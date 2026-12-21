#!/usr/bin/env lua
-- Retrieval benchmark: would a stronger embedding model help local Lean provers?
--
--   lua scripts/embbench/run.lua [--model NAME] [--endpoint URL] [--batch N]
--        [--no-instruct] [--pool-only] [--baseline-only] [--verbose]
--
-- Every question is an invented Mathlib name a local model used, plus the
-- intent in words (scripts/embbench/questions.tsv). For each, a pool of 300
-- Mathlib theorems (the true one, nearest neighbours from the lemma finder,
-- random fill) is ranked by cosine similarity to "<invented>: <intent>".
-- Reports hit@1, hit@5, MRR for the embedder and for the lemma finder.
--
-- Add another model later with one flag, e.g.
--   lua scripts/embbench/run.lua --model Qwen3-Embedding-8B-GGUF
--   lua scripts/embbench/run.lua --endpoint http://ovms:8000/v3/embeddings --model OpenVINO/Qwen3-Embedding-0.6B-int8-ov
-- Second stage: rerank the embedder's top 20 (--rerank-top N) with
--   --rerank-endpoint http://ovms:8000/v3/rerank --rerank-model OpenVINO/Qwen3-Reranker-0.6B-int8-ov
-- One request at a time; 503 / model-not-loaded waits and retries.
-- Scratch: lean/.lake/tmp-embbench/ (pool cache, embedding cache by sha256).

local HOME = os.getenv("HOME")
local ROOT = arg[0]:match("^(.*)/scripts/embbench/[^/]*$") or "."
local SCRATCH = ROOT .. "/lean/.lake/tmp-embbench"
local RECORDS = HOME .. "/.cache/tillandsias-project/lemma-index/records.tsv"
local FINDER = (os.getenv("CARGO_TARGET_DIR") or (HOME .. "/.cache/tillandsias-project/cargo/target"))
  .. "/release/lemma-finder"
local POOL_SIZE = 300

local opt = { model = "Qwen3-Embedding-4B-GGUF", endpoint = "http://inference:13305/api/v1/embeddings",
  batch = 16, instruct = true, rerank_top = 20 }
do
  local i = 1
  while i <= #arg do
    local a = arg[i]
    if a == "--model" then opt.model = arg[i + 1]; i = i + 1
    elseif a == "--endpoint" then opt.endpoint = arg[i + 1]; i = i + 1
    elseif a == "--batch" then opt.batch = tonumber(arg[i + 1]); i = i + 1
    elseif a == "--rerank-endpoint" then opt.rerank_endpoint = arg[i + 1]; i = i + 1
    elseif a == "--rerank-model" then opt.rerank_model = arg[i + 1]; i = i + 1
    elseif a == "--rerank-top" then opt.rerank_top = tonumber(arg[i + 1]); i = i + 1
    elseif a == "--no-instruct" then opt.instruct = false
    elseif a == "--pool-only" then opt.pool_only = true
    elseif a == "--baseline-only" then opt.baseline_only = true
    elseif a == "--verbose" then opt.verbose = true
    else io.stderr:write("unknown flag " .. a .. "\n"); os.exit(2) end
    i = i + 1
  end
end

local function sh(cmd)
  local p = assert(io.popen(cmd, "r")); local s = p:read("a"); p:close(); return s
end
local function q(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
sh("mkdir -p " .. q(SCRATCH))

---------------------------------------------------------------- sha256
local function sha256(msg)
  local k = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 }
  local M = 0xffffffff
  local function rr(x, n) return ((x >> n) | (x << (32 - n))) & M end
  local h0, h1, h2, h3, h4, h5, h6, h7 =
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  local len = #msg
  msg = msg .. "\128" .. string.rep("\0", (55 - len) % 64) .. string.pack(">I8", len * 8)
  local w = {}
  for chunk = 1, #msg, 64 do
    for i = 0, 15 do w[i] = string.unpack(">I4", msg, chunk + i * 4) end
    for i = 16, 63 do
      local s0 = rr(w[i - 15], 7) ~ rr(w[i - 15], 18) ~ (w[i - 15] >> 3)
      local s1 = rr(w[i - 2], 17) ~ rr(w[i - 2], 19) ~ (w[i - 2] >> 10)
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) & M
    end
    local a, b, c, d, e, f, g, h = h0, h1, h2, h3, h4, h5, h6, h7
    for i = 0, 63 do
      local S1 = rr(e, 6) ~ rr(e, 11) ~ rr(e, 25)
      local ch = (e & f) ~ ((~e & M) & g)
      local t1 = (h + S1 + ch + k[i + 1] + w[i]) & M
      local S0 = rr(a, 2) ~ rr(a, 13) ~ rr(a, 22)
      local mj = (a & b) ~ (a & c) ~ (b & c)
      local t2 = (S0 + mj) & M
      h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M, c, b, a, (t1 + t2) & M
    end
    h0 = (h0 + a) & M; h1 = (h1 + b) & M; h2 = (h2 + c) & M; h3 = (h3 + d) & M
    h4 = (h4 + e) & M; h5 = (h5 + f) & M; h6 = (h6 + g) & M; h7 = (h7 + h) & M
  end
  return string.format("%08x%08x%08x%08x%08x%08x%08x%08x", h0, h1, h2, h3, h4, h5, h6, h7)
end

---------------------------------------------------------------- questions
local questions = {}
for l in io.lines(ROOT .. "/scripts/embbench/questions.tsv") do
  local a, b, c, d = l:match("^([^\t]+)\t([^\t]+)\t([^\t]+)\t([^\t]+)$")
  if a then questions[#questions + 1] = { invented = a, intent = b, real = c, file = d } end
end

---------------------------------------------------------------- pool
-- Pool file: one question per block: "#<idx>\t<finder_rank or 0>" then "name<TAB>text" lines.
local POOL_FILE = SCRATCH .. "/pool.tsv"

local function finder_names(query)
  local out = sh(FINDER .. " search " .. q(query) .. " -k 100 --no-check 2>&1")
  local names = {}
  for name in out:gmatch("\n?([^\n%s]+)  [%w_.]+:%d+  [%d.]+") do names[#names + 1] = name end
  return names
end

local function build_pool()
  io.stderr:write("building candidate pools (lemma finder + records.tsv)\n")
  local is_thm = {}
  for l in io.lines(RECORDS) do
    local n, kind = l:match("^([^\t]+)\t([^\t]+)\t")
    if kind == "theorem" then is_thm[n] = true end
  end
  local pools = {}
  local wanted = {}
  for qi, qu in ipairs(questions) do
    assert(is_thm[qu.real], "true name is not a theorem record: " .. qu.real)
    local words = qu.invented:gsub("[._']", " ")
    local primary = finder_names(qu.intent)
    local ranks = {}
    local ri = 0
    for _, n in ipairs(primary) do
      if is_thm[n] then ri = ri + 1; if not ranks[n] then ranks[n] = ri end end
    end
    local order, seen = { qu.real }, { [qu.real] = true }
    local function add(list)
      for _, n in ipairs(list) do
        if is_thm[n] and not seen[n] and #order < POOL_SIZE then seen[n] = true; order[#order + 1] = n end
      end
    end
    add(primary)
    add(finder_names(qu.invented .. ": " .. qu.intent))
    add(finder_names(words))
    pools[qi] = { order = order, rank = ranks[qu.real] or 0 }
    for _, n in ipairs(order) do wanted[n] = true end
  end
  -- second pass: signatures, plus a reservoir of random theorems for fill
  math.randomseed(20261220)
  local reservoir, seen_thm, R = {}, 0, 4000
  local sig = {}
  for l in io.lines(RECORDS) do
    local n, kind, _, _, s = l:match("^([^\t]+)\t([^\t]+)\t([^\t]+)\t([^\t]+)\t([^\t]*)")
    if kind == "theorem" then
      if wanted[n] then sig[n] = s end
      seen_thm = seen_thm + 1
      if #reservoir < R then reservoir[#reservoir + 1] = { n, s }
      else local j = math.random(seen_thm); if j <= R then reservoir[j] = { n, s } end end
    end
  end
  local f = assert(io.open(POOL_FILE, "w"))
  local ridx = 0
  for qi, p in ipairs(pools) do
    local inpool = {}
    for _, n in ipairs(p.order) do inpool[n] = true end
    local entries = {}
    for _, n in ipairs(p.order) do entries[#entries + 1] = { n, sig[n] } end
    while #entries < POOL_SIZE do
      ridx = ridx + 1
      local e = reservoir[ridx]
      if not inpool[e[1]] then inpool[e[1]] = true; entries[#entries + 1] = e end
    end
    f:write("#", qi, "\t", p.rank, "\n")
    for _, e in ipairs(entries) do
      local text = e[2]:gsub("[\t\n\r]", " ")
      text = text:sub(1, 300)
      f:write(e[1], "\t", text, "\n")
    end
  end
  f:close()
end

local function load_pool()
  local f = io.open(POOL_FILE, "r")
  if not f then build_pool(); f = assert(io.open(POOL_FILE, "r")) end
  local pools, cur = {}, nil
  for l in f:lines() do
    local qi, rank = l:match("^#(%d+)\t(%d+)$")
    if qi then cur = { rank = tonumber(rank), entries = {} }; pools[tonumber(qi)] = cur
    else
      local n, t = l:match("^([^\t]+)\t(.*)$")
      while #t > 0 and not utf8.len(t) do t = t:sub(1, -2) end -- 300-byte cut may split a character
      cur.entries[#cur.entries + 1] = { name = n, text = t }
    end
  end
  f:close()
  return pools
end

local pools = load_pool()
for _, p in ipairs(pools) do
  p.text_of = {}
  for _, e in ipairs(p.entries) do p.text_of[e.name] = e.text end
end
if opt.rerank_endpoint and not opt.rerank_model then io.stderr:write("--rerank-endpoint needs --rerank-model\n"); os.exit(2) end
if #pools ~= #questions then
  io.stderr:write("pool/question count mismatch; delete " .. POOL_FILE .. " to rebuild\n"); os.exit(1)
end
if opt.pool_only then print("pool ready: " .. #questions .. " questions"); os.exit(0) end

---------------------------------------------------------------- metrics
local function summarize(label, ranks)
  local n, h1, h5, mrr = #ranks, 0, 0, 0
  for _, r in ipairs(ranks) do
    if r > 0 then
      if r == 1 then h1 = h1 + 1 end
      if r <= 5 then h5 = h5 + 1 end
      mrr = mrr + 1 / r
    end
  end
  print(string.format("%-34s n=%d  hit@1=%.3f  hit@5=%.3f  MRR=%.3f", label, n, h1 / n, h5 / n, mrr / n))
end

local base_ranks = {}
for qi = 1, #questions do base_ranks[qi] = pools[qi].rank end
if opt.baseline_only then summarize("lemma-finder (intent only)", base_ranks); os.exit(0) end

---------------------------------------------------------------- embeddings
local CACHE = SCRATCH .. "/cache-" .. opt.model:gsub("[^%w_.-]", "_")
sh("mkdir -p " .. q(CACHE))
local requests = 0

local function cache_path(text)
  local h = sha256(opt.model .. "\0" .. text)
  return CACHE .. "/" .. h:sub(1, 2) .. "/" .. h, h:sub(1, 2)
end

local function json_str(s)
  return '"' .. s:gsub('[%c"\\]', function(c)
    local m = { ['"'] = '\\"', ["\\"] = "\\\\", ["\n"] = "\\n", ["\r"] = "\\r", ["\t"] = "\\t" }
    return m[c] or string.format("\\u%04x", c:byte())
  end) .. '"'
end

local function request(texts)
  local parts = {}
  for i, t in ipairs(texts) do parts[i] = json_str(t) end
  local body = '{"model":' .. json_str(opt.model) .. ',"input":[' .. table.concat(parts, ",") .. "]}"
  local bf = SCRATCH .. "/req.json"
  local f = assert(io.open(bf, "w")); f:write(body); f:close()
  local wait = 10
  while true do
    requests = requests + 1
    local resp = sh("curl -s -m 600 -w '\\n%{http_code}' -H 'Content-Type: application/json' --data-binary @"
      .. q(bf) .. " " .. q(opt.endpoint))
    local code = resp:match("\n(%d+)$")
    local payload = resp:gsub("\n%d+$", "")
    if code == "200" and payload:find('"embedding"', 1, true) then
      local vecs = {}
      for arr in payload:gmatch('"embedding"%s*:%s*%[(.-)%]') do
        local v = {}
        for num in arr:gmatch("[-+0-9.eE]+") do v[#v + 1] = tonumber(num) end
        vecs[#vecs + 1] = v
      end
      if #vecs == #texts then return vecs end
      io.stderr:write("got " .. #vecs .. " vectors for " .. #texts .. " inputs; retrying\n")
    else
      io.stderr:write(string.format("endpoint answered %s (%s); waiting %ds\n", tostring(code),
        payload:sub(1, 120):gsub("%s+", " "), wait))
    end
    sh("sleep " .. wait)
    wait = math.min(wait * 2, 120)
  end
end

local mem = {}
local function embed_all(texts)
  local need, seen = {}, {}
  for _, t in ipairs(texts) do
    local path, shard = cache_path(t)
    if not mem[path] then
      local f = io.open(path, "rb")
      if f then
        local raw = f:read("a"); f:close()
        local v = {}
        for i = 1, #raw // 4 do v[i] = string.unpack("<f", raw, (i - 1) * 4 + 1) end
        mem[path] = v
      elseif not seen[path] then
        seen[path] = true; need[#need + 1] = { text = t, path = path, shard = shard }
      end
    end
  end
  for i = 1, #need, opt.batch do
    local chunk, ts = {}, {}
    for j = i, math.min(i + opt.batch - 1, #need) do chunk[#chunk + 1] = need[j]; ts[#ts + 1] = need[j].text end
    local vecs = request(ts)
    for j, item in ipairs(chunk) do
      local v = vecs[j]
      local norm = 0
      for _, x in ipairs(v) do norm = norm + x * x end
      norm = math.sqrt(norm)
      local packed = {}
      for k, x in ipairs(v) do v[k] = x / norm; packed[k] = string.pack("<f", v[k]) end
      sh("mkdir -p " .. q(CACHE .. "/" .. item.shard))
      local f = assert(io.open(item.path, "wb")); f:write(table.concat(packed)); f:close()
      mem[item.path] = v
    end
  end
  local out = {}
  for i, t in ipairs(texts) do out[i] = mem[(cache_path(t))] end
  return out
end

local function rerank(query, docs)
  local parts = {}
  for i, t in ipairs(docs) do parts[i] = json_str(t) end
  local body = '{"model":' .. json_str(opt.rerank_model) .. ',"query":' .. json_str(query)
    .. ',"documents":[' .. table.concat(parts, ",") .. "]}"
  local bf = SCRATCH .. "/rerank-req.json"
  local f = assert(io.open(bf, "w")); f:write(body); f:close()
  local wait, tries = 10, 0
  while true do
    tries = tries + 1
    local resp = sh("curl -s -m 300 -w '\n%{http_code}' -H 'Content-Type: application/json' --data-binary @"
      .. q(bf) .. " " .. q(opt.rerank_endpoint))
    local code = resp:match("\n(%d+)$")
    local payload = resp:gsub("\n%d+$", "")
    if code == "200" and payload:find("relevance_score", 1, true) then
      local scores = {}
      for obj in payload:gmatch("{[^{}]*}") do
        local idx = obj:match('"index"%s*:%s*(%d+)')
        local sc = obj:match('"relevance_score"%s*:%s*([-+0-9.eE]+)')
        if idx and sc then scores[tonumber(idx) + 1] = tonumber(sc) end
      end
      return scores
    end
    io.stderr:write(string.format("rerank endpoint answered %s (%s)\n", tostring(code), payload:sub(1, 120):gsub("%s+", " ")))
    if code == "000" or code == "404" or tries >= 6 then io.stderr:write("rerank endpoint unavailable; giving up\n"); os.exit(3) end
    sh("sleep " .. wait); wait = math.min(wait * 2, 120)
  end
end

---------------------------------------------------------------- run
local INSTRUCT = "Instruct: Given the name and intent of a Lean 4 Mathlib lemma that does not exist, "
  .. "retrieve the statement of the real Mathlib theorem that was meant\nQuery: "
local t0 = os.time()
local ranks, detail = {}, {}
for qi, qu in ipairs(questions) do
  local qtext = qu.invented .. ": " .. qu.intent
  if opt.instruct then qtext = INSTRUCT .. qtext end
  local texts = { qtext }
  for _, e in ipairs(pools[qi].entries) do texts[#texts + 1] = e.text end
  local vecs = embed_all(texts)
  local qv = vecs[1]
  local scored = {}
  for i, e in ipairs(pools[qi].entries) do
    local v, dot = vecs[i + 1], 0
    for k = 1, #qv do dot = dot + qv[k] * v[k] end
    scored[i] = { e.name, dot }
  end
  table.sort(scored, function(a, b) return a[2] > b[2] end)
  if opt.rerank_endpoint then
    local top = math.min(opt.rerank_top, #scored)
    local docs = {}
    for i = 1, top do docs[i] = pools[qi].text_of[scored[i][1]] end
    local sc = rerank(qu.invented .. ": " .. qu.intent, docs)
    local head = {}
    for i = 1, top do head[i] = { scored[i][1], sc[i] or -1e9 } end
    table.sort(head, function(a, b) return a[2] > b[2] end)
    for i = 1, top do scored[i] = head[i] end
  end
  local r = 0
  for i, s in ipairs(scored) do if s[1] == qu.real then r = i; break end end
  ranks[qi] = r
  detail[qi] = { top = scored[1][1] }
  io.stderr:write(string.format("[%d/%d] %-34s embedder rank %3d  finder rank %3d  (%ds, %d requests)\n",
    qi, #questions, qu.invented, r, base_ranks[qi], os.time() - t0, requests))
end

print(string.format("model=%s instruct=%s pool=%d questions=%d seconds=%d requests=%d",
  opt.model, tostring(opt.instruct), POOL_SIZE, #questions, os.time() - t0, requests))
summarize("embedder " .. opt.model .. (opt.rerank_endpoint and (" + rerank " .. opt.rerank_model) or ""), ranks)
summarize("lemma-finder (intent only)", base_ranks)
if opt.verbose then
  for qi, qu in ipairs(questions) do
    print(string.format("%-34s -> %-34s embedder=%d finder=%d top=%s", qu.invented, qu.real, ranks[qi],
      base_ranks[qi], detail[qi].top))
  end
end

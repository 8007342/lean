#!/usr/bin/env lua
-- Batches of the art pipeline (plan/art-pipeline.md): Blender layouts, then the studio's paint workflow, one job at a time.
--
--   lua scripts/art_batch.lua prepare lean/art/batch/<name>.json [explore|final] [scene=seed ...]
--       renders the layouts (blender-python), stages them and the canon picture under /work/tmp/imagegen/batch/<name>/,
--       and writes the jobs, one JSON object a line, to /work/tmp/imagegen/batch/<name>/jobs.jsonl: the exact arguments of
--       studio.queue_workflow. Submit them one at a time, in a GPU window: a ticket sent while another runs is refused
--       (runtime_busy) and not retried.
--   lua scripts/art_batch.lua collect lean/art/batch/<name>.json <done.tsv>
--       done.tsv: one line per finished job, `job-id<TAB>output png`. Copies each render to lean/art/<key>/hq/ as WebP
--       (1600x1000 and the full 3200x2000), records it in lean/art/<group>/candidates-hq.json with every input, and lays
--       out a contact sheet per scene. Nothing is chosen: the operator chooses (lean/art/tools/choose.mjs).
--   lua scripts/art_batch.lua wait <manifest> <scene> <steps> <count> <first seed> <submitted at, unix s>
--       waits for that ticket's renders in the studio folder and appends them to done.tsv
--   lua scripts/art_batch.lua --self-test
local ROOT = (arg and arg[0] or ""):match("^(.*)/scripts/[^/]+$") or "."
if not ROOT:match("^/") then local p = io.popen("cd '" .. ROOT .. "' && pwd"); ROOT = p:read("l"); p:close() end
local STAGE = "/work/tmp/imagegen/batch"

local function read(p) local f = io.open(p); if not f then return nil end local s = f:read("a"); f:close(); return s end
local function write(p, s) local f = assert(io.open(p, "w"), "cannot write " .. p); f:write(s); f:close() end
local function q(s) return "'" .. tostring(s):gsub("'", "'\\''") .. "'" end
local function sh(cmd)
  local p = io.popen("cd " .. q(ROOT) .. " && " .. cmd .. " 2>&1 < /dev/null"); local o = p:read("a"); local _, _, c = p:close(); return o, c
end
local function sha12(path) return (sh("sha256sum " .. q(path)):match("^(%x+)") or "?"):sub(1, 12) end

-- JSON: enough for the manifests (objects, arrays, strings, numbers, booleans).
local function decode(s)
  local i = 1
  local function ws() i = s:find("[^ \t\r\n]", i) or #s + 1 end
  local val
  local function str()
    local out, j = {}, i + 1
    while true do
      local c = s:sub(j, j)
      if c == '"' then i = j + 1; return table.concat(out) end
      if c == "\\" then
        local e = s:sub(j + 1, j + 1)
        if e == "u" then out[#out + 1] = utf8.char(tonumber(s:sub(j + 2, j + 5), 16)); j = j + 6
        else out[#out + 1] = ({ n = "\n", t = "\t", r = "\r", b = "\b", f = "\f" })[e] or e; j = j + 2 end
      else out[#out + 1] = c; j = j + 1 end
    end
  end
  val = function()
    ws()
    local c = s:sub(i, i)
    if c == "{" then
      local o = {}; i = i + 1; ws()
      if s:sub(i, i) == "}" then i = i + 1; return o end
      while true do
        ws(); local k = str(); ws(); i = i + 1; o[k] = val(); ws()
        local d = s:sub(i, i); i = i + 1
        if d == "}" then return o end
      end
    elseif c == "[" then
      local a = {}; i = i + 1; ws()
      if s:sub(i, i) == "]" then i = i + 1; return a end
      while true do
        a[#a + 1] = val(); ws()
        local d = s:sub(i, i); i = i + 1
        if d == "]" then return a end
      end
    elseif c == '"' then return str()
    elseif s:sub(i, i + 3) == "true" then i = i + 4; return true
    elseif s:sub(i, i + 4) == "false" then i = i + 5; return false
    elseif s:sub(i, i + 3) == "null" then i = i + 4; return nil
    else local n = s:match("^-?[%d.eE+-]+", i); i = i + #n; return tonumber(n) end
  end
  return val()
end
local function encode(v, ind)
  ind = ind or ""
  local t = type(v)
  if t == "string" then
    return '"' .. v:gsub('[%c"\\]', function(c)
      if c == '"' then return '\\"' elseif c == "\\" then return "\\\\" elseif c == "\n" then return "\\n" end
      return string.format("\\u%04x", c:byte())
    end) .. '"'
  elseif t == "number" then return math.type(v) == "integer" and tostring(v) or string.format("%.4g", v)
  elseif t == "boolean" then return tostring(v)
  elseif t == "nil" then return "null" end
  local n = 0
  for _ in pairs(v) do n = n + 1 end
  local inner, parts = ind .. "  ", {}
  if n == #v then
    if n == 0 then return "[]" end
    for _, x in ipairs(v) do parts[#parts + 1] = inner .. encode(x, inner) end
    return "[\n" .. table.concat(parts, ",\n") .. "\n" .. ind .. "]"
  end
  local keys = {}
  for k in pairs(v) do keys[#keys + 1] = k end
  table.sort(keys)
  for _, k in ipairs(keys) do parts[#parts + 1] = inner .. encode(k) .. ": " .. encode(v[k], inner) end
  return "{\n" .. table.concat(parts, ",\n") .. "\n" .. ind .. "}"
end
local function oneline(v) return (encode(v):gsub("\n%s*", " ")) end

-- The prompt of a scene: its own words with {setting}, {tlatoani} and {macron} filled in, after the shared style.
local function prompt(M, sc)
  local body = sc.prompt:gsub("{(%w+)}", function(k) return assert(M[k], "no " .. k .. " in the manifest") end)
  return M.style .. " " .. body .. " No text, no letters, no numbers, no speech bubbles, no captions."
end

local function validate_settings(M)
  for _, sc in ipairs(M.scenes) do
    local text = type(sc.prompt) == "string" and sc.prompt or ""
    local named
    if text:find("{setting}", 1, true) then
      named = type(M.setting) == "string" and M.setting:match("%S")
    else
      named = text:match("^%s*Setting:%s*%S") or text:match("[.!?]%s+Setting:%s*%S")
    end
    assert(named, "scene " .. tostring(sc.scene or "?") ..
      " must name its setting with {setting} or a sentence starting 'Setting:'")
  end
end

local function name_of(path) return path:match("([^/]+)%.json$") end

local function prepare(path, mode, picks)
  local M = decode(assert(read(ROOT .. "/" .. path), "no manifest " .. path))
  validate_settings(M)
  local name, dir = name_of(path), STAGE .. "/" .. name_of(path)
  mode = mode or "explore"
  -- Blender runs in its own container, which sees the checkout but not /work: render there, then copy.
  local tmp = ROOT .. "/lean/.lake/tmp-art/" .. name
  sh("mkdir -p " .. q(dir .. "/layouts") .. " " .. q(tmp))
  -- A scene's layout comes from the manifest's block-out script (scenes by name), from its own script (`blockout`, which
  -- writes clay.png), or from a file kept in lean/art (`layout`, for pictures whose layout has no script).
  local named = {}
  for _, sc in ipairs(M.scenes) do
    if sc.layout then
      assert(select(2, sh("magick " .. q(ROOT .. "/" .. sc.layout) .. " " .. q(dir .. "/layouts/" .. sc.scene .. ".png"))) == 0, "cannot copy " .. sc.layout)
    elseif sc.blockout then
      local own = tmp .. "/" .. sc.scene
      sh("mkdir -p " .. q(own))
      local out, code = sh("blender-python " .. q(sc.blockout) .. " " .. q(own))
      if code ~= 0 then io.stderr:write(out); error("the block-out of " .. sc.scene .. " failed") end
      sh("cp " .. q(own .. "/clay.png") .. " " .. q(dir .. "/layouts/" .. sc.scene .. ".png"))
    else named[#named + 1] = q(sc.blockout_scene or sc.scene) end
  end
  if #named > 0 then
    local out, code = sh("blender-python " .. q(M.blockout) .. " " .. q(tmp) .. " " .. table.concat(named, " "))
    if code ~= 0 then io.stderr:write(out); error("the block-out failed") end
    for _, sc in ipairs(M.scenes) do
      if not sc.layout and not sc.blockout then
        sh("cp " .. q(tmp .. "/" .. (sc.blockout_scene or sc.scene) .. ".png") .. " " .. q(dir .. "/layouts/" .. sc.scene .. ".png"))
      end
    end
  end
  local canon = dir .. "/canon.png"
  if not read(canon) then
    local _, c = sh("curl -sfL --max-time 120 -o " .. q(canon) .. " " .. q(M.canon.url))
    assert(c == 0, "cannot fetch the canon picture " .. M.canon.url)
  end
  local jobs, n = {}, 0
  for _, sc in ipairs(M.scenes) do
    local layout = dir .. "/layouts/" .. sc.scene .. ".png"
    assert(read(layout), "no layout for " .. sc.scene)
    local seeds = mode == "final" and { picks[sc.scene] } or M.explore.seeds
    for _, seed in ipairs(seeds) do
      if seed then
        n = n + 1
        local steps = mode == "final" and M.final.steps or M.explore.steps
        jobs[#jobs + 1] = oneline({
          id = string.format("%s-%d-%d", sc.scene, seed, steps), scene = sc.scene, seed = seed, steps = steps,
          workflow = M.workflow, init_image = canon, inputs = { layout = layout },
          overrides = { seed = seed, ["$node:11.steps"] = steps, prompt = prompt(M, sc), negative_prompt = M.negative },
          layout_sha = sha12(layout), canon_sha = sha12(canon) })
      end
    end
  end
  write(dir .. "/jobs.jsonl", table.concat(jobs, "\n") .. "\n")
  print(string.format("prepared %d jobs in %s/jobs.jsonl (%s); about %d min at %d s a job", n, dir, mode, math.ceil(n * (mode == "final" and 421 or 259) / 60), mode == "final" and 421 or 259))
end

local function collect(path, done)
  local M = decode(assert(read(ROOT .. "/" .. path), "no manifest " .. path))
  local name, dir = name_of(path), STAGE .. "/" .. name_of(path)
  local jobs = {}
  for l in (read(dir .. "/jobs.jsonl") or ""):gmatch("[^\n]+") do local j = decode(l); jobs[j.id] = j end
  local scenes = {}
  for _, sc in ipairs(M.scenes) do scenes[sc.scene] = sc end
  local recp = ROOT .. "/lean/art/" .. name .. "/candidates-hq.json"
  local rec = decode(read(recp) or "[]")
  local have = {}
  for _, r in ipairs(rec) do have[r.id] = true end
  local sheets = {}
  for l in assert(read(done), "no " .. done):gmatch("[^\n]+") do
    local id, png = l:match("^(%S+)\t(%S+)$")
    local j = id and jobs[id]
    if id and not j then
      -- A job that was submitted but not staged (a final chosen after exploring): its record comes from the manifest.
      local scene, seed, steps = id:match("^(.+)%-(%d+)%-(%d+)$")
      local sc = scene and scenes[scene]
      if sc then
        local layout, canon = dir .. "/layouts/" .. scene .. ".png", dir .. "/canon.png"
        j = { id = id, scene = scene, seed = tonumber(seed), steps = tonumber(steps), workflow = M.workflow,
          overrides = { prompt = prompt(M, sc), negative_prompt = M.negative }, layout_sha = sha12(layout), canon_sha = sha12(canon) }
      end
    end
    if j and not have[id] then
      local sc = scenes[j.scene]
      local to = ROOT .. "/lean/art/" .. sc.key .. "/hq"
      sh("mkdir -p " .. q(to))
      -- Explore renders keep only 1600x1000 (about 250 KB); a final keeps the full 3200x2000 too, for the site's large size.
      local final = j.steps == M.final.steps
      local full, small = final and (to .. "/" .. id .. "-3200.webp") or nil, to .. "/" .. id .. ".webp"
      if full then assert(select(2, sh("magick " .. q(png) .. " -quality 90 " .. q(full))) == 0, "cannot convert " .. png) end
      assert(select(2, sh("magick " .. q(png) .. " -resize 1600x1000 -quality 88 " .. q(small))) == 0, "cannot convert " .. png)
      rec[#rec + 1] = { id = id, key = sc.key, scene = j.scene, alt = sc.alt, chosen = false, faults = "not yet reviewed",
        file = small:sub(#ROOT + 2), full = full and full:sub(#ROOT + 2) or nil, output_sha = sha12(png),
        steps = { { workflow = j.workflow, seed = j.seed, sampler_steps = j.steps, prompt = j.overrides.prompt,
          negative_prompt = j.overrides.negative_prompt, inputs = { "canon " .. M.canon.file .. " " .. j.canon_sha,
            M.blockout .. " " .. j.scene .. " " .. j.layout_sha } } } }
      sheets[j.scene] = sheets[j.scene] or {}
      table.insert(sheets[j.scene], small)
    end
  end
  sh("mkdir -p " .. q(ROOT .. "/lean/art/" .. name))
  write(recp, encode(rec) .. "\n")
  for scene, files in pairs(sheets) do
    local args = {}
    for _, f in ipairs(files) do args[#args + 1] = q(f) end
    sh("magick montage " .. table.concat(args, " ") .. " -tile " .. #files .. "x1 -geometry 800x500+6+6 " .. q(dir .. "/sheet-" .. scene .. ".jpg"))
  end
  print(string.format("collected into %s; contact sheets in %s/sheet-<scene>.jpg", recp:sub(#ROOT + 2), dir))
end

-- Waits for the studio's output of one ticket and records it in done.tsv: the newest job folder made after `after`
-- (seconds since 1970) that holds `count` renders with their provenance. Seeds are seed, seed + 1, ... as the studio runs them.
local function wait(path, scene, steps, count, seed, after)
  local dir, studio = STAGE .. "/" .. name_of(path), "/work/tmp/imagegen/studio"
  while true do
    for d in sh("ls -t " .. q(studio)):gmatch("[^\n]+") do
      local ms = tonumber(d:match("^st%-(%d+)%-"))
      if ms and ms / 1000 >= after then
        local n = select(2, sh("ls " .. q(studio .. "/" .. d)):gsub("provenance%.json", ""))
        if n >= count then
          local f = assert(io.open(dir .. "/done.tsv", "a"))
          for k = 0, count - 1 do
            f:write(string.format("%s-%d-%d\t%s/%s/%04d_00001_.png\n", scene, seed + k, steps, studio, d, k))
          end
          f:close()
          print("recorded " .. count .. " renders of " .. scene .. " from " .. d)
          return
        end
      end
    end
    sh("sleep 15")
  end
end

local function self_test()
  local M = decode('{"style":"S.","setting":"a room","tlatoani":"T","macron":"m","x":[1,2.5,true],"u":"\\u00e9"}')
  assert(M.x[2] == 2.5 and M.x[3] == true and M.u == "é", "decode")
  assert(prompt(M, { prompt = "In {setting}, {tlatoani} and {macron}." }) == "S. In a room, T and m. No text, no letters, no numbers, no speech bubbles, no captions.", "prompt")
  assert(decode(oneline({ a = { 1, 2 }, b = "q\"" })).b == 'q"', "round trip")
  validate_settings({ setting = "a room", scenes = { { scene = "placeholder", prompt = "In {setting}." } } })
  validate_settings({ scenes = { { scene = "sentence", prompt = "A room is ready. Setting: a greenhouse." } } })
  local ok, err = pcall(validate_settings, { setting = "a room", scenes = { { scene = "zeta", prompt = "A character stands by a desk." } } })
  assert(not ok and tostring(err):find("zeta", 1, true), "missing setting names the scene")
  local missing_value = pcall(validate_settings, { scenes = { { scene = "empty", prompt = "Setting: {setting}." } } })
  assert(not missing_value, "setting placeholder requires a manifest setting")
  local real = decode(assert(read(ROOT .. "/lean/art/batch/fermat-margin.json")))
  validate_settings(real)
  for _, sc in ipairs(real.scenes) do assert(not prompt(real, sc):find("{"), sc.scene .. ": an unfilled {name}") end
  print("ok: art_batch self-test")
end

local cmd = arg[1]
if cmd == "--self-test" then self_test()
elseif cmd == "prepare" and arg[2] then
  local picks = {}
  for i = 4, #arg do local s, n = arg[i]:match("^(.-)=(%d+)$"); if s then picks[s] = tonumber(n) end end
  prepare(arg[2], arg[3], picks)
elseif cmd == "collect" and arg[2] and arg[3] then collect(arg[2], arg[3])
elseif cmd == "wait" and arg[7] then wait(arg[2], arg[3], tonumber(arg[4]), tonumber(arg[5]), tonumber(arg[6]), tonumber(arg[7]))
else io.stderr:write("usage: art_batch.lua prepare <manifest> [explore|final] [scene=seed ...] | collect <manifest> <done.tsv> | --self-test\n"); os.exit(2) end

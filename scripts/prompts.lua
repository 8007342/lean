-- The request each prover was trained on, from its model card, so that a test measures the model and not our words.
-- Returns the system message (or nil) and the user message for a Lean file that ends in `sorry`.
--   Goedel-Prover V2 and V3, Pythagoras-Prover 4B: "Complete the following Lean 4 code", no system message.
--   Kimina-Prover Distill 8B and 1.7B: their system message, then the problem in words and the formal statement.
--   BFS-Prover V2 takes one proof state followed by ":::" and is not a chat model: see `steps` in swarm.lua.
--   Every other model gets `general`, our own instructions.
local function family(model)
  local m = model:lower()
  if m:find("goedel", 1, true) or m:find("pythagoras", 1, true) then return "complete" end
  if m:find("kimina", 1, true) then return "kimina" end
  if m:find("bfs%-prover") then return "steps" end
  return "general"
end
local function request(model, file, words, general)
  local kind = family(model)
  if kind == "complete" then
    return nil, "Complete the following Lean 4 code:\n\n```lean4\n" .. file .. "```\n\nBefore producing the Lean 4 code to formally "
      .. "prove the given theorem, provide a detailed proof plan outlining the main proof steps and strategies.\nThe plan should highlight "
      .. "key ideas, intermediate lemmas, and proof structures that will guide the construction of the final formal proof."
  elseif kind == "kimina" then
    words = words:gsub("%s+", " "):gsub("^ ", ""):gsub(" $", "")
    return "You are an expert in mathematics and Lean 4.", "Think about and solve the following problem step by step in Lean 4."
      .. (words ~= "" and "\n# Problem:" .. words or "") .. "\n# Formal statement:\n```lean4\n" .. file .. "\n```\n"
  end
  assert(kind ~= "steps", "BFS-Prover answers one proof state at a time, not a whole file")
  return general, file
end
return { family = family, request = request }

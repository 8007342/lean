"""Parallel streams and cancel-on-close. Runs where http://inference:13305 resolves.
usage: par.py <model> <prompt-file> <streams,comma-separated>"""
import http.client, json, sys, threading, time

model, prompt, levels = sys.argv[1], open(sys.argv[2]).read(), [int(x) for x in sys.argv[3].split(",")]
HOST, PORT, API = "inference", 13305, "/api/v1"


def post(body, timeout=900):
    c = http.client.HTTPConnection(HOST, PORT, timeout=timeout)
    c.request("POST", API + "/chat/completions", json.dumps(body), {"content-type": "application/json"})
    return c, c.getresponse()


def body(i, n, stream=False):
    return {"model": model, "max_tokens": n, "temperature": 0.6, "stream": stream,
            "messages": [{"role": "user", "content": "Request %d at %f.\n%s" % (i, time.time(), prompt)}]}


def one(i, n, out):
    t = time.time()
    try:
        c, r = post(body(i, n))
        d = json.loads(r.read())
        c.close()
        out.append((d["usage"]["completion_tokens"], d["usage"]["prompt_tokens"], time.time() - t))
    except Exception as e:
        out.append(("error", repr(e)[:200], time.time() - t))


for k in levels:
    out, t = [], time.time()
    ts = [threading.Thread(target=one, args=(i, 512, out)) for i in range(k)]
    [x.start() for x in ts]
    [x.join() for x in ts]
    wall = time.time() - t
    bad = [o for o in out if o[0] == "error"]
    toks = sum(o[0] for o in out if o[0] != "error")
    print(json.dumps({"model": model, "streams": k, "errors": bad, "tokens": toks, "wall_s": round(wall, 2),
                      "aggregate_tps_incl_prefill": round(toks / wall, 1),
                      "slowest_s": round(max(o[2] for o in out), 2)}), flush=True)

# Cancel: fill every slot (max level) with long streams, close them all, then time a short request.
# If generation went on, the short request would wait for the abandoned ones.
def short():
    out = []
    one(99, 16, out)
    return out[0]

base = short()
conns = []
for i in range(max(levels)):
    c, r = post(body(i, 4000, True))
    r.read(200)
    conns.append((c, r))
time.sleep(1)
for c, r in conns:
    r.close()
    c.close()
after = short()
print(json.dumps({"model": model, "cancel_check": True, "short_request_idle": base, "short_request_after_closing_all": after}), flush=True)

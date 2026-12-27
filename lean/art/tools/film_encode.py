"""From the pictures of a film to the files of the website: AV1, H.264 for the devices without AV1, a poster and the last picture.

    python3 lean/art/tools/film_encode.py FRAMES_DIR OUT_DIR           needs ffmpeg with libsvtav1, libx264 and libwebp

Then it checks what it made: the number of pictures, the size of the files, the colours, and at every stop the picture of the film against the rendered picture.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

SRC, OUT, WIDTH, LIMIT = sys.argv[1], sys.argv[2], 960, 1_000_000
film = json.load(open(f"{SRC}/film.json"))
FPS, N = film["fps"], film["frames"]
VF = f"scale={WIDTH}:-2:flags=lanczos:out_color_matrix=bt709:out_range=tv,format=yuv420p,setparams=range=tv:colorspace=bt709:color_primaries=bt709:color_trc=bt709"
KEYS = ",".join(f"{f / FPS:.4f}" for f in film["chapters"])                       # one can go back to the start of a part at once
COMMON = ["-pix_fmt", "yuv420p", "-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709", "-color_range", "tv", "-movflags", "+faststart", "-an"]
CODECS = {"av1": ["-c:v", "libsvtav1", "-preset", "4", "-crf", "38", "-g", "240", "-svtav1-params", "tune=0"],
          "h264": ["-c:v", "libx264", "-preset", "veryslow", "-crf", "23", "-tune", "animation", "-profile:v", "high", "-level", "4.0", "-g", "240", "-force_key_frames", KEYS]}


def ff(*a):
    r = subprocess.run(["ffmpeg", "-hide_banner", "-y", *a], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr[-800:]
    return r.stderr


def name(c):
    return f"{OUT}/film-{WIDTH}.{c}.mp4"


def make(c):
    ff("-framerate", str(FPS), "-i", f"{SRC}/f%04d.png", "-vf", VF, *CODECS[c], *COMMON, name(c))


def check(c):
    q = json.loads(subprocess.run(["ffprobe", "-v", "error", "-count_packets", "-show_streams", "-of", "json", name(c)], capture_output=True, text=True, check=True).stdout)["streams"]
    assert len(q) == 1 and int(q[0]["nb_read_packets"]) == N, "every picture is in the film, and there is no sound"
    assert q[0]["color_space"] == q[0]["color_transfer"] == q[0]["color_primaries"] == "bt709"
    size = os.path.getsize(name(c))
    assert size <= LIMIT, size
    pick = "+".join(f"eq(n,{f})" for f in film["stops"])
    log = ff("-i", name(c), "-framerate", str(FPS), "-i", f"{SRC}/f%04d.png",
             "-lavfi", f"[0:v]select='{pick}'[a];[1:v]{VF},select='{pick}'[b];[a][b]ssim=stats_file=-", "-f", "null", "-")
    worst = float(re.search(r"All:([\d.]+)", log).group(1))
    assert worst > 0.97, (c, worst)
    return {"file": os.path.basename(name(c)), "bytes": size, "sha256": hashlib.sha256(open(name(c), "rb").read()).hexdigest(), "ssimAtTheStops": round(worst, 4)}


os.makedirs(OUT, exist_ok=True)
assert len([f for f in os.listdir(SRC) if re.fullmatch(r"f\d{4}\.png", f)]) == N, "all pictures are rendered"
with ThreadPoolExecutor() as ex:
    list(ex.map(make, CODECS))
    files = dict(zip(CODECS, ex.map(check, CODECS)))
for n, f in (("poster", 0), ("last", N - 1)):
    ff("-i", f"{SRC}/f{f:04d}.png", "-vf", f"scale={WIDTH}:-2:flags=lanczos", "-c:v", "libwebp", "-q:v", "82", f"{OUT}/{n}.webp")
with open(f"{OUT}/film.json", "w") as h:
    json.dump({**film, "files": files}, h, indent=1, ensure_ascii=False)
    h.write("\n")
stops = " ".join(str(f) for f in film["stops"])
steps = "\n".join(f"      <li>{a} over {b} to {c}</li>" for a, b, c in ([f"({x}, {y})".replace("-", "\u2212") for x, y in j] for j in film.get("jumpsFromOverTo", [])))
note = f"<p>{film['names']}</p>" if "names" in film else ""
h = film["size_px"][1] * WIDTH // film["size_px"][0]
with open(f"{OUT}/figure.html", "w") as page:
    page.write(f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>{film["title"]}</title>
<style>body{{margin:0 auto;max-width:60rem;padding:1rem;font:1.1rem/1.5 system-ui}} .film{{margin:0}} .film video{{display:block;width:100%;height:auto;aspect-ratio:{WIDTH}/{h}}}
.film button{{min-width:3rem;min-height:3rem;font:inherit}} .film output{{padding:0 1rem;font-variant-numeric:tabular-nums}}</style>
<!-- Made by lean/art/tools/film_encode.py. The figure below is what a page needs, with film.js. -->
<figure class="film" data-fps="{FPS}" data-stops="{stops}">
  <video controls muted playsinline preload="none" width="{WIDTH}" height="{h}" poster="poster.webp" aria-describedby="film-text">
    <source src="film-{WIDTH}.av1.mp4" type='video/mp4; codecs="av01.0.04M.08"'>
    <source src="film-{WIDTH}.h264.mp4" type='video/mp4; codecs="avc1.640028"'>
  </video>
  <p><button type="button" data-step="-1" aria-label="One jump back">\u25c0</button><output aria-live="polite"></output><button type="button" data-step="1" aria-label="Next jump">\u25b6</button></p>
  <p data-failed role="status" hidden>The film could not be loaded. The jumps are written below.</p>
  <figcaption id="film-text">{film["text"]}
    <details><summary>The jumps in words</summary>{note}<ol>
{steps}
    </ol></details>
  </figcaption>
</figure>
<script src="../../tools/film.js" defer></script>
</html>
""")
print("ok:film-encoded", film["name"], {c: v["bytes"] for c, v in files.items()}, {c: v["ssimAtTheStops"] for c, v in files.items()})

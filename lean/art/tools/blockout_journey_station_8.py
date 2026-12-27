"""Block-out for station-8 of `journey`; the scene is in stations.py.

    blender-python lean/art/tools/blockout_journey_station_8.py OUT_DIR [--draft]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stations  # noqa: E402

if __name__ == "__main__":
    stations.run(8)

"""Put every topic directory of tools/ on sys.path.

The Python tools share one flat module namespace (module names are unique
across tools/), but the probe scripts live in topic subdirectories. A script in
a subdirectory starts with a two-line prelude that puts tools/ on sys.path and
imports this module; a script in tools/ itself only needs `import _toolpath`
when it imports a module from a subdirectory.
"""
import os
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
TOPICS = ['fibration', 'gray', 'homotopy_polygraphs', 'relative_coherence', 'surface']

for _d in [ROOT] + [os.path.join(ROOT, _t) for _t in TOPICS]:
    if _d not in sys.path:
        sys.path.append(_d)

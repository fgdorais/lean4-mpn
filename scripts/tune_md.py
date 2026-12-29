#!/usr/bin/env python3
# Copyright © 2026 François G. Dorais. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Turns the outputs of `lake exe tune64` (or `tune32`) on several machines into one Markdown table
of each width: the thresholds found on each machine against the defaults.

    scripts/tune_md.py DIR

reads every `tune.txt` under `DIR` (the artifacts of the Tune workflow, one folder each, named
after the run's matrix entry) and prints the tables. A threshold that differs from its default by
more than a fifth is in bold. Outputs without the final `options = { … }` line, from runs that
failed, are listed as missing.
"""

import os
import re
import sys

OPTS = re.compile(r'^\s*options = \{(.*)\}\s*$', re.M)
KV = re.compile(r'w(32|64)_(\w+) = "(\d+)"')
DEFAULT = re.compile(r'^Default: (.*?)^\s*$', re.M | re.S)
FIELD = re.compile(r'(\w+) := (\d+)')


def read(path):
    """(width, machine, found, defaults) of one output, or (None, machine, None, None)."""
    with open(path, encoding='utf-8', errors='replace') as f:
        text = f.read()
    first = text.splitlines()[0] if text else ''
    machine = first.removeprefix('Runner: ') or os.path.basename(os.path.dirname(path))
    m = OPTS.search(text)
    d = DEFAULT.search(text)
    if not m or not d:
        return None, machine, None, None
    kvs = KV.findall(m.group(1))
    width = kvs[0][0] if kvs else None
    found = {k: int(v) for _, k, v in kvs}
    defaults = {k: int(v) for k, v in FIELD.findall(d.group(1))}
    return width, machine, found, defaults


def main(root):
    runs = {}
    missing = []
    for dirpath, _, files in sorted(os.walk(root)):
        if 'tune.txt' in files:
            width, machine, found, defaults = read(os.path.join(dirpath, 'tune.txt'))
            if width is None:
                missing.append(os.path.basename(dirpath))
            else:
                runs.setdefault(width, []).append((machine, found, defaults))
    for width in sorted(runs, reverse=True):
        rs = runs[width]
        print(f'## Thresholds of {width}-bit limbs\n')
        for i, (machine, _, _) in enumerate(rs, 1):
            print(f'{i}. {machine}')
        print()
        print('| threshold | default | ' + ' | '.join(str(i) for i in range(1, len(rs) + 1)) + ' |')
        print('|---|---:|' + '---:|' * len(rs))
        for k in rs[0][1]:
            dft = rs[0][2].get(k)
            cells = []
            for _, found, _ in rs:
                v = found.get(k)
                far = v is not None and dft is not None and \
                    max(v, dft) > 1.2 * max(1, min(v, dft))
                cells.append('' if v is None else f'**{v}**' if far else str(v))
            print(f'| `{k}` | {"" if dft is None else dft} | ' + ' | '.join(cells) + ' |')
        print()
    if missing:
        print('Missing (the run failed): ' + ', '.join(missing))


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else '.')

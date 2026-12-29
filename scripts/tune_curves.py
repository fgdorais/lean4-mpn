#!/usr/bin/env python3
# Copyright © 2026 François G. Dorais. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Combines the cost curves of `lake exe tune64 curve` from several machines into the value of each
threshold whose worst slowdown over the machines is least.

    scripts/tune_curves.py [--md] [--margin=P] FILE...

Each file is the output of one or more runs on one machine, named by its first `Runner: …` line,
else by the file's name; files with the same name are the same machine. For each machine and
threshold, the time of each value at each size is the fastest over its runs, the slowdown of a
value at a size is its time over the best value's there, and the cost of a value is the geometric
mean of its slowdowns over the sizes. The value chosen has the least worst cost over the machines,
then the least mean cost; it replaces the library's value only if its worst cost is less by more
than the margin, 2% by default, since the slowdowns against the best value at each size carry the
noise of the timings. The other thresholds stay at the library's values while one is
measured, so a choice that moves one threshold far may move the best values of those it feeds.

Prints, for each threshold, the library's value, the value chosen and its worst and mean cost
against those of the library's value; with `--md`, a Markdown table, and the cost of each value on
each machine below it.
"""

import math
import os
import sys


def read(path):
    """(machine, {threshold: (default, {(size, value): ns})})."""
    machine = None
    curves = {}
    with open(path, encoding='utf-8', errors='replace') as f:
        for line in f:
            if machine is None and line.startswith('Runner: '):
                machine = line[len('Runner: '):].strip()
            f_ = line.split()
            if len(f_) >= 4 and f_[0] == '#' and f_[1] == 'curve':
                curves.setdefault(f_[2], (int(f_[4]), {}))
            elif len(f_) == 5 and f_[0] == 'curve':
                name, n, v, t = f_[1], int(f_[2]), int(f_[3]), int(f_[4])
                times = curves.setdefault(name, (None, {}))[1]
                times[(n, v)] = min(t, times.get((n, v), t))
    return machine or os.path.basename(path), curves


def costs(times):
    """{value: geometric mean slowdown over the sizes where every value was timed}."""
    sizes = sorted({n for n, _ in times})
    values = sorted({v for _, v in times})
    logs = {v: [] for v in values}
    for n in sizes:
        row = {v: times.get((n, v)) for v in values}
        if any(t is None or t <= 0 for t in row.values()):
            continue
        best = min(row.values())
        for v in values:
            logs[v].append(math.log(row[v] / best))
    return {v: math.exp(sum(ls) / len(ls)) for v, ls in logs.items() if ls}


def main(args):
    md = '--md' in args
    margin = next((float(a.split('=', 1)[1]) for a in args if a.startswith('--margin=')), 2.0)
    files = [a for a in args if not a.startswith('--')]
    machines = {}
    for path in files:
        machine, curves = read(path)
        m = machines.setdefault(machine, {})
        for name, (dflt, times) in curves.items():
            d, ts = m.setdefault(name, [dflt, {}])
            if d is None:
                m[name][0] = dflt
            for k, t in times.items():
                ts[k] = min(t, ts.get(k, t))
    names = []
    for m in machines.values():
        for name in m:
            if name not in names:
                names.append(name)
    order = list(machines)

    def pct(c):
        return f'{100 * (c - 1):+.1f}%'

    if md:
        print('| threshold | library | chosen | worst | mean | worst at library '
              '| mean at library |')
        print('|---|---:|---:|---:|---:|---:|---:|')
    details = []
    for name in names:
        per = {mc: costs(machines[mc][name][1]) for mc in order if name in machines[mc]}
        dflt = next((machines[mc][name][0] for mc in order if name in machines[mc]), None)
        values = sorted(set.intersection(*(set(c) for c in per.values()))) if per else []
        if not values:
            continue
        worst = {v: max(c[v] for c in per.values()) for v in values}
        mean = {v: math.exp(sum(math.log(c[v]) for c in per.values()) / len(per)) for v in values}
        best = min(values, key=lambda v: (round(worst[v], 3), mean[v]))
        at = dflt if dflt in worst else None
        if at is not None and worst[best] > worst[at] - margin / 100:
            best = at
        wl = pct(worst[at]) if at is not None else ''
        ml = pct(mean[at]) if at is not None else ''
        if md:
            mark = '' if best == dflt else '**'
            print(f'| `{name}` | {dflt} | {mark}{best}{mark} | {pct(worst[best])} | '
                  f'{pct(mean[best])} | {wl} | {ml} |')
        else:
            print(f'{name:15} library {dflt}  chosen {best}  worst {pct(worst[best])} '
                  f'mean {pct(mean[best])}  (library: worst {wl}, mean {ml})')
        details.append((name, values, per))
    if md:
        print()
        print('Machines: ' + '; '.join(f'{i + 1}. {mc}' for i, mc in enumerate(order)))
        for name, values, per in details:
            print(f'\n<details><summary><code>{name}</code></summary>\n')
            cols = [i for i, mc in enumerate(order) if mc in per]
            print('| value | ' + ' | '.join(str(i + 1) for i in cols) + ' |')
            print('|---:|' + '---:|' * len(cols))
            for v in values:
                print(f'| {v} | ' + ' | '.join(pct(per[order[i]][v]) for i in cols) + ' |')
            print('\n</details>')


if __name__ == '__main__':
    main(sys.argv[1:])

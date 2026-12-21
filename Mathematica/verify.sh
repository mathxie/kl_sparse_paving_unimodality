#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
# A load abort or an incomplete run must not pass silently.
WolframKernel -noprompt <<'WL'
ok = CheckAbort[Get["paper.wl"], False];
If[TrueQ[ok] && TrueQ[SPKL`success], Exit[0], Exit[1]];
WL

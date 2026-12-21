#!/usr/bin/env bash
# Run from a fresh checkout after 'lake exe cache get'.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean --version
lake build
lake env lean SparsePaving/AxiomAudit.lean | grep 'AXIOM_AUDIT_PASS'
lake env lean ProofRouteAudit.lean | grep 'PROOF_ROUTE_AUDIT_PASS'
lake env lean Statements.lean

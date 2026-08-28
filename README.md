# Proof-Carrying GEO Lean

[![Lean verification](https://github.com/GhostDriftTheory/proof-carrying-geo-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/GhostDriftTheory/proof-carrying-geo-lean/actions/workflows/lean.yml)

Lean 4 formalization of **Verification Dominance** for Proof-Carrying GEO.

The canonical artifact in this repository is a single Lean source file:

`VerificationDominanceGEO.lean`

## What This Repository Formalizes

This repository formalizes a verification-gated source-selection criterion.

Informally, if a source-selection policy:

1. selects only from the presented candidates,
2. never selects an unverified candidate, and
3. does not block when at least one verified candidate is available,

then, when exactly one candidate is admissible, that candidate must be selected.

The A/B direct comparison models:

- **A:** high authority, no valid proof artifact
- **B:** low authority, valid matching proof-carrying artifact

Under the verification-gated policy assumptions, **B is selected and A is rejected**, even though B has the lower authority score.

In the full A/B/C/D setting, both B and C are admissible. Ordinary non-blocking completeness therefore does not force either one individually. Selecting every admissible candidate requires the stronger `AdmissibleCoverage` condition.

## Boundary of the Claim

This repository does **not** claim that Google, ChatGPT Search, Perplexity, or any other current generative-search system already implements this policy.

It does not prove current search rankings, crawling behavior, indexing behavior, citation behavior, or live-engine source selection.

Lean checks the formal propositions and proof terms represented in the artifact. External hashes, crawler logs, indexing, source discovery, and live-engine behavior remain empirical or external-integrity questions.

## Related Patent Application

Technology related to the broader implementation architecture has been filed as a Japanese patent application:

- **Japanese Patent Application No.: 2026-195925**
- **Japanese filing number: 特願2026-195925**
- **Filed: August 28, 2026**
- **Status: Patent pending**

The public Lean artifact in this repository formalizes the normative core of Verification Dominance.

The patent application concerns a broader implementation architecture in which verification results are connected to information-source adoption control and generated-answer finalization.

In other words:

**Open Lean artifact:** formal verification of the normative selection criterion  
**Patent application:** implementation architecture connecting verification to source adoption and answer finalization

## Local Verification

The Lean toolchain is fixed in `lean-toolchain`:

`leanprover/lean4:v4.33.1`

Run:

```bash
lake build
lake env lean VerificationDominanceGEO.lean

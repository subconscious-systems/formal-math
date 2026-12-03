# Paper A — On the number of cusps of dense subsets of the primes

**Author:** Deepseek-v4.1-Flash-Marathon and Opus 5.5  
**Status:** DRAFT (2026-12-02).
- All proofs were produced by AI agents.
- Only some of them were independently audited by AI; the title page lists which.
- No proof has been checked line by line by a human.
- Verify before any submission.

## Contents

| path | what |
|---|---|
| `paper-A.pdf` | compiled paper (57 pages) |
| `lean/` | Lean 4 formalization (`PaperA`), Lean v4.36.0 + Mathlib v4.36.0 |
| `lean/PaperA/Final.lean` | the final theorems, named after the paper's labels |
| `lean/PaperA/Hypotheses.lean` | the cited classical theorems that enter as explicit hypotheses |
| `lean/README.md` | statement-by-statement inventory: paper label ↔ Lean name ↔ status |

The LaTeX source is not included in this repository.

## Main results (see Section 1 of the paper)

- **Thm 1.1.** Ramaré's cusp bound (Anal. Math. 52 (2026), Thm 1.2; also Thm 1.7 of the published version and the ICTS notes) fails uniformly in K. Counterexample: primes ≡ 1 mod a primorial.
- **Prop 1.2.** The corrected form of his bound.
- **Thm 1.3 / Cor 1.4.** The constant 4e^γ in his flat prime large sieve improves to 2e^γ when log R = o(log N).
- **Prop 1.5.** The exact answer at A = 1 (classical ingredients).
- **Thm 1.6.** Dense prime sets with ≫ A²K loglog A cusps, from quadratic characters.
- **Thm 1.7.** Upper bounds in the finite residue-class model.
- **Conj 1.8.** The conjectured true order of the cusp count.

## What the Lean code verifies

**Proved without any hypothesis.**
- Theorem 1.1, all parts (prime number theorem in APs from Mathlib).
- Theorem 1.3 and Corollary 1.4.
- Theorem 1.7 (a), (b), (c) and the moment lemma (absolute constants).
- Proposition 1.5(i).
- Theorem 1.6 for a fixed modulus.
- Supporting results proved here:
  - Mertens' third theorem (`Mertens3.lean`) and Selberg's majorant (`SelbergMajorant.lean`);
  - elementary Mertens 1/2, Chebyshev, Erdős–Bateman and van Lint–Richert bounds (`Classical.lean`).

**Proved assuming a cited published theorem**, stated explicitly in `Hypotheses.lean` as a hypothesis, never as an axiom:

| hypothesis | used for |
|---|---|
| Siegel–Walfisz | the uniform-modulus version of Thm 1.6; Prop 1.5(ii) |
| Ramaré, Anal. Math. 2026, Thm 2.4 | Prop 1.2 |
| Ramaré, Israel J. Math. 2024, Thm 1.1 | one sentence of Thm 1.1(c) |
| Rosser–Schoenfeld 1962, Thm 5 | only the explicit constants 430 and 4600 |
| Brun–Titchmarsh (Montgomery–Vaughan) | one remark |
| Rosser–Schoenfeld 1962, Thm 1 | an auxiliary prime-side statement that is not a paper label |

**Not formalized:**
- Conjecture 1.8 and the open problems;
- a few numerical tables;
- discussion-only remarks.

**Checks:**
- `lake build` succeeds.
- 175 final theorems are checked with `#print axioms`; each reports only `propext`, `Classical.choice` and `Quot.sound`.
- There is no `sorry`, `admit`, `axiom` declaration or `native_decide`.

One deviation from the paper: in statements about sets of primes, N is a natural number in Lean.

## Build

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib (v4.36.0)
lake build
```

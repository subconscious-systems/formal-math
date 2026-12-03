# Paper A — Lean 4 formalization

Formal companion to the draft *On the number of cusps of dense subsets of the primes*
(`../paper/`). The draft and its proofs were produced by AI agents and have **not** been checked
line by line by a human. The Lean library checks the Lean statements listed below; whether each
Lean statement says the same thing as the paper statement it is listed against is an informal
judgement (made by the agents and by two independent AI fidelity audits), not something Lean
certifies.

The final form of every formalized statement is in **`PaperA/Final.lean`** (namespace
`PaperA.Final`), named after the paper's labels. This README is generated from that file and
from `PaperA/Hypotheses.lean`.

## Status (final integration, 2026-12-02)

| check | result |
|---|---|
| `lake build` | **success**, 18286 jobs, 0 errors; root `PaperA.lean` imports all 17 modules |
| warnings in project code | only in `ConstantSieve.lean` (6 linter warnings: unused `<;>`, unused simp arguments; one `Try this` info) and Lake's module-system notices for `Basic.lean`, `ProductMoment.lean`; none in `Final.lean` |
| `sorry`, `admit`, `axiom` declarations, `native_decide`, `decide +native`, `ofReduceBool`, `opaque`, `@[extern]`, `implemented_by`, `unsafe`, `skipKernelTC` | none (grep over `PaperA.lean`, `PaperA/*.lean`; the only hits are the words "sorry"/"native_decide" inside two docstrings) |
| `set_option` | one: `set_option exponentiation.threshold 1000 in` (`ConstantSieve.lean`, a performance option; no soundness effect) |
| kernel computation | `decide +kernel` in `Classical` (6), `Counterexample` (9), `FiniteProduct` (3), `Kdep2` (17); checked by the kernel, adds no axiom |
| `#print axioms` | all 505 lines printed during `lake build` (every module ends with them; 175 in `Final.lean`) are exactly `[propext, Classical.choice, Quot.sound]`; a separate file `import PaperA` + `#print axioms` on all 175 `PaperA.Final.*` names (and on `Mertens3.mertensThird`, `SelbergMajorant.selbergMajorant`, `Construction.ratio_Qy`, `ConstantMain.prop_const_explicit_of_data`) gives the same |
| literature hypotheses | only as explicit arguments `H_... : PaperA.Hyp.X` (Props in `Hypotheses.lean`), never as axioms; see [Remaining classical hypotheses](#remaining-classical-hypotheses) |
| `lakefile.toml`, `lake-manifest.json` | unchanged |

## How to build

```sh
cd lean            # this folder
lake build         # builds PaperA.lean and all modules in PaperA/, prints the axiom checks
```

Single module: `lake env lean PaperA/Final.lean`. In this folder Mathlib is already built under
`.lake/`; on a fresh checkout run `lake exe cache get` first (needs network access). With
everything else built, `lake env lean PaperA/Final.lean` takes about 4 s.

To repeat the axiom check by hand:

```lean
import PaperA
#print axioms PaperA.Final.thm_constant_R
#print axioms PaperA.Final.thm_Kdep
-- ... one line per theorem; the full list is at the end of PaperA/Final.lean
```

## Toolchain

| item | value |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`) |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`) |
| lean options | `autoImplicit = false`, `relaxedAutoImplicit = false` (`lakefile.toml`) |

## Layout

| file | content | namespace |
|---|---|---|
| `PaperA.lean` | root; imports every module | — |
| `PaperA/Basic.lean` | `eC`, `T`, `distZ`, `IsCusp`, `WellSpaced` | `PaperA` |
| `PaperA/Hypotheses.lean` | literature hypotheses `Hyp.*`, shared definitions, interface Props | `PaperA.Hyp`, `PaperA.Shared`, `PaperA.Interface` |
| `PaperA/Counterexample.lean` | first version of `thm:Kdep` (finite core, numerics) | `PaperA.Kdep` |
| `PaperA/OneCusp.lean` | `prop:Aone`(i) | `PaperA` |
| `PaperA/GaussFlat.lean` | finite model of `thm:construction`; `thm:finite`(c) | `PaperA.GaussFlat` |
| `PaperA/CuspCS.lean` | the Cauchy–Schwarz cusp bound (claim D0; not a paper label) | `PaperA.CuspCS` |
| `PaperA/ProductMoment.lean` | Steps 1–2 of `lem:moment`; `lem:s6-local`(i),(ii),(iv); `lem:s5-crt` (general) | `PaperA.ProductMoment` |
| `PaperA/Classical.lean` | Mertens 1–2, Chebyshev, Erdős–Bateman, van Lint–Richert, Landau | `PaperA.Classical` |
| `PaperA/Mertens3.lean` | **Mertens' third theorem, proved** (`mertensThird : Hyp.MertensThird`) | `PaperA.Mertens3` |
| `PaperA/SelbergMajorant.lean` | **Selberg's majorant, proved** (`selbergMajorant : Hyp.SelbergMajorant`) | `PaperA.SelbergMajorant` |
| `PaperA/Kdep2.lean` | `thm:Kdep` (all parts), `prop:corrected`, `prop:Aone`(ii), `lem:Kdep-*`, `rem:Kdep-*` | `PaperA.Kdep2` |
| `PaperA/Construction.lean` | `thm:construction`, `cor:s5-monotone`, `prop:s5-everyA`, §5 lemmas | `PaperA.Construction` |
| `PaperA/FiniteCoset.lean` | `thm:finite`(a),(c), `lem:s6-Phi`, `lem:s6-charsum`, `prop:s6-coset`, `lem:remarks-Kone` | `PaperA.FiniteCoset` |
| `PaperA/FiniteProduct.lean` | `thm:finite`(b), `lem:moment`, `lem:s6-mertens`, `lem:s6-local`(iii), `rem:s6-energy` | `PaperA.FiniteProduct` |
| `PaperA/ConstantSieve.lean` | §4 sieve weights: `lem:const-Ra31`, `lem:const-eta`, `lem:const-weights`, `lem:const-dyadic` | `PaperA.ConstantSieve` |
| `PaperA/ConstantMain.lean` | `lem:const-kernel`, large sieve, `prop:const-*`, `thm:constant`, `cor:cuspconst`, `rem:const-farey` | `PaperA.ConstantMain` |
| `PaperA/Final.lean` | final statements, named after paper labels; all interfaces and the two proved hypotheses discharged | `PaperA.Final` |

Each module begins with a docstring that maps its theorems to paper labels and lists its
deviations and what it does not formalize.

## Conventions

* `eC x = exp(2πix)`; `T P α = ∑_{p∈P} e(αp)`; `IsCusp P A α :⇔ ‖T P α‖ ≥ #P/A`;
  `distZ x` is the distance to the nearest integer; `WellSpaced δ X` means
  `distZ (x − x') ≥ δ` for distinct `x, x' ∈ X`. Points of `ℝ/ℤ` are real representatives.
* `Kdep.RamareSetting N P`: `#P ≥ 2` and every `p ∈ P` is a prime with `N ≤ p²`, `p ≤ N`.
  `K = Kdep.Kpar P N = N/(#P log N)`. `A'² = A²K(1 + (Nδ)⁻¹)`.
* `ℛ_δ(𝒫*, A)` is not a Lean object (except `Kdep2.Dmax` for `δ = 1/N`): "`ℛ ≥ M`" is "there is
  a `δ`-well spaced `X` of `A`-cusps with `#X = M`", "`ℛ ≤ g`" is "every such `X` has `#X ≤ g`".
* `o(1)` statements are written with explicit quantifiers (`∀ ε > 0, ∃ N₀ …`); the encoding is
  stated in each docstring (for `thm:constant`: `∀ ε ∃ t₀ N₀ κ > 0`, `t₀ ≤ R ≤ N^κ`, uniformly in
  `δ`, the point set and the coefficients, the paper's §4.1).
* **`N` is a natural number** in every statement about sets of primes `𝒫*` (paper: real
  `N ≥ 2`). For refutations and constructions this is harmless; the upper bounds
  (`prop_corrected*`, `cor_cuspconst*`, `prop_Aone_ii` upper half, `rem_Kdep_BT`) are proved only
  for integer `N`. Theorem 1.3 itself (`thm_constant_*`) is stated for real `N`.
* Mathlib's `primorial y = ∏_{p≤y} p` is the modulus `M_y` of `thm:Kdep`, **not** the paper's
  `\primorial{y} = ∏_{p<y} p` (that one is `Shared.primorialBelow`). `Construction.Qy y` is
  `Q_y = ∏_{3≤p≤y} p`.
* In the finite model `ψ_m = ZMod.stdAddChar`, proved equal to `j ↦ e(j/m)`. `GaussFlat`,
  `CuspCS` and `ProductMoment` each define their own `ĥ`/`Spec`; `Final` uses `GaussFlat`'s.

## Remaining classical hypotheses

These are the only analytic inputs not proved in the library. Each is a `Prop` in
`PaperA/Hypotheses.lean` whose docstring quotes the published statement and argues that the
`Prop` is no stronger than it (checked by an independent AI hypothesis audit, which also checked
the Rosser–Schoenfeld and Brun–Titchmarsh Props numerically).

| `Prop` (`PaperA.Hyp.`) | statement | exact reference | used by (in `Final`) |
|---|---|---|---|
| `SiegelWalfisz` | `∀ B > 0, ∀ A, ∃ C`: `|π(x;q,a) − li(x)/φ(q)| ≤ C x/(log x)^A` for `x ≥ 3`, `1 ≤ q ≤ (log x)^B`, `(a,q) = 1` (weaker than the published `exp(−c√log x)` error) | A. Walfisz, Math. Z. 40 (1936); H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Ch. 22; paper `lem:prelim-pnt`(iii) | `prop_Aone_ii`, `thm_construction_i`, `_ii_iii`, `_ratio`, `_Qy`, `rem_const_farey`, `rem_const_farey_best_constant` (`c* ≥ 1/2`), `lem_prelim_pnt_iii`, `lem_s5_SW` |
| `BrunTitchmarshMV` | `π(x+y;q,a) − π(x;q,a) < 2y/(φ(q) log(y/q))` for `x, y > 0`, `(a,q) = 1`, `q < y` | H. L. Montgomery, R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 2; paper `lem:prelim-pnt`(iv) | `rem_Kdep_BT` only |
| `RamareThm24Explicit` | `∑_{x∈X} |∑_{p≤N} u_p e(xp)|² ≤ 19 (N+δ⁻¹)/log N · log(2|X|) ∑|u_p|²` for `N ≥ 10⁴`, `X` `δ`-well spaced | O. Ramaré, Anal. Math. 52 (2026), 1175–1219, Theorem 2.4 (explicit part) | `prop_corrected`, `prop_corrected_asymp`, `rem_Kdep_lemma81` |
| `RamareThm24Asymptotic` | the same with factor `4e^γ + η` for `N ≥ N₁(η)`, `|X| ≥ R₁(η)` | same, Theorem 2.4 (asymptotic part) | `prop_corrected_asymp` |
| `Ramare24Thm11` | the same shape with constant `280` for `N ≥ 1000` | O. Ramaré, *Notes on restriction theory in the primes*, Israel J. Math. 261 (2024), 717–738, Theorem 1.1 (read from arXiv:2109.10180v2) | `thm_Kdep_c_Ra24` only |
| `RS62Theorem5` | `∃ B ≤ 0.2615`: `log log x + B − 1/(2log²x) < ∑_{p≤x} 1/p` (`x > 1`) and `∑_{p≤x} 1/p < log log x + B + 1/(2log²x)` (`x ≥ 286`) | J. B. Rosser, L. Schoenfeld, Illinois J. Math. 6 (1962), 64–94, Theorem 5 | `lem_moment_430`, `thm_finite_b_4600`, `lem_s6_mertens`, `rem_s6_energy`, `rem_s6_energy_A4` (only the explicit constants; the `∃ C` forms `lem_moment`, `thm_finite_b` are unconditional) |
| `RS62Theorem1Upper` | `π(x) < x/log x · (1 + 3/(2 log x))` for `x > 1` | same paper, Theorem 1, (3.2) | `D0_prime_card_le_RS` only (not a paper label) |

`Hypotheses.lean` also contains `RS62Theorem9` and `RS62Theorem4Lower`; no module uses them.

### Hypotheses that are now theorems

| former hypothesis | proved as | method |
|---|---|---|
| `Hyp.MertensThird` (`(∏_{p≤x} p/(p−1))/log x → e^γ`) | `PaperA.Mertens3.mertensThird` = `Final.mertens_third` | Abel summation, Mathlib's `γ = −∫ log log`, Euler product and the pole of `ζ` at `1` |
| `Hyp.SelbergMajorant` (`lem:const-majorant`: `ψ ≥ 1_{[0,N]}`, `ψ̂ = 0` off `[−δ, δ]`, `∫ψ = N + δ⁻¹`) | `PaperA.SelbergMajorant.selbergMajorant` = `Final.lem_const_majorant` | Beurling's function, Fejér kernel, Mathlib's Poisson summation and Fourier inversion |

Every `Final` theorem that needed one of these is stated twice: `X_of_hyp` keeps the hypothesis
as an argument, `X` is the final form with it discharged.

### Interfaces discharged in `Final.lean`

`Interface.Mertens2BigO` (`Classical.mertens2_bigO`), `Mertens3BigO`
(`Classical.mertens3_bigO mertens_third`), `ErdosSum` (`Classical.erdos_sum`), `LandauBound`
(`Classical.landau_bound mertens_third`), `VanLintRichert` (`Classical.vanLint_richert`), the
sieve package `SieveMajorantPackage` (`ConstantSieve.sieveMajorantPackage`), and the old
`H_PNT_AP` of `Counterexample.lean` (`Kdep2.pnt_ap_Pstar`, from Mathlib's PNT in APs).

## Inventory: every paper statement

Status: **unconditional** = no hypothesis; **conditional (X)** = takes `Hyp.X` as an argument;
**partial** = only the parts named in the notes are formalized; **not formalized**;
**no math content** = discussion only. All Lean names are in `PaperA.Final` unless a namespace
is given.

### Main results (§1)

| paper statement | Lean name(s) | status | notes |
|---|---|---|---|
| Theorem 1.1 `thm:Kdep`, main statement (`|𝒫*| ≥ 2`, `ℛ(𝒫*,1) ≥ M`, `K ≤ (1+o(1))φ(M)`, `liminf ℛ/K ≥ M/φ(M) = ∏_{p≤y} p/(p−1)`) | `thm_Kdep`; `thm_Kdep_eventually` (any `M ≥ 2`) | unconditional | `liminf` encoded as `∀ ε > 0`, eventually `ℛ/K ≥ (1−ε)M/φ(M)`. PNT in APs for a fixed modulus is Mathlib's |
| Theorem 1.1, `eq:intro-Kdep`: `M/φ(M) = (e^γ + o(1)) log y` | `thm_Kdep_mertens` | unconditional | |
| Theorem 1.1(a) | `thm_Kdep_a`, `thm_Kdep_a_no_uniform_bound` (threshold `10⁴`), `thm_Kdep_a_no_uniform_bound_from` (any threshold `N₀`) | unconditional | |
| Theorem 1.1(b) (constants 19, 20; asymptotic form at `A = 1`; second reading) | `thm_Kdep_b`, `thm_Kdep_b_of_ratio` | unconditional | Ramaré's statements are transcribed as Props (`Kdep.RamareExplicitBound`, `Kdep.RamareAsymptoticBoundAtOne`, `Kdep2.RamareAsymptoticSecondReading`); faithfulness is an informal judgement |
| Theorem 1.1(c) ([Ra26, Thm 1.7] pointwise and integrated, [RaICTS] Thms 9.2 and D, the `O(A²K log A)` attributed to [Ra24]) | `thm_Kdep_c`, `thm_Kdep_c_RaICTS_parts` | unconditional | refuted for every `C₂` and threshold `N₀`; the integrated bound is refuted at `A = 2` via `D(𝒫*,a)/a³ ≥ M/8` instead of the paper's `3/8` integral; each conjunct of Thms 9.2 and D fails separately |
| Theorem 1.1(c), [Ra24] paragraph (`R ≤ 280A'² log 2R`, `R < 443A'² log(560A'²)`) | `thm_Kdep_c_Ra24` | conditional (`Ramare24Thm11`) | requires `N ≥ 1000` |
| Proposition 1.2 `prop:corrected` (`R ≤ 19A'² log 2R`, `R < 30.07A'² log(38A'²)`; `(4e^γ+o(1))A'² log A'²`) | `prop_corrected`, `prop_corrected_asymp` | conditional (`RamareThm24Explicit`; asymptotic part also `RamareThm24Asymptotic`) | `X = ∅` needs no extra hypothesis (Chebyshev bound); integer `N` |
| Theorem 1.3 `thm:constant` (form with `R = |B|`, form with `s(f)`, dual form `eq:intro-dual`) | `thm_constant_R`, `thm_constant_s`, `thm_constant_dual` | **unconditional** | `o(1)` encoded as `∀ ε ∃ t₀ N₀ κ > 0`, `t₀ ≤ R ≤ N^κ` (§4.1); uniform in `δ`, `B`, `f`; real `N` |
| Corollary 1.4 `cor:cuspconst` (both sentences) | `cor_cuspconst`, `cor_cuspconst_one_over_N` | **unconditional** | range `A₀² ≤ A'² ≤ N^{2κ'}`; the `δ = 1/N` form for every `ε > 0`; integer `N` |
| Proposition 1.5(i) `prop:Aone`(i) | `prop_Aone_i` | unconditional | valid for any finite `P ⊂ [0, N]`, `#P ≥ 2`; primality not used |
| Proposition 1.5(ii) (`ℛ₁^max = (e^γ+o(1)) K log log K` for `K ≤ (log N)^C`) | `prop_Aone_ii` | conditional (`SiegelWalfisz`) | upper bound for every admissible `𝒫*`, lower bound exhibits one `𝒫*`; integer `N` |
| Theorem 1.6 `thm:construction`, fixed modulus `m₁` (`K → 2`, cusps at `A₀(1+o(1))`, ratio) | `thm_construction_fixed` | unconditional | Mathlib's PNT in APs; gives `K → 2` without the rate |
| Theorem 1.6(i) (`K = 2 + O(1/log N)` uniformly for `m₁ ≤ (log N)^C`) | `thm_construction_i` | conditional (`SiegelWalfisz`) | |
| Theorem 1.6(ii), (iii) | `thm_construction_ii_iii` | conditional (`SiegelWalfisz`) for (ii); (iii) unconditional | |
| Theorem 1.6, ratio `ℛ/(A²K) ≥ (1−o(1))(√m₁−1)²/φ(m₁)` | `thm_construction_ratio` | conditional (`SiegelWalfisz`) | two error functions `ε_N` (in `A`) and `ε'_N` (in the ratio), as the paper's two `o(1)` |
| Theorem 1.6, `m₁ = Q_y`: `(√Q_y−1)²/φ(Q_y) = (e^γ/2+o(1)) log log A` and the cusp count | `thm_construction_Qy_loglog` (asymptotic equality); `thm_construction_Qy` (with the cusps) | `_loglog`: unconditional; `_Qy`: conditional (`SiegelWalfisz`) | **corrected**: the cusp level is fixed to `A = A₀(Q_y)(1+ε₁(N)) ≥ 3` and `#X = 2φ(Q_y)` (see [Corrections](#corrections-made-in-the-final-integration)) |
| Theorem 1.6, last sentence (`f(u) ≥ (e^γ/2 − o(1)) log u`) | `thm_construction_f_lower_bound` | unconditional | needs `f` monotone only on `[0, ∞)` |
| Theorem 1.7(a) `thm:finite-coset` (`|Spec| ≤ 11J³A²Φ(JA)`, `Φ(T) = e^γ log log T + O(1)`) | `thm_finite_a`, `thm_finite_a_full` | unconditional | |
| Theorem 1.7(b) `thm:finite-product`, absolute `C` | `thm_finite_b` | unconditional | |
| Theorem 1.7(b) with `C = 4600` | `thm_finite_b_4600` | conditional (`RS62Theorem5`) | |
| Theorem 1.7(c) (Jacobi kernel: `K = 2`, `|Spec_{1/A₀}| ≥ 2φ(m₁)`; coset mod `d`: `K = φ(d)`, `|Spec_1| ≥ d`) | `thm_finite_c` | unconditional | for `m = m₁m₂`, `m₂` even coprime to `m₁` (every squarefree multiple of `2m₁`, `GaussFlat.decomp_of_squarefree`) |
| Theorem 1.7(c), sharpness in `K` (primorial `d`) | `prop_s6_coset_primorial` | unconditional | |
| Lemma `lem:moment`, `e^{O(1)} K max(1/δ, log log 3K)` | `lem_moment`, `lem_moment_steps12`, `lem_moment_step3` | unconditional | Step 4's greedy rearrangement is replaced by a cut at `T = max((64/δ)², 128 log 3K)` |
| Lemma `lem:moment` with `430` | `lem_moment_430` | conditional (`RS62Theorem5`) | RS62 Thms 9 and 4 are not needed |
| Conjecture `conj:loglog` | — | not formalized | conjecture |

### §2 Preliminaries

| paper statement | Lean name(s) | status | notes |
|---|---|---|---|
| `subsec:prelim-notation` (`δ`-spaced sets have `≤ max(1, 1/δ)` points; `D(𝒫*,A)` attained, `≤ N`, monotone) | `prelim_card_le_of_wellSpaced`, `prelim_exists_card_eq_Dmax`, `prelim_le_Dmax`, `prelim_Dmax_le`, `prelim_Dmax_mono` | unconditional | |
| `lem:prelim-ramanujan` | `lem_prelim_ramanujan_iii`, `_iv`, `_ii_crt`, `_prime` | partial | (iii), (iv) in full; (ii) only in the CRT-twisted form `c_{mn}(b) = c_m(n⁻¹b) c_n(m⁻¹b)`; (i) (divisor-sum formula) not formalized |
| `lem:prelim-gauss` | `lem_prelim_gauss_jacobi` | partial | the Jacobi-symbol case (the one used) in full; the general primitive-character statement is Mathlib's and not restated |
| `lem:prelim-pnt` | `lem_prelim_pnt_i_li`, `lem_prelim_pnt_ii`, `lem_prelim_pnt_iii` | partial | (i): only `li(x) = x/log x + O(x/log²x)` and Mathlib's `π(x) ~ x/log x`, no `exp(−c√log x)` error; (ii): fixed modulus, no error term; (iii) is `Hyp.SiegelWalfisz`; (iv) is `Hyp.BrunTitchmarshMV` |
| `eq:prelim-mertens` (`∏ p/(p−1) = e^γ log x + O(1)`) | `eq_prelim_mertens`; `mertens_third`, `mertens_third_inv` | unconditional | |
| Mertens' second theorem (§2.4) | `prelim_mertens2` | unconditional | |
| `eq:prelim-RS` (RS62 Thm 15, `n/φ(n) < e^γ log log n + 2.51/log log n`) | — | not formalized | not used by any Lean proof |
| `lem:prelim-landau` | `lem_prelim_landau` | unconditional | proof differs from the paper's (primes split at `log n`) |
| `lem:prelim-erdos` (`#{φ(n) ≤ X} ≤ 11X`, `∑ φ(n) ≤ 11X²`, `F(X) ≤ 11X²`) | `lem_prelim_erdos` | unconditional | proof by partial summation with `C' ≤ 85/12`; the paper's numerical `C' < 4.4311` is not checked |
| `eq:prelim-xi` ([Ra26, (3.6)]) | `eq_prelim_xi_eq`, `eq_prelim_xi_le` | unconditional | |
| quoted [Ra26] results (`subsec:prelim-ramare`): Thm 2.4; Lemmas 3.1, 4.1, 5.1; Thm 6.2, Lemmas 4.2, 4.4, 5.2–5.4, Thm 5.7 | `Hyp.RamareThm24Explicit/Asymptotic`; `eq_const_beta`, `lem_const_Ra31` (Lemma 3.1, `τ = 1`); `rem_const_Ramare_lemma41` (Lemma 4.1); `lem_const_weights_ii` (Lemma 5.1) | partial | Thm 2.4 enters only as hypotheses; Thm 6.2, Lemmas 4.2, 4.4, 5.2–5.4 and Thm 5.7 are not formalized (the paper does not use them) |

### §3 (Theorem 1.1, Proposition 1.2, Proposition 1.5)

| paper statement | Lean name(s) | status | notes |
|---|---|---|---|
| `lem:Kdep-coset` (i), (ii) | `lem_Kdep_coset_i`, `lem_Kdep_coset_ii` | unconditional | |
| `lem:Kdep-numerics` (i)–(iii), minimality of `y = 13, 1583, 2351` | `lem_Kdep_numerics_i`, `_ii_iii`, `_minimal` | unconditional | all values enclosed to five decimals, incl. `4.93818 < 4e^γ log 2 < 4.93819` |
| `rem:Kdep-fixedK` | — | no math content | the bounded-`K` bound it cites is `cor:cuspconst` |
| `rem:Kdep-measure` | `rem_Kdep_measure`, `rem_Kdep_measure_family` | partial | `meas(𝒞(𝒫*,2)) ≥ M/(2πN)` proved; the closing sentence ("not `O(K)`") is not stated as one theorem (it follows from `thm_Kdep` and `Kdep.exists_primorial_ratio_gt`) |
| `rem:Kdep-numerical` (table at `N = 10⁸`) | — | not formalized | too large for kernel evaluation |
| `rem:Kdep-pigeonhole` | `rem_Kdep_pigeonhole` | unconditional | |
| `rem:Kdep-lemma81` | `rem_Kdep_lemma81` | partial; conditional (`RamareThm24Explicit`) | the final display `R < 60.14A²K log(76A²K)` is formalized; items (i)–(iii) comment on Ramaré's argument; `|Y| ≤ (38+o(1))A² log A` of item (i) is not formalized |
| `subsec:Kdep-downstream` (`|Ξ| < 14494A³K log(9158A³K)`) | — | not formalized | |
| `lem:Kdep-gcd` | `lem_Kdep_gcd_modEq`, `_coprime`, `_lt`, `_lt_K` | unconditional | |
| `rem:Kdep-BT` | `rem_Kdep_BT` | conditional (`BrunTitchmarshMV`) | integer `N` |

### §4 (Theorem 1.3, Corollary 1.4)

| paper statement | Lean name(s) | status | notes |
|---|---|---|---|
| `lem:const-Ra31`, `eq:const-beta` | `lem_const_Ra31`, `eq_const_beta` | unconditional | |
| `def:const-eta` | `ConstantSieve.eta` | no math content | definition (`sSup`); `lem_const_eta_a` shows it is attained at the least prime `≥ z₀` |
| `lem:const-eta` | `lem_const_eta_a`, `_b`, `_c` | partial | (a) with `F` non-increasing (strict decrease not formalized, not used); (b), (c) complete |
| `lem:const-weights` (i)–(v) | `lem_const_weights_i` … `_v` | unconditional | (i)–(iii) need only `z ≥ 1`; van Lint–Richert proved |
| `rem:const-Ramare-lemmas` | `rem_const_Ramare_lemma41`, `lem_const_weights_ii` | partial | Lemmas 4.1 and 5.1 formalized; the comparisons with Lemmas 4.2, 4.4, 5.2–5.4 are not |
| `lem:const-majorant` (Selberg) | `lem_const_majorant` | **unconditional** | interval `[0, N]` (`M = 0`; general `M` by translation, not stated); `ψ` continuous, not claimed smooth |
| `lem:const-kernel` | `lem_const_kernel` | unconditional | the properties of `ψ` are the lemma's hypotheses; allows `δ₁ ≤ 1/2` |
| `lem:const-dyadic` (every `M ∣ P(z₀)`); §4.4 facts (F), (C) | `lem_const_dyadic`, `const_fact_F`, `const_fact_C` | unconditional | |
| `rem:const-onefraction` | — | no math content | |
| `prop:const-explicit` | `prop_const_explicit` | **unconditional** | the paper's statement with `η = η(z₀)` (the older "some `η` with the same bounds" form is `prop_const_explicit_of_hyp`) |
| `rem:const-level` | — | no math content | heuristic |
| `prop:const-asymp` | `prop_const_asymp` | unconditional | |
| large sieve with constant `N + δ⁻¹` (used in §4.7) | `large_sieve`, `large_sieve_dual` | unconditional | proved from Selberg's majorant and Poisson summation |
| `rem:const-range` | `rem_const_range` | unconditional | second item; items 1 and 3 make no claim |
| `rem:const-farey` (`c* ≥ 1/2`; `c* ≤ 2e^γ`) | `rem_const_farey`, `rem_const_farey_best_constant` | conditional (`SiegelWalfisz`) for `c* ≥ 1/2`; `c* ≤ 2e^γ` unconditional | `Q = ⌊log N⌋`, Siegel–Walfisz with `A = 4` |
| `rem:const-cor` | — | not formalized | commentary with elementary specializations of `cor:cuspconst` |
| `rem:const-M` | `lem_const_dyadic` (case `M = P(z₀)`) | partial | the coprimality expansion and the comparison model are not formalized |

### §5 (Theorem 1.6)

| paper statement | Lean name(s) | status | notes |
|---|---|---|---|
| `lem:s5-crt` | `lem_s5_crt_two`, `lem_s5_crt_primitive`, `lem_s5_crt_hhat` | partial | (ii) for two factors with `u₁ = n⁻¹`, `u₂ = m⁻¹`, and for `k` factors in ring-isomorphism form; (i) not stated for an arbitrary Bézout choice |
| `lem:s5-padding` | `lem_s5_padding_i`, `lem_s5_padding_ii` | partial | (i) for two factors; (ii) as `|Spec_1((ℤ/m₂)ˣ)| ≥ 2` for even `m₂` |
| `lem:s5-primitive` | `lem_s5_primitive`, `lem_s5_primitive_jacobi` | unconditional | |
| `prop:s5-finite-model` (i)–(iii) | `prop_s5_finite_model_i`, `_ii`, `_iii`; `units_subset_Spec_Ujac` | unconditional | "subgroup of index 2" recorded as `K = 2` |
| `rem:s5-exact` | `rem_s5_exact` | partial | the FFT values `22, 110, 1046, 11846` are not formalized |
| `prop:s5-everyA` | `prop_s5_everyA_ratio`, `prop_s5_everyA`, `eq_s5_key` | unconditional | for moduli `n m₂`, `m₂` even coprime to `n`; "next prime" encoded as `∀ y' > y prime, A < A₀(Q_{y'})` |
| `lem:s5-SW` | `lem_s5_SW` (= `Hyp.SiegelWalfisz.uniform_pi`) | partial; conditional (`SiegelWalfisz`) | only the power-of-log, `li`-free form for `p ≤ x` |
| `cor:s5-monotone` | `cor_s5_monotone` | unconditional | stronger than the paper: no Siegel–Walfisz (padding replaces `K_N < 2`), `f` need not be positive |
| `rem:s5-range` | `rem_s5_range`, `rem_s5_range_prime` | partial | `2A₀(Q_y)² ≤ 1.04 Q_y` and `A₀(p) = √p + 1`; `A_N²K ≤ 1.05 Q_y` not formalized |
| `rem:s5-positioning` | — | no math content | the integral estimate `K log A log log A` is not formalized |

### §6 (Theorem 1.7, Lemma `lem:moment`)

| paper statement | Lean name(s) | status | notes |
|---|---|---|---|
| `lem:s6-Phi` | `lem_s6_Phi_basic`, `lem_s6_Phi_explicit`, `lem_s6_Phi_asymp`, `lem_s6_Phi_ratio` | unconditional | |
| `lem:s6-charsum` | `lem_s6_charsum` | unconditional | |
| `rem:s6-index2` | `rem_s6_index2`, `rem_s6_index2_asymp` | unconditional | the combined "exact order `log log A`" sentence is not one theorem |
| `rem:s6-litmus` (`(ℤ/3ℤ)^r` model) | — | not formalized | |
| `ssec:s6-product` facts (`|U| = ∏ v_p`, `K = ∏ κ_p`, `∑ 1/(p(p−1)) < 0.7732`) | `s6_product_card_K`, `s6_sum_inv_p_mul_pred_lt` | unconditional | |
| `lem:s6-local` (i)–(iv) | `lem_s6_local_i` … `_iv` | unconditional | (iii) does not need `0 ∉ V` |
| `lem:s6-mertens` | `lem_s6_mertens` | conditional (`RS62Theorem5`) | |
| `rem:s6-energy` | `rem_s6_energy_identity` (unconditional), `rem_s6_energy`, `rem_s6_energy_A4` | conditional (`RS62Theorem5`) for the bounds with `430` | |
| `prop:s6-coset` | `prop_s6_coset`, `prop_s6_coset_product`, `prop_s6_coset_spec_one`, `prop_s6_coset_primorial` | unconditional | |
| `rem:s6-K1` | `lem_remarks_Kone` | unconditional | |
| `rem:s6-known` | — | not formalized | transfers of [RR14], [Ra24] from the literature |
| `rem:s6-BV` | — | no math content | |
| `rem:s6-rational` | `rem_s6_rational_ratio`, `_K`, `rem_s6_rational`, `rem_s6_rational_count` | unconditional | |

### §7 and other

| paper statement | Lean name(s) | status | notes |
|---|---|---|---|
| `lem:remarks-Kone` | `lem_remarks_Kone` | unconditional | |
| `eq:remarks-energy`, §7 open problems | — | not formalized | |
| claim D0 (Cauchy–Schwarz cusp bound; not a paper label; the reduction behind `subsec:remarks-conj`) | `D0_finite_model`, `D0_prime_card_le`, `D0_prime_card_le_RS` | unconditional; `_RS` conditional (`RS62Theorem1Upper`) | |

## What is not formalized

Nothing in this list has a Lean proof, not even a conditional one.

* **Analytic inputs taken as hypotheses** (above): Siegel–Walfisz, Brun–Titchmarsh (MV form),
  Ramaré's large sieves [Ra26, Thm 2.4] and [Ra24, Thm 1.1], Rosser–Schoenfeld Theorems 1 and 5.
  Ramaré's own proofs (in particular of [Ra26, Thm 6.2]) are not re-verified.
* **Error terms**: the `exp(−c√log x)` error in the PNT and in Siegel–Walfisz (only power-of-log
  savings are used); `lem:prelim-pnt`(ii) only without error term.
* **Paper statements**: `conj:loglog`; `eq:prelim-RS`; `lem:prelim-ramanujan`(i);
  `rem:Kdep-numerical`; `subsec:Kdep-downstream` (`|Ξ|` bound); item (i) of `rem:Kdep-lemma81`;
  the closing sentence of `rem:Kdep-measure` as one theorem; strict decrease in
  `lem:const-eta`(a); the comparisons in `rem:const-Ramare-lemmas`; `rem:const-cor`; the
  expansion in `rem:const-M`; `lem:s5-crt`(i) for arbitrary Bézout coefficients; the general
  inclusion in `lem:s5-padding`(ii); the FFT values of `rem:s5-exact`; `A_N²K ≤ 1.05 Q_y` in
  `rem:s5-range`; the exp-error form of `lem:s5-SW`; `rem:s6-litmus`; `rem:s6-known`;
  `eq:remarks-energy` and the open problems of §7; Selberg's majorant for a general interval
  `[M, M + N]` and its smoothness.
* **Real `N`**: statements about sets of primes take `N ∈ ℕ` (see Conventions).
* **Numerical computations** quoted in the paper from Python (e.g. `rem:Kdep-numerical`,
  `rem:s5-exact`, the constant `C'` in `lem:prelim-erdos`) are not formal verification.
* **Positioning** (novelty, attributions, comparisons with the literature) is not mathematics and
  is not formalized.

## Corrections made in the final integration

* **Vacuous statement fixed** (`thm:construction`, `m₁ = Q_y`). `Construction.ratio_Qy` and
  `Final.thm_construction_Qy` used to conclude `∃ A ≥ 1, ∃ X, …, (e^γ/2 − ε) log log A ≤ #X/(A²K)`,
  which `A = 1`, `X = ∅` satisfy because `log (log 1) = 0` in Lean (found by an AI fidelity
  audit). The statement now fixes the construction's level `A = A₀(Q_y)(1 + ε₁(N))` with
  `ε₁ → 0`, `ε₁ ≥ 0`, proves `A ≥ 3`, and fixes `#X = 2φ(Q_y)`. The paper's asymptotic equality
  `(√Q_y − 1)²/φ(Q_y) = (e^γ/2 + o(1)) log log A₀(Q_y)`, which was formalized only as a lower bound
  before, is now `thm_construction_Qy_loglog` (using Chebyshev's bound `θ(y) ≥ y/5` and
  `Q_y³ ≤ φ(Q_y)⁵`).
* `Hyp.MertensThird` and `Hyp.SelbergMajorant` are discharged (proved in `Mertens3.lean`,
  `SelbergMajorant.lean`).
* `prop:const-explicit` is now stated literally with `η = η(z₀)` (via the new
  `ConstantMain.prop_const_explicit_of_data`).
* The two data-level premises of the earlier library (`hLS` of `Kdep2.ra24_corrected`, `H_RS` of
  `CuspCS.D0_prime_card_le_RS`) are now derived in `Final` from the Props `Hyp.Ramare24Thm11` and
  `Hyp.RS62Theorem1Upper`.
* New: `thm_Kdep_a_no_uniform_bound_from` (any threshold), `thm_Kdep_c_RaICTS_parts`.
* Docstrings: the stale "not formalized" sections of `Counterexample`, `OneCusp`, `GaussFlat`,
  `ProductMoment`, `CuspCS`, `Kdep2` now point to the later modules; the natural-number `N`
  deviation is named in `Kdep2`, `Construction`, `ConstantMain`; `Hypotheses.lean` records the
  audit's corrections (the `θ(x)/x` sanity check of `RS62Theorem9`, the `ψ(0)`/`ψ̂(0)` misprint in
  [Ra26, Lemma 6.1], the range of independent content of `RamareThm24Explicit`, why `|X| → ∞`
  suffices in `RamareThm24Asymptotic`, and which Props are unused).
* An earlier fix (first library version): `Kdep.no_uniform_bound_of_PNT_AP` assumed `H_PNT_AP`
  also for the modulus `1`, where it is false; it now needs it only for `y ≥ 2`, and the
  hypothesis is discharged from Mathlib anyway (`Kdep2.pnt_ap_Pstar`).

`PLAN.md` (the original formalization plan) still shows the old, vacuous shape of `ratio_Qy` in
its §4.3; the Lean files are authoritative.

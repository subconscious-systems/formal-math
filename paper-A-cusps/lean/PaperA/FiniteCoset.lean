import PaperA.Hypotheses
import PaperA.GaussFlat
import PaperA.Counterexample

/-!
# Paper A — Theorem 1.7(a) (unions of cosets) and the related finite-model statements

This module formalizes `s6-finite.tex` §6.1–6.2 (`lem:s6-Phi`, `thm:finite`(a),
`lem:s6-charsum`, `rem:s6-index2`), the coset part of §6.3–6.4 (`prop:s6-coset`,
`thm:finite`(c) for cosets, `rem:s6-rational`), `lem:remarks-Kone` of `s7-remarks.tex`, and
`lem:prelim-ramanujan`(iii) of `s2-prelim.tex`.

Imports: `PaperA.Hypotheses`, `PaperA.GaussFlat` and `PaperA.Counterexample` (the last one only for
`Kdep.Kpar`, `Kdep.RamareSetting` and `Kdep.ratPoints` in `rem:s6-rational`); no new module is
imported.

Finite model (as in `GaussFlat`): `m` squarefree with `[NeZero m]`, `U' ⊆ (ℤ/m)ˣ`,
`ĥ(b) = GaussFlat.hhat U' b = ∑_{x ∈ U'} e(xb/m)`, `Spec_{1/A}(U') = GaussFlat.Spec U' A`,
`K = GaussFlat.Kidx U' = φ(m)/|U'|`, `c_m(b) = GaussFlat.ramSum b`.
`G(χ, b) = Gs χ b = ∑_{x mod m} χ(x) e(bx/m)` (equal to the paper's sum over units, since a
Dirichlet character vanishes off the units).  `eγ = e^γ = Real.exp Real.eulerMascheroniConstant`.

## Main results

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `ramSum_eq` | `c_m(b) = μ(m/(b,m)) φ((b,m))` | `lem:prelim-ramanujan`(iii) | none |
| `ramSum_eq_moebius_of_isUnit` | `c_m(b) = μ(m)` for `(b,m) = 1` | `lem:prelim-ramanujan`(iii) | none |
| `norm_ramSum_eq` | `‖c_m(b)‖ = φ(m)/φ(m/(b,m))` | `lem:prelim-ramanujan`(iii) | none |
| `norm_charSum` | `‖G(χ,b)‖ = 1_{(b,f)=1} √f φ(m'')/φ(m''/(b,m''))`, `f` = conductor, `m'' = m/f` | `lem:s6-charsum` | none |
| `Spec_units` | `Spec_{1/A}((ℤ/m)ˣ) = {b : φ(m/(b,m)) ≤ A}` (`A > 0`) | `lem:remarks-Kone` | none |
| `card_Spec_units` | `\|Spec_{1/A}((ℤ/m)ˣ)\| = ∑_{q∣m, φ(q)≤A} φ(q)` | `lem:remarks-Kone` | none |
| `card_Spec_units_le` | `\|Spec_{1/A}((ℤ/m)ˣ)\| ≤ 11 A²` (`A ≥ 1`) | `lem:remarks-Kone`, `rem:s6-K1` | `Interface.ErdosSum` |
| `Phi`, `Phi_bddAbove` | `Φ(T) = sup{f/φ(f) : f ≥ 1 squarefree, φ(f) ≤ T√f}` is finite | `lem:s6-Phi` | none |
| `one_le_Phi`, `Phi_mono` | `Φ(T) ≥ 1` and `Φ` non-decreasing on `[1, ∞)` | `lem:s6-Phi` | none |
| `Wprod_log_le_Phi` | `∏_{p ≤ log T} p/(p−1) ≤ Φ(T)` (`T ≥ 1`) | `lem:s6-Phi` (lower bound) | none |
| `Phi_le_Wprod` | `Φ(T) ≤ ∏_{p ≤ log T} p/(p−1) · (1 + 24/log log T)` (`log log T ≥ 24`) | `lem:s6-Phi` (upper bound) | none |
| `Phi_asymp` | `∃ C, ∀ T ≥ 3, \|Φ(T) − e^γ log log T\| ≤ C` | `lem:s6-Phi`, `thm:finite`(a) | `Interface.Mertens3BigO` (+ unused `Interface.ThetaLowerLinear`) |
| `Phi_asymp_of_mertens3` | same, without the unused argument | `lem:s6-Phi` | `Interface.Mertens3BigO` |
| `Phi_ratio` | `Φ(T)/log log T → e^γ` | `lem:s6-Phi` (ratio form) | `Hyp.MertensThird` |
| `card_Spec_coset_le` | `U'` a union of cosets of `H`, index `J`: `\|Spec_{1/A}(U')\| ≤ 11 J³ A² Φ(JA)` | **`thm:finite`(a)** | `Interface.ErdosSum` |
| `exists_witness_conductor` | every `b ∈ Spec_{1/A}(U')` has a witness `χ ∈ H^⊥` with `(b,f)=1`, `φ(f) ≤ JA√f` | remark after the proof of `thm:finite`(a) | none |
| `card_Spec_index_two_le` | index `2`: `\|Spec_{1/A}(U')\| ≤ 88 A² Φ(2A)` | `rem:s6-index2` | `Interface.ErdosSum` |
| `card_Spec_index_two_asymp` | index `2`: `\|Spec_{1/A}(U')\| ≤ A²·2·(44 e^γ log log A + C)` (`A ≥ 3`) | `rem:s6-index2` | `Interface.ErdosSum`, `Interface.Mertens3BigO` |
| `cosetSet`, `Kidx_cosetSet` | `U' = {x ∈ (ℤ/m)ˣ : x ≡ a (d)}`, `K = φ(d)` | `prop:s6-coset`, `thm:finite`(c) | none |
| `cosetSet_eq_prod`, `cosetV_prodHyp` | `U'` is the CRT product set with `V_p = {a}` (`p ∣ d`), `(ℤ/p)ˣ` (`p ∤ d`) | `prop:s6-coset` | none |
| `mem_Spec_one_cosetSet` | `(m/d)ℤ/mℤ ⊆ Spec_1(U')` | `prop:s6-coset` | none |
| `card_Spec_cosetSet_ge` | `\|Spec_{1/A}(U')\| ≥ d` for `A ≥ 1` | `prop:s6-coset`, `thm:finite`(c) | none |
| `prop_s6_coset` | the three claims of `prop:s6-coset` for general `a` (`K = φ(d)`, `d = K d/φ(d)`, `\|Spec_{1/A}\| ≥ d`) | `prop:s6-coset` | none |
| `thm_finite_c_coset` | `a = 1`: `K = φ(d)` and `\|Spec_1(U')\| ≥ d` | `thm:finite`(c), second sentence | none |
| `Pres`, `tendsto_ratio_Pres` | `𝒫*_N = {p ∈ [√N, N] prime : p mod m ∈ U'}`: `\|T*(b/m)\|/\|𝒫*_N\| → \|ĥ(b)\|/\|U'\|` | `rem:s6-rational`, §1.5 | none (Mathlib's PNT in APs) |
| `tendsto_Kpar_Pres` | `K(𝒫*_N) → φ(m)/\|U'\|` | `rem:s6-rational`, §1.5 | none |
| `rational_cusps` | for large `N`: `Spec_{1/((1−ε)A)}(U') ⊆ {b : b/m ∈ 𝒞(𝒫*_N, A)} ⊆ Spec_{1/A}(U')` | `rem:s6-rational` | none |
| `rational_cusps_count` | for large `N`, a `1/N`-well spaced set of `\|Spec_{1/((1−ε)A)}(U')\|` rational `A`-cusps | `rem:s6-rational` | none |
| `coset_primorial_asymp` | `d = P(y)`: `\|Spec_{1/A}(U')\| ≥ (e^γ − ε) K log log K` for `y ≥ y₀(ε)`, `K = φ(d)` | `prop:s6-coset` (sharpness of (b) in `K`) | `Hyp.MertensThird` |

## Interface hypotheses (provided by `Classical.lean`, see `PLAN.md`)

* `H_Classical_erdosSum : Interface.ErdosSum` (`lem:prelim-erdos`, `∑_{φ(n) ≤ X} φ(n) ≤ 11X²`);
* `H_Classical_mertens3 : Interface.Mertens3BigO` (`eq:prelim-mertens`, the `O(1)` form of
  Mertens' third theorem; `Classical` derives it from `Hyp.MertensThird` as a stretch goal);
* `H_Classical_thetaLower : Interface.ThetaLowerLinear` appears in `Phi_asymp` only to match the
  signature of `PLAN.md`; it is **not used** (see below).
The literature hypothesis `Hyp.MertensThird` (ratio form) is used by `Phi_ratio` and
`coset_primorial_asymp`.  Everything else, in particular `lem:s6-charsum`, the character
theory of `(ℤ/m)ˣ/H` and the reduction to `Φ`, is unconditional.

## Proof notes and deviations from the paper (all statements are at least as strong)

* `lem:s6-Phi`.  The upper bound does not order the prime factors as in the paper.  Instead,
  for `y = log T`, primes `p ∣ f` with `p ≤ y` contribute at most `W(y) = ∏_{p≤y} p/(p−1)`, and
  the `k` primes `p > y` satisfy `(y/4)^k ≤ 2T²` (from `φ(f)²/f = ∏ (p−1)²/p ≤ T²`), so they
  contribute at most `(1 + 2/y)^k ≤ 1 + 24/log log T` (`ratio_le_master`, `Phi_le_Wprod`).  The
  lower bound takes `f = ∏_{p ≤ log T} p ≤ 4^{log T} ≤ T²` (Mathlib's `primorial_le_four_pow`)
  instead of `ϑ(q) ≤ 2 log T` and Bertrand.  Hence Chebyshev's lower bound
  `Interface.ThetaLowerLinear` is not needed.
* `thm:finite`(a).  `U'` is a `Finset (ZMod m)` of units closed under multiplication by `H`
  (`hcoset`); this is exactly "a non-empty union of cosets of `H`".  `H^⊥` is
  `charsOn H` (Dirichlet characters trivial on `H`); `|H^⊥| ≤ J` is proved from Mathlib's
  duality for finite abelian groups (`CommGroup.card_domRestrictHom_ker`), and the orthogonality
  `∑_{χ ∈ H^⊥} χ(y) = 0` for `y ∉ H` from `CommGroup.forall_monoidHom_apply_eq_one_iff`.
  Instead of choosing coset representatives, the proof averages over `h ∈ H`:
  `|H| ĥ(b) = ∑_{u ∈ U'} ∑_{h ∈ H} e(buh/m)`.
* `lem:s6-charsum` uses Mathlib's `primitiveCharacter`, `gaussSum_mulShift_of_isPrimitive` and
  `norm_gaussSum_stdAddChar`; the CRT step is `GaussFlat.sum_crt`.
* `Spec_units`, `card_Spec_units` hold for every `A > 0` (the paper states `A ≥ 1`).
* `mem_Spec_one_cosetSet` and `card_Spec_cosetSet_ge` need neither `m` squarefree nor
  `(a, d) = 1`; these hypotheses of `PLAN.md` are dropped (the statements are stronger).
* `ramSum_eq` has implicit `m`; `ramSum_eq_aux` is the same statement with explicit `m`
  (used for the induction).
* `rem:s6-rational` (transfer to primes for a fixed modulus): Mathlib's
  `Nat.tendsto_card_prime_modEq_mul_log_div_atTop` (PNT in APs, fixed modulus) is used; the primes
  below `√N` (at most `√N + 1` of them) are negligible.  The theorems hold for every `m ≥ 1` and
  every `A > 0` (the paper takes `m` squarefree and `A ≥ 1`).  `√N ≤ p` is written `N ≤ p * p`.

## Not done

Nothing from the `FiniteCoset` targets of `PLAN.md` is missing.  The two numerical inputs
`lem:prelim-erdos` (`Interface.ErdosSum`) and the `O(1)` Mertens theorem
(`Interface.Mertens3BigO`) are owned by `Classical.lean` and enter as interface arguments.
-/

namespace PaperA.FiniteCoset

open Finset Filter Topology

noncomputable section

local notation "eγ" => Real.exp Real.eulerMascheroniConstant

lemma gcd_mod_left (a k : ℕ) : Nat.gcd (a % k) k = Nat.gcd a k := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]

lemma gcd_val_cast {M k : ℕ} [NeZero M] (b : ZMod M) :
    Nat.gcd (ZMod.cast b : ZMod k).val k = Nat.gcd b.val k := by
  rw [ZMod.cast_eq_val, ZMod.val_natCast, gcd_mod_left]

lemma gcd_val_unit_mul {k : ℕ} [NeZero k] {u : ZMod k} (hu : IsUnit u) (c : ZMod k) :
    Nat.gcd (u * c).val k = Nat.gcd c.val k := by
  rw [ZMod.val_mul, gcd_mod_left]
  exact Nat.Coprime.gcd_mul_left_cancel _ ((GaussFlat.isUnit_iff_coprime_val u).mp hu)

lemma isUnit_inv_natCast {k l : ℕ} (h : k.Coprime l) : IsUnit ((l : ZMod k)⁻¹) :=
  IsUnit.of_mul_eq_one_right _ (ZMod.coe_mul_inv_eq_one l h.symm)

/-- Induction form of `ramSum_eq` (over the least prime factor of `m`). -/
theorem ramSum_eq_aux : ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ b : ZMod m,
    GaussFlat.ramSum b =
      (ArithmeticFunction.moebius (m / Nat.gcd b.val m) : ℂ) * Nat.totient (Nat.gcd b.val m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro _ hsq b
  by_cases h1 : m = 1
  · subst h1
    have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    rw [GaussFlat.ramSum, Fintype.sum_subsingleton _ 0,
      MulChar.one_apply (isUnit_of_subsingleton _)]
    simp
  · obtain ⟨p, n, hp, rfl, hcop, hlt, hpos⟩ := GaussFlat.exists_prime_mul hsq h1 (NeZero.ne m)
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero n := ⟨hpos.ne'⟩
    have hsqn : Squarefree n := Squarefree.of_mul_right hsq
    rw [GaussFlat.ramSum_mul hcop, ih n hlt hsqn,
      gcd_val_unit_mul (isUnit_inv_natCast hcop.symm), gcd_val_cast,
      Nat.Coprime.gcd_mul _ hcop]
    set g := Nat.gcd b.val n with hg
    have hgn : g ∣ n := Nat.gcd_dvd_right _ _
    have hcopg : p.Coprime g := Nat.Coprime.coprime_dvd_right hgn hcop
    have hcopg' : p.Coprime (n / g) := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgn) hcop
    by_cases hpb : p ∣ b.val
    · have hc1 : (n : ZMod p)⁻¹ * ZMod.cast b = 0 := by
        rw [ZMod.cast_eq_val, (ZMod.natCast_eq_zero_iff _ _).mpr hpb, mul_zero]
      rw [hc1, GaussFlat.ramSum_zero, Nat.gcd_eq_right hpb, Nat.mul_div_mul_left _ _ hp.pos,
        Nat.totient_mul hcopg, Nat.totient_prime hp]
      push_cast
      ring
    · have hc1 : (n : ZMod p)⁻¹ * ZMod.cast b ≠ 0 := by
        rw [ZMod.cast_eq_val]
        refine mul_ne_zero ?_ ?_
        · exact (isUnit_inv_natCast hcop).ne_zero
        · rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hg1 : Nat.gcd b.val p = 1 :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb)
      rw [GaussFlat.ramSum_prime p _ hc1, hg1, one_mul, Nat.mul_div_assoc p hgn,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopg',
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring

/-- **`lem:prelim-ramanujan`(iii)**: for squarefree `m` and every `b`,
`c_m(b) = μ(m/(b,m)) φ((b,m))`.  In particular `c_m(b) = μ(m)` for `(b, m) = 1`. -/
theorem ramSum_eq {m : ℕ} [NeZero m] (hsq : Squarefree m) (b : ZMod m) :
    GaussFlat.ramSum b =
      (ArithmeticFunction.moebius (m / Nat.gcd b.val m) : ℂ) * Nat.totient (Nat.gcd b.val m) :=
  ramSum_eq_aux m hsq b

/-- `c_m(b) = μ(m)` for `b` a unit (the case used in `prop:s5-finite-model`). -/
theorem ramSum_eq_moebius_of_isUnit {m : ℕ} [NeZero m] (hsq : Squarefree m) (b : ZMod m)
    (hb : IsUnit b) : GaussFlat.ramSum b = (ArithmeticFunction.moebius m : ℂ) := by
  have hc : Nat.gcd b.val m = 1 := (GaussFlat.isUnit_iff_coprime_val b).mp hb
  rw [ramSum_eq hsq b, hc, Nat.div_one, Nat.totient_one, Nat.cast_one, mul_one]

/-- `lem:prelim-ramanujan`(iii), modulus form: `|c_m(b)| = φ(m)/φ(m/(b,m))` for squarefree `m`. -/
theorem norm_ramSum_eq {m : ℕ} [NeZero m] (hsq : Squarefree m) (b : ZMod m) :
    ‖GaussFlat.ramSum b‖ = (Nat.totient m : ℝ) / Nat.totient (m / Nat.gcd b.val m) := by
  rw [ramSum_eq hsq b, norm_mul]
  set g := Nat.gcd b.val m with hg
  have hgm : g ∣ m := Nat.gcd_dvd_right _ _
  have hm : m = g * (m / g) := (Nat.mul_div_cancel' hgm).symm
  have hsq' : Squarefree (g * (m / g)) := hm ▸ hsq
  have hcop : g.Coprime (m / g) := Nat.coprime_of_squarefree_mul hsq'
  have hmu : ‖((ArithmeticFunction.moebius (m / g) : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs,
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree (Squarefree.of_mul_right hsq'),
      Int.cast_one]
  have hpos : (0 : ℝ) < Nat.totient (m / g) := by
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm0 hgm) (Nat.pos_of_dvd_of_pos hgm hm0)
    exact_mod_cast Nat.totient_pos.mpr this
  rw [hmu, one_mul, Complex.norm_natCast, eq_div_iff hpos.ne']
  conv_rhs => rw [hm, Nat.totient_mul hcop]
  push_cast
  ring

lemma isUnit_cast_iff_coprime {M d : ℕ} [NeZero M] (b : ZMod M) :
    IsUnit (ZMod.cast b : ZMod d) ↔ Nat.Coprime b.val d := by
  rw [ZMod.cast_eq_val, ZMod.isUnit_iff_coprime]

/-- CRT form of `lem:s6-charsum`: for `χ = ψ ⊗ 1` on `ℤ/(dk)`, `ψ` primitive mod `d`,
`k` squarefree, `|G(χ, b)| = 1_{(b,d)=1} √d φ(k)/φ(k/(b,k))`. -/
lemma norm_charSum_crt {d k : ℕ} [NeZero d] [NeZero k] (hcop : d.Coprime k) (hk : Squarefree k)
    (ψ : DirichletCharacter ℂ d) (hψ : ψ.IsPrimitive) (b : ZMod (d * k)) :
    ‖∑ x : ZMod (d * k), ψ (ZMod.cast x) * (1 : MulChar (ZMod k) ℂ) (ZMod.cast x) *
        ZMod.stdAddChar (b * x)‖ =
      if Nat.Coprime b.val d then
        Real.sqrt d * (Nat.totient k : ℝ) / Nat.totient (k / Nat.gcd b.val k)
      else 0 := by
  rw [GaussFlat.sum_crt hcop (fun y => ψ y) (fun z => (1 : MulChar (ZMod k) ℂ) z) b, norm_mul]
  have h1 : ∑ y : ZMod d, ψ y * ZMod.stdAddChar ((k : ZMod d)⁻¹ * ZMod.cast b * y) =
      gaussSum ψ (ZMod.stdAddChar.mulShift ((k : ZMod d)⁻¹ * ZMod.cast b)) := by
    simp [gaussSum, AddChar.mulShift_apply]
  have h2 : ∑ z : ZMod k, (1 : MulChar (ZMod k) ℂ) z *
      ZMod.stdAddChar ((d : ZMod k)⁻¹ * ZMod.cast b * z) =
      GaussFlat.ramSum ((d : ZMod k)⁻¹ * ZMod.cast b) := rfl
  rw [h1, h2, gaussSum_mulShift_of_isPrimitive _ hψ, norm_mul,
    DirichletCharacter.norm_gaussSum_stdAddChar hψ, norm_ramSum_eq hk,
    gcd_val_unit_mul (isUnit_inv_natCast hcop.symm), gcd_val_cast]
  have hunit : IsUnit ((k : ZMod d)⁻¹ * ZMod.cast b) ↔ Nat.Coprime b.val d := by
    rw [IsUnit.mul_iff, isUnit_cast_iff_coprime]
    exact ⟨fun h => h.2, fun h => ⟨isUnit_inv_natCast hcop, h⟩⟩
  by_cases hb : Nat.Coprime b.val d
  · have hn := (ψ⁻¹).unit_norm_eq_one (hunit.mpr hb).unit
    rw [IsUnit.unit_spec] at hn
    rw [hn, ite_eq_left hb]
    ring
  · rw [MulChar.map_nonunit _ (fun h => hb (hunit.mp h)), norm_zero, ite_eq_right hb]
    ring

lemma norm_charSum_aux (M d k : ℕ) [NeZero M] (hM : M = d * k) (hcop : d.Coprime k)
    (hk : Squarefree k) (χ : DirichletCharacter ℂ M) (hdvd : d ∣ M) (ψ : DirichletCharacter ℂ d)
    (hψ : ψ.IsPrimitive) (hχ : χ = DirichletCharacter.changeLevel hdvd ψ) (b : ZMod M) :
    ‖∑ x : ZMod M, χ x * ZMod.stdAddChar (b * x)‖ =
      if Nat.Coprime b.val d then
        Real.sqrt d * (Nat.totient k : ℝ) / Nat.totient (k / Nat.gcd b.val k)
      else 0 := by
  subst hM
  subst hχ
  have : NeZero d := ⟨left_ne_zero_of_mul (NeZero.ne (d * k))⟩
  have : NeZero k := ⟨right_ne_zero_of_mul (NeZero.ne (d * k))⟩
  rw [← norm_charSum_crt hcop hk ψ hψ b]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  by_cases hx : IsUnit x
  · have h := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hdvd hx.unit
    rw [IsUnit.unit_spec] at h
    rw [h, MulChar.one_apply ((GaussFlat.isUnit_mul_iff x).mp hx).2, mul_one]
  · rw [MulChar.map_nonunit _ hx]
    rcases not_and_or.mp (fun h' => hx ((GaussFlat.isUnit_mul_iff x).mpr h')) with h' | h'
    · rw [MulChar.map_nonunit _ h', zero_mul]
    · rw [MulChar.map_nonunit _ h', mul_zero]

/-- **`lem:s6-charsum`.** Let `m` be squarefree, `χ` a Dirichlet character mod `m` with
conductor `f`, `m'' = m/f`.  Then
`|∑_x χ(x) e(bx/m)| = 1_{(b,f)=1} √f φ(m'')/φ(m''/(b,m''))`. -/
theorem norm_charSum {m : ℕ} [NeZero m] (hsq : Squarefree m) (χ : DirichletCharacter ℂ m)
    (b : ZMod m) :
    ‖∑ x : ZMod m, χ x * ZMod.stdAddChar (b * x)‖ =
      if Nat.Coprime b.val χ.conductor then
        Real.sqrt χ.conductor * (Nat.totient (m / χ.conductor) : ℝ) /
          Nat.totient ((m / χ.conductor) / Nat.gcd b.val (m / χ.conductor))
      else 0 := by
  have hdvd := χ.conductor_dvd_level
  have hm : m = χ.conductor * (m / χ.conductor) := (Nat.mul_div_cancel' hdvd).symm
  have hsq' : Squarefree (χ.conductor * (m / χ.conductor)) := hm ▸ hsq
  exact norm_charSum_aux m χ.conductor (m / χ.conductor) hm (Nat.coprime_of_squarefree_mul hsq')
    (Squarefree.of_mul_right hsq') χ hdvd χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    (χ.changeLevel_primitiveCharacter).symm b

/-- Counting residues through their values. -/
lemma card_filter_val {n : ℕ} [NeZero n] (Q : ℕ → Prop) [DecidablePred Q] :
    (univ.filter (fun c : ZMod n => Q c.val)).card = ((range n).filter Q).card := by
  refine Finset.card_nbij' (fun c => c.val) (fun k => (k : ZMod n)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_range] at hc ⊢
    exact ⟨ZMod.val_lt c, hc⟩
  · intro k hk
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_univ, true_and] at hk ⊢
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]
    exact hk.2
  · intro c _
    simp
  · intro k hk
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]

/-- For `q ∣ n`, exactly `φ(q)` residues `c mod n` have `n/(c, n) = q`. -/
lemma card_fiber {n q : ℕ} [NeZero n] (hq : q ∣ n) :
    (univ.filter (fun c : ZMod n => n / Nat.gcd c.val n = q)).card = Nat.totient q := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hn0
  rw [card_filter_val (fun k => n / Nat.gcd k n = q)]
  have hdvd : n / q ∣ n := Nat.div_dvd_of_dvd hq
  rw [← Nat.div_div_self hq hn0.ne', Nat.totient_div_of_dvd hdvd, Nat.div_div_self hq hn0.ne']
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  rw [Nat.gcd_comm n k]
  have hg : Nat.gcd k n ∣ n := Nat.gcd_dvd_right _ _
  constructor
  · intro h
    rw [← h, Nat.div_div_self hg hn0.ne']
  · intro h
    rw [h, Nat.div_div_self hq hn0.ne']

/-- `#{c mod n : P(n/(c,n))} = ∑_{q ∣ n, P q} φ(q)`. -/
lemma card_filter_div_gcd {n : ℕ} [NeZero n] (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun c : ZMod n => P (n / Nat.gcd c.val n))).card =
      ∑ q ∈ n.divisors.filter P, Nat.totient q := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : ZMod n => n / Nat.gcd c.val n)
    (t := n.divisors.filter P)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at hq
    rw [← card_fiber hq.1.1, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun c _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hq.2, h⟩
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), NeZero.ne n⟩, hc⟩

/-! ## `lem:remarks-Kone`: the full unit group -/

/-- `lem:remarks-Kone`, first claim: `Spec_{1/A}((ℤ/m)ˣ) = {b : φ(m/(b,m)) ≤ A}`. -/
theorem Spec_units {m : ℕ} [NeZero m] (hsq : Squarefree m) (A : ℝ) (hA : 0 < A) :
    GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A =
      Finset.univ.filter (fun b : ZMod m => (Nat.totient (m / Nat.gcd b.val m) : ℝ) ≤ A) := by
  ext b
  simp only [GaussFlat.Spec, mem_filter, mem_univ, true_and]
  rw [GaussFlat.hhat_units, GaussFlat.card_filter_isUnit, norm_ramSum_eq hsq]
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hφm : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm0
  have hg : Nat.gcd b.val m ∣ m := Nat.gcd_dvd_right _ _
  have hq : (0 : ℝ) < Nat.totient (m / Nat.gcd b.val m) := by
    exact_mod_cast Nat.totient_pos.mpr
      (Nat.div_pos (Nat.le_of_dvd hm0 hg) (Nat.pos_of_dvd_of_pos hg hm0))
  exact div_le_div_iff_of_pos_left hφm hA hq

/-- `lem:remarks-Kone`, exact count: `|Spec_{1/A}((ℤ/m)ˣ)| = ∑_{q ∣ m, φ(q) ≤ A} φ(q)`. -/
theorem card_Spec_units {m : ℕ} [NeZero m] (hsq : Squarefree m) (A : ℝ) (hA : 0 < A) :
    (GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A).card =
      ∑ q ∈ m.divisors.filter (fun q => (Nat.totient q : ℝ) ≤ A), Nat.totient q := by
  rw [Spec_units hsq A hA, card_filter_div_gcd (fun q => (Nat.totient q : ℝ) ≤ A)]

/-- `lem:remarks-Kone`, bound: `|Spec_{1/A}((ℤ/m)ˣ)| ≤ 11 A²` (from `lem:prelim-erdos`). -/
theorem card_Spec_units_le (H_Classical_erdosSum : Interface.ErdosSum) {m : ℕ} [NeZero m]
    (hsq : Squarefree m) (A : ℝ) (hA : 1 ≤ A) :
    ((GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A).card : ℝ) ≤ 11 * A ^ 2 := by
  rw [card_Spec_units hsq A (by linarith), Nat.cast_sum]
  refine H_Classical_erdosSum A (by linarith) _ fun n hn => ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hn
  exact ⟨Nat.pos_of_dvd_of_pos hn.1.1 (Nat.pos_of_ne_zero (NeZero.ne m)), hn.2⟩

/-! ## `prop:s6-coset`: cosets modulo a divisor -/

/-- `U' = {x ∈ (ℤ/m)ˣ : x ≡ a (mod d)}` (a coset of the kernel of reduction modulo `d`). -/
def cosetSet (m d a : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun x => IsUnit x ∧ (ZMod.cast x : ZMod d) = (a : ZMod d))

/-- For `m = d k`, `cosetSet` is the CRT product `{a mod d} × (ℤ/k)ˣ`. -/
lemma cosetSet_eq_crtProd {d k a : ℕ} [NeZero d] [NeZero k] (ha : Nat.Coprime a d) :
    cosetSet (d * k) d a =
      GaussFlat.crtProd ({(a : ZMod d)} : Finset (ZMod d)) (Finset.univ.filter IsUnit) := by
  ext x
  simp only [cosetSet, GaussFlat.crtProd, mem_filter, mem_univ, true_and, mem_singleton]
  rw [GaussFlat.isUnit_mul_iff]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩
    refine ⟨⟨?_, h2⟩, h3⟩
    rw [h3]
    exact (ZMod.isUnit_iff_coprime a d).mpr ha

/-- `|U'| = φ(m)/φ(d)`, i.e. `K = φ(d)` (`prop:s6-coset`). -/
theorem Kidx_cosetSet {m d a : ℕ} [NeZero m] (hsq : Squarefree m) (hd : d ∣ m)
    (ha : Nat.Coprime a d) : GaussFlat.Kidx (cosetSet m d a) = Nat.totient d := by
  obtain ⟨k, rfl⟩ := hd
  have : NeZero d := ⟨left_ne_zero_of_mul (NeZero.ne (d * k))⟩
  have : NeZero k := ⟨right_ne_zero_of_mul (NeZero.ne (d * k))⟩
  have hcop : d.Coprime k := Nat.coprime_of_squarefree_mul hsq
  have hk : (0 : ℝ) < Nat.totient k := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [GaussFlat.Kidx, cosetSet_eq_crtProd ha, GaussFlat.card_crtProd hcop, card_singleton,
    GaussFlat.card_filter_isUnit, one_mul, Nat.totient_mul hcop, div_eq_iff hk.ne']
  push_cast
  ring

lemma norm_stdAddChar {n : ℕ} [NeZero n] (j : ZMod n) : ‖(ZMod.stdAddChar j : ℂ)‖ = 1 := by
  rw [GaussFlat.stdAddChar_eq_eC, norm_eC]

/-- `(m/d) ℤ/mℤ ⊂ Spec_1(U')` (`prop:s6-coset`): for `b = (m/d) j` and `x ∈ U'`,
`xb/m ≡ aj/d (mod 1)` does not depend on `x`, so `|ĥ(b)| = |U'|`. -/
theorem mem_Spec_one_cosetSet {m d a : ℕ} [NeZero m] (hd : d ∣ m) (j : ℕ) :
    (((m / d) * j : ℕ) : ZMod m) ∈ GaussFlat.Spec (cosetSet m d a) 1 := by
  have : NeZero d := ⟨fun h => NeZero.ne m (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have hm : m = d * (m / d) := (Nat.mul_div_cancel' hd).symm
  simp only [GaussFlat.Spec, mem_filter, mem_univ, true_and, div_one]
  have key : ∀ x ∈ cosetSet m d a,
      ZMod.stdAddChar ((((m / d) * j : ℕ) : ZMod m) * x) =
        ZMod.stdAddChar ((j : ZMod d) * (a : ZMod d)) := by
    intro x hx
    simp only [cosetSet, mem_filter, mem_univ, true_and] at hx
    have e : (((m / d) * j : ℕ) : ZMod m) * x = ((m / d : ℕ) : ZMod m) * ((j : ZMod m) * x) := by
      push_cast; ring
    rw [e, ← GaussFlat.stdAddChar_cast_of_eq hm, ZMod.cast_mul hd, ZMod.cast_natCast hd, hx.2]
  rw [GaussFlat.hhat, Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, norm_mul,
    norm_stdAddChar, mul_one, Complex.norm_natCast]

lemma Spec_mono_one {m : ℕ} [NeZero m] (U : Finset (ZMod m)) {A : ℝ} (hA : 1 ≤ A) :
    GaussFlat.Spec U 1 ⊆ GaussFlat.Spec U A := by
  intro b hb
  simp only [GaussFlat.Spec, mem_filter, mem_univ, true_and, div_one] at hb ⊢
  refine le_trans ?_ hb
  exact div_le_self (Nat.cast_nonneg _) hA

/-- `prop:s6-coset`: `|Spec_{1/A}(U')| ≥ d` for every `A ≥ 1`. -/
theorem card_Spec_cosetSet_ge {m d a : ℕ} [NeZero m] (hd : d ∣ m) (A : ℝ) (hA : 1 ≤ A) :
    d ≤ (GaussFlat.Spec (cosetSet m d a) A).card := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 hd) (Nat.pos_of_dvd_of_pos hd hm0)
  have hlt : ∀ j < d, (m / d) * j < m := by
    intro j hj
    calc (m / d) * j < (m / d) * d := Nat.mul_lt_mul_of_pos_left hj hq
      _ = m := Nat.div_mul_cancel hd
  calc d = (range d).card := (card_range d).symm
    _ ≤ (GaussFlat.Spec (cosetSet m d a) A).card := by
      refine Finset.card_le_card_of_injOn (fun j => (((m / d) * j : ℕ) : ZMod m)) ?_ ?_
      · intro j _
        exact Spec_mono_one _ hA (mem_Spec_one_cosetSet hd j)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [coe_range, Set.mem_Iio] at hj₁ hj₂
        have h' := congrArg ZMod.val h
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _ hj₁),
          Nat.mod_eq_of_lt (hlt _ hj₂)] at h'
        exact Nat.eq_of_mul_eq_mul_left hq h'

/-- The local sets of the coset `x ≡ a (mod d)` (`prop:s6-coset`): `V_p = {a mod p}` for `p ∣ d`
and `V_p = (ℤ/p)ˣ = {x ≠ 0}` for `p ∤ d` (only primes `p ∣ m` matter; `V_0 = ∅` is a dummy
value). -/
def cosetV (d a p : ℕ) : Finset (ZMod p) :=
  if p ∣ d then {(a : ZMod p)} else
    if h : p = 0 then ∅ else
      haveI : NeZero p := ⟨h⟩
      Finset.univ.filter (fun x : ZMod p => x ≠ 0)

/-- The local sets `V_p` of `cosetV` are non-empty sets of units (the hypothesis `ProdHyp` of
`FiniteProduct`). -/
theorem cosetV_prodHyp {m d a : ℕ} (ha : Nat.Coprime a d) :
    ∀ p ∈ m.primeFactors, (cosetV d a p).Nonempty ∧ (0 : ZMod p) ∉ cosetV d a p := by
  classical
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  unfold cosetV
  by_cases hpd : p ∣ d
  · rw [ite_eq_left hpd]
    refine ⟨singleton_nonempty _, ?_⟩
    rw [mem_singleton, eq_comm, ZMod.natCast_eq_zero_iff]
    intro hpa
    have h1 : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [Nat.Coprime.gcd_eq_one ha] at h1
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
  · rw [ite_eq_right hpd, dite_eq_right hpp.ne_zero]
    refine ⟨⟨1, by simp⟩, ?_⟩
    simp

/-- `prop:s6-coset`: `U' = {x ∈ (ℤ/m)ˣ : x ≡ a (mod d)}` is the CRT product set with local
sets `cosetV d a p`, `p ∣ m` (same shape as `FiniteProduct.prodSet`). -/
theorem cosetSet_eq_prod {m d a : ℕ} [NeZero m] (hsq : Squarefree m) (hd : d ∣ m) :
    cosetSet m d a = Finset.univ.filter (fun x : ZMod m =>
      IsUnit x ∧ ∀ p ∈ m.primeFactors, (ZMod.cast x : ZMod p) ∈ cosetV d a p) := by
  classical
  ext x
  simp only [cosetSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hu, hxa⟩
    refine ⟨hu, fun p hp => ?_⟩
    unfold cosetV
    by_cases hpd : p ∣ d
    · rw [ite_eq_left hpd, mem_singleton]
      rw [ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff] at hxa ⊢
      exact Nat.ModEq.of_dvd hpd hxa
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hpp⟩
      rw [ite_eq_right hpd, dite_eq_right hpp.ne_zero]
      simp only [mem_filter, mem_univ, true_and]
      have hunit : IsUnit (ZMod.cast x : ZMod p) := by
        rw [isUnit_cast_iff_coprime]
        exact Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)
          ((GaussFlat.isUnit_iff_coprime_val x).mp hu)
      exact hunit.ne_zero
  · rintro ⟨hu, hV⟩
    refine ⟨hu, ?_⟩
    have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hd hsq
    have hp : ∀ p ∈ d.primeFactors, x.val ≡ a [MOD p] := by
      intro p hp
      have hpm : p ∈ m.primeFactors := Nat.primeFactors_mono hd (NeZero.ne m) hp
      have h := hV p hpm
      unfold cosetV at h
      rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp), mem_singleton, ZMod.cast_eq_val,
        ZMod.natCast_eq_natCast_iff] at h
      exact h
    rw [ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd]
    have hprod : ∏ p ∈ d.primeFactors, (p : ℤ) ∣ (a : ℤ) - x.val := by
      refine Finset.prod_dvd_of_coprime ?_ fun p hp' => (Nat.modEq_iff_dvd.mp (hp p hp'))
      intro p hp' q hq' hpq
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
        (Nat.prime_of_mem_primeFactors hq')).mpr hpq)
    rwa [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq] at hprod

/-- **`prop:s6-coset`** (summary).  For `d ∣ m` (`m` squarefree) and `(a, d) = 1`, the coset
`U' = {x ∈ (ℤ/m)ˣ : x ≡ a (mod d)}` has `K = φ(d)`, and for every `A ≥ 1`,
`|Spec_{1/A}(U')| ≥ d = K · d/φ(d)`. -/
theorem prop_s6_coset {m d a : ℕ} [NeZero m] (hsq : Squarefree m) (hd : d ∣ m)
    (ha : Nat.Coprime a d) (A : ℝ) (hA : 1 ≤ A) :
    GaussFlat.Kidx (cosetSet m d a) = Nat.totient d ∧
      (d : ℝ) = GaussFlat.Kidx (cosetSet m d a) * ((d : ℝ) / Nat.totient d) ∧
      d ≤ (GaussFlat.Spec (cosetSet m d a) A).card := by
  have hK := Kidx_cosetSet hsq hd ha
  have hd0 : d ≠ 0 := fun h => NeZero.ne m (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  have hφ : (0 : ℝ) < Nat.totient d := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
  refine ⟨hK, ?_, card_Spec_cosetSet_ge hd A hA⟩
  rw [hK]
  field_simp

/-- **`thm:finite`(c), second statement**: for `d ∣ m` and `U' = {x ∈ (ℤ/m)ˣ : x ≡ 1 (mod d)}`,
`K = φ(d)` and `|Spec_1(U')| ≥ d`. -/
theorem thm_finite_c_coset {m d : ℕ} [NeZero m] (hsq : Squarefree m) (hd : d ∣ m) :
    GaussFlat.Kidx (cosetSet m d 1) = Nat.totient d ∧
      d ≤ (GaussFlat.Spec (cosetSet m d 1) 1).card :=
  ⟨Kidx_cosetSet hsq hd (Nat.coprime_one_left d), card_Spec_cosetSet_ge hd 1 le_rfl⟩

/-! ## `lem:s6-Phi`: the function `Φ` -/

/-- `Φ(T) = sup{f/φ(f) : f ≥ 1 squarefree, φ(f) ≤ T √f}` (`thm:finite`(a), `lem:s6-Phi`). -/
def Phi (T : ℝ) : ℝ :=
  sSup ((fun f : ℕ => (f : ℝ) / Nat.totient f) ''
    {f : ℕ | 1 ≤ f ∧ Squarefree f ∧ (Nat.totient f : ℝ) ≤ T * Real.sqrt f})

/-- `W(y) = ∏_{p ≤ y} p/(p − 1)`. -/
def Wprod (y : ℝ) : ℝ := ∏ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ) / ((p : ℝ) - 1))

lemma one_le_ratio_prime {p : ℕ} (hp : p.Prime) : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma one_le_Wprod (y : ℝ) : 1 ≤ Wprod y :=
  Finset.one_le_prod₀ fun _ hp => one_le_ratio_prime (Nat.prime_of_mem_primesLE hp)

/-- For squarefree `f`, `φ(f) = ∏_{p ∣ f} (p − 1)`. -/
lemma totient_eq_prod_of_squarefree {f : ℕ} (hf : Squarefree f) :
    Nat.totient f = ∏ p ∈ f.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors f
  rw [Nat.prod_primeFactors_of_squarefree hf] at h
  have hf0 : 0 < f := Nat.pos_of_ne_zero hf.ne_zero
  rw [mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left hf0 h

lemma cast_totient_eq_prod {f : ℕ} (hf : Squarefree f) :
    (Nat.totient f : ℝ) = ∏ p ∈ f.primeFactors, ((p : ℝ) - 1) := by
  rw [totient_eq_prod_of_squarefree hf, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

lemma cast_eq_prod {f : ℕ} (hf : Squarefree f) :
    (f : ℝ) = ∏ p ∈ f.primeFactors, (p : ℝ) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hf]
  rw [Nat.cast_prod]

/-- `f/φ(f) = ∏_{p ∣ f} p/(p−1)` for squarefree `f`. -/
lemma ratio_eq_prod {f : ℕ} (hf : Squarefree f) :
    (f : ℝ) / Nat.totient f = ∏ p ∈ f.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [cast_eq_prod hf, cast_totient_eq_prod hf, Finset.prod_div_distrib]

/-- `φ(f)²/f = ∏_{p ∣ f} (p−1)²/p` for squarefree `f`. -/
lemma sq_ratio_eq_prod {f : ℕ} (hf : Squarefree f) :
    (Nat.totient f : ℝ) ^ 2 / f = ∏ p ∈ f.primeFactors, (((p : ℝ) - 1) ^ 2 / p) := by
  rw [cast_eq_prod hf, cast_totient_eq_prod hf, ← Finset.prod_pow, Finset.prod_div_distrib]

/-- **Master inequality** (proof of `lem:s6-Phi`, upper bound).  Let `f` be squarefree with
`φ(f) ≤ T √f`, and `y ≥ 8`.  If `k` is the number of prime factors of `f` above `y`, then
`(y/4)^k ≤ 2T²` and `f/φ(f) ≤ W(y) (1 + 2/y)^k`. -/
lemma ratio_le_master {f : ℕ} (hf : Squarefree f) {y T : ℝ} (hy : 8 ≤ y)
    (hT : (Nat.totient f : ℝ) ≤ T * Real.sqrt f) :
    ∃ k : ℕ, (y / 4) ^ k ≤ 2 * T ^ 2 ∧ (f : ℝ) / Nat.totient f ≤ Wprod y * (1 + 2 / y) ^ k := by
  classical
  set S := f.primeFactors with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set S₁ : Finset ℕ := S.filter (fun p : ℕ => (p : ℝ) ≤ y) with hS₁
  set S₂ : Finset ℕ := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y) with hS₂
  refine ⟨S₂.card, ?_, ?_⟩
  · -- lower bound for `φ(f)²/f`
    have hf0 : (0 : ℝ) < f := by exact_mod_cast Nat.pos_of_ne_zero hf.ne_zero
    have hsq : (Nat.totient f : ℝ) ^ 2 ≤ T ^ 2 * f := by
      have h0 : (0 : ℝ) ≤ Nat.totient f := Nat.cast_nonneg _
      have := pow_le_pow_left₀ h0 hT 2
      rwa [mul_pow, Real.sq_sqrt hf0.le] at this
    have hprod : ∏ p ∈ S, (((p : ℝ) - 1) ^ 2 / p) ≤ T ^ 2 := by
      rw [← sq_ratio_eq_prod hf, div_le_iff₀ hf0]
      exact hsq
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p : ℕ => (p : ℝ) ≤ y)] at hprod
    have hs_nonneg : ∀ p ∈ S, 0 ≤ ((p : ℝ) - 1) ^ 2 / p := fun p _ => by positivity
    have h1 : (1 / 2 : ℝ) ≤ ∏ p ∈ S₁, (((p : ℝ) - 1) ^ 2 / p) := by
      have hge : ∀ p ∈ S₁, p ≠ 2 → 1 ≤ ((p : ℝ) - 1) ^ 2 / p := by
        intro p hp hp2
        have hpp := hSp p (Finset.mem_of_mem_filter p hp)
        have h3 : (3 : ℝ) ≤ p := by
          have := hpp.two_le
          have : 3 ≤ p := by omega
          exact_mod_cast this
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      by_cases h2 : 2 ∈ S₁
      · rw [← Finset.mul_prod_erase S₁ _ h2]
        have : (1 : ℝ) ≤ ∏ p ∈ S₁.erase 2, (((p : ℝ) - 1) ^ 2 / p) :=
          Finset.one_le_prod₀ fun p hp => hge p (Finset.mem_of_mem_erase hp)
            (Finset.ne_of_mem_erase hp)
        have e : (((2 : ℕ) : ℝ) - 1) ^ 2 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
        rw [e]
        linarith
      · have : (1 : ℝ) ≤ ∏ p ∈ S₁, (((p : ℝ) - 1) ^ 2 / p) :=
          Finset.one_le_prod₀ fun p hp => hge p hp (fun h => h2 (h ▸ hp))
        linarith
    have h2 : (y / 4) ^ S₂.card ≤ ∏ p ∈ S₂, (((p : ℝ) - 1) ^ 2 / p) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hpy : y < p := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by linarith
      rw [le_div_iff₀ hp0]
      nlinarith
    have hS₂ : 0 ≤ (y / 4) ^ S₂.card := by positivity
    nlinarith [Finset.prod_nonneg (fun p (hp : p ∈ S₁) => hs_nonneg p (Finset.mem_of_mem_filter p hp))]
  · -- upper bound for `f/φ(f)`
    rw [ratio_eq_prod hf, ← Finset.prod_filter_mul_prod_filter_not S (fun p : ℕ => (p : ℝ) ≤ y)]
    have hr_nonneg : ∀ p ∈ S, 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := fun p hp =>
      le_trans zero_le_one (one_le_ratio_prime (hSp p hp))
    have hA : ∏ p ∈ S₁, ((p : ℝ) / ((p : ℝ) - 1)) ≤ Wprod y := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Nat.mem_primesLE]
        exact ⟨Nat.le_floor hp.2, hSp p hp.1⟩
      · exact fun p hp => hr_nonneg p (Finset.mem_of_mem_filter p hp)
      · exact fun p hp _ => one_le_ratio_prime (Nat.prime_of_mem_primesLE hp)
    have hB : ∏ p ∈ S₂, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (1 + 2 / y) ^ S₂.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun p hp => hr_nonneg p (Finset.mem_of_mem_filter p hp))
        fun p hp => ?_
      have hpy : y < p := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [div_le_iff₀ hp1]
      have : 2 / y * ((p : ℝ) - 1) ≥ 1 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        linarith
      nlinarith
    have hA0 : 0 ≤ ∏ p ∈ S₁, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => hr_nonneg p (Finset.mem_of_mem_filter p hp)
    exact mul_le_mul hA hB (Finset.prod_nonneg fun p hp =>
      hr_nonneg p (Finset.mem_of_mem_filter p hp)) (le_trans zero_le_one (one_le_Wprod y))

/-- The set whose image defines `Φ(T)`. -/
lemma one_mem_PhiSet {T : ℝ} (hT : 1 ≤ T) :
    (1 : ℕ) ∈ {f : ℕ | 1 ≤ f ∧ Squarefree f ∧ (Nat.totient f : ℝ) ≤ T * Real.sqrt f} := by
  refine ⟨le_rfl, squarefree_one, ?_⟩
  simpa using hT

/-- `lem:s6-Phi`, finiteness: the set defining `Φ(T)` is bounded above (by `2 W(8) T²`). -/
theorem Phi_bddAbove (T : ℝ) :
    BddAbove ((fun f : ℕ => (f : ℝ) / Nat.totient f) ''
      {f : ℕ | 1 ≤ f ∧ Squarefree f ∧ (Nat.totient f : ℝ) ≤ T * Real.sqrt f}) := by
  refine ⟨Wprod 8 * (2 * T ^ 2), ?_⟩
  rintro _ ⟨f, ⟨_, hfsq, hfT⟩, rfl⟩
  obtain ⟨k, hk1, hk2⟩ := ratio_le_master hfsq (le_refl 8) hfT
  refine le_trans hk2 ?_
  have hW := one_le_Wprod 8
  have h1 : (1 + 2 / (8 : ℝ)) ^ k ≤ (8 / 4 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  exact mul_le_mul_of_nonneg_left (le_trans h1 hk1) (by linarith)

/-- `Φ(T) ≥ 1` for `T ≥ 1` (take `f = 1`). -/
theorem one_le_Phi (T : ℝ) (hT : 1 ≤ T) : 1 ≤ Phi T :=
  calc (1 : ℝ) = ((1 : ℕ) : ℝ) / Nat.totient 1 := by simp
    _ ≤ Phi T := le_csSup (Phi_bddAbove T) ⟨1, one_mem_PhiSet hT, rfl⟩

/-- `lem:s6-Phi`, monotonicity: `Φ` is non-decreasing on `[1, ∞)`. -/
theorem Phi_mono : MonotoneOn Phi (Set.Ici 1) := by
  intro T hT T' _ hTT'
  refine csSup_le_csSup (Phi_bddAbove T') ⟨1, 1, one_mem_PhiSet hT, by simp⟩ ?_
  apply Set.image_mono
  rintro f ⟨h1, h2, h3⟩
  exact ⟨h1, h2, le_trans h3 (mul_le_mul_of_nonneg_right hTT' (Real.sqrt_nonneg _))⟩

/-- `lem:s6-Phi`, lower bound: `Φ(T) ≥ W(log T) = ∏_{p ≤ log T} p/(p−1)` for `T ≥ 1`
(take `f = ∏_{p ≤ log T} p`, so that `f ≤ 4^{log T} ≤ T²`). -/
theorem Wprod_log_le_Phi (T : ℝ) (hT : 1 ≤ T) : Wprod (Real.log T) ≤ Phi T := by
  set n := ⌊Real.log T⌋₊ with hn_def
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hn : (n : ℝ) ≤ Real.log T := Nat.floor_le hlogT
  have h2n : (2 : ℝ) ^ n ≤ T := by
    have h : Real.log ((2 : ℝ) ^ n) ≤ Real.log T := by
      rw [Real.log_pow]
      have h2 := Real.log_two_lt_d9
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact (Real.log_le_log_iff (by positivity) (by linarith)).mp h
  have hf : ((primorial n : ℕ) : ℝ) ≤ T ^ 2 := by
    have h4 := primorial_le_four_pow n
    calc ((primorial n : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by exact_mod_cast h4
      _ = ((2 : ℝ) ^ n) ^ 2 := by
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
  have hmem : primorial n ∈
      {f : ℕ | 1 ≤ f ∧ Squarefree f ∧ (Nat.totient f : ℝ) ≤ T * Real.sqrt f} := by
    refine ⟨primorial_pos n, squarefree_primorial n, ?_⟩
    have hsqrt : Real.sqrt (primorial n) ≤ T :=
      (Real.sqrt_le_left (by linarith)).mpr hf
    calc (Nat.totient (primorial n) : ℝ) ≤ primorial n := by
          exact_mod_cast Nat.totient_le _
      _ = Real.sqrt (primorial n) * Real.sqrt (primorial n) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ T * Real.sqrt (primorial n) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
  have e : ((primorial n : ℕ) : ℝ) / Nat.totient (primorial n) = Wprod (Real.log T) := by
    rw [ratio_eq_prod (squarefree_primorial n), primeFactors_primorial, Wprod]
  calc Wprod (Real.log T) = ((primorial n : ℕ) : ℝ) / Nat.totient (primorial n) := e.symm
    _ ≤ Phi T := le_csSup (Phi_bddAbove T) ⟨primorial n, hmem, rfl⟩

lemma exp_le_one_add_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  rcases h0.eq_or_lt with h | hpos
  · rw [← h]; simp
  have h3 := Real.exp_bound_div_one_sub_of_interval' hpos (by linarith)
  have h2 : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma one_add_pow_le_exp {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : (1 + a) ^ k ≤ Real.exp (a * k) := by
  calc (1 + a) ^ k ≤ (Real.exp a) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) k
    _ = Real.exp (a * k) := by rw [← Real.exp_nat_mul, mul_comm]

/-- `lem:s6-Phi`, upper bound: for `T ≥ 1` with `log log T ≥ 24`,
`Φ(T) ≤ W(log T) (1 + 24/log log T)`. -/
theorem Phi_le_Wprod (T : ℝ) (hT1 : 1 ≤ T) (hT : 24 ≤ Real.log (Real.log T)) :
    Phi T ≤ Wprod (Real.log T) * (1 + 24 / Real.log (Real.log T)) := by
  set y := Real.log T with hy_def
  set L := Real.log y with hL_def
  have hy0 : 0 < y := by
    rcases (Real.log_nonneg hT1).eq_or_lt with h | h
    · have h0 : y = 0 := by rw [hy_def]; exact h.symm
      rw [hL_def, h0, Real.log_zero] at hT; linarith
    · exact h
  have hyexp : y = Real.exp L := (Real.exp_log hy0).symm
  have hy8 : 8 ≤ y := by
    rw [hyexp]
    have := Real.add_one_le_exp L
    linarith
  have hL0 : 0 < L := by linarith
  refine csSup_le ⟨_, 1, one_mem_PhiSet hT1, rfl⟩ ?_
  rintro _ ⟨f, ⟨_, hfsq, hfT⟩, rfl⟩
  obtain ⟨k, hk1, hk2⟩ := ratio_le_master hfsq hy8 hfT
  refine le_trans hk2 (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (one_le_Wprod y)))
  -- `k log(y/4) ≤ log(2T²) = log 2 + 2y`
  have hT0 : 0 < T := by linarith
  have hlogk : (k : ℝ) * Real.log (y / 4) ≤ Real.log 2 + 2 * y := by
    have h := Real.log_le_log (by positivity) hk1
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  have hlog4 : Real.log (y / 4) ≥ L / 2 := by
    rw [Real.log_div hy0.ne' (by norm_num)]
    have : Real.log 4 < 2 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      rw [e]
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk : (k : ℝ) * L ≤ 6 * y := by
    have h2 := Real.log_two_lt_d9
    nlinarith
  have hu : 2 / y * k ≤ 12 / L := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hy0 hL0]
    nlinarith
  have hu2 : 12 / L ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    linarith
  calc (1 + 2 / y) ^ k ≤ Real.exp (2 / y * k) := one_add_pow_le_exp (by positivity) k
    _ ≤ Real.exp (12 / L) := Real.exp_le_exp.mpr hu
    _ ≤ 1 + 2 * (12 / L) := exp_le_one_add_two_mul (by positivity) hu2
    _ = 1 + 24 / L := by ring

/-- **`lem:s6-Phi`, asymptotic form** (conditional on the `O(1)` form of Mertens' third theorem,
`Interface.Mertens3BigO`): `Φ(T) = e^γ log log T + O(1)` for `T ≥ 3`. -/
theorem Phi_asymp_of_mertens3 (H : Interface.Mertens3BigO) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → |Phi T - eγ * Real.log (Real.log T)| ≤ C := by
  obtain ⟨C₃, hC₃⟩ := H
  set T₁ := Real.exp (Real.exp 24) with hT₁_def
  have hT₁ : 1 ≤ T₁ := Real.one_le_exp (by positivity)
  refine ⟨max (Phi T₁ + 24 * eγ) (24 * eγ + 2 * |C₃|), fun T hT => ?_⟩
  have heγ : 0 < eγ := Real.exp_pos _
  have hT1 : 1 ≤ T := by linarith
  have hlogT : 1 < Real.log T := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < Real.log (Real.log T) := Real.log_pos hlogT
  by_cases hTT : T₁ ≤ T
  · have h1 : Real.exp 24 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact hTT
    have hL : 24 ≤ Real.log (Real.log T) := by
      have := Real.log_le_log (Real.exp_pos 24) h1
      rwa [Real.log_exp] at this
    have hy2 : 2 ≤ Real.log T := by
      have := Real.add_one_le_exp 24
      linarith
    have hW : |Wprod (Real.log T) - eγ * Real.log (Real.log T)| ≤ C₃ := hC₃ (Real.log T) hy2
    have hup := Phi_le_Wprod T hT1 hL
    have hlow := Wprod_log_le_Phi T hT1
    set L := Real.log (Real.log T)
    set W := Wprod (Real.log T)
    have hW1 := one_le_Wprod (Real.log T)
    rw [abs_le] at hW
    have hu0 : 0 < 24 / L := by positivity
    have hu1 : 24 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
    have hLu : L * (24 / L) = 24 := by field_simp
    have hC : C₃ * (1 + 24 / L) ≤ 2 * |C₃| := by
      have := le_abs_self C₃
      have := abs_nonneg C₃
      nlinarith
    have hup' : Phi T ≤ (eγ * L + C₃) * (1 + 24 / L) :=
      le_trans hup (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have : (eγ * L + C₃) * (1 + 24 / L) = eγ * L + eγ * (L * (24 / L)) + C₃ * (1 + 24 / L) := by
      ring
    rw [this, hLu] at hup'
    rw [abs_le]
    constructor
    · have := neg_abs_le C₃
      have := le_max_right (Phi T₁ + 24 * eγ) (24 * eγ + 2 * |C₃|)
      nlinarith
    · have := le_max_right (Phi T₁ + 24 * eγ) (24 * eγ + 2 * |C₃|)
      linarith
  · have hTT' : T ≤ T₁ := le_of_lt (not_le.mp hTT)
    have hPhi1 := one_le_Phi T hT1
    have hPhiT₁ : Phi T ≤ Phi T₁ :=
      Phi_mono (Set.mem_Ici.mpr hT1) (Set.mem_Ici.mpr hT₁) hTT'
    have hL24 : Real.log (Real.log T) ≤ 24 := by
      have h1 : Real.log T ≤ Real.exp 24 := by
        rw [Real.log_le_iff_le_exp (by linarith)]
        exact hTT'
      have := Real.log_le_log (by linarith) h1
      rwa [Real.log_exp] at this
    have := le_max_left (Phi T₁ + 24 * eγ) (24 * eγ + 2 * |C₃|)
    rw [abs_le]
    constructor <;> nlinarith

/-- **`lem:s6-Phi`** with the hypotheses named in `PLAN.md`.  The proof only uses
`Interface.Mertens3BigO`; the Chebyshev lower bound `Interface.ThetaLowerLinear` is *not* needed
(the lower bound uses `primorial n ≤ 4^n` from Mathlib instead), so it is an unused argument
kept for interface compatibility.  See `Phi_asymp_of_mertens3`. -/
theorem Phi_asymp (H_Classical_mertens3 : Interface.Mertens3BigO)
    (_H_Classical_thetaLower : Interface.ThetaLowerLinear) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → |Phi T - eγ * Real.log (Real.log T)| ≤ C :=
  Phi_asymp_of_mertens3 H_Classical_mertens3

/-- **`lem:s6-Phi`, ratio form** (conditional only on the ratio form of Mertens' third theorem):
`Φ(T)/log log T → e^γ`. -/
theorem Phi_ratio (H_Mertens : Hyp.MertensThird) :
    Tendsto (fun T => Phi T / Real.log (Real.log T)) atTop (𝓝 eγ) := by
  have hg : Tendsto (fun T => Wprod (Real.log T) / Real.log (Real.log T)) atTop (𝓝 eγ) :=
    H_Mertens.comp Real.tendsto_log_atTop
  have hLL : Tendsto (fun T => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hu : Tendsto (fun T => 24 / Real.log (Real.log T)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hLL
  have hupper : Tendsto (fun T => Wprod (Real.log T) / Real.log (Real.log T) *
      (1 + 24 / Real.log (Real.log T))) atTop (𝓝 eγ) := by
    have := hg.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hu)
    simpa using this
  have hev : ∀ᶠ T in atTop, 1 ≤ T ∧ 24 ≤ Real.log (Real.log T) :=
    (eventually_ge_atTop 1).and (hLL.eventually (eventually_ge_atTop 24))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hupper ?_ ?_
  · filter_upwards [hev] with T hT
    have hL0 : 0 < Real.log (Real.log T) := by linarith [hT.2]
    exact div_le_div_of_nonneg_right (Wprod_log_le_Phi T hT.1) hL0.le
  · filter_upwards [hev] with T hT
    have hL0 : 0 < Real.log (Real.log T) := by linarith [hT.2]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (Phi_le_Wprod T hT.1 hT.2) hL0.le

/-! ## Characters trivial on a subgroup, and the witness character -/

section chars

variable {m : ℕ} [NeZero m]

open scoped Classical in
/-- The characters mod `m` that are trivial on `H` (the group `H^⊥`). -/
def charsOn (H : Subgroup (ZMod m)ˣ) : Finset (DirichletCharacter ℂ m) :=
  Finset.univ.filter (fun χ => ∀ h ∈ H, χ (h : ZMod m) = 1)

omit [NeZero m] in
/-- `ℂ` has enough roots of unity for `(ℤ/m)ˣ` (used locally for character duality). -/
lemma hasEnoughRootsOfUnity_units :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod m)ˣ) := by
  have : NeZero ((Monoid.exponent (ZMod m)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

attribute [local instance] hasEnoughRootsOfUnity_units

lemma mem_charsOn {H : Subgroup (ZMod m)ˣ} {χ : DirichletCharacter ℂ m} :
    χ ∈ charsOn H ↔ ∀ h ∈ H, χ (h : ZMod m) = 1 := by
  simp [charsOn]

lemma exists_charsOn_ne_one (H : Subgroup (ZMod m)ˣ) {y : (ZMod m)ˣ} (hy : y ∉ H) :
    ∃ χ ∈ charsOn H, χ (y : ZMod m) ≠ 1 := by
  have h := (CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) H y).not.mpr hy
  push Not at h
  obtain ⟨φ, hφH, hφy⟩ := h
  refine ⟨MulChar.ofUnitHom φ, mem_charsOn.mpr fun h hh => ?_, ?_⟩
  · rw [MulChar.ofUnitHom_coe, hφH h hh, Units.val_one]
  · rw [MulChar.ofUnitHom_coe]
    intro h
    exact hφy (Units.val_eq_one.mp h)

lemma sum_charsOn_of_mem (H : Subgroup (ZMod m)ˣ) {y : (ZMod m)ˣ} (hy : y ∈ H) :
    ∑ χ ∈ charsOn H, χ (y : ZMod m) = ((charsOn H).card : ℂ) := by
  rw [Finset.sum_congr rfl (fun χ hχ => mem_charsOn.mp hχ y hy)]
  simp

/-- Orthogonality on `(ℤ/m)ˣ/H`: `∑_{χ ∈ H^⊥} χ(y) = 0` for `y ∉ H`. -/
lemma sum_charsOn_of_not_mem (H : Subgroup (ZMod m)ˣ) {y : (ZMod m)ˣ} (hy : y ∉ H) :
    ∑ χ ∈ charsOn H, χ (y : ZMod m) = 0 := by
  obtain ⟨χ₀, hχ₀, hne⟩ := exists_charsOn_ne_one H hy
  refine eq_zero_of_mul_eq_self_left hne ?_
  rw [Finset.mul_sum]
  simp_rw [← MulChar.mul_apply]
  refine Finset.sum_nbij' (fun χ => χ₀ * χ) (fun χ => χ₀⁻¹ * χ) ?_ ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [mem_charsOn] at hχ ⊢
    intro h hh
    rw [MulChar.mul_apply, mem_charsOn.mp hχ₀ h hh, hχ h hh, one_mul]
  · intro χ hχ
    rw [mem_charsOn] at hχ ⊢
    intro h hh
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', mem_charsOn.mp hχ₀ h hh, hχ h hh,
      inv_one, one_mul]
  · intro χ _
    simp
  · intro χ _
    simp
  · intro χ _
    rfl

lemma card_charsOn_le (H : Subgroup (ZMod m)ˣ) : (charsOn H).card ≤ H.index := by
  classical
  let K := (MonoidHom.domRestrictHom H ℂˣ).ker
  have hK : Nat.card K = H.index := CommGroup.card_domRestrictHom_ker ℂ H
  have hmem : ∀ χ ∈ charsOn H, χ.toUnitHom ∈ K := by
    intro χ hχ
    rw [MonoidHom.mem_ker]
    ext h
    simp only [MonoidHom.domRestrictHom_apply, MonoidHom.domRestrict_apply, MonoidHom.one_apply,
      Units.val_one]
    rw [MulChar.coe_toUnitHom]
    exact mem_charsOn.mp hχ h h.2
  let f : (charsOn H) → K := fun χ => ⟨χ.1.toUnitHom, hmem χ.1 χ.2⟩
  have hf : Function.Injective f := by
    intro χ₁ χ₂ h
    apply Subtype.ext
    have h' : χ₁.1.toUnitHom = χ₂.1.toUnitHom := congrArg Subtype.val h
    rw [MulChar.toUnitHom_eq, MulChar.toUnitHom_eq] at h'
    exact MulChar.equivToUnitHom.injective h'
  calc (charsOn H).card = Nat.card (charsOn H) := (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card K := Nat.card_le_card_of_injective f hf
    _ = H.index := hK

/-- `G(χ, b) = ∑_x χ(x) e(bx/m)`. -/
def Gs (χ : DirichletCharacter ℂ m) (b : ZMod m) : ℂ :=
  ∑ x : ZMod m, χ x * ZMod.stdAddChar (b * x)

lemma Gs_eq_gaussSum (χ : DirichletCharacter ℂ m) (b : ZMod m) :
    Gs χ b = gaussSum χ (ZMod.stdAddChar.mulShift b) := by
  simp [Gs, gaussSum, AddChar.mulShift_apply]

lemma norm_Gs_mul_unit (χ : DirichletCharacter ℂ m) (b : ZMod m) (u : (ZMod m)ˣ) :
    ‖Gs χ (b * u)‖ = ‖Gs χ b‖ := by
  rw [Gs_eq_gaussSum, Gs_eq_gaussSum, ← AddChar.mulShift_mulShift, gaussSum_mulShift_eq,
    norm_mul, (χ⁻¹).unit_norm_eq_one u, one_mul]

open scoped Classical in
/-- The subgroup `H` as a finset of units. -/
def Hfin (H : Subgroup (ZMod m)ˣ) : Finset (ZMod m)ˣ := Finset.univ.filter (· ∈ H)

lemma card_Hfin (H : Subgroup (ZMod m)ˣ) : (Hfin H).card = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Hfin]

/-- Sum over `ZMod m` of a function vanishing off the units. -/
lemma sum_eq_sum_units (F : ZMod m → ℂ) (hF : ∀ x, ¬ IsUnit x → F x = 0) :
    ∑ x : ZMod m, F x = ∑ y : (ZMod m)ˣ, F y := by
  classical
  have e : ∑ y : (ZMod m)ˣ, F y =
      ∑ x ∈ Finset.univ.map ⟨((↑) : (ZMod m)ˣ → ZMod m), Units.val_injective⟩, F x := by
    rw [Finset.sum_map]
    rfl
  rw [e]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hF x ?_
  rintro ⟨u, rfl⟩
  exact hx (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)

/-- Coset sums through characters: `|H^⊥| ∑_{h ∈ H} e(ch/m) = ∑_{χ ∈ H^⊥} G(χ, c)`. -/
lemma card_mul_sum_Hfin (H : Subgroup (ZMod m)ˣ) (c : ZMod m) :
    ((charsOn H).card : ℂ) * ∑ h ∈ Hfin H, ZMod.stdAddChar (c * (h : ZMod m)) =
      ∑ χ ∈ charsOn H, Gs χ c := by
  classical
  simp only [Gs]
  rw [Finset.sum_comm, sum_eq_sum_units]
  · rw [Finset.mul_sum, Hfin, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ H
    · rw [ite_eq_left hy, sum_charsOn_of_mem H hy]
    · rw [ite_eq_right hy, sum_charsOn_of_not_mem H hy, zero_mul]
  · intro x hx
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit _ hx, zero_mul]

lemma one_mem_charsOn (H : Subgroup (ZMod m)ˣ) : (1 : DirichletCharacter ℂ m) ∈ charsOn H :=
  mem_charsOn.mpr fun h _ => by rw [MulChar.one_apply h.isUnit]

lemma norm_sum_Hfin_le (H : Subgroup (ZMod m)ˣ) (c : ZMod m) :
    ‖∑ h ∈ Hfin H, ZMod.stdAddChar (c * (h : ZMod m))‖ ≤
      (∑ χ ∈ charsOn H, ‖Gs χ c‖) / (charsOn H).card := by
  have hX : (0 : ℝ) < (charsOn H).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, one_mem_charsOn H⟩
  rw [le_div_iff₀ hX, mul_comm]
  have h := congrArg norm (card_mul_sum_Hfin H c)
  rw [norm_mul, Complex.norm_natCast] at h
  rw [h]
  exact norm_sum_le _ _

/-- **Witness character** (proof of `thm:finite`(a)): if `U` is a union of cosets of `H` and
`b ∈ Spec_{1/A}(U)`, then `|G(χ, b)| ≥ |H|/A` for some `χ ∈ H^⊥`. -/
lemma exists_witness (H : Subgroup (ZMod m)ˣ) (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x)
    (hcoset : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U)
    (A : ℝ) (b : ZMod m) (hb : b ∈ GaussFlat.Spec U A) :
    ∃ χ ∈ charsOn H, ((Hfin H).card : ℝ) / A ≤ ‖Gs χ b‖ := by
  classical
  have hX : (0 : ℝ) < (charsOn H).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, one_mem_charsOn H⟩
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
  set M := (∑ χ ∈ charsOn H, ‖Gs χ b‖) / (charsOn H).card with hM
  -- step (iii): translation invariance of `U`
  have htrans : ∀ h ∈ Hfin H, ∑ u ∈ U, ZMod.stdAddChar (b * u * (h : ZMod m)) =
      GaussFlat.hhat U b := by
    intro h hh
    have hhH : h ∈ H := by simpa [Hfin] using hh
    unfold GaussFlat.hhat
    refine Finset.sum_nbij' (fun u => u * h) (fun u => u * ↑h⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      have hu' : (u : ZMod m) ∈ U := hu
      have := hcoset (hUunits u hu').unit (by rwa [IsUnit.unit_spec]) h hhH
      rwa [Units.val_mul, IsUnit.unit_spec] at this
    · intro u hu
      have hu' : (u : ZMod m) ∈ U := hu
      have := hcoset (hUunits u hu').unit (by rwa [IsUnit.unit_spec]) h⁻¹ (H.inv_mem hhH)
      rwa [Units.val_mul, IsUnit.unit_spec] at this
    · intro u _
      simp [mul_assoc]
    · intro u _
      simp [mul_assoc]
    · intro u _
      simp [mul_assoc]
  have hsum : ((Hfin H).card : ℂ) * GaussFlat.hhat U b =
      ∑ u ∈ U, ∑ h ∈ Hfin H, ZMod.stdAddChar (b * u * (h : ZMod m)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl htrans, Finset.sum_const, nsmul_eq_mul]
  have hu_le : ∀ u ∈ U, ‖∑ h ∈ Hfin H, ZMod.stdAddChar (b * u * (h : ZMod m))‖ ≤ M := by
    intro u hu
    have e : ∑ χ ∈ charsOn H, ‖Gs χ (b * u)‖ = ∑ χ ∈ charsOn H, ‖Gs χ b‖ :=
      Finset.sum_congr rfl fun χ _ => by
        have := norm_Gs_mul_unit χ b (hUunits u hu).unit
        rwa [IsUnit.unit_spec] at this
    have := norm_sum_Hfin_le H (b * u)
    rwa [e] at this
  have h1 : ((Hfin H).card : ℝ) * ‖GaussFlat.hhat U b‖ ≤ U.card * M := by
    have h := congrArg norm hsum
    rw [norm_mul, Complex.norm_natCast] at h
    rw [h]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hu_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hb' : (U.card : ℝ) / A ≤ ‖GaussFlat.hhat U b‖ := by
    simpa [GaussFlat.Spec] using hb
  have h2 : ((Hfin H).card : ℝ) / A ≤ M := by
    have h3 : ((Hfin H).card : ℝ) * ((U.card : ℝ) / A) ≤ U.card * M :=
      le_trans (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)) h1
    have h4 : (U.card : ℝ) * (((Hfin H).card : ℝ) / A) ≤ U.card * M := by
      convert h3 using 1
      ring
    exact le_of_mul_le_mul_left h4 hUpos
  have h5 : ∑ _χ ∈ charsOn H, ((Hfin H).card : ℝ) / A ≤ ∑ χ ∈ charsOn H, ‖Gs χ b‖ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left h2 hX.le
    rwa [hM, mul_div_cancel₀ _ hX.ne'] at this
  exact Finset.exists_le_of_sum_le ⟨_, one_mem_charsOn H⟩ h5

end chars

/-! ## `thm:finite`(a): unions of cosets -/

lemma cast_pair_injective {M d k : ℕ} [NeZero M] (hM : M = d * k) (hcop : d.Coprime k) :
    Function.Injective (fun x : ZMod M => ((ZMod.cast x : ZMod d), (ZMod.cast x : ZMod k))) := by
  subst hM
  intro x y h
  apply (ZMod.chineseRemainder hcop).injective
  rw [GaussFlat.crt_apply, GaussFlat.crt_apply]
  exact h

/-- Size of `S_χ = {b : |G(χ, b)| ≥ φ(m)/T}` (proof of `thm:finite`(a)):
`|S_χ| ≤ 11 T² Φ(T)` for `T ≥ 1`. -/
lemma card_S_le (H_Classical_erdosSum : Interface.ErdosSum) {m : ℕ} [NeZero m]
    (hsq : Squarefree m) (χ : DirichletCharacter ℂ m) (T : ℝ) (hT : 1 ≤ T) :
    ((univ.filter (fun b : ZMod m => (Nat.totient m : ℝ) / T ≤ ‖Gs χ b‖)).card : ℝ) ≤
      11 * T ^ 2 * Phi T := by
  classical
  have hdvd : χ.conductor ∣ m := χ.conductor_dvd_level
  have hm : m = χ.conductor * (m / χ.conductor) := (Nat.mul_div_cancel' hdvd).symm
  have hsq' : Squarefree (χ.conductor * (m / χ.conductor)) := hm ▸ hsq
  have hcop : χ.conductor.Coprime (m / χ.conductor) := Nat.coprime_of_squarefree_mul hsq'
  have hsqf : Squarefree χ.conductor := Squarefree.of_mul_left hsq'
  have hf0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hk0 : m / χ.conductor ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact NeZero.ne m hm
  have : NeZero χ.conductor := ⟨hf0⟩
  have : NeZero (m / χ.conductor) := ⟨hk0⟩
  have hnorm : ∀ b : ZMod m, ‖Gs χ b‖ = if Nat.Coprime b.val χ.conductor then
      Real.sqrt χ.conductor * (Nat.totient (m / χ.conductor) : ℝ) /
        Nat.totient ((m / χ.conductor) / Nat.gcd b.val (m / χ.conductor)) else 0 :=
    fun b => norm_charSum hsq χ b
  set f := χ.conductor with hf_def
  set k := m / f with hk_def
  have hφf : (0 : ℝ) < Nat.totient f := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hf0)
  have hφk : (0 : ℝ) < Nat.totient k := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hφm : (Nat.totient m : ℝ) = Nat.totient f * Nat.totient k := by
    conv_lhs => rw [hm, Nat.totient_mul hcop]
    push_cast
    ring
  set X' : ℝ := T * Real.sqrt f / Nat.totient f with hX'
  set Tk : Finset (ZMod k) :=
    (univ : Finset (ZMod k)).filter (fun c => (Nat.totient (k / Nat.gcd c.val k) : ℝ) ≤ X')
    with hTk_def
  have hT0 : 0 < T := by linarith
  have hsub : univ.filter (fun b : ZMod m => (Nat.totient m : ℝ) / T ≤ ‖Gs χ b‖) ⊆
      univ.filter (fun b : ZMod m => IsUnit (ZMod.cast b : ZMod f) ∧
        (ZMod.cast b : ZMod k) ∈ Tk) := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    have hpos : 0 < (Nat.totient m : ℝ) / T := by
      have : (0 : ℝ) < Nat.totient m := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
      positivity
    by_cases hc : Nat.Coprime b.val f
    · rw [hnorm b, ite_eq_left hc] at hb
      refine ⟨(isUnit_cast_iff_coprime b).mpr hc, ?_⟩
      simp only [hTk_def, mem_filter, mem_univ, true_and]
      rw [gcd_val_cast]
      have hgk : Nat.gcd b.val k ∣ k := Nat.gcd_dvd_right _ _
      have hq : (0 : ℝ) < Nat.totient (k / Nat.gcd b.val k) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd
          (Nat.pos_of_ne_zero hk0) hgk) (Nat.pos_of_dvd_of_pos hgk (Nat.pos_of_ne_zero hk0)))
      rw [hφm, div_le_div_iff₀ hT0 hq] at hb
      rw [hX', le_div_iff₀ hφf]
      have hsf : 0 ≤ Real.sqrt f := Real.sqrt_nonneg _
      nlinarith
    · rw [hnorm b, ite_eq_right hc] at hb
      linarith
  have hcard : (univ.filter (fun b : ZMod m => IsUnit (ZMod.cast b : ZMod f) ∧
      (ZMod.cast b : ZMod k) ∈ Tk)).card ≤ Nat.totient f * Tk.card := by
    rw [← GaussFlat.card_filter_isUnit (m := f), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun b => ((ZMod.cast b : ZMod f), (ZMod.cast b : ZMod k))) ?_
      (cast_pair_injective hm hcop).injOn
    intro b hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and]
    exact hb
  have hTk : Tk.card = ∑ q ∈ k.divisors.filter (fun q => (Nat.totient q : ℝ) ≤ X'),
      Nat.totient q := card_filter_div_gcd (fun q => (Nat.totient q : ℝ) ≤ X')
  have hS : ((univ.filter (fun b : ZMod m => (Nat.totient m : ℝ) / T ≤ ‖Gs χ b‖)).card : ℝ) ≤
      Nat.totient f * ∑ q ∈ k.divisors.filter (fun q => (Nat.totient q : ℝ) ≤ X'),
        (Nat.totient q : ℝ) := by
    rw [← Nat.cast_sum, ← hTk]
    exact_mod_cast le_trans (Finset.card_le_card hsub) hcard
  have hPhi1 := one_le_Phi T hT
  by_cases hne : (k.divisors.filter (fun q => (Nat.totient q : ℝ) ≤ X')).Nonempty
  · obtain ⟨q, hq⟩ := hne
    rw [mem_filter, Nat.mem_divisors] at hq
    have hq1 : (1 : ℝ) ≤ Nat.totient q := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hq.1.1 (Nat.pos_of_ne_zero hk0))
    have hX1 : 1 ≤ X' := le_trans hq1 hq.2
    have hfT : (Nat.totient f : ℝ) ≤ T * Real.sqrt f := by
      rw [hX', le_div_iff₀ hφf] at hX1
      linarith
    have hPhi : (f : ℝ) / Nat.totient f ≤ Phi T :=
      le_csSup (Phi_bddAbove T) ⟨f, ⟨Nat.one_le_iff_ne_zero.mpr hf0, hsqf, hfT⟩, rfl⟩
    have hE := H_Classical_erdosSum X' (by linarith)
      (k.divisors.filter (fun q => (Nat.totient q : ℝ) ≤ X')) (fun n hn => by
        rw [mem_filter, Nat.mem_divisors] at hn
        exact ⟨Nat.pos_of_dvd_of_pos hn.1.1 (Nat.pos_of_ne_zero hk0), hn.2⟩)
    have e : (Nat.totient f : ℝ) * (11 * X' ^ 2) = 11 * T ^ 2 * ((f : ℝ) / Nat.totient f) := by
      rw [hX', div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    calc _ ≤ _ := hS
      _ ≤ (Nat.totient f : ℝ) * (11 * X' ^ 2) := mul_le_mul_of_nonneg_left hE hφf.le
      _ = 11 * T ^ 2 * ((f : ℝ) / Nat.totient f) := e
      _ ≤ 11 * T ^ 2 * Phi T := mul_le_mul_of_nonneg_left hPhi (by positivity)
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty, mul_zero] at hS
    have : 0 ≤ 11 * T ^ 2 * Phi T := by positivity
    linarith

/-- **Theorem 1.7(a)** (`thm:finite-coset`).  Let `m` be squarefree, `H ≤ (ℤ/m)ˣ` a subgroup of
index `J`, and `∅ ≠ U' ⊆ (ℤ/m)ˣ` a union of cosets of `H`.  Then for every `A ≥ 1`,
`|Spec_{1/A}(U')| ≤ 11 J³ A² Φ(JA)`. -/
theorem card_Spec_coset_le (H_Classical_erdosSum : Interface.ErdosSum) {m : ℕ} [NeZero m]
    (hsq : Squarefree m) (H : Subgroup (ZMod m)ˣ) (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x)
    (hcoset : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U)
    (A : ℝ) (hA : 1 ≤ A) :
    ((GaussFlat.Spec U A).card : ℝ) ≤ 11 * (H.index : ℝ) ^ 3 * A ^ 2 * Phi (H.index * A) := by
  classical
  set J := H.index with hJ_def
  have hJ0 : J ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hJ0
  have hJA : 1 ≤ (J : ℝ) * A := by nlinarith
  have hA0 : 0 < A := by linarith
  have hHJ : ((Hfin H).card : ℝ) * J = Nat.totient m := by
    rw [card_Hfin]
    have h := Subgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card (α := (ZMod m)ˣ), ZMod.card_units_eq_totient] at h
    exact_mod_cast h
  have hthr : ((Hfin H).card : ℝ) / A = (Nat.totient m : ℝ) / (J * A) := by
    rw [← hHJ]
    field_simp
  have hsub : GaussFlat.Spec U A ⊆ (charsOn H).biUnion (fun χ =>
      univ.filter (fun b : ZMod m => (Nat.totient m : ℝ) / (J * A) ≤ ‖Gs χ b‖)) := by
    intro b hb
    obtain ⟨χ, hχ, hle⟩ := exists_witness H U hU hUunits hcoset A b hb
    rw [mem_biUnion]
    refine ⟨χ, hχ, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    rwa [← hthr]
  have hPhi := one_le_Phi _ hJA
  calc ((GaussFlat.Spec U A).card : ℝ)
      ≤ ∑ χ ∈ charsOn H, ((univ.filter (fun b : ZMod m =>
          (Nat.totient m : ℝ) / (J * A) ≤ ‖Gs χ b‖)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _χ ∈ charsOn H, 11 * ((J : ℝ) * A) ^ 2 * Phi (J * A) :=
        Finset.sum_le_sum fun χ _ => card_S_le H_Classical_erdosSum hsq χ _ hJA
    _ = ((charsOn H).card : ℝ) * (11 * ((J : ℝ) * A) ^ 2 * Phi (J * A)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (11 * ((J : ℝ) * A) ^ 2 * Phi (J * A)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_charsOn_le H) (by positivity)
    _ = 11 * (J : ℝ) ^ 3 * A ^ 2 * Phi (J * A) := by ring

/-- `rem:s6-index2`, first claim: for a subgroup of index `2` (so `K = 2` when `U' = H`),
`|Spec_{1/A}(U')| ≤ 88 A² Φ(2A)`. -/
theorem card_Spec_index_two_le (H_Classical_erdosSum : Interface.ErdosSum) {m : ℕ} [NeZero m]
    (hsq : Squarefree m) (H : Subgroup (ZMod m)ˣ) (hH : H.index = 2) (U : Finset (ZMod m))
    (hU : U.Nonempty) (hUunits : ∀ x ∈ U, IsUnit x)
    (hcoset : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U)
    (A : ℝ) (hA : 1 ≤ A) :
    ((GaussFlat.Spec U A).card : ℝ) ≤ 88 * A ^ 2 * Phi (2 * A) := by
  have h := card_Spec_coset_le H_Classical_erdosSum hsq H U hU hUunits hcoset A hA
  rw [hH] at h
  push_cast at h
  linarith

/-- `rem:s6-index2`, asymptotic form: for subgroups of index `2` (`K = 2` when `U' = H`),
`|Spec_{1/A}(U')| ≤ 88 A² Φ(2A) = A² K (44 e^γ log log A + O(1))` for `A ≥ 3`, uniformly in `m`,
`H` and `U'` (conditional on `Interface.Mertens3BigO` through `lem:s6-Phi`). -/
theorem card_Spec_index_two_asymp (H_Classical_erdosSum : Interface.ErdosSum)
    (H_Classical_mertens3 : Interface.Mertens3BigO) :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ H : Subgroup (ZMod m)ˣ, H.index = 2 →
      ∀ U : Finset (ZMod m), U.Nonempty → (∀ x ∈ U, IsUnit x) →
      (∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U) →
      ∀ A : ℝ, 3 ≤ A →
        ((GaussFlat.Spec U A).card : ℝ) ≤ A ^ 2 * 2 * (44 * eγ * Real.log (Real.log A) + C) := by
  obtain ⟨C₀, hC₀⟩ := Phi_asymp_of_mertens3 H_Classical_mertens3
  refine ⟨44 * (eγ * Real.log 2 + C₀), fun m _ hsq H hH U hU hUunits hcoset A hA => ?_⟩
  have h88 := card_Spec_index_two_le H_Classical_erdosSum hsq H hH U hU hUunits hcoset A
    (by linarith)
  have hPhi := hC₀ (2 * A) (by linarith)
  rw [abs_le] at hPhi
  have hlogA : 1 < Real.log A := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLL : Real.log (Real.log (2 * A)) ≤ Real.log 2 + Real.log (Real.log A) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h1 : Real.log 2 + Real.log A ≤ 2 * Real.log A := by linarith
    have h2 := Real.log_le_log (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith) h1
    rwa [Real.log_mul (by norm_num) (by linarith)] at h2
  have heγ : 0 < eγ := Real.exp_pos _
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hPhi' : Phi (2 * A) ≤ eγ * Real.log (Real.log A) + (eγ * Real.log 2 + C₀) := by
    nlinarith
  calc ((GaussFlat.Spec U A).card : ℝ) ≤ 88 * A ^ 2 * Phi (2 * A) := h88
    _ ≤ 88 * A ^ 2 * (eγ * Real.log (Real.log A) + (eγ * Real.log 2 + C₀)) :=
        mul_le_mul_of_nonneg_left hPhi' (by positivity)
    _ = A ^ 2 * 2 * (44 * eγ * Real.log (Real.log A) + 44 * (eγ * Real.log 2 + C₀)) := by ring

/-- Remark after the proof of `thm:finite`(a): every `b ∈ Spec_{1/A}(U')` is witnessed by a
character `χ ∈ H^⊥` whose conductor `f` satisfies `(b, f) = 1` and `φ(f) ≤ J A √f`. -/
theorem exists_witness_conductor {m : ℕ} [NeZero m] (hsq : Squarefree m)
    (H : Subgroup (ZMod m)ˣ) (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x)
    (hcoset : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U)
    (A : ℝ) (hA : 0 < A) (b : ZMod m) (hb : b ∈ GaussFlat.Spec U A) :
    ∃ χ ∈ charsOn H, Nat.Coprime b.val χ.conductor ∧
      (Nat.totient χ.conductor : ℝ) ≤ H.index * A * Real.sqrt χ.conductor := by
  classical
  obtain ⟨χ, hχ, hle⟩ := exists_witness H U hU hUunits hcoset A b hb
  refine ⟨χ, hχ, ?_⟩
  set J := H.index with hJ_def
  have hJ0 : J ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hJpos : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero hJ0
  have hHJ : ((Hfin H).card : ℝ) * J = Nat.totient m := by
    rw [card_Hfin]
    have h := Subgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card (α := (ZMod m)ˣ), ZMod.card_units_eq_totient] at h
    exact_mod_cast h
  have hdvd : χ.conductor ∣ m := χ.conductor_dvd_level
  have hm : m = χ.conductor * (m / χ.conductor) := (Nat.mul_div_cancel' hdvd).symm
  have hsq' : Squarefree (χ.conductor * (m / χ.conductor)) := hm ▸ hsq
  have hcop : χ.conductor.Coprime (m / χ.conductor) := Nat.coprime_of_squarefree_mul hsq'
  have hk0 : m / χ.conductor ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact NeZero.ne m hm
  have hnorm := norm_charSum hsq χ b
  have hGs : Gs χ b = ∑ x : ZMod m, χ x * ZMod.stdAddChar (b * x) := rfl
  rw [← hGs] at hnorm
  set f := χ.conductor with hf_def
  set k := m / f with hk_def
  have hφk : (0 : ℝ) < Nat.totient k := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hφm : (Nat.totient m : ℝ) = Nat.totient f * Nat.totient k := by
    conv_lhs => rw [hm, Nat.totient_mul hcop]
    push_cast
    ring
  have hthr : ((Hfin H).card : ℝ) / A = Nat.totient f * Nat.totient k / (J * A) := by
    rw [← hφm, ← hHJ, mul_comm _ (J : ℝ), mul_div_mul_left _ _ hJpos.ne']
  rw [hthr] at hle
  have hpos : (0 : ℝ) < Nat.totient f * Nat.totient k / (J * A) := by
    have : (0 : ℝ) < Nat.totient f := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    positivity
  by_cases hc : Nat.Coprime b.val f
  · refine ⟨hc, ?_⟩
    rw [hnorm, ite_eq_left hc] at hle
    have hgk : Nat.gcd b.val k ∣ k := Nat.gcd_dvd_right _ _
    have hq1 : (1 : ℝ) ≤ Nat.totient (k / Nat.gcd b.val k) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd
        (Nat.pos_of_ne_zero hk0) hgk) (Nat.pos_of_dvd_of_pos hgk (Nat.pos_of_ne_zero hk0)))
    rw [div_le_div_iff₀ (by positivity) (by linarith)] at hle
    have hsf : 0 ≤ Real.sqrt f := Real.sqrt_nonneg _
    have hφf0 : (0 : ℝ) ≤ Nat.totient f := Nat.cast_nonneg _
    -- `φ(f) φ(k) φ(q) ≤ √f φ(k) J A`, hence `φ(f) ≤ J A √f`
    have h1 : (Nat.totient f : ℝ) * Nat.totient (k / Nat.gcd b.val k) ≤ Real.sqrt f * (J * A) := by
      nlinarith
    nlinarith
  · rw [hnorm, ite_eq_right hc] at hle
    linarith

/-! ## `prop:s6-coset` for primorial moduli: sharpness of `thm:finite`(b) in `K` -/

lemma primorialBelow_eq {y : ℝ} (hy : 0 < y) :
    Shared.primorialBelow y = primorial (⌈y⌉₊ - 1) := by
  have h1 : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy).ne'
  unfold Shared.primorialBelow primorial
  rw [Nat.sub_add_cancel h1]

lemma totient_primorial_five : Nat.totient (primorial 5) = 8 := by decide

/-- `d/φ(d) ≥ (e^γ − ε) log log φ(d)` for `d = ∏_{p ≤ n} p`, `n` large (from Mertens' third
theorem, ratio form, and `d ≤ 4ⁿ`). -/
lemma primorial_ratio_lower (H_Mertens : Hyp.MertensThird) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (eγ - ε) * (Nat.totient (primorial n) : ℝ) *
        Real.log (Real.log (Nat.totient (primorial n))) ≤ primorial n := by
  have heγ : 0 < eγ := Real.exp_pos _
  have hev := H_Mertens.eventually (Ioi_mem_nhds (show eγ - ε / 2 < eγ by linarith))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max X₀ (Real.exp (2 * eγ / ε)))
  refine ⟨max n₁ 5, fun n hn => ?_⟩
  have hn5 : 5 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hnX : X₀ ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) hn₁) hn1
  have hnE : Real.exp (2 * eγ / ε) ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) hn₁) hn1
  have hn0 : (0 : ℝ) < n := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  set P := primorial n with hP_def
  -- `P = φ(P) W(n)`
  have hW : (P : ℝ) / Nat.totient P = Wprod (n : ℝ) := by
    rw [ratio_eq_prod (squarefree_primorial n), primeFactors_primorial, Wprod, Nat.floor_natCast]
  have hφP0 : (0 : ℝ) < Nat.totient P := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos n)
  have hPeq : (P : ℝ) = Nat.totient P * Wprod (n : ℝ) := by
    rw [← hW]
    field_simp
  -- `φ(P) ≥ 8`
  have hφ8 : (8 : ℝ) ≤ Nat.totient P := by
    have hd : Nat.totient (primorial 5) ∣ Nat.totient P :=
      Nat.totient_dvd_of_dvd (primorial_dvd_primorial hn5)
    rw [totient_primorial_five] at hd
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (primorial_pos n)) hd
  have hlogφ : 1 < Real.log (Nat.totient P) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLL0 : 0 < Real.log (Real.log (Nat.totient P)) := Real.log_pos hlogφ
  -- `log log φ(P) ≤ log n + 1`
  have hlog4 : Real.log 4 ≤ 2 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [e]
    have := Real.log_two_lt_d9
    linarith
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLL : Real.log (Real.log (Nat.totient P)) ≤ Real.log n + 1 := by
    have h1 : Real.log (Nat.totient P) ≤ n * Real.log 4 := by
      have hP4 : (Nat.totient P : ℝ) ≤ (4 : ℝ) ^ n := by
        have := le_trans (Nat.totient_le P) (primorial_le_four_pow n)
        exact_mod_cast this
      have := Real.log_le_log hφP0 hP4
      rwa [Real.log_pow] at this
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul hn0.ne' hlog4pos.ne'] at h2
    have h3 : Real.log (Real.log 4) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos hlog4pos
      linarith
    linarith
  -- Mertens at `n`
  have hlogn : 2 * eγ / ε ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact hnE
  have hlogn0 : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlogn
  have hWn : (eγ - ε / 2) * Real.log n ≤ Wprod (n : ℝ) := by
    have h : eγ - ε / 2 < Wprod (n : ℝ) / Real.log n := hX₀ (n : ℝ) hnX
    rw [lt_div_iff₀ hlogn0] at h
    exact h.le
  rw [hPeq]
  rcases le_or_gt (eγ - ε) 0 with hneg | hpos
  · have h1 : (eγ - ε) * (Nat.totient P : ℝ) * Real.log (Real.log (Nat.totient P)) ≤ 0 := by
      have := mul_nonneg hφP0.le hLL0.le
      nlinarith
    have h2 : 0 ≤ (Nat.totient P : ℝ) * Wprod (n : ℝ) :=
      mul_nonneg hφP0.le (le_trans zero_le_one (one_le_Wprod _))
    linarith
  · have hkey : (eγ - ε) * (Real.log n + 1) ≤ (eγ - ε / 2) * Real.log n := by
      have : eγ ≤ ε / 2 * Real.log n := by
        rw [div_le_iff₀ hε] at hlogn
        linarith
      nlinarith
    calc (eγ - ε) * (Nat.totient P : ℝ) * Real.log (Real.log (Nat.totient P))
        = (Nat.totient P : ℝ) * ((eγ - ε) * Real.log (Real.log (Nat.totient P))) := by ring
      _ ≤ (Nat.totient P : ℝ) * ((eγ - ε) * (Real.log n + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL hpos.le) hφP0.le
      _ ≤ (Nat.totient P : ℝ) * ((eγ - ε / 2) * Real.log n) :=
          mul_le_mul_of_nonneg_left hkey hφP0.le
      _ ≤ (Nat.totient P : ℝ) * Wprod (n : ℝ) := mul_le_mul_of_nonneg_left hWn hφP0.le

/-- **`prop:s6-coset`, primorial case.**  For `d = P(y) = ∏_{p<y} p`, `d ∣ m`, `m` squarefree and
`U' = {x ∈ (ℤ/m)ˣ : x ≡ 1 (mod d)}` (so `K = φ(d)`), `|Spec_{1/A}(U')| ≥ (e^γ − ε) K log log K`
for every `A ≥ 1`, once `y ≥ y₀(ε)`. -/
theorem coset_primorial_asymp (H_Mertens : Hyp.MertensThird) :
    ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (m : ℕ) [NeZero m], Squarefree m →
      Shared.primorialBelow y ∣ m → ∀ A : ℝ, 1 ≤ A →
        (eγ - ε) * (Nat.totient (Shared.primorialBelow y) : ℝ) *
          Real.log (Real.log (Nat.totient (Shared.primorialBelow y))) ≤
        (GaussFlat.Spec (cosetSet m (Shared.primorialBelow y) 1) A).card := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := primorial_ratio_lower H_Mertens ε hε
  refine ⟨n₀ + 1, fun y hy m _ _ hdvd A hA => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [primorialBelow_eq hy0] at hdvd ⊢
  have hn : n₀ ≤ ⌈y⌉₊ - 1 := by
    have h1 : ((n₀ + 1 : ℕ) : ℝ) ≤ ⌈y⌉₊ := le_trans (by exact_mod_cast hy) (Nat.le_ceil y)
    have h2 : n₀ + 1 ≤ ⌈y⌉₊ := by exact_mod_cast h1
    omega
  exact le_trans (hn₀ _ hn) (by exact_mod_cast card_Spec_cosetSet_ge hdvd A hA)

/-! ## `rem:s6-rational`: rational cusps of sets of primes in residue classes -/

section rational

variable {m : ℕ} [NeZero m]

/-- `𝒫*_N = {p prime : √N ≤ p ≤ N, p mod m ∈ U'}` (`rem:s6-rational`). -/
def Pres (U : Finset (ZMod m)) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ ((p : ZMod m) ∈ U))

/-- `#{p prime : √N ≤ p ≤ N, p ≡ r (mod m)}`. -/
def cntRes (r : ZMod m) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ (p : ZMod m) = r)).card

omit [NeZero m] in
lemma tendsto_log_div_sqrt :
    Tendsto (fun N : ℕ => Real.log N / Real.sqrt N) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have h' := h.comp tendsto_natCast_atTop_atTop
  refine h'.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_rpow]

omit [NeZero m] in
lemma tendsto_log_div_self' :
    Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

/-- PNT in the progression `r mod m` restricted to `[√N, N]` (Mathlib's
`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`; the primes below `√N` are negligible). -/
lemma tendsto_cntRes {r : ZMod m} (hr : IsUnit r) :
    Tendsto (fun N : ℕ => (cntRes r N : ℝ) * Real.log N / N) atTop
      (𝓝 (Nat.totient m : ℝ)⁻¹) := by
  classical
  have ha : r.val.Coprime m := (GaussFlat.isUnit_iff_coprime_val r).mp hr
  set π' : ℕ → ℕ := fun N =>
    ((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ r.val [MOD m])).card with hπ'
  have h1 : Tendsto (fun N : ℕ => (π' N : ℝ) * Real.log N / N) atTop
      (𝓝 (Nat.totient m : ℝ)⁻¹) := by
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' (Eventually.of_forall fun N => ?_)
    simp only [Function.comp_apply, Nat.floor_natCast, hπ']
  have hmod : ∀ p : ℕ, (p : ZMod m) = r ↔ p ≡ r.val [MOD m] := by
    intro p
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    exact ZMod.natCast_eq_natCast_iff _ _ _
  have hle : ∀ N, cntRes r N ≤ π' N := by
    intro N
    refine Finset.card_le_card fun p hp => ?_
    simp only [mem_filter, mem_Icc, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2⟩, hp.2.1, (hmod p).mp hp.2.2.2⟩
  have hge : ∀ N, π' N ≤ cntRes r N + (Nat.sqrt N + 1) := by
    intro N
    rw [← card_range (Nat.sqrt N + 1)]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    rw [mem_union]
    by_cases hNp : N ≤ p * p
    · left
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨hp.1.1, hp.1.2⟩, hp.2.1, hNp, (hmod p).mpr hp.2.2⟩
    · right
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.le_sqrt.mpr (le_of_lt (not_le.mp hNp))
  have herr : Tendsto (fun N : ℕ => ((Nat.sqrt N + 1 : ℕ) : ℝ) * Real.log N / N) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => 2 * (Real.log N / Real.sqrt N)) atTop (𝓝 0) := by
      simpa using tendsto_log_div_sqrt.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hlog : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hN1
      have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
      have hsq : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
      have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
      have hs0 : 0 < Real.sqrt N := by linarith
      rw [div_le_iff₀ (by linarith)]
      calc ((Nat.sqrt N + 1 : ℕ) : ℝ) * Real.log N ≤ (2 * Real.sqrt N) * Real.log N := by
            push_cast
            exact mul_le_mul_of_nonneg_right (by linarith) hlog
        _ = 2 * Real.log N * (Real.sqrt N * Real.sqrt N) / Real.sqrt N := by
            field_simp
        _ = 2 * (Real.log N / Real.sqrt N) * N := by
            rw [hss]
            ring
  have hlow := h1.sub herr
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    rw [← sub_div, ← sub_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hlog) hN1.le
    have := hge N
    have h' : (π' N : ℝ) ≤ cntRes r N + ((Nat.sqrt N + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hlog) hN1.le
    exact_mod_cast hle N

omit [NeZero m] in
lemma fiber_Pres (U : Finset (ZMod m)) (N : ℕ) {r : ZMod m} (hr : r ∈ U) :
    (Pres U N).filter (fun p : ℕ => (p : ZMod m) = r) =
      (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ (p : ZMod m) = r) := by
  unfold Pres
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun p _ => ?_
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ hr⟩, h4⟩

omit [NeZero m] in
lemma mapsTo_Pres (U : Finset (ZMod m)) (N : ℕ) :
    ∀ p ∈ Pres U N, (p : ZMod m) ∈ U := by
  intro p hp
  simp only [Pres, mem_filter] at hp
  exact hp.2.2.2

omit [NeZero m] in
/-- `|𝒫*_N| = ∑_{r ∈ U'} #{p ∈ 𝒫*_N : p ≡ r}`. -/
lemma card_Pres (U : Finset (ZMod m)) (N : ℕ) : (Pres U N).card = ∑ r ∈ U, cntRes r N := by
  rw [card_eq_sum_card_fiberwise (mapsTo_Pres U N)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [fiber_Pres U N hr]
  rfl

lemma eC_eq_stdAddChar (b : ZMod m) (p : ℕ) :
    eC ((b.val : ℝ) / m * p) = ZMod.stdAddChar (b * (p : ZMod m)) := by
  have hx : b * (p : ZMod m) = ((b.val * p : ℕ) : ZMod m) := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  rw [hx, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, eC]
  congr 1
  push_cast
  ring

/-- `T*(b/m) = ∑_{r ∈ U'} #{p ∈ 𝒫*_N : p ≡ r} e(rb/m)`. -/
lemma T_Pres (U : Finset (ZMod m)) (N : ℕ) (b : ZMod m) :
    T (Pres U N) ((b.val : ℝ) / m) =
      ∑ r ∈ U, (cntRes r N : ℂ) * ZMod.stdAddChar (b * r) := by
  unfold T
  simp_rw [eC_eq_stdAddChar]
  rw [← Finset.sum_fiberwise_of_maps_to (mapsTo_Pres U N)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), sum_const,
    nsmul_eq_mul, fiber_Pres U N hr]
  rfl

lemma tendsto_card_Pres (U : Finset (ZMod m)) (hUunits : ∀ x ∈ U, IsUnit x) :
    Tendsto (fun N : ℕ => ((Pres U N).card : ℝ) * Real.log N / N) atTop
      (𝓝 (U.card * (Nat.totient m : ℝ)⁻¹)) := by
  have e : ∀ N : ℕ, ((Pres U N).card : ℝ) * Real.log N / N =
      ∑ r ∈ U, (cntRes r N : ℝ) * Real.log N / N := by
    intro N
    rw [card_Pres, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp_rw [e]
  have h := tendsto_finsetSum U (fun r hr => tendsto_cntRes (hUunits r hr))
  simpa [Finset.sum_const, nsmul_eq_mul] using h

lemma tendsto_T_Pres (U : Finset (ZMod m)) (hUunits : ∀ x ∈ U, IsUnit x) (b : ZMod m) :
    Tendsto (fun N : ℕ => T (Pres U N) ((b.val : ℝ) / m) * ((Real.log N / N : ℝ) : ℂ)) atTop
      (𝓝 (((Nat.totient m : ℝ)⁻¹ : ℝ) * GaussFlat.hhat U b)) := by
  have e : ∀ N : ℕ, T (Pres U N) ((b.val : ℝ) / m) * ((Real.log N / N : ℝ) : ℂ) =
      ∑ r ∈ U, (((cntRes r N : ℝ) * Real.log N / N : ℝ) : ℂ) * ZMod.stdAddChar (b * r) := by
    intro N
    rw [T_Pres, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    ring
  simp_rw [e]
  rw [GaussFlat.hhat, Finset.mul_sum]
  refine tendsto_finsetSum U fun r hr => ?_
  refine Tendsto.mul_const _ ?_
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_cntRes (hUunits r hr))

/-- `rem:s6-rational` (and §1.5): for fixed `m` and `U'`, `|T*(b/m)|/|𝒫*_N| → |ĥ(b)|/|U'|`. -/
theorem tendsto_ratio_Pres (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x) (b : ZMod m) :
    Tendsto (fun N : ℕ => ‖T (Pres U N) ((b.val : ℝ) / m)‖ / (Pres U N).card) atTop
      (𝓝 (‖GaussFlat.hhat U b‖ / U.card)) := by
  have hφ : (0 : ℝ) < Nat.totient m := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
  have hnum : Tendsto (fun N : ℕ => ‖T (Pres U N) ((b.val : ℝ) / m)‖ * (Real.log N / N))
      atTop (𝓝 ((Nat.totient m : ℝ)⁻¹ * ‖GaussFlat.hhat U b‖)) := by
    have h := (tendsto_T_Pres U hUunits b).norm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg]
    have : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  have hden := tendsto_card_Pres U hUunits
  have hdiv := hnum.div hden (by positivity)
  have e : (Nat.totient m : ℝ)⁻¹ * ‖GaussFlat.hhat U b‖ / (U.card * (Nat.totient m : ℝ)⁻¹) =
      ‖GaussFlat.hhat U b‖ / U.card := by
    field_simp
  rw [e] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N / N := div_pos (Real.log_pos hN1) (by linarith)
  simp only [Pi.div_apply]
  have hlog : Real.log N ≠ 0 := (Real.log_pos hN1).ne'
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  by_cases hc : ((Pres U N).card : ℝ) = 0
  · rw [hc]
    simp
  · field_simp

/-- §1.5 and `rem:s6-rational`: `K = N/(|𝒫*_N| log N) → φ(m)/|U'|`. -/
theorem tendsto_Kpar_Pres (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x) :
    Tendsto (fun N : ℕ => Kdep.Kpar (Pres U N) N) atTop (𝓝 (GaussFlat.Kidx U)) := by
  have hφ : (0 : ℝ) < Nat.totient m := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
  have h := (tendsto_card_Pres U hUunits).inv₀ (by positivity)
  have e : ((U.card : ℝ) * (Nat.totient m : ℝ)⁻¹)⁻¹ = GaussFlat.Kidx U := by
    unfold GaussFlat.Kidx
    field_simp
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Kdep.Kpar]
  rw [inv_div]

lemma eventually_two_le_card_Pres (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x) : ∀ᶠ N : ℕ in atTop, 2 ≤ (Pres U N).card := by
  have hφ : (0 : ℝ) < Nat.totient m := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
  set L : ℝ := U.card * (Nat.totient m : ℝ)⁻¹ with hL_def
  have hL : 0 < L := by positivity
  have h1 := (tendsto_card_Pres U hUunits).eventually (lt_mem_nhds (half_lt_self hL))
  have h2 := tendsto_log_div_self'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < L / 4))
  filter_upwards [h1, h2, eventually_ge_atTop 2] with N hN1 hN2 hN
  have hN1' : (1 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < Real.log N / N := div_pos (Real.log_pos hN1') (by linarith)
  have hN1'' : L / 2 < ((Pres U N).card : ℝ) * (Real.log N / N) := by
    rw [← mul_div_assoc, hL_def]
    exact hN1
  have : (2 : ℝ) < (Pres U N).card := by
    by_contra h
    push Not at h
    have : ((Pres U N).card : ℝ) * (Real.log N / N) ≤ 2 * (Real.log N / N) :=
      mul_le_mul_of_nonneg_right h hx.le
    linarith
  exact_mod_cast this.le

/-- **`rem:s6-rational`.**  Let `m` be fixed, `∅ ≠ U' ⊆ (ℤ/m)ˣ`,
`𝒫*_N = {p prime : √N ≤ p ≤ N, p mod m ∈ U'}`, `A > 0` and `0 < ε < 1`.  For all large `N`,
`𝒫*_N` is in Ramaré's setting and
`Spec_{1/((1−ε)A)}(U') ⊆ {b mod m : b/m ∈ 𝒞(𝒫*_N, A)} ⊆ Spec_{1/A}(U')`. -/
theorem rational_cusps (U : Finset (ZMod m)) (hU : U.Nonempty) (hUunits : ∀ x ∈ U, IsUnit x)
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ N : ℕ in atTop, Kdep.RamareSetting N (Pres U N) ∧ ∀ b : ZMod m,
      (b ∈ GaussFlat.Spec U ((1 - ε) * A) → IsCusp (Pres U N) A ((b.val : ℝ) / m)) ∧
      (IsCusp (Pres U N) A ((b.val : ℝ) / m) → b ∈ GaussFlat.Spec U A) := by
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
  have hεA : 0 < (1 - ε) * A := mul_pos (by linarith) hA
  have hcard := eventually_two_le_card_Pres U hU hUunits
  have hall : ∀ᶠ N : ℕ in atTop, ∀ b : ZMod m,
      (b ∈ GaussFlat.Spec U ((1 - ε) * A) → IsCusp (Pres U N) A ((b.val : ℝ) / m)) ∧
      (IsCusp (Pres U N) A ((b.val : ℝ) / m) → b ∈ GaussFlat.Spec U A) := by
    rw [Filter.eventually_all]
    intro b
    have ht := tendsto_ratio_Pres U hU hUunits b
    by_cases hb1 : b ∈ GaussFlat.Spec U ((1 - ε) * A)
    · have hb1' : (U.card : ℝ) / ((1 - ε) * A) ≤ ‖GaussFlat.hhat U b‖ := by
        simpa [GaussFlat.Spec] using hb1
      have hρ : 1 / A < ‖GaussFlat.hhat U b‖ / U.card := by
        rw [lt_div_iff₀ hUc]
        refine lt_of_lt_of_le ?_ hb1'
        rw [one_div_mul_eq_div, div_lt_div_iff_of_pos_left hUc hA hεA]
        nlinarith
      filter_upwards [ht.eventually (lt_mem_nhds hρ), hcard] with N hN hc
      have hcpos : (0 : ℝ) < (Pres U N).card := by
        have : (2 : ℝ) ≤ (Pres U N).card := by exact_mod_cast hc
        linarith
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · unfold IsCusp
        rw [lt_div_iff₀ hcpos, one_div_mul_eq_div] at hN
        exact hN.le
      · simp only [GaussFlat.Spec, mem_filter, mem_univ, true_and]
        refine le_trans ?_ hb1'
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hεA (by nlinarith)
    · by_cases hb2 : b ∈ GaussFlat.Spec U A
      · exact Eventually.of_forall fun N => ⟨fun h => absurd h hb1, fun _ => hb2⟩
      · have hb2' : ‖GaussFlat.hhat U b‖ < (U.card : ℝ) / A := by
          simpa [GaussFlat.Spec] using hb2
        have hρ : ‖GaussFlat.hhat U b‖ / U.card < 1 / A := by
          rw [div_lt_iff₀ hUc, one_div_mul_eq_div]
          exact hb2'
        filter_upwards [ht.eventually (gt_mem_nhds hρ), hcard] with N hN hc
        have hcpos : (0 : ℝ) < (Pres U N).card := by
          have : (2 : ℝ) ≤ (Pres U N).card := by exact_mod_cast hc
          linarith
        refine ⟨fun h => absurd h hb1, fun hcusp => ?_⟩
        exfalso
        unfold IsCusp at hcusp
        rw [div_lt_iff₀ hcpos, one_div_mul_eq_div] at hN
        linarith
  filter_upwards [hall, hcard] with N hN hc
  refine ⟨⟨hc, fun p hp => ?_⟩, hN⟩
  simp only [Pres, mem_filter, mem_Icc] at hp
  exact ⟨hp.2.1, hp.2.2.1, hp.1.2⟩

/-- `rem:s6-rational`, counting form: for all large `N` there is a `1/N`-well spaced set of
`|Spec_{1/((1−ε)A)}(U')|` rational `A`-cusps `b/m` of `𝒫*_N`; so the bounds of `thm:finite`
count, up to the factor `1 − ε` in `A`, the rational cusps of `𝒫*_N` with denominator dividing
`m`. -/
theorem rational_cusps_count (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x) (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ N : ℕ in atTop, Kdep.RamareSetting N (Pres U N) ∧ ∃ X : Finset ℝ,
      WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp (Pres U N) A x) ∧
      X.card = (GaussFlat.Spec U ((1 - ε) * A)).card := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  filter_upwards [rational_cusps U hU hUunits A ε hA hε hε1, eventually_ge_atTop m]
    with N hN hmN
  refine ⟨hN.1, (GaussFlat.Spec U ((1 - ε) * A)).image (fun b : ZMod m => (b.val : ℝ) / m),
    ?_, ?_, ?_⟩
  · have hsub : (GaussFlat.Spec U ((1 - ε) * A)).image (fun b : ZMod m => (b.val : ℝ) / m) ⊆
        Kdep.ratPoints m := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := mem_image.mp hx
      simp only [Kdep.ratPoints, mem_image, mem_range]
      exact ⟨b.val, ZMod.val_lt b, rfl⟩
    have hws := Kdep.wellSpaced_ratPoints_of_le hm0 hmN
    exact fun x hx x' hx' hne => hws x (hsub hx) x' (hsub hx') hne
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact (hN.2 b).1 hb
  · refine Finset.card_image_of_injective _ fun b b' h => ?_
    simp only [div_left_inj₀ hm'] at h
    exact ZMod.val_injective m (by exact_mod_cast h)

end rational

end

end PaperA.FiniteCoset

#print axioms PaperA.FiniteCoset.ramSum_eq
#print axioms PaperA.FiniteCoset.ramSum_eq_moebius_of_isUnit
#print axioms PaperA.FiniteCoset.norm_ramSum_eq
#print axioms PaperA.FiniteCoset.norm_charSum
#print axioms PaperA.FiniteCoset.Spec_units
#print axioms PaperA.FiniteCoset.card_Spec_units
#print axioms PaperA.FiniteCoset.card_Spec_units_le
#print axioms PaperA.FiniteCoset.Phi_bddAbove
#print axioms PaperA.FiniteCoset.one_le_Phi
#print axioms PaperA.FiniteCoset.Phi_mono
#print axioms PaperA.FiniteCoset.Wprod_log_le_Phi
#print axioms PaperA.FiniteCoset.Phi_le_Wprod
#print axioms PaperA.FiniteCoset.Phi_asymp_of_mertens3
#print axioms PaperA.FiniteCoset.Phi_asymp
#print axioms PaperA.FiniteCoset.Phi_ratio
#print axioms PaperA.FiniteCoset.card_Spec_coset_le
#print axioms PaperA.FiniteCoset.exists_witness_conductor
#print axioms PaperA.FiniteCoset.card_Spec_index_two_le
#print axioms PaperA.FiniteCoset.card_Spec_index_two_asymp
#print axioms PaperA.FiniteCoset.Kidx_cosetSet
#print axioms PaperA.FiniteCoset.cosetSet_eq_prod
#print axioms PaperA.FiniteCoset.cosetV_prodHyp
#print axioms PaperA.FiniteCoset.mem_Spec_one_cosetSet
#print axioms PaperA.FiniteCoset.card_Spec_cosetSet_ge
#print axioms PaperA.FiniteCoset.coset_primorial_asymp
#print axioms PaperA.FiniteCoset.prop_s6_coset
#print axioms PaperA.FiniteCoset.thm_finite_c_coset
#print axioms PaperA.FiniteCoset.tendsto_ratio_Pres
#print axioms PaperA.FiniteCoset.tendsto_Kpar_Pres
#print axioms PaperA.FiniteCoset.rational_cusps
#print axioms PaperA.FiniteCoset.rational_cusps_count

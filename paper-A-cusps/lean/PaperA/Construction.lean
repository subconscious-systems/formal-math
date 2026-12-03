import PaperA.Hypotheses
import PaperA.GaussFlat
import PaperA.Counterexample

/-!
# Paper A — Theorem 1.6 (`thm:construction`): the quadratic-character construction

Paper: `sections/s1-intro.tex` (Theorem 1.6), `sections/s5-construction.tex` (all of §5),
`sections/s2-prelim.tex` (`lem:prelim-gauss`, `lem:prelim-ramanujan`).

Setting: `m₁ > 1` odd squarefree, `χ = J(· | m₁)` the Jacobi symbol,
`𝒫* = Pjac m₁ N = {p prime : √N ≤ p ≤ N, χ(p) = 1}`, `A₀(m₁) = φ(m₁)/(√m₁ − 1)` (`A0`),
the `2φ(m₁)` cusp points `c/m₁`, `c/m₁ + 1/2` (`cuspPts`), `Q_y = ∏_{3 ≤ p ≤ y} p` (`Qy`).
`K = Kdep.Kpar P N = N/(|P| log N)`, `Kdep.RamareSetting N P` (= `2 ≤ |P|`, primes in `[√N, N]`).
The finite model (`GaussFlat.Ujac`, `GaussFlat.Ulift`, `GaussFlat.Spec`, …) is reused from
`GaussFlat.lean`.  Hypotheses: `Hyp.SiegelWalfisz` (`H_SW`), `Hyp.MertensThird` (`H_Mertens`).
**No interface hypotheses** are used: every auxiliary fact is proved in this file.

## Map: Lean theorem ↦ paper statement

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `jacobiChar`, `jacobiChar_apply` | `x ↦ J(x | m₁)` as a `DirichletCharacter ℂ m₁` | `lem:s5-primitive` | — |
| `jacobiChar_isPrimitive` | the Jacobi character of odd squarefree `m₁` is primitive | `lem:s5-primitive` | — |
| `isPrimitive_of_squarefree_prod` | `∏_{p∣f} χ_p` (each `χ_p ≠ 1`) is primitive mod squarefree `f` | `lem:s5-primitive` (general) | — |
| `jac_neg_one` | `χ(−1) = (−1)^{(m₁−1)/2}` | `lem:s5-primitive` | — |
| `ramSum_eq_moebius` | `c_m(b) = μ(m)` for `m` squarefree, `b` a unit | `lem:prelim-ramanujan`(iii) | — |
| `Gj_eq` | `∑_x χ(x) e(bx/m₁) = χ(b) τ(χ)` for **all** `b` | `lem:prelim-gauss` | — |
| `norm_Gj_one`, `Gj_one_sq` | `|τ(χ)| = √m₁`, `τ(χ)² = χ(−1) m₁` | `lem:prelim-gauss` | — |
| `hhat_Ujac_eq` | `ĥ_V(b) = (μ(m₁) + χ(b) τ(χ))/2`, `(b, m₁) = 1` | `prop:s5-finite-model`(i) | — |
| `mem_Spec_Ulift_two` | for `m = 2m₁`, all `b` with `(b, m₁) = 1` lie in `Spec_{1/A₀}(U')` | `prop:s5-finite-model`(iii) | — |
| `norm_hhat_Ujac_three`, `units_subset_Spec_three` | `m₁ ≡ 3 (4)`: `|ĥ_V(b)| = √(m₁+1)/2`; cusps at `A = φ(m₁)/√(m₁+1)` | `rem:s5-exact` | — |
| `norm_hhat_Ujac_one` | `m₁ ≡ 1 (4)`: `|ĥ_V(b)| ∈ {(√m₁ ∓ 1)/2}` | `rem:s5-exact` | — |
| `card_cuspPts` | `#cuspPts = 2φ(m₁)` | `thm:construction`(iii) | — |
| `wellSpaced_cuspPts` | the cusp points are `1/(2m₁)`-well spaced | `thm:construction`(iii) | — |
| `norm_T_cusp_ge`, `isCusp_of_ge` | `‖T(x)‖ ≥ |𝒫*|/A₀ − ∑_{v∈V}|π*(v) − |𝒫*|/|V||` at every cusp point | Steps 2, 4 of the proof | — |
| `tendsto_cntAP` | PNT in APs for primes in `[√N, N]`, fixed modulus (from Mathlib) | `lem:prelim-pnt`(ii) | — |
| `K_tendsto_two` | fixed `m₁`: `K → 2` | `thm:construction`(i), fixed `m₁` | — |
| `cusps_fixed` | fixed `m₁`: all cusp points are `A₀(1 + ε_N)`-cusps, `ε_N → 0` | `thm:construction`(ii), fixed `m₁` | — |
| `ratio_fixed` | fixed `m₁`: `|X|/(A²K) ≥ (1 − ε)(√m₁ − 1)²/φ(m₁)`, `A/A₀ → 1` | `thm:construction` (ratio), fixed `m₁` | — |
| `exists_padded` | fixed `m₁`: the same cusps for a set of primes with `K ≤ 2` | (used for `cor:s5-monotone`) | — |
| `Qy_ratio_mertens` | `Q_y/φ(Q_y) ~ (e^γ/2) log y` | Step 7 | `H_Mertens` |
| `cor_s5_monotone'` / `cor_s5_monotone` | `f(u) ≥ (e^γ/2 − o(1)) log u` | `cor:s5-monotone` | `H_Mertens` (`H_SW` unused) |
| `f_lower_bound'` / `f_lower_bound` | same, under the bound for `K ≤ 3`, `A ≤ A₁(N) → ∞` | `thm:construction`, last sentence | `H_Mertens` |
| `li_eq`, `li_asymp` | `li(x) = x/log x + O(x/log² x)` (constant `100`) | `lem:prelim-pnt`(i) (li part) | — |
| `uniform_core` | uniform estimates for `m₁ ≤ (log N)^C` | Steps 1–4 | `H_SW` |
| `K_uniform` | `K = 2 + O(1/log N)` uniformly | `thm:construction`(i) | `H_SW` |
| `cusps_uniform` | uniform cusps at `A₀(1 + ε_N)`, `2m₁ ≤ N`, Ramaré's setting | `thm:construction`(ii),(iii) | `H_SW` |
| `ratio_uniform` | uniform ratio `≥ (1 − ε'_N)(√m₁ − 1)²/φ(m₁)` | `thm:construction` (ratio) | `H_SW` |
| `ratio_Qy` | `m₁ = Q_y`, `A = A₀(Q_y)(1 + ε₁(N))`, `|X| = 2φ(Q_y)`: ratio `≥ (e^γ/2 − ε) log log A` (lower bound only) | `thm:construction` (Step 7) | `H_SW`, `H_Mertens` |
| `key_ineq` | `|Spec_{1/A}(U')|/(A²K) ≥ φ(n)/A²` for `A ≥ A₀(n)` | `eq:s5-key` | — |
| `everyA_ratio` | every `A ≥ A₀(Q₁₃)`: ratio `≥ (1/81)(Q_y/φ(Q_y))(1 − Q_y^{−1/2})²` | `prop:s5-everyA` (first ineq.) | — |
| `everyA` | every large `A`: ratio `≥ 0.01 log log A` | `prop:s5-everyA` | `H_Mertens` |
| `two_A0_Qy_sq_le`, `A0_prime` | `2A₀(Q_y)² ≤ 1.04 Q_y` (`y ≥ 5`); `A₀(p) = √p + 1` | `rem:s5-range` | — |

## Deviations from `PLAN.md` / the paper (all named here)

* **Weaker hypotheses, stronger theorems.**  `jacobiChar_isPrimitive`, `Gj_eq`, `Gj_one_sq`,
  `hhat_Ujac_eq` do not need `1 < m₁`; `card_cuspPts`, `wellSpaced_cuspPts` only need `Odd m₁`.
* **`cor:s5-monotone` without Siegel–Walfisz.**  The paper uses `K_N < 2`, which needs the
  second-order term of `li` and hence SW.  `cor_s5_monotone'` avoids it: for the fixed modulus
  `m₁ = Q_y`, `exists_padded` adds `o(|𝒫*|)` further primes of `[√N, N]` so that `K ≤ 2`, and
  the cusp property survives with `A = A₀(1 + o(1))`.  `cor_s5_monotone` keeps the `PLAN.md`
  signature (with an unused `H_SW`).  Both corollaries only need `f` monotone on `[0, ∞)` (the
  primed versions) and do not need `f > 0`.
* **`ratio_uniform` has two error functions** `ε` (in `A = A₀(1 + ε_N)`) and `ε'` (in the
  ratio), as the paper's two `o(1)`s.  With one function it would require
  `(1 − ε)(1 + ε)² K ≤ 2`, i.e. a quantitative margin `K ≤ 2 − c ε`, which the paper does not
  claim.  It also records `ε ≥ 0` and `|X| = 2φ(m₁)`.
* **`thm:construction`(i) for a fixed modulus** is `K → 2` (Mathlib's PNT in APs has no error
  term); the rate `O(1/log N)` is `K_uniform` (under `H_SW`, via `li_asymp`).
* **`everyA_ratio`**: "`y⁺` = the next prime" is encoded as `∀ y' prime, y < y' → A < A₀(Q_{y'})`;
  the threshold is `A₀(Q₁₃)` (so that `y ≥ 13`).  The proof bounds the ratio below by `φ(n)/A²`
  directly (so the lower bound `A₀(n) ≥ 0.43 A` of the paper is not needed).  `everyA` uses
  `Q_P ≤ 4^P` and Bertrand instead of `θ(t) < 1.01624 t` (`e^γ/162 > 0.0101`, `γ > 1/2`).
* `everyA_ratio`/`everyA` quantify over `m₂` even coprime to `n` (the statement for every
  squarefree `m` divisible by `2n` follows by `GaussFlat.decomp_of_squarefree`).
* **`N` is a natural number** (project convention, as in `Kdep.RamareSetting`); the paper
  allows real `N ≥ 2`.  The upper-bound hypotheses of `cor_s5_monotone`/`f_lower_bound` are
  accordingly only assumed for integer `N` (which makes those theorems stronger, not weaker).
* **`ratio_Qy`** proves the lower bound `≥ (e^γ/2 − ε) log log A` at the construction's level
  `A = A₀(Q_y)(1 + ε₁(N))` with `|X| = 2φ(Q_y)`.  The paper's asymptotic *equality*
  `(√Q_y − 1)²/φ(Q_y) = (e^γ/2 + o(1)) log log A₀(Q_y)` is `Final.thm_construction_Qy_loglog`
  (it needs Chebyshev's lower bound from `Classical`, which this module does not import).
  (An earlier version of `ratio_Qy` quantified `∃ A ≥ 1, ∃ X` and was vacuous; it was corrected.)

## Not formalized

Nothing among the `PLAN.md` targets for this module is missing.  Not formalized: the remark
`rem:s5-positioning` (no mathematical content), the numerical values `|Spec| = 22, 110, 1046, 11846`
quoted in `rem:s5-exact`, and the claim `A_N² K ≤ 1.05 Q_y` of `rem:s5-range` (only
`2A₀(Q_y)² ≤ 1.04 Q_y` is proved).
-/

namespace PaperA.Construction

open Finset Filter Topology

noncomputable section


/-! ## Definitions -/

/-- `𝒫* = {p prime : √N ≤ p ≤ N, χ(p) = 1}`, `χ = J(· | m₁)` (`N ≤ p²` encodes `√N ≤ p`). -/
def Pjac (m₁ N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ jacobiSym p m₁ = 1)

/-- `A₀(m₁) = φ(m₁)/(√m₁ − 1)`. -/
def A0 (m₁ : ℕ) : ℝ := (Nat.totient m₁ : ℝ) / (Real.sqrt m₁ - 1)

/-- The `2φ(m₁)` points `c/m₁` and `c/m₁ + 1/2`, `0 ≤ c < m₁`, `(c, m₁) = 1`. -/
def cuspPts (m₁ : ℕ) : Finset ℝ :=
  ((Finset.range m₁).filter (fun c => Nat.Coprime c m₁)).image (fun c : ℕ => (c : ℝ) / m₁) ∪
  ((Finset.range m₁).filter (fun c => Nat.Coprime c m₁)).image (fun c : ℕ => (c : ℝ) / m₁ + 1 / 2)

/-- `Q_y = ∏_{3 ≤ p ≤ y} p`. -/
def Qy (y : ℕ) : ℕ := ∏ p ∈ (Nat.primesLE y).filter (fun p => 3 ≤ p), p

/-! ## Part A. The Jacobi character and the finite model -/

section jacobi

lemma jac_natCast (m k : ℕ) [NeZero m] : GaussFlat.jac m (k : ZMod m) = jacobiSym k m := by
  unfold GaussFlat.jac
  rw [ZMod.val_natCast]
  apply jacobiSym.mod_left'
  push_cast
  rw [Int.emod_emod_of_dvd _ dvd_rfl]

lemma jac_mul' (m : ℕ) [NeZero m] (x y : ZMod m) :
    GaussFlat.jac m (x * y) = GaussFlat.jac m x * GaussFlat.jac m y := by
  have hxy : x * y = ((x.val * y.val : ℕ) : ZMod m) := by
    push_cast [ZMod.natCast_zmod_val]; rfl
  rw [hxy, jac_natCast]
  unfold GaussFlat.jac
  push_cast
  exact jacobiSym.mul_left _ _ _

lemma jac_one (m : ℕ) [NeZero m] : GaussFlat.jac m 1 = 1 := by
  have : (1 : ZMod m) = ((1 : ℕ) : ZMod m) := by simp
  rw [this, jac_natCast]
  exact_mod_cast jacobiSym.one_left m

/-- The Jacobi symbol `x ↦ J(x | m₁)` as a Dirichlet character modulo `m₁` (with values in `ℂ`). -/
def jacobiChar (m₁ : ℕ) [NeZero m₁] : DirichletCharacter ℂ m₁ where
  toFun x := ((GaussFlat.jac m₁ x : ℤ) : ℂ)
  map_one' := by simp [jac_one]
  map_mul' x y := by simp [jac_mul']
  map_nonunit' x hx := by simp [GaussFlat.jac_eq_zero_of_not_isUnit hx]

variable {m₁ : ℕ} [NeZero m₁]

theorem jacobiChar_apply (x : ZMod m₁) : jacobiChar m₁ x = (GaussFlat.jac m₁ x : ℂ) := rfl

lemma jacobiChar_isQuadratic : (jacobiChar m₁).IsQuadratic := by
  intro x
  by_cases hx : IsUnit x
  · rcases GaussFlat.jac_of_isUnit hx with h | h
    · right; left; simp [jacobiChar_apply, h]
    · right; right; simp [jacobiChar_apply, h]
  · left; exact MulChar.map_nonunit _ hx


/-- A proper divisor `d` of a squarefree `m ≠ 0` misses some prime factor of `m`. -/
lemma exists_prime_not_dvd {m d : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) (hd : d ∣ m)
    (hne : d ≠ m) : ∃ p, p.Prime ∧ p ∣ m ∧ ¬ p ∣ d := by
  obtain ⟨k, rfl⟩ := hd
  have hk1 : k ≠ 1 := by rintro rfl; exact hne (mul_one d).symm
  have hk0 : k ≠ 0 := by rintro rfl; exact hm (mul_zero d)
  refine ⟨k.minFac, Nat.minFac_prime hk1, dvd_mul_of_dvd_right (Nat.minFac_dvd k) d, ?_⟩
  intro hpd
  have : k.minFac * k.minFac ∣ d * k := Nat.mul_dvd_mul hpd (Nat.minFac_dvd k)
  exact (Nat.minFac_prime hk1).one_lt.ne' (Nat.isUnit_iff.mp (hsq _ this))

/-- **`lem:s5-primitive`.** For `m₁` odd and squarefree, the Jacobi symbol modulo `m₁` is a
primitive Dirichlet character.  (No assumption `m₁ > 1` is needed: for `m₁ = 1` it is the
trivial character of level `1`.) -/
theorem jacobiChar_isPrimitive (hsq : Squarefree m₁) (hodd : Odd m₁) :
    (jacobiChar m₁).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  set d := (jacobiChar m₁).conductor with hd_def
  have hd : d ∣ m₁ := DirichletCharacter.conductor_dvd_level _
  have hf := DirichletCharacter.factorsThrough_conductor (jacobiChar m₁)
  rw [← hd_def, DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at hf
  by_contra hne
  have hm0 : m₁ ≠ 0 := NeZero.ne m₁
  obtain ⟨p, hp, hpm, hpd⟩ := exists_prime_not_dvd hm0 hsq hd hne
  have : Fact p.Prime := ⟨hp⟩
  set n := m₁ / p with hn
  have hmpn : m₁ = p * n := (Nat.mul_div_cancel' hpm).symm
  have hn0 : n ≠ 0 := by rintro h; rw [h, mul_zero] at hmpn; exact hm0 hmpn
  have : NeZero n := ⟨hn0⟩
  have hcop : Nat.Coprime p n := by
    have := hsq; rw [hmpn] at this; exact Nat.coprime_of_squarefree_mul this
  have hdn : d ∣ n := by
    have hdp : Nat.Coprime d p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd |>.symm
    exact hdp.dvd_of_dvd_mul_left (hmpn ▸ hd)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpm)
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop a.val 1
  have hxp : (x : ZMod p) = a := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx1, ZMod.natCast_zmod_val]
  have hxn : (x : ZMod n) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx2, Nat.cast_one]
  have hJp : jacobiSym x p = -1 := by
    rw [← jac_natCast, hxp, GaussFlat.jac_prime, ha]
  have hJn : jacobiSym x n = 1 := by
    rw [← jac_natCast, hxn, jac_one]
  have hJ : jacobiSym x m₁ = -1 := by
    rw [hmpn, jacobiSym.mul_right, hJp, hJn]; norm_num
  have hxcop : Nat.Coprime x m₁ := by
    have := jacobiSym.eq_zero_iff_not_coprime (a := (x : ℤ)) (b := m₁)
    rw [Int.gcd_natCast_natCast] at this
    by_contra h
    rw [this.mpr h] at hJ
    norm_num at hJ
  set u := ZMod.unitOfCoprime x hxcop
  have hu : u ∈ (ZMod.unitsMap hd).ker := by
    rw [MonoidHom.mem_ker, ← Units.val_inj, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast hd, Units.val_one]
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd hdn hx2), Nat.cast_one]
  have h1 := hf hu
  rw [MonoidHom.mem_ker, ← Units.val_inj, MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime,
    Units.val_one, jacobiChar_apply, jac_natCast, hJ] at h1
  norm_num at h1

end jacobi

section finite_model

variable {m₁ : ℕ} [NeZero m₁]

/-- `lem:s5-primitive`, last claim: `χ(−1) = (−1)^{(m₁−1)/2}`. -/
theorem jac_neg_one (hodd : Odd m₁) : GaussFlat.jac m₁ (-1) = (-1) ^ ((m₁ - 1) / 2) := by
  have hm1 : 1 ≤ m₁ := hodd.pos
  have e : (-1 : ZMod m₁) = ((m₁ - 1 : ℕ) : ZMod m₁) := by
    rw [Nat.cast_sub hm1, ZMod.natCast_self]; simp
  rw [e, jac_natCast]
  have h1 : jacobiSym ((m₁ - 1 : ℕ) : ℤ) m₁ = jacobiSym (-1) m₁ := by
    apply jacobiSym.mod_left'
    have : ((m₁ - 1 : ℕ) : ℤ) = -1 + (m₁ : ℤ) * 1 := by push_cast [Nat.cast_sub hm1]; ring
    rw [this, Int.add_mul_emod_self_left]
  rw [h1, jacobiSym.at_neg_one hodd, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hodd)]
  congr 1
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **`lem:prelim-ramanujan`(iii), units.** For `m` squarefree and `b` a unit,
`c_m(b) = μ(m)`. -/
theorem ramSum_eq_moebius_aux : ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ b : ZMod m, IsUnit b →
    GaussFlat.ramSum b = (ArithmeticFunction.moebius m : ℂ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro _ hsq b hb
  by_cases h1 : m = 1
  · subst h1
    have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    rw [GaussFlat.ramSum, Fintype.sum_subsingleton _ 0,
      MulChar.one_apply (isUnit_of_subsingleton _)]
    simp
  · obtain ⟨p, n, hp, rfl, hcop, hlt, hpos⟩ := GaussFlat.exists_prime_mul hsq h1 (NeZero.ne m)
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero n := ⟨hpos.ne'⟩
    have hu := GaussFlat.isUnit_inv_mul_cast hcop hb
    rw [GaussFlat.ramSum_mul hcop, GaussFlat.ramSum_prime p _ hu.1.ne_zero,
      ih n hlt (Squarefree.of_mul_right hsq) _ hu.2,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp]
    push_cast; ring

theorem ramSum_eq_moebius {m : ℕ} [NeZero m] (hsq : Squarefree m) (b : ZMod m) (hb : IsUnit b) :
    GaussFlat.ramSum b = (ArithmeticFunction.moebius m : ℂ) :=
  ramSum_eq_moebius_aux m hsq b hb

lemma Gj_eq_gaussSum (b : ZMod m₁) :
    GaussFlat.Gj m₁ b = gaussSum (jacobiChar m₁) (ZMod.stdAddChar.mulShift b) := by
  unfold GaussFlat.Gj gaussSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.mulShift_apply, jacobiChar_apply]

/-- **`lem:prelim-gauss`, first identity, for the Jacobi character.** For `m₁` odd and
squarefree and every `b` (unit or not), `∑_x χ(x) e(bx/m₁) = χ(b) τ(χ)`, `τ(χ) = Gj m₁ 1`.
(Uses primitivity, `jacobiChar_isPrimitive`, and Mathlib's
`gaussSum_mulShift_of_isPrimitive`; `χ̄ = χ` since `χ` is real.) -/
theorem Gj_eq (hsq : Squarefree m₁) (hodd : Odd m₁) (b : ZMod m₁) :
    GaussFlat.Gj m₁ b = (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1 := by
  rw [Gj_eq_gaussSum, Gj_eq_gaussSum, AddChar.mulShift_one,
    gaussSum_mulShift_of_isPrimitive _ (jacobiChar_isPrimitive hsq hodd),
    jacobiChar_isQuadratic.inv, jacobiChar_apply]

/-- `‖τ(χ)‖ = √m₁` for the Jacobi character (`lem:prelim-gauss`; Mathlib's
`DirichletCharacter.norm_gaussSum_stdAddChar`). -/
theorem norm_Gj_one (hsq : Squarefree m₁) (hodd : Odd m₁) :
    ‖GaussFlat.Gj m₁ 1‖ = Real.sqrt m₁ := by
  rw [Gj_eq_gaussSum, AddChar.mulShift_one]
  exact DirichletCharacter.norm_gaussSum_stdAddChar (jacobiChar_isPrimitive hsq hodd)

/-- **`lem:prelim-gauss`, last claim.** `τ(χ)² = χ(−1) m₁` for the Jacobi character. -/
theorem Gj_one_sq (hsq : Squarefree m₁) (hodd : Odd m₁) :
    GaussFlat.Gj m₁ 1 ^ 2 = (GaussFlat.jac m₁ (-1) : ℂ) * m₁ := by
  have hn := norm_Gj_one hsq hodd
  have hG : GaussFlat.Gj m₁ 1 = gaussSum (jacobiChar m₁) ZMod.stdAddChar := by
    rw [Gj_eq_gaussSum, AddChar.mulShift_one]
  have h1 := gaussSum_inv_eq_conj (jacobiChar m₁) ZMod.stdAddChar
  rw [jacobiChar_isQuadratic.inv, ← hG] at h1
  set G := GaussFlat.Gj m₁ 1
  have hGG : G * (starRingEnd ℂ) G = m₁ := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  calc G ^ 2 = G * G := sq G
    _ = G * (jacobiChar m₁ (-1) * starRingEnd ℂ G) := by rw [← h1]
    _ = jacobiChar m₁ (-1) * (G * starRingEnd ℂ G) := by ring
    _ = _ := by rw [hGG, jacobiChar_apply]

/-- **`prop:s5-finite-model`(i), exact formula.** For `(b, m₁) = 1`,
`ĥ_V(b) = (μ(m₁) + χ(b) τ(χ))/2`. -/
theorem hhat_Ujac_eq (hsq : Squarefree m₁) (hodd : Odd m₁) (b : ZMod m₁) (hb : IsUnit b) :
    GaussFlat.hhat (GaussFlat.Ujac m₁) b =
      ((ArithmeticFunction.moebius m₁ : ℂ) + (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1) / 2 := by
  have h := GaussFlat.two_mul_hhat_Ujac (m := m₁) b
  rw [ramSum_eq_moebius hsq b hb, Gj_eq hsq hodd b] at h
  rw [← h]; ring

lemma norm_hhat_units_two (c : ZMod 2) :
    ‖GaussFlat.hhat ((Finset.univ : Finset (ZMod 2)).filter IsUnit) c‖ = 1 := by
  rw [GaussFlat.hhat_units]
  by_cases hc : c = 0
  · subst hc; rw [GaussFlat.ramSum_zero]; simp
  · exact GaussFlat.norm_ramSum 2 (Nat.squarefree_two) c (isUnit_iff_ne_zero.mpr hc)

lemma card_units_two : ((Finset.univ : Finset (ZMod 2)).filter IsUnit).card = 1 := by
  rw [GaussFlat.card_filter_isUnit]; rfl

/-- **`prop:s5-finite-model`(iii).** For `m = 2m₁`, every residue `b mod 2m₁` with
`(b, m₁) = 1` lies in `Spec_{1/A₀(m₁)}(U')`. -/
theorem mem_Spec_Ulift_two (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁)
    (b : ZMod (m₁ * 2)) (hb : Nat.Coprime b.val m₁) :
    b ∈ GaussFlat.Spec (GaussFlat.Ulift m₁ 2) (A0 m₁) := by
  have hm1 : (1 : ℝ) < m₁ := by exact_mod_cast h1
  have hφ : (0 : ℝ) < Nat.totient m₁ := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcop2 : Nat.Coprime m₁ 2 := Nat.coprime_two_right.mpr hodd
  simp only [GaussFlat.Spec, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [GaussFlat.Ulift, GaussFlat.hhat_crtProd hcop2, norm_mul, norm_hhat_units_two, mul_one,
    GaussFlat.card_crtProd hcop2, card_units_two, mul_one]
  -- the first factor is evaluated at a unit
  have hu2 : IsUnit ((2 : ℕ) : ZMod m₁)⁻¹ :=
    IsUnit.of_mul_eq_one_right _ (ZMod.coe_mul_inv_eq_one 2 hcop2.symm)
  have hub : IsUnit (ZMod.cast b : ZMod m₁) := by
    rw [GaussFlat.isUnit_iff_coprime_val, ZMod.cast_eq_val, ZMod.val_natCast, Nat.Coprime,
      ← Nat.gcd_rec, Nat.gcd_comm]
    exact hb
  have hge := GaussFlat.norm_hhat_Ujac_ge hsq hodd _ (hu2.mul hub)
  refine le_trans ?_ hge
  exact GaussFlat.div_le_half_of_A0 hφ (by exact_mod_cast GaussFlat.card_Ujac hsq hodd h1)
    (GaussFlat.one_lt_sqrt_of_one_lt hm1) le_rfl

end finite_model

/-! ## Part B. The cusp points: count and spacing (`thm:construction`(iii)) -/

section cuspPts

lemma card_coprime_range (m : ℕ) :
    ((Finset.range m).filter (fun c => Nat.Coprime c m)).card = Nat.totient m := by
  rw [Nat.totient]
  congr 1
  exact Finset.filter_congr (fun c _ => Nat.coprime_comm)

lemma mem_cuspPts {m₁ : ℕ} {x : ℝ} :
    x ∈ cuspPts m₁ ↔ ∃ c, c < m₁ ∧ Nat.Coprime c m₁ ∧
      (x = (c : ℝ) / m₁ ∨ x = (c : ℝ) / m₁ + 1 / 2) := by
  simp only [cuspPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (⟨c, ⟨hc, hcop⟩, rfl⟩ | ⟨c, ⟨hc, hcop⟩, rfl⟩)
    · exact ⟨c, hc, hcop, Or.inl rfl⟩
    · exact ⟨c, hc, hcop, Or.inr rfl⟩
  · rintro ⟨c, hc, hcop, rfl | rfl⟩
    · exact Or.inl ⟨c, ⟨hc, hcop⟩, rfl⟩
    · exact Or.inr ⟨c, ⟨hc, hcop⟩, rfl⟩

/-- **`thm:construction`(iii), count.** There are exactly `2φ(m₁)` cusp points. -/
theorem card_cuspPts {m₁ : ℕ} (hodd : Odd m₁) : (cuspPts m₁).card = 2 * Nat.totient m₁ := by
  have hm : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hodd.pos.ne'
  rw [cuspPts, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, card_coprime_range]
  · ring
  · intro a b h
    simp only [add_left_inj, div_left_inj₀ hm] at h
    exact_mod_cast h
  · intro a b h
    simp only [div_left_inj₀ hm] at h
    exact_mod_cast h
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hx'
    have h2 : (2 * b + m₁ : ℝ) = 2 * a := by
      field_simp at hb; linarith
    have h3 : 2 * b + m₁ = 2 * a := by exact_mod_cast h2
    obtain ⟨k, hk⟩ := hodd
    omega

lemma cuspPts_eq_int_div {m₁ : ℕ} {x : ℝ} (hx : x ∈ cuspPts m₁) :
    ∃ c s : ℕ, c < m₁ ∧ s < 2 ∧ x = ((2 * c + s * m₁ : ℕ) : ℝ) / ((2 * m₁ : ℕ) : ℝ) := by
  obtain ⟨c, hc, -, h | h⟩ := mem_cuspPts.mp hx
  · refine ⟨c, 0, hc, by norm_num, ?_⟩
    rw [h]
    rcases Nat.eq_zero_or_pos m₁ with h0 | h0
    · subst h0; simp
    · have : (m₁ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast; field_simp; ring
  · refine ⟨c, 1, hc, by norm_num, ?_⟩
    rw [h]
    rcases Nat.eq_zero_or_pos m₁ with h0 | h0
    · omega
    · have : (m₁ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast; field_simp

/-- **`thm:construction`(iii), spacing.** The cusp points are `1/(2m₁)`-well spaced. -/
theorem wellSpaced_cuspPts {m₁ : ℕ} (hodd : Odd m₁) :
    WellSpaced (1 / (2 * m₁)) (cuspPts m₁) := by
  intro x hx x' hx' hne
  obtain ⟨c, s, hc, hs, rfl⟩ := cuspPts_eq_int_div hx
  obtain ⟨c', s', hc', hs', rfl⟩ := cuspPts_eq_int_div hx'
  have hM : 0 < 2 * m₁ := by have := hodd.pos; omega
  have e : ((2 * c + s * m₁ : ℕ) : ℝ) / ((2 * m₁ : ℕ) : ℝ) -
      ((2 * c' + s' * m₁ : ℕ) : ℝ) / ((2 * m₁ : ℕ) : ℝ) =
      (((2 * c + s * m₁ : ℕ) : ℤ) - ((2 * c' + s' * m₁ : ℕ) : ℤ) : ℤ) / ((2 * m₁ : ℕ) : ℝ) := by
    push_cast; ring
  have h1 : (1 : ℝ) / (2 * m₁) = 1 / ((2 * m₁ : ℕ) : ℝ) := by push_cast; ring
  rw [e, h1]
  apply Kdep.distZ_int_div_ge hM
  intro hdvd
  apply hne
  obtain ⟨k, hk⟩ := hodd
  have h2 : (2 : ℤ) ∣ ((2 * c + s * m₁ : ℕ) : ℤ) - ((2 * c' + s' * m₁ : ℕ) : ℤ) :=
    dvd_trans ⟨(m₁ : ℤ), by push_cast; ring⟩ hdvd
  have hss : s = s' := by
    push_cast at h2
    interval_cases s <;> interval_cases s' <;> omega
  subst hss
  have hcc : c = c' := by
    have h3 : ((2 * m₁ : ℕ) : ℤ) ∣ 2 * ((c : ℤ) - c') := by
      have : ((2 * c + s * m₁ : ℕ) : ℤ) - ((2 * c' + s * m₁ : ℕ) : ℤ) = 2 * ((c : ℤ) - c') := by
        push_cast; ring
      rwa [this] at hdvd
    have h4 : (m₁ : ℤ) ∣ (c : ℤ) - c' := by
      push_cast at h3
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h3
    have h5 : (c : ℤ) - c' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h4
      rw [abs_lt]; constructor <;> omega
    omega
  rw [hcc]

end cuspPts

/-! ## Part C. Exponential sums of `𝒫*` at the cusp points (deterministic part) -/

section expsum

lemma stdAddChar_natCast_eq (m n : ℕ) [NeZero m] :
    ZMod.stdAddChar (n : ZMod m) = eC ((n : ℝ) / m) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, eC]
  congr 1
  push_cast
  ring

/-- `T(c/m) = ∑_{p ∈ P} ψ_m(c p)`. -/
lemma T_rat (P : Finset ℕ) (m c : ℕ) [NeZero m] :
    T P ((c : ℝ) / m) = ∑ p ∈ P, ZMod.stdAddChar ((c : ZMod m) * (p : ZMod m)) := by
  unfold T
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Nat.cast_mul, stdAddChar_natCast_eq]
  congr 1
  push_cast
  ring

lemma eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_half : eC (1 / 2) = -1 := by
  unfold eC
  have : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma eC_odd_half {p : ℕ} (hp : Odd p) : eC ((p : ℝ) / 2) = -1 := by
  obtain ⟨k, rfl⟩ := hp
  have : ((2 * k + 1 : ℕ) : ℝ) / 2 = 1 / 2 + ((k : ℤ) : ℝ) := by push_cast; ring
  rw [this, Kdep.eC_add_int, eC_half]

/-- If every element of `P` is odd, then `T(α + 1/2) = −T(α)`. -/
lemma T_add_half (P : Finset ℕ) (hP : ∀ p ∈ P, Odd p) (α : ℝ) :
    T P (α + 1 / 2) = -T P α := by
  unfold T
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have : (α + 1 / 2) * p = α * p + (p : ℝ) / 2 := by ring
  rw [this, eC_add, eC_odd_half (hP p hp)]
  ring

lemma norm_T_le_card (P : Finset ℕ) (α : ℝ) : ‖T P α‖ ≤ P.card := by
  unfold T
  calc ‖∑ p ∈ P, eC (α * p)‖ ≤ ∑ p ∈ P, ‖eC (α * p)‖ := norm_sum_le _ _
    _ = P.card := by simp [norm_eC]

lemma T_union_le {P P' : Finset ℕ} (h : P ⊆ P') (α : ℝ) :
    ‖T P α‖ - ((P'.card : ℝ) - P.card) ≤ ‖T P' α‖ := by
  have e : T P' α = T P α + T (P' \ P) α := by
    unfold T
    rw [← Finset.sum_sdiff h, add_comm]
  have hc : ((P' \ P).card : ℝ) = P'.card - P.card := by
    rw [Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]
  have := norm_T_le_card (P' \ P) α
  rw [e]
  have h2 := norm_sub_le (T P α + T (P' \ P) α) (T (P' \ P) α)
  rw [add_sub_cancel_right] at h2
  linarith

variable {m₁ : ℕ} [NeZero m₁]

/-- The number of `p ∈ 𝒫*` in the residue class `v mod m₁`. -/
def cnt (m₁ N : ℕ) [NeZero m₁] (v : ZMod m₁) : ℕ :=
  ((Pjac m₁ N).filter (fun p : ℕ => (p : ZMod m₁) = v)).card

/-- The total deviation `∑_{v ∈ V} |π*(v) − |𝒫*|/|V||` of the class counts from equidistribution. -/
def Dev (m₁ N : ℕ) [NeZero m₁] : ℝ :=
  ∑ v ∈ GaussFlat.Ujac m₁,
    |(cnt m₁ N v : ℝ) - ((Pjac m₁ N).card : ℝ) / (GaussFlat.Ujac m₁).card|

lemma Dev_nonneg (N : ℕ) : 0 ≤ Dev m₁ N := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma mem_Pjac_iff {N p : ℕ} :
    p ∈ Pjac m₁ N ↔ p ∈ Finset.Icc 1 N ∧ p.Prime ∧ N ≤ p * p ∧
      (p : ZMod m₁) ∈ GaussFlat.Ujac m₁ := by
  simp only [Pjac, GaussFlat.Ujac, Finset.mem_filter, Finset.mem_univ, true_and, jac_natCast]

lemma cnt_eq_zero {N : ℕ} {v : ZMod m₁} (hv : v ∉ GaussFlat.Ujac m₁) : cnt m₁ N v = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpv
  rw [mem_Pjac_iff, hpv] at hp
  exact hv hp.2.2.2

lemma sum_cnt (N : ℕ) : ∑ v ∈ GaussFlat.Ujac m₁, (cnt m₁ N v : ℝ) = (Pjac m₁ N).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Pjac m₁ N) (t := Finset.univ)
    (f := fun p : ℕ => (p : ZMod m₁)) (fun _ _ => Finset.mem_univ _)
  rw [h, Nat.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (GaussFlat.Ujac m₁))]
  · rfl
  · intro v _ hv
    have := cnt_eq_zero (N := N) hv
    simp only [cnt] at this
    simp [this]

/-- `T(c/m₁) = ∑_{v ∈ V} π*(v) ψ(c v)`. -/
lemma T_Pjac_rat (N c : ℕ) :
    T (Pjac m₁ N) ((c : ℝ) / m₁) =
      ∑ v ∈ GaussFlat.Ujac m₁, (cnt m₁ N v : ℂ) * ZMod.stdAddChar ((c : ZMod m₁) * v) := by
  rw [T_rat, ← Finset.sum_fiberwise' (Pjac m₁ N) (fun p : ℕ => (p : ZMod m₁))
    (fun v => ZMod.stdAddChar ((c : ZMod m₁) * v))]
  rw [← Finset.sum_subset (Finset.subset_univ (GaussFlat.Ujac m₁))]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro v _ hv
    have := cnt_eq_zero (N := N) hv
    simp only [cnt, Finset.card_eq_zero] at this
    rw [this, Finset.sum_empty]

/-- The deterministic core of Step 4: for `(c, m₁) = 1`,
`‖T(c/m₁)‖ ≥ |𝒫*|/A₀(m₁) − ∑_{v∈V} |π*(v) − |𝒫*|/|V||`. -/
theorem norm_T_Pjac_rat_ge (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) (N c : ℕ)
    (hc : Nat.Coprime c m₁) :
    ((Pjac m₁ N).card : ℝ) / A0 m₁ - Dev m₁ N ≤ ‖T (Pjac m₁ N) ((c : ℝ) / m₁)‖ := by
  set V := GaussFlat.Ujac m₁
  have hm1 : (1 : ℝ) < m₁ := by exact_mod_cast h1
  have hφ : (0 : ℝ) < Nat.totient m₁ := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hV2 : 2 * V.card = Nat.totient m₁ := GaussFlat.card_Ujac hsq hodd h1
  have hVpos : (0 : ℝ) < V.card := by
    have := Nat.totient_pos.mpr (show 0 < m₁ by omega)
    have : 0 < V.card := by omega
    exact_mod_cast this
  set M : ℝ := ((Pjac m₁ N).card : ℝ)
  have hcu : IsUnit (c : ZMod m₁) := (ZMod.isUnit_iff_coprime c m₁).mpr hc
  have hh := GaussFlat.norm_hhat_Ujac_ge hsq hodd _ hcu
  -- decomposition
  have e : T (Pjac m₁ N) ((c : ℝ) / m₁) =
      ((M / V.card : ℝ) : ℂ) * GaussFlat.hhat V (c : ZMod m₁) +
      ∑ v ∈ V, (((cnt m₁ N v : ℝ) - M / V.card : ℝ) : ℂ) *
        ZMod.stdAddChar ((c : ZMod m₁) * v) := by
    rw [T_Pjac_rat, GaussFlat.hhat, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast; ring
  have hR : ‖∑ v ∈ V, (((cnt m₁ N v : ℝ) - M / V.card : ℝ) : ℂ) *
      ZMod.stdAddChar ((c : ZMod m₁) * v)‖ ≤ Dev m₁ N := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    unfold Dev
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖(ZMod.stdAddChar ((c : ZMod m₁) * v) : ℂ)‖ = 1 := by
      simp [ZMod.stdAddChar_apply]
    rw [this, mul_one]
  have hmain : M / A0 m₁ ≤ ‖((M / V.card : ℝ) : ℂ) * GaussFlat.hhat V (c : ZMod m₁)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hA : V.card / A0 m₁ = (Real.sqrt m₁ - 1) / 2 := by
      unfold A0
      have hs : 0 < Real.sqrt m₁ - 1 := by
        have := GaussFlat.one_lt_sqrt_of_one_lt hm1; linarith
      rw [← hV2]; push_cast; field_simp
    calc M / A0 m₁ = M / V.card * (V.card / A0 m₁) := by field_simp
      _ ≤ M / V.card * ‖GaussFlat.hhat V (c : ZMod m₁)‖ := by
        rw [hA]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  rw [e]
  have := norm_sub_le (((M / V.card : ℝ) : ℂ) * GaussFlat.hhat V (c : ZMod m₁) +
      ∑ v ∈ V, (((cnt m₁ N v : ℝ) - M / V.card : ℝ) : ℂ) * ZMod.stdAddChar ((c : ZMod m₁) * v))
    (∑ v ∈ V, (((cnt m₁ N v : ℝ) - M / V.card : ℝ) : ℂ) * ZMod.stdAddChar ((c : ZMod m₁) * v))
  rw [add_sub_cancel_right] at this
  linarith

lemma odd_of_mem_Pjac {N p : ℕ} (hN : 5 ≤ N) (hp : p ∈ Pjac m₁ N) : Odd p := by
  rw [mem_Pjac_iff] at hp
  obtain ⟨-, hpr, hNp, -⟩ := hp
  refine hpr.odd_of_ne_two ?_
  rintro rfl
  omega

/-- **Step 4, deterministic form, with padding.** Let `N ≥ 5`, and let `P' ⊇ 𝒫*` be a finite set
of natural numbers. Then every cusp point `x` satisfies
`‖T_{P'}(x)‖ ≥ |P'|/A₀ − (Dev + (1 + 1/A₀)(|P'| − |𝒫*|))`. -/
theorem norm_T_cusp_ge (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) {N : ℕ}
    (hN : 5 ≤ N) {P' : Finset ℕ} (hPP' : Pjac m₁ N ⊆ P') {x : ℝ} (hx : x ∈ cuspPts m₁) :
    (P'.card : ℝ) / A0 m₁ -
      (Dev m₁ N + (1 + 1 / A0 m₁) * ((P'.card : ℝ) - (Pjac m₁ N).card)) ≤ ‖T P' x‖ := by
  obtain ⟨c, -, hc, hxc⟩ := mem_cuspPts.mp hx
  have hbase := norm_T_Pjac_rat_ge hsq hodd h1 N c hc
  have hPodd : ∀ p ∈ Pjac m₁ N, Odd p := fun p hp => odd_of_mem_Pjac hN hp
  have hnorm : ‖T (Pjac m₁ N) x‖ = ‖T (Pjac m₁ N) ((c : ℝ) / m₁)‖ := by
    rcases hxc with rfl | rfl
    · rfl
    · rw [T_add_half _ hPodd, norm_neg]
  have hU := T_union_le hPP' x
  rw [hnorm] at hU
  have e : (P'.card : ℝ) / A0 m₁ - (Dev m₁ N + (1 + 1 / A0 m₁) * ((P'.card : ℝ) - (Pjac m₁ N).card))
      = ((Pjac m₁ N).card : ℝ) / A0 m₁ - Dev m₁ N - ((P'.card : ℝ) - (Pjac m₁ N).card) := by
    field_simp; ring
  rw [e]
  linarith

/-- Turning the lower bound into the cusp property: if `‖T(x)‖ ≥ |P|/A₀ − |P| t` with
`0 ≤ A₀ t ≤ 1/2`, then `x` is an `A₀(1 + 2A₀t)`-cusp. -/
lemma isCusp_of_ge {P : Finset ℕ} {a t x : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hat : a * t ≤ 1 / 2)
    (h : (P.card : ℝ) / a - P.card * t ≤ ‖T P x‖) : IsCusp P (a * (1 + 2 * a * t)) x := by
  unfold IsCusp
  refine le_trans ?_ h
  have hM : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hpos : 0 < 1 + 2 * a * t := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : ((P.card : ℝ) / a - P.card * t) * (a * (1 + 2 * a * t)) =
      P.card * ((1 - a * t) * (1 + 2 * a * t)) := by field_simp
  rw [this]
  have h2 : 1 ≤ (1 - a * t) * (1 + 2 * a * t) := by
    nlinarith [mul_nonneg (mul_nonneg ha.le ht) (by linarith : 0 ≤ 1 - 2 * (a * t))]
  calc (P.card : ℝ) = P.card * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hM

end expsum

/-! ## Part D. Counting primes in `[√N, N]` in a residue class (fixed modulus) -/

section count

/-- `#{p prime : √N ≤ p ≤ N, p ≡ a (mod q)}`. -/
def cntAP (q a N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ p ≡ a [MOD q])).card

lemma cntAP_le (q a N : ℕ) : cntAP q a N ≤ Hyp.primeCountAP N q a := by
  unfold cntAP Hyp.primeCountAP
  rw [Nat.floor_natCast]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
  exact ⟨⟨by omega, hp.1.2⟩, hp.2.1, hp.2.2.2⟩

lemma primeCountAP_le (q a N : ℕ) :
    Hyp.primeCountAP N q a ≤ cntAP q a N + (Nat.sqrt N + 1) := by
  unfold cntAP Hyp.primeCountAP
  rw [Nat.floor_natCast]
  calc ((Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card
      ≤ (((Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ p ≡ a [MOD q])) ∪
          Finset.range (Nat.sqrt N + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        by_cases h : N ≤ p * p
        · exact Or.inl ⟨⟨by omega, hp.1.2⟩, hp.2.1, h, hp.2.2⟩
        · right
          have : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
          omega
    _ ≤ _ := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_range]

lemma tendsto_log_div_sqrt :
    Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.sqrt_eq_rpow]

/-- `(⌊√N⌋ + 1) log N / N → 0`. -/
lemma tendsto_sqrt_log_div :
    Tendsto (fun N : ℕ => ((Nat.sqrt N : ℝ) + 1) * Real.log N / N) atTop (𝓝 0) := by
  have h := (tendsto_log_div_sqrt.comp tendsto_natCast_atTop_atTop).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := Real.log_nonneg this
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog := Real.log_nonneg hN1
    have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
    have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
    have hspos : 0 < Real.sqrt N := by linarith
    simp only [Function.comp]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < N)]
    calc ((Nat.sqrt N : ℝ) + 1) * Real.log N ≤ (2 * Real.sqrt N) * Real.log N := by
          apply mul_le_mul_of_nonneg_right _ hlog; linarith
      _ = 2 * (Real.log N / Real.sqrt N) * (Real.sqrt N * Real.sqrt N) := by field_simp
      _ = 2 * (Real.log N / Real.sqrt N) * N := by rw [hss]

lemma tendsto_log_div_self_nat :
    Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_sqrt_log_div
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := Real.log_nonneg this
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hl := Real.log_nonneg this
    gcongr
    have : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
    exact le_mul_of_one_le_left hl (by linarith)

/-- **PNT in arithmetic progressions for primes in `[√N, N]`, fixed modulus** (from Mathlib's
`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`). -/
theorem tendsto_cntAP (q a : ℕ) [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun N : ℕ => (cntAP q a N : ℝ) * Real.log N / N) atTop
      (𝓝 ((Nat.totient q : ℝ)⁻¹)) := by
  have hM := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp tendsto_natCast_atTop_atTop
  have hM' : Tendsto (fun N : ℕ => (Hyp.primeCountAP N q a : ℝ) * Real.log N / N) atTop
      (𝓝 ((Nat.totient q : ℝ)⁻¹)) := by
    refine hM.congr' (Eventually.of_forall fun N => ?_)
    simp only [Function.comp, Hyp.primeCountAP]
  have hlow := hM'.sub tendsto_sqrt_log_div
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hM' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog := Real.log_nonneg hN1
    have h := primeCountAP_le q a N
    have h' : (Hyp.primeCountAP N q a : ℝ) ≤ cntAP q a N + ((Nat.sqrt N : ℝ) + 1) := by
      exact_mod_cast h
    rw [← sub_div, div_le_div_iff_of_pos_right (by linarith)]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog := Real.log_nonneg hN1
    have h' : (cntAP q a N : ℝ) ≤ Hyp.primeCountAP N q a := by exact_mod_cast cntAP_le q a N
    rw [div_le_div_iff_of_pos_right (by linarith)]
    exact mul_le_mul_of_nonneg_right h' hlog

end count

/-! ## Part E. Theorem 1.6 for a fixed modulus `m₁` (unconditional) -/

section fixed

variable {m₁ : ℕ} [NeZero m₁]

lemma isUnit_of_mem_Ujac {v : ZMod m₁} (hv : v ∈ GaussFlat.Ujac m₁) : IsUnit v := by
  by_contra h
  have := GaussFlat.jac_eq_zero_of_not_isUnit h
  simp only [GaussFlat.Ujac, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rw [hv] at this
  exact one_ne_zero this

lemma cnt_eq_cntAP {N : ℕ} {v : ZMod m₁} (hv : v ∈ GaussFlat.Ujac m₁) :
    cnt m₁ N v = cntAP m₁ v.val N := by
  rw [cnt, cntAP, Pjac, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [← jac_natCast]
  have hiff : (p : ZMod m₁) = v ↔ p ≡ v.val [MOD m₁] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨⟨hp, hN, -⟩, hpv⟩
    exact ⟨hp, hN, hiff.mp hpv⟩
  · rintro ⟨hp, hN, hmod⟩
    have hpv := hiff.mpr hmod
    refine ⟨⟨hp, hN, ?_⟩, hpv⟩
    rw [hpv]
    simpa [GaussFlat.Ujac] using hv

lemma tendsto_cnt {v : ZMod m₁} (hv : v ∈ GaussFlat.Ujac m₁) :
    Tendsto (fun N : ℕ => (cnt m₁ N v : ℝ) * Real.log N / N) atTop
      (𝓝 ((Nat.totient m₁ : ℝ)⁻¹)) := by
  have hcop : v.val.Coprime m₁ := (GaussFlat.isUnit_iff_coprime_val v).mp (isUnit_of_mem_Ujac hv)
  refine (tendsto_cntAP m₁ v.val hcop).congr' (Eventually.of_forall fun N => ?_)
  simp only [cnt_eq_cntAP hv]

lemma card_Ujac_real (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    ((GaussFlat.Ujac m₁).card : ℝ) = (Nat.totient m₁ : ℝ) / 2 := by
  have := GaussFlat.card_Ujac hsq hodd h1
  have h' : (2 : ℝ) * (GaussFlat.Ujac m₁).card = Nat.totient m₁ := by exact_mod_cast this
  linarith

lemma totient_pos_real {m : ℕ} (h1 : 1 < m) : (0 : ℝ) < Nat.totient m := by
  exact_mod_cast Nat.totient_pos.mpr (by omega)

lemma A0_pos {m : ℕ} (h1 : 1 < m) : 0 < A0 m := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast h1
  have := GaussFlat.one_lt_sqrt_of_one_lt hm1
  unfold A0
  have := totient_pos_real h1
  apply div_pos this; linarith

/-- `|𝒫*| log N / N → 1/2` (PNT in APs, fixed modulus). -/
theorem tendsto_card_Pjac (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    Tendsto (fun N : ℕ => ((Pjac m₁ N).card : ℝ) * Real.log N / N) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun N : ℕ => ∑ v ∈ GaussFlat.Ujac m₁, (cnt m₁ N v : ℝ) * Real.log N / N)
      atTop (𝓝 (∑ v ∈ GaussFlat.Ujac m₁, (Nat.totient m₁ : ℝ)⁻¹)) :=
    tendsto_finsetSum _ (fun v hv => tendsto_cnt hv)
  rw [Finset.sum_const, nsmul_eq_mul, card_Ujac_real hsq hodd h1] at h
  have hφ := totient_pos_real h1
  rw [show (Nat.totient m₁ : ℝ) / 2 * (Nat.totient m₁ : ℝ)⁻¹ = 1 / 2 by field_simp] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [← Finset.sum_div, ← Finset.sum_mul, sum_cnt]

/-- **`thm:construction`(i), fixed modulus.** `K = N/(|𝒫*| log N) → 2`. -/
theorem K_tendsto_two (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    Tendsto (fun N : ℕ => Kdep.Kpar (Pjac m₁ N) N) atTop (𝓝 2) := by
  have h := (tendsto_card_Pjac hsq hodd h1).inv₀ (by norm_num)
  rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Kdep.Kpar]
  rw [inv_div]

lemma eventually_two_le_card (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (Pjac m₁ N).card := by
  have h1' := (tendsto_card_Pjac hsq hodd h1).eventually
    (lt_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1 / 2))
  have h2' := tendsto_log_div_self_nat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [h1', h2', eventually_ge_atTop 1] with N hN1 hN2 hN
  by_contra hlt
  push Not at hlt
  have hc : ((Pjac m₁ N).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (Pjac m₁ N).card ≤ 1)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N / N := div_nonneg (Real.log_nonneg hN1') (by linarith)
  have : ((Pjac m₁ N).card : ℝ) * Real.log N / N ≤ Real.log N / N := by
    rw [mul_div_assoc]; exact mul_le_of_le_one_left hlog hc
  linarith

omit [NeZero m₁] in
lemma ramareSetting_Pjac {N : ℕ} (h : 2 ≤ (Pjac m₁ N).card) :
    Kdep.RamareSetting N (Pjac m₁ N) := by
  refine ⟨h, fun p hp => ?_⟩
  simp only [Pjac, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.2.1, hp.2.2.1, hp.1.2⟩

/-- The relative deviation `t_N = Dev/|𝒫*|`. -/
def tdev (m₁ N : ℕ) [NeZero m₁] : ℝ := Dev m₁ N / (Pjac m₁ N).card

lemma tdev_nonneg (N : ℕ) : 0 ≤ tdev m₁ N := div_nonneg (Dev_nonneg N) (Nat.cast_nonneg _)

/-- Equidistribution of `𝒫*` in the classes of `V`: `t_N → 0`. -/
theorem tendsto_tdev (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    Tendsto (fun N => tdev m₁ N) atTop (𝓝 0) := by
  set V := GaussFlat.Ujac m₁
  have hφ := totient_pos_real h1
  have hV := card_Ujac_real hsq hodd h1
  have hVpos : (0 : ℝ) < V.card := by rw [hV]; positivity
  have hP := tendsto_card_Pjac hsq hodd h1
  have hterm : ∀ v ∈ V, Tendsto (fun N : ℕ => |((cnt m₁ N v : ℝ) * Real.log N / N) /
      (((Pjac m₁ N).card : ℝ) * Real.log N / N) - 1 / V.card|) atTop (𝓝 0) := by
    intro v hv
    have := ((tendsto_cnt hv).div hP (by norm_num)).sub_const (1 / (V.card : ℝ))
    have e : (Nat.totient m₁ : ℝ)⁻¹ / (1 / 2) - 1 / V.card = 0 := by
      rw [hV]; field_simp; ring
    rw [e] at this
    simpa using this.abs
  have hsum := tendsto_finsetSum V hterm
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_two_le_card hsq hodd h1, eventually_ge_atTop 2] with N hN hN2
  have hPpos : (0 : ℝ) < (Pjac m₁ N).card := by exact_mod_cast (by omega : 0 < (Pjac m₁ N).card)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNpos : (0 : ℝ) < N := by positivity
  unfold tdev Dev
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e1 : ((cnt m₁ N v : ℝ) * Real.log N / N) / (((Pjac m₁ N).card : ℝ) * Real.log N / N) =
      (cnt m₁ N v : ℝ) / (Pjac m₁ N).card := by
    field_simp
  have e2 : |(cnt m₁ N v : ℝ) - ((Pjac m₁ N).card : ℝ) / V.card| / (Pjac m₁ N).card =
      |((cnt m₁ N v : ℝ) - ((Pjac m₁ N).card : ℝ) / V.card) / (Pjac m₁ N).card| := by
    rw [abs_div, abs_of_pos hPpos]
  rw [e1, e2]
  congr 1
  field_simp

/-- **`thm:construction`(ii), fixed modulus.** There is `ε_N → 0` such that, for all large `N`,
`𝒫*` is in Ramaré's setting and every cusp point is an `A₀(m₁)(1 + ε_N)`-cusp of `𝒫*`. -/
theorem cusps_fixed (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, Kdep.RamareSetting N (Pjac m₁ N) ∧
        ∀ x ∈ cuspPts m₁, IsCusp (Pjac m₁ N) (A0 m₁ * (1 + ε N)) x := by
  have hA0 := A0_pos h1
  refine ⟨fun N => 2 * A0 m₁ * tdev m₁ N, ?_, ?_⟩
  · have := (tendsto_tdev hsq hodd h1).const_mul (2 * A0 m₁)
    rwa [mul_zero] at this
  · have ht := (tendsto_tdev hsq hodd h1).const_mul (A0 m₁)
    rw [mul_zero] at ht
    filter_upwards [eventually_two_le_card hsq hodd h1, eventually_ge_atTop 5,
      ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN2 hN5 hAt
    refine ⟨ramareSetting_Pjac hN2, fun x hx => ?_⟩
    have hPpos : (0 : ℝ) < (Pjac m₁ N).card := by
      exact_mod_cast (by omega : 0 < (Pjac m₁ N).card)
    have hb := norm_T_cusp_ge hsq hodd h1 hN5 (subset_refl _) hx
    simp only [sub_self, mul_zero, add_zero] at hb
    have e : ((Pjac m₁ N).card : ℝ) * tdev m₁ N = Dev m₁ N := by
      unfold tdev; field_simp
    have := isCusp_of_ge (P := Pjac m₁ N) (x := x) hA0 (tdev_nonneg N) hAt (by rw [e]; exact hb)
    convert this using 2

omit [NeZero m₁] in
lemma wellSpaced_cuspPts_N {N : ℕ} (hodd : Odd m₁) (hN : 2 * m₁ ≤ N) :
    WellSpaced (1 / N) (cuspPts m₁) := by
  refine Kdep.wellSpaced_mono (wellSpaced_cuspPts hodd) ?_
  have h0 : (0 : ℝ) < 2 * m₁ := by have := hodd.pos; positivity
  exact one_div_le_one_div_of_le h0 (by exact_mod_cast hN)

omit [NeZero m₁] in
lemma totient_div_A0_sq (h1 : 1 < m₁) :
    (Nat.totient m₁ : ℝ) / A0 m₁ ^ 2 = (Real.sqrt m₁ - 1) ^ 2 / Nat.totient m₁ := by
  have hm1 : (1 : ℝ) < m₁ := by exact_mod_cast h1
  have hs : 0 < Real.sqrt m₁ - 1 := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hm1; linarith
  have hφ := totient_pos_real h1
  unfold A0
  field_simp

/-- **`thm:construction`, ratio, fixed modulus.** For every `ε > 0` and all large `N` there is
`A` with `|A/A₀ − 1| ≤ ε` and a `1/N`-well spaced set `X` of `A`-cusps of `𝒫*` with
`|X|/(A²K) ≥ (1 − ε)(√m₁ − 1)²/φ(m₁)`. -/
theorem ratio_fixed (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A : ℝ, |A / A0 m₁ - 1| ≤ ε ∧
      ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp (Pjac m₁ N) A x) ∧
        (1 - ε) * ((Real.sqrt m₁ - 1) ^ 2 / Nat.totient m₁) ≤
          X.card / (A ^ 2 * Kdep.Kpar (Pjac m₁ N) N) := by
  intro ε hε
  obtain ⟨e, he, hev⟩ := cusps_fixed hsq hodd h1
  have hA0 := A0_pos h1
  have hφ := totient_pos_real h1
  set g := (Real.sqrt m₁ - 1) ^ 2 / (Nat.totient m₁ : ℝ) with hg_def
  have hm1 : (1 : ℝ) < m₁ := by exact_mod_cast h1
  have hg : 0 < g := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hm1
    have : 0 < Real.sqrt m₁ - 1 := by linarith
    positivity
  have hden : Tendsto (fun N => (A0 m₁ * (1 + e N)) ^ 2 * Kdep.Kpar (Pjac m₁ N) N) atTop
      (𝓝 ((A0 m₁ * (1 + 0)) ^ 2 * 2)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add he)).pow 2).mul (K_tendsto_two hsq hodd h1)
  have hlim : Tendsto (fun N => ((2 * Nat.totient m₁ : ℕ) : ℝ) /
      ((A0 m₁ * (1 + e N)) ^ 2 * Kdep.Kpar (Pjac m₁ N) N)) atTop (𝓝 g) := by
    have := (tendsto_const_nhds (x := ((2 * Nat.totient m₁ : ℕ) : ℝ))).div hden (by positivity)
    convert this using 2
    rw [hg_def, ← totient_div_A0_sq h1]
    push_cast
    field_simp
    ring
  have hsmall := Metric.tendsto_nhds.mp he ε hε
  filter_upwards [hev, hsmall, hlim.eventually (lt_mem_nhds (by nlinarith : (1 - ε) * g < g)),
    eventually_ge_atTop (2 * m₁)] with N hev' hs hratio hN
  obtain ⟨-, hcusp⟩ := hev'
  refine ⟨A0 m₁ * (1 + e N), ?_, cuspPts m₁, wellSpaced_cuspPts_N hodd hN, hcusp, ?_⟩
  · rw [mul_div_cancel_left₀ _ hA0.ne', add_sub_cancel_left]
    rw [Real.dist_eq, sub_zero] at hs
    exact hs.le
  · rw [card_cuspPts hodd]
    exact hratio.le

end fixed

/-! ## Part F. Padding: the same cusps for a set of primes with `K ≤ 2`

The paper obtains `K_N < 2` from the second-order term of `li` (and hence from Siegel–Walfisz).
For a fixed modulus we avoid this: we add to `𝒫*` a few further primes of `[√N, N]`, so that
`|P'| ≥ N/(2 log N)` (hence `K ≤ 2`); since only `o(|𝒫*|)` primes are added, the cusp property
survives with `A = A₀(1 + o(1))`. -/

section padding

/-- `k_N = ⌈N/(2 log N)⌉`. -/
def kN (N : ℕ) : ℕ := ⌈(N : ℝ) / (2 * Real.log N)⌉₊

lemma tendsto_kN : Tendsto (fun N : ℕ => (kN N : ℝ) * Real.log N / N) atTop (𝓝 (1 / 2)) := by
  have hup : Tendsto (fun N : ℕ => 1 / 2 + Real.log N / N) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_log_div_self_nat.const_add (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hNpos : (0 : ℝ) < N := by positivity
    have h : (N : ℝ) / (2 * Real.log N) ≤ kN N := Nat.le_ceil _
    rw [le_div_iff₀ hNpos]
    calc 1 / 2 * (N : ℝ) = (N : ℝ) / (2 * Real.log N) * Real.log N := by field_simp
      _ ≤ (kN N : ℝ) * Real.log N := mul_le_mul_of_nonneg_right h hlog.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hNpos : (0 : ℝ) < N := by positivity
    have h : (kN N : ℝ) < (N : ℝ) / (2 * Real.log N) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ hNpos]
    calc (kN N : ℝ) * Real.log N ≤ ((N : ℝ) / (2 * Real.log N) + 1) * Real.log N :=
          mul_le_mul_of_nonneg_right h.le hlog.le
      _ = (1 / 2 + Real.log N / N) * N := by field_simp

/-- The primes in `[√N, N]`. -/
def Rset (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p)

lemma card_Rset (N : ℕ) : (Rset N).card = cntAP 1 0 N := by
  unfold Rset cntAP
  congr 1
  exact Finset.filter_congr (fun p _ => by simp [Nat.modEq_one])

lemma tendsto_card_Rset :
    Tendsto (fun N : ℕ => ((Rset N).card : ℝ) * Real.log N / N) atTop (𝓝 1) := by
  have := tendsto_cntAP 1 0 (Nat.coprime_one_right 0)
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  simp only [card_Rset]

lemma Pjac_subset_Rset {m₁ N : ℕ} : Pjac m₁ N ⊆ Rset N := by
  intro p hp
  simp only [Pjac, Rset, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

lemma eventually_kN_le_Rset : ∀ᶠ N : ℕ in atTop, kN N ≤ (Rset N).card := by
  filter_upwards [tendsto_card_Rset.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1)),
    tendsto_kN.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 3 / 4)),
    eventually_ge_atTop 2] with N h1 h2 hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNpos : (0 : ℝ) < N := by positivity
  have h : (kN N : ℝ) * Real.log N / N < ((Rset N).card : ℝ) * Real.log N / N := by linarith
  rw [div_lt_div_iff_of_pos_right hNpos] at h
  have := lt_of_mul_lt_mul_right h hlog.le
  exact_mod_cast this.le

variable {m₁ : ℕ} [NeZero m₁]

/-- The error parameter after padding:
`u_N = t_N + (1 + 1/A₀) max(0, k_N/|𝒫*| − 1)`. -/
def uPad (m₁ N : ℕ) [NeZero m₁] : ℝ :=
  tdev m₁ N + (1 + 1 / A0 m₁) * max 0 ((kN N : ℝ) / (Pjac m₁ N).card - 1)

lemma uPad_nonneg (h1 : 1 < m₁) (N : ℕ) : 0 ≤ uPad m₁ N := by
  have := A0_pos h1
  unfold uPad
  have := tdev_nonneg (m₁ := m₁) N
  have : 0 ≤ max 0 ((kN N : ℝ) / (Pjac m₁ N).card - 1) := le_max_left _ _
  positivity

lemma tendsto_uPad (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    Tendsto (fun N => uPad m₁ N) atTop (𝓝 0) := by
  have hk : Tendsto (fun N : ℕ => (kN N : ℝ) / (Pjac m₁ N).card) atTop (𝓝 1) := by
    have := tendsto_kN.div (tendsto_card_Pjac hsq hodd h1) (by norm_num)
    rw [show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hNpos : (0 : ℝ) < N := by positivity
    have hc : Real.log N / N ≠ 0 := (div_pos hlog hNpos).ne'
    have e : ∀ a b : ℝ, a * Real.log N / N / (b * Real.log N / N) = a / b := fun a b => by
      by_cases hb : b = 0
      · simp [hb]
      · field_simp
    exact e _ _
  have h2 : Tendsto (fun N : ℕ => max 0 ((kN N : ℝ) / (Pjac m₁ N).card - 1)) atTop (𝓝 0) := by
    have := tendsto_const_nhds (x := (0 : ℝ)) |>.max (hk.sub_const 1)
    simpa using this
  have := (tendsto_tdev hsq hodd h1).add (h2.const_mul (1 + 1 / A0 m₁))
  simpa [uPad] using this

/-- **Padded form of `thm:construction`(ii) for a fixed modulus.** There is `ε_N ≥ 0`,
`ε_N → 0`, such that for all large `N` there is a set `P` of primes in `[√N, N]`, in Ramaré's
setting, with `0 < K ≤ 2`, of which all `2φ(m₁)` cusp points are `A₀(m₁)(1 + ε_N)`-cusps. -/
theorem exists_padded (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ N, 0 ≤ ε N) ∧
      ∀ᶠ N : ℕ in atTop, ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ Kdep.Kpar P N ≤ 2 ∧
        0 < Kdep.Kpar P N ∧ ∀ x ∈ cuspPts m₁, IsCusp P (A0 m₁ * (1 + ε N)) x := by
  have hA0 := A0_pos h1
  refine ⟨fun N => 2 * A0 m₁ * uPad m₁ N, ?_, fun N => by have := uPad_nonneg h1 N; positivity,
    ?_⟩
  · have := (tendsto_uPad hsq hodd h1).const_mul (2 * A0 m₁)
    rwa [mul_zero] at this
  have hu := (tendsto_uPad hsq hodd h1).const_mul (A0 m₁)
  rw [mul_zero] at hu
  filter_upwards [eventually_two_le_card hsq hodd h1, eventually_ge_atTop 5,
    hu.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_kN_le_Rset]
    with N hN2 hN5 hAu hkR
  set P := Pjac m₁ N
  set n := max P.card (kN N)
  have hPR : P ⊆ Rset N := Pjac_subset_Rset
  obtain ⟨P', hPP', hP'R, hP'card⟩ := Finset.exists_subsuperset_card_eq hPR (le_max_left _ _)
    (max_le (Finset.card_le_card hPR) hkR)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNpos : (0 : ℝ) < N := by positivity
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hP'ge : (P.card : ℝ) ≤ P'.card := by exact_mod_cast Finset.card_le_card hPP'
  have hP'pos : (0 : ℝ) < P'.card := lt_of_lt_of_le hPpos hP'ge
  have hk : (kN N : ℝ) ≤ P'.card := by
    rw [hP'card]; exact_mod_cast le_max_right _ _
  refine ⟨P', ⟨by omega, fun p hp => ?_⟩, ?_, ?_, fun x hx => ?_⟩
  · have := hP'R hp
    simp only [Rset, Finset.mem_filter, Finset.mem_Icc] at this
    exact ⟨this.2.1, this.2.2, this.1.2⟩
  · -- K ≤ 2 since |P'| ≥ N/(2 log N)
    unfold Kdep.Kpar
    have h : (N : ℝ) / (2 * Real.log N) ≤ P'.card := le_trans (Nat.le_ceil _) hk
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  · unfold Kdep.Kpar; positivity
  · have hb := norm_T_cusp_ge hsq hodd h1 hN5 hPP' hx
    refine isCusp_of_ge hA0 (uPad_nonneg h1 N) hAu (le_trans ?_ hb)
    -- the error is at most |P'| u_N
    have hE1 : Dev m₁ N ≤ (P'.card : ℝ) * tdev m₁ N := by
      unfold tdev
      rw [mul_div_assoc', le_div_iff₀ hPpos]
      rw [mul_comm (P'.card : ℝ)]
      exact mul_le_mul_of_nonneg_left hP'ge (Dev_nonneg (m₁ := m₁) N)
    have hE2 : (P'.card : ℝ) - P.card ≤
        (P'.card : ℝ) * max 0 ((kN N : ℝ) / P.card - 1) := by
      rcases le_total (kN N) P.card with hkP | hkP
      · have : P'.card = P.card := by rw [hP'card]; exact max_eq_left hkP
        rw [this, sub_self]
        exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
      · have hc : P'.card = kN N := by rw [hP'card]; exact max_eq_right hkP
        rw [hc]
        have hkP' : (P.card : ℝ) ≤ kN N := by exact_mod_cast hkP
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
        rw [mul_sub, mul_one, mul_div_assoc', le_sub_iff_add_le, le_div_iff₀ hPpos]
        nlinarith
    have hA1 : 0 ≤ 1 + 1 / A0 m₁ := by positivity
    have e : (P'.card : ℝ) * uPad m₁ N = (P'.card : ℝ) * tdev m₁ N +
        (1 + 1 / A0 m₁) * ((P'.card : ℝ) * max 0 ((kN N : ℝ) / P.card - 1)) := by
      unfold uPad; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hE2 hA1
    linarith

end padding

/-! ## Part G. The moduli `Q_y = ∏_{3 ≤ p ≤ y} p` and the size of `A₀` -/

section Qy

lemma mem_Qy_set {y p : ℕ} : p ∈ (Nat.primesLE y).filter (fun p => 3 ≤ p) ↔
    p ≤ y ∧ p.Prime ∧ 3 ≤ p := by
  rw [Finset.mem_filter, Nat.mem_primesLE, and_assoc]

lemma Qy_dvd_primorial (y : ℕ) : Qy y ∣ primorial y := by
  rw [Qy, primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma Qy_squarefree (y : ℕ) : Squarefree (Qy y) :=
  (squarefree_primorial y).squarefree_of_dvd (Qy_dvd_primorial y)

lemma Qy_odd (y : ℕ) : Odd (Qy y) := by
  rw [← Nat.coprime_two_right, Qy]
  refine Nat.Coprime.prod_left fun p hp => ?_
  rw [mem_Qy_set] at hp
  exact (Nat.coprime_primes hp.2.1 Nat.prime_two).mpr (by omega)

lemma Qy_pos (y : ℕ) : 0 < Qy y := (Qy_odd y).pos

lemma le_Qy {y p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hpy : p ≤ y) : p ≤ Qy y :=
  Nat.le_of_dvd (Qy_pos y) (Finset.dvd_prod_of_mem _ (mem_Qy_set.mpr ⟨hpy, hp, h3⟩))

lemma one_lt_Qy {y : ℕ} (hy : 3 ≤ y) : 1 < Qy y :=
  lt_of_lt_of_le (by norm_num) (le_Qy Nat.prime_three le_rfl hy)

lemma Qy_le_four_pow (y : ℕ) : Qy y ≤ 4 ^ y :=
  (Nat.le_of_dvd (primorial_pos y) (Qy_dvd_primorial y)).trans (primorial_le_four_pow y)

lemma tendsto_Qy : Tendsto (fun y : ℕ => (Qy y : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun b => ?_)
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (max b 3)
  filter_upwards [eventually_ge_atTop p] with y hy
  exact le_trans (le_of_max_le_left hbp) (le_Qy hp (le_of_max_le_right hbp) hy)

/-- `Q_y/φ(Q_y) = ½ ∏_{p ≤ y} p/(p − 1)` for `y ≥ 2`. -/
lemma Qy_ratio_eq {y : ℕ} (hy : 2 ≤ y) :
    (Qy y : ℝ) / Nat.totient (Qy y) = (1 / 2) * ∏ p ∈ Nat.primesLE y, ((p : ℝ) / ((p : ℝ) - 1)) := by
  set s := (Nat.primesLE y).filter (fun p => 3 ≤ p)
  have hs : ∀ p ∈ s, p.Prime := fun p hp => (mem_Qy_set.mp hp).2.1
  have hφ : (Nat.totient (Qy y) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
    rw [Qy, Kdep.totient_prod_primes s hs, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hs p hp).one_lt.le, Nat.cast_one]
  have hQ : (Qy y : ℝ) = ∏ p ∈ s, (p : ℝ) := by rw [Qy, Nat.cast_prod]
  rw [hQ, hφ, ← Finset.prod_div_distrib,
    ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE y) (fun p => 3 ≤ p)]
  have h2 : (Nat.primesLE y).filter (fun p => ¬ 3 ≤ p) = {2} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hp⟩, h3⟩
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨⟨hy, Nat.prime_two⟩, by norm_num⟩
  rw [h2, Finset.prod_singleton]
  simp only [s]
  ring

/-- **Step 7 of the proof of `thm:construction`** (Mertens): `Q_y/φ(Q_y) ~ (e^γ/2) log y`. -/
theorem Qy_ratio_mertens (H_Mertens : Hyp.MertensThird) :
    Tendsto (fun y : ℕ => ((Qy y : ℝ) / Nat.totient (Qy y)) / Real.log y) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant / 2)) := by
  have h := (H_Mertens.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * Real.exp Real.eulerMascheroniConstant =
    Real.exp Real.eulerMascheroniConstant / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with y hy
  simp only [Function.comp, Nat.floor_natCast]
  rw [Qy_ratio_eq hy]
  ring

variable {m : ℕ}

/-- `φ(m) ≥ √m` for `m` odd and squarefree. -/
theorem sqrt_le_totient : ∀ m : ℕ, Squarefree m → Odd m → Real.sqrt m ≤ Nat.totient m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hsq hodd
  by_cases h1 : m = 1
  · subst h1; simp
  · obtain ⟨p, n, hp, rfl, hcop, hlt, hpos⟩ :=
      GaussFlat.exists_prime_mul hsq h1 (hodd.pos.ne')
    have hodd' := Nat.odd_mul.mp hodd
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 3 with h | h
      · have : p = 2 := by omega
        subst this; exact absurd hodd'.1 (by decide)
      · exact h
    have ihn := ih n hlt (Squarefree.of_mul_right hsq) hodd'.2
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    have hp' : Real.sqrt p ≤ ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, Real.sqrt_le_left]
      · have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        nlinarith
      · have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        linarith
    exact mul_le_mul hp' ihn (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

/-- `A₀(m) ≥ 1` for `m > 1` odd and squarefree. -/
theorem one_le_A0 (hsq : Squarefree m) (hodd : Odd m) (h1 : 1 < m) : 1 ≤ A0 m := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast h1
  have hs : 0 < Real.sqrt m - 1 := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hm1; linarith
  unfold A0
  rw [le_div_iff₀ hs, one_mul]
  have := sqrt_le_totient m hsq hodd
  linarith

/-- `A₀(m) ≤ √m + 1` for `m > 1` (since `φ(m) ≤ m − 1`). -/
theorem A0_le_sqrt_add_one (h1 : 1 < m) : A0 m ≤ Real.sqrt m + 1 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast h1
  have hs : 0 < Real.sqrt m - 1 := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hm1; linarith
  unfold A0
  rw [div_le_iff₀ hs]
  have hφ : (Nat.totient m : ℝ) ≤ m - 1 := by
    have := Nat.totient_lt m h1
    have : (Nat.totient m : ℝ) + 1 ≤ m := by exact_mod_cast this
    linarith
  have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- `log(2A₀(Q_y)) ≤ 3y` for `y ≥ 3`. -/
lemma log_two_A0_Qy_le {y : ℕ} (hy : 3 ≤ y) : Real.log (2 * A0 (Qy y)) ≤ 3 * y := by
  have h1 := one_lt_Qy hy
  have hm1 : (1 : ℝ) < Qy y := by exact_mod_cast h1
  have hA0 := A0_pos h1
  have hle := A0_le_sqrt_add_one h1
  have hs1 : 1 ≤ Real.sqrt (Qy y) := by rw [Real.one_le_sqrt]; exact hm1.le
  have hspos : 0 < Real.sqrt (Qy y) := by linarith
  have h4 : 2 * A0 (Qy y) ≤ 4 * Real.sqrt (Qy y) := by linarith
  have hQ : (Qy y : ℝ) ≤ 4 ^ y := by exact_mod_cast Qy_le_four_pow y
  have hlogQ : Real.log (Qy y) ≤ y * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log (by linarith) hQ
  have hlog4 : Real.log 4 < 1.4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hy' : (3 : ℝ) ≤ y := by exact_mod_cast hy
  calc Real.log (2 * A0 (Qy y)) ≤ Real.log (4 * Real.sqrt (Qy y)) :=
        Real.log_le_log (by positivity) h4
    _ = Real.log 4 + Real.log (Qy y) / 2 := by
        rw [Real.log_mul (by norm_num) hspos.ne', Real.log_sqrt (by linarith)]
    _ ≤ 3 * y := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith

end Qy

/-! ## Part H. `cor:s5-monotone` and the last sentence of `thm:construction` -/

section monotone

/-- `g(y) = φ(Q_y)/A₀(Q_y)² = (√Q_y − 1)²/φ(Q_y)`. -/
def gQ (y : ℕ) : ℝ := (Nat.totient (Qy y) : ℝ) / A0 (Qy y) ^ 2

lemma gQ_nonneg (y : ℕ) : 0 ≤ gQ y := by unfold gQ; positivity

lemma gQ_eq {y : ℕ} (hy : 3 ≤ y) :
    gQ y = ((Qy y : ℝ) / Nat.totient (Qy y)) * (1 - 1 / Real.sqrt (Qy y)) ^ 2 := by
  have h1 := one_lt_Qy hy
  have hm1 : (1 : ℝ) < Qy y := by exact_mod_cast h1
  have hs : 0 < Real.sqrt (Qy y) := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hm1; linarith
  have hss : Real.sqrt (Qy y) ^ 2 = Qy y := Real.sq_sqrt (by linarith)
  have hφ := totient_pos_real h1
  rw [gQ, totient_div_A0_sq h1]
  field_simp
  rw [hss]
  ring

lemma tendsto_gQ (H_Mertens : Hyp.MertensThird) :
    Tendsto (fun y : ℕ => gQ y / Real.log y) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant / 2)) := by
  have hQ : Tendsto (fun y : ℕ => (1 - 1 / Real.sqrt (Qy y)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) := by
    have : Tendsto (fun y : ℕ => 1 / Real.sqrt (Qy y)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_Qy)
    exact (tendsto_const_nhds.sub this).pow 2
  have := (Qy_ratio_mertens H_Mertens).mul hQ
  rw [show (1 - 0 : ℝ) ^ 2 = 1 by norm_num, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with y hy
  rw [gQ_eq hy]
  ring

/-- `f(log(2A₀(Q_y))) ≥ g(y)` for every `y ≥ 3`, from the padded construction with `m₁ = Q_y`. -/
theorem f_ge_gQ (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Ici 0))
    (hbound : ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → Kdep.Kpar P N ≤ 2 → ∀ X : Finset ℝ,
      WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A))
    {y : ℕ} (hy : 3 ≤ y) : gQ y ≤ f (Real.log (2 * A0 (Qy y))) := by
  set m := Qy y
  have hsq := Qy_squarefree y
  have hodd := Qy_odd y
  have h1 := one_lt_Qy hy
  have : NeZero m := ⟨(Qy_pos y).ne'⟩
  obtain ⟨ε, hε, hε0, hev⟩ := exists_padded hsq hodd h1
  have hA0 := A0_pos h1
  have hA01 := one_le_A0 hsq hodd h1
  set u := Real.log (2 * A0 m)
  have hu0 : 0 ≤ u := Real.log_nonneg (by linarith)
  obtain ⟨N₀, hN₀⟩ := hbound (2 * A0 m) (by linarith)
  have hφ := totient_pos_real h1
  have key : ∀ᶠ N : ℕ in atTop, ((2 * Nat.totient m : ℕ) : ℝ) ≤
      (A0 m * (1 + ε N)) ^ 2 * 2 * f u := by
    filter_upwards [hev, eventually_ge_atTop N₀, eventually_ge_atTop (2 * m),
      hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hP hN0 hNm hε1
    obtain ⟨P, hset, hK2, hK0, hcusp⟩ := hP
    set A := A0 m * (1 + ε N)
    have hA1 : 1 ≤ A := by
      have := hε0 N
      calc (1 : ℝ) ≤ A0 m := hA01
        _ ≤ A := by simp only [A]; nlinarith
    have hAA : A ≤ 2 * A0 m := by simp only [A]; nlinarith
    have hb := hN₀ N hN0 A hA1 hAA P hset hK2 (cuspPts m) (wellSpaced_cuspPts_N hodd hNm) hcusp
    rw [card_cuspPts hodd] at hb
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
    have hfle : f (Real.log A) ≤ f u :=
      hf (Set.mem_Ici.mpr hlogA) (Set.mem_Ici.mpr hu0)
        (Real.log_le_log (by linarith) hAA)
    have hAK : 0 ≤ A ^ 2 * Kdep.Kpar P N := by positivity
    have h2 : ((2 * Nat.totient m : ℕ) : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f u :=
      hb.trans (mul_le_mul_of_nonneg_left hfle hAK)
    have hfu : 0 ≤ f u := by
      by_contra hneg
      push Not at hneg
      have : A ^ 2 * Kdep.Kpar P N * f u < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      have : (0 : ℝ) < ((2 * Nat.totient m : ℕ) : ℝ) := by push_cast; linarith
      linarith
    calc ((2 * Nat.totient m : ℕ) : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f u := h2
      _ ≤ A ^ 2 * 2 * f u := by
          apply mul_le_mul_of_nonneg_right _ hfu
          exact mul_le_mul_of_nonneg_left hK2 (by positivity)
  have hlim : Tendsto (fun N => (A0 m * (1 + ε N)) ^ 2 * 2 * f u) atTop
      (𝓝 ((A0 m * (1 + 0)) ^ 2 * 2 * f u)) :=
    (((tendsto_const_nhds.mul (tendsto_const_nhds.add hε)).pow 2).mul_const 2).mul_const _
  have := ge_of_tendsto hlim key
  rw [add_zero, mul_one] at this
  push_cast at this
  show (Nat.totient m : ℝ) / A0 m ^ 2 ≤ f u
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **`cor:s5-monotone`** (unconditional apart from Mertens' theorem).  Let `f` be
non-decreasing on `[0, ∞)`.  Suppose that for every `A₁ ≥ 1` there is `N₀(A₁)` such that
`ℛ(𝒫*, A) ≤ A² K f(log A)` for all `N ≥ N₀(A₁)`, all `A ∈ [1, A₁]` and all sets `𝒫*` of primes
in `[√N, N]` with `K ≤ 2`.  Then `f(u) ≥ (e^γ/2 − o(1)) log u`.

Deviation (a strengthening): no Siegel–Walfisz hypothesis is needed.  The paper uses
`K_N < 2` (second-order term of `li`); here a fixed modulus `m₁ = Q_y` suffices, and `K ≤ 2` is
obtained by padding `𝒫*` with `o(|𝒫*|)` further primes (`exists_padded`). -/
theorem cor_s5_monotone' (H_Mertens : Hyp.MertensThird) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0))
    (hbound : ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → Kdep.Kpar P N ≤ 2 → ∀ X : Finset ℝ,
      WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      (Real.exp Real.eulerMascheroniConstant / 2 - ε) * Real.log u ≤ f u := by
  intro ε hε
  set c := Real.exp Real.eulerMascheroniConstant / 2 - ε
  have hlogy : Tendsto (fun y : ℕ => Real.log y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (tendsto_gQ H_Mertens).eventually
    (lt_mem_nhds (by linarith : Real.exp Real.eulerMascheroniConstant / 2 - ε / 2 <
      Real.exp Real.eulerMascheroniConstant / 2))
  have hl := hlogy.eventually_ge_atTop (2 * |c| * Real.log 6 / ε)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hg.and (hl.and (eventually_ge_atTop 3)))
  refine ⟨3 * (Y + 3 : ℕ), fun u hu => ?_⟩
  have hu3 : (0 : ℝ) ≤ u / 3 := by
    have : (0 : ℝ) ≤ 3 * (Y + 3 : ℕ) := by positivity
    linarith
  set y := ⌊u / 3⌋₊
  have hyY : Y + 3 ≤ y := Nat.le_floor (by push_cast at hu ⊢; linarith)
  obtain ⟨hgy, hly, hy3⟩ := hY y (by omega)
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have hlogy0 : 0 < Real.log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hyu : 3 * (y : ℝ) ≤ u := by
    have : (y : ℝ) ≤ u / 3 := Nat.floor_le hu3
    linarith
  have huy : u < 3 * ((y : ℝ) + 1) := by
    have : u / 3 < (y : ℝ) + 1 := Nat.lt_floor_add_one (u / 3)
    linarith
  have hupos : 0 < u := by linarith
  -- f(u) ≥ g(y)
  have hfu : gQ y ≤ f u := by
    have h1 := f_ge_gQ f hf hbound hy3
    have hle := log_two_A0_Qy_le hy3
    have h0 : 0 ≤ Real.log (2 * A0 (Qy y)) := by
      have := one_le_A0 (Qy_squarefree y) (Qy_odd y) (one_lt_Qy hy3)
      exact Real.log_nonneg (by linarith)
    exact h1.trans (hf (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hupos.le) (by linarith))
  -- g(y) ≥ (e^γ/2 − ε/2) log y
  have hgy' : (Real.exp Real.eulerMascheroniConstant / 2 - ε / 2) * Real.log y ≤ gQ y := by
    rw [lt_div_iff₀ hlogy0] at hgy; exact hgy.le
  rcases le_or_gt c 0 with hc | hc
  · have : c * Real.log u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (Real.log_nonneg (by linarith))
    linarith [gQ_nonneg y]
  · have hlu : Real.log u ≤ Real.log y + Real.log 6 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      exact Real.log_le_log hupos (by linarith)
    have hc' : c * Real.log 6 ≤ ε / 2 * Real.log y := by
      rw [abs_of_pos hc] at hly
      rw [div_le_iff₀ hε] at hly
      linarith
    calc c * Real.log u ≤ c * (Real.log y + Real.log 6) := mul_le_mul_of_nonneg_left hlu hc.le
      _ ≤ (Real.exp Real.eulerMascheroniConstant / 2 - ε / 2) * Real.log y := by
          have e1 : Real.exp Real.eulerMascheroniConstant / 2 - ε / 2 = c + ε / 2 := by
            simp only [c]; ring
          rw [e1]
          have e2 : (c + ε / 2) * Real.log y = c * Real.log y + ε / 2 * Real.log y := by ring
          have e3 : c * (Real.log y + Real.log 6) = c * Real.log y + c * Real.log 6 := by ring
          linarith
      _ ≤ gQ y := hgy'
      _ ≤ f u := hfu

/-- **`cor:s5-monotone`**, in the signature of `PLAN.md` (with the Siegel–Walfisz hypothesis,
which is *not used*: see `cor_s5_monotone'`). -/
theorem cor_s5_monotone (_H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird)
    (f : ℝ → ℝ) (hf : Monotone f)
    (hbound : ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → Kdep.Kpar P N ≤ 2 → ∀ X : Finset ℝ,
      WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      (Real.exp Real.eulerMascheroniConstant / 2 - ε) * Real.log u ≤ f u :=
  cor_s5_monotone' H_Mertens f (hf.monotoneOn _) hbound

/-- **Last sentence of `thm:construction`.**  If `f` is non-decreasing (on `[0, ∞)`) and
`ℛ(𝒫*, A) ≤ A² K f(log A)` for all large `N`, all `𝒫*` with `K ≤ 3` and all `A` with
`1 ≤ A ≤ A₁(N)`, where `A₁(N) → ∞`, then `f(u) ≥ (e^γ/2 − o(1)) log u`.  Only Mertens' theorem
is assumed (PNT in APs for fixed moduli is Mathlib's). -/
theorem f_lower_bound' (H_Mertens : Hyp.MertensThird) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0))
    (A₁ : ℕ → ℝ) (hA₁ : Tendsto A₁ atTop atTop)
    (hbound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : Finset ℕ, Kdep.RamareSetting N P →
      Kdep.Kpar P N ≤ 3 → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ N → ∀ X : Finset ℝ, WellSpaced (1 / N) X →
      (∀ x ∈ X, IsCusp P A x) → (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      (Real.exp Real.eulerMascheroniConstant / 2 - ε) * Real.log u ≤ f u := by
  apply cor_s5_monotone' H_Mertens f hf
  intro B hB
  obtain ⟨N₀, hN₀⟩ := hbound
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hA₁.eventually_ge_atTop B)
  refine ⟨max N₀ N₁, fun N hN A hA1 hAB P hset hK X hX hc => ?_⟩
  exact hN₀ N (le_of_max_le_left hN) P hset (by linarith) A hA1
    (hAB.trans (hN₁ N (le_of_max_le_right hN))) X hX hc

theorem f_lower_bound (H_Mertens : Hyp.MertensThird) (f : ℝ → ℝ) (hf : Monotone f)
    (A₁ : ℕ → ℝ) (hA₁ : Tendsto A₁ atTop atTop)
    (hbound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : Finset ℕ, Kdep.RamareSetting N P →
      Kdep.Kpar P N ≤ 3 → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ N → ∀ X : Finset ℝ, WellSpaced (1 / N) X →
      (∀ x ∈ X, IsCusp P A x) → (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      (Real.exp Real.eulerMascheroniConstant / 2 - ε) * Real.log u ≤ f u :=
  f_lower_bound' H_Mertens f (hf.monotoneOn _) A₁ hA₁ hbound

end monotone

/-! ## Part I. `li(x) = x/log x + O(x/log² x)` -/

section li

lemma log_sq_le_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hss : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs
  have h1 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    rw [Real.log_sqrt hs.le, Real.log_sqrt (by linarith)]; ring
  have h2 := Real.log_le_sub_one_of_pos hss
  have h3 : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by linarith
  have h4 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt hs.le
  calc Real.log x ^ 2 ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 2 := by gcongr
    _ = 16 * Real.sqrt x := by rw [mul_pow, h4]; norm_num

lemma continuousOn_log_Icc {a b : ℝ} (ha : 0 < a) : ContinuousOn Real.log (Set.Icc a b) :=
  Real.continuousOn_log.mono fun t ht => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (lt_of_lt_of_le ha ht.1).ne'

lemma log_pos_of_mem {a b t : ℝ} (ha : 1 < a) (ht : t ∈ Set.Icc a b) : 0 < Real.log t :=
  Real.log_pos (lt_of_lt_of_le ha ht.1)

lemma intervalIntegrable_inv_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => 1 / Real.log t ^ 2) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuousOn_const.div ((continuousOn_log_Icc (by linarith)).pow 2)
    (fun t ht => (pow_pos (log_pos_of_mem ha ht) 2).ne')

lemma intervalIntegrable_dF {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (Real.log t - 1) / Real.log t ^ 2) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact ((continuousOn_log_Icc (by linarith)).sub continuousOn_const).div
    ((continuousOn_log_Icc (by linarith)).pow 2)
    (fun t ht => (pow_pos (log_pos_of_mem ha ht) 2).ne')

/-- `li(x) = x/log x − 2/log 2 + ∫₂ˣ dt/log² t` (integration by parts). -/
lemma li_eq {x : ℝ} (hx : 2 ≤ x) :
    Hyp.li x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => t / Real.log t) ((Real.log t - 1) / Real.log t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : Real.log t ≠ 0 := (log_pos_of_mem h12 ht).ne'
    have := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hl
    convert this using 1
    · rfl
    · simp only [id]
      field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_dF h12 hx)
  unfold Hyp.li
  have hsplit : ∫ t in (2 : ℝ)..x, 1 / Real.log t =
      ∫ t in (2 : ℝ)..x, ((Real.log t - 1) / Real.log t ^ 2 + 1 / Real.log t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have hl : Real.log t ≠ 0 := (log_pos_of_mem h12 ht).ne'
    simp only
    field_simp
    ring
  rw [hsplit, intervalIntegral.integral_add (intervalIntegrable_dF h12 hx)
    (intervalIntegrable_inv_log_sq h12 hx), hFTC]

/-- `∫_a^b dt/log² t ≤ (b − a)/log² a` for `1 < a ≤ b`. -/
lemma integral_inv_log_sq_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤ (b - a) / Real.log a ^ 2 := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_log_sq ha hab)
    (intervalIntegrable_const (c := 1 / Real.log a ^ 2)) (fun t ht => by
      have hlt : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      gcongr)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  calc ∫ t in a..b, 1 / Real.log t ^ 2 ≤ (b - a) * (1 / Real.log a ^ 2) := h
    _ = (b - a) / Real.log a ^ 2 := by ring

lemma integral_inv_log_sq_nonneg {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, 1 / Real.log t ^ 2 :=
  intervalIntegral.integral_nonneg hab (fun t _ => by positivity)

lemma one_div_log_two_sq_lt : 1 / Real.log 2 ^ 2 < 2.1 := by
  have := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- **`li(x) = x/log x + O(x/log² x)`** for `x ≥ 3` (constant `100`). -/
theorem li_asymp : ∃ c : ℝ, ∀ x : ℝ, 3 ≤ x →
    |Hyp.li x - x / Real.log x| ≤ c * x / Real.log x ^ 2 := by
  refine ⟨100, fun x hx => ?_⟩
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hLsq := log_sq_le_sqrt (x := x) (by linarith)
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  -- x / log² x ≥ √x / 16
  have hR : Real.sqrt x / 16 ≤ x / Real.log x ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hs1 : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  have hlog2 := Real.log_two_gt_d9
  have hF2 : 2 / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  set I := ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2
  have hI0 : 0 ≤ I := integral_inv_log_sq_nonneg (by linarith)
  have hIle : I ≤ 52 * (x / Real.log x ^ 2) := by
    by_cases hx4 : 4 ≤ x
    · have hs2 : 2 ≤ Real.sqrt x := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hx4
      have hsplit : I = (∫ t in (2 : ℝ)..Real.sqrt x, 1 / Real.log t ^ 2) +
          ∫ t in Real.sqrt x..x, 1 / Real.log t ^ 2 :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_inv_log_sq h12 hs2)
          (intervalIntegrable_inv_log_sq (by linarith) (by nlinarith))).symm
      have hI1 := integral_inv_log_sq_le h12 hs2
      have hI2 := integral_inv_log_sq_le (a := Real.sqrt x) (b := x) (by linarith) (by nlinarith)
      have hls : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
      rw [hls] at hI2
      have hI1' : (Real.sqrt x - 2) / Real.log 2 ^ 2 ≤ 2.1 * Real.sqrt x := by
        have := one_div_log_two_sq_lt
        calc (Real.sqrt x - 2) / Real.log 2 ^ 2 = (Real.sqrt x - 2) * (1 / Real.log 2 ^ 2) := by
              ring
          _ ≤ Real.sqrt x * 2.1 := by
              apply mul_le_mul (by linarith) this.le (by positivity) (by linarith)
          _ = 2.1 * Real.sqrt x := by ring
      have hI2' : (x - Real.sqrt x) / (Real.log x / 2) ^ 2 ≤ 4 * (x / Real.log x ^ 2) := by
        rw [div_pow, div_div_eq_mul_div]
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      rw [hsplit]
      nlinarith
    · push Not at hx4
      have := integral_inv_log_sq_le h12 (by linarith : (2 : ℝ) ≤ x)
      have h21 := one_div_log_two_sq_lt
      have : I ≤ 2 * 2.1 := by
        calc I ≤ (x - 2) / Real.log 2 ^ 2 := this
          _ = (x - 2) * (1 / Real.log 2 ^ 2) := by ring
          _ ≤ 2 * 2.1 := by apply mul_le_mul (by linarith) h21.le (by positivity) (by norm_num)
      have : (1 : ℝ) ≤ x / Real.log x ^ 2 := by
        have hl4 : Real.log x ≤ Real.log 4 := Real.log_le_log (by linarith) hx4.le
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9
        have hlx : Real.log x < 1.39 := by linarith
        rw [le_div_iff₀ (by positivity), one_mul]
        nlinarith
      nlinarith
  rw [li_eq (by linarith)]
  have e : x / Real.log x - 2 / Real.log 2 + I - x / Real.log x = I - 2 / Real.log 2 := by ring
  rw [e, mul_div_assoc]
  have h2pos : 0 < 2 / Real.log 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end li

/-! ## Part J. Theorem 1.6 uniformly in `m₁ ≤ (log N)^C` (conditional on Siegel–Walfisz) -/

section uniform

/-- `(log x)^R (√x + 1)/x → 0`. -/
lemma tendsto_logpow_sqrt_div (R : ℝ) :
    Tendsto (fun x : ℝ => Real.log x ^ R * (Real.sqrt x + 1) / x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop R (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have := Real.log_nonneg hx
    have : 0 ≤ Real.log x ^ R := Real.rpow_nonneg this R
    have : (0 : ℝ) < x := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hL := Real.log_nonneg hx
    have hs1 : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; exact hx
    have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    have hxs : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    rw [hxs]
    have hR : 0 ≤ Real.log x ^ R := Real.rpow_nonneg hL R
    rw [div_le_iff₀ (by linarith)]
    calc Real.log x ^ R * (Real.sqrt x + 1) ≤ Real.log x ^ R * (2 * Real.sqrt x) := by
          apply mul_le_mul_of_nonneg_left _ hR; linarith
      _ = 2 * (Real.log x ^ R / Real.sqrt x) * (Real.sqrt x * Real.sqrt x) := by
          field_simp
      _ = 2 * (Real.log x ^ R / Real.sqrt x) * x := by rw [hsx]

/-- The Siegel–Walfisz bound in the shape used below (exponent `n`, constant `C₁ ≥ 0`). -/
def SWBound (C C₁ : ℝ) (n : ℕ) : Prop :=
  ∀ x : ℝ, 3 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ C → Nat.Coprime a q →
    |(Hyp.primeCountAP x q a : ℝ) - Hyp.li x / Nat.totient q| ≤ C₁ * x / Real.log x ^ (n : ℝ)

lemma exists_SWBound (H_SW : Hyp.SiegelWalfisz) {C : ℝ} (hC : 0 < C) (n : ℕ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ SWBound C C₁ n := by
  obtain ⟨C₀, h⟩ := H_SW C n hC
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx q a hq hqB ha => (h x hx q a hq hqB ha).trans ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have : 0 < Real.log x ^ (n : ℝ) := Real.rpow_pos_of_pos hL _
  apply div_le_div_of_nonneg_right _ this.le
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

variable {m₁ : ℕ} [NeZero m₁]

/-- The error `E_N = C₁ N/(log N)^n + √N + 1` bounds `|π*(v) − li(N)/φ(m₁)|` for each `v ∈ V`. -/
lemma cnt_close {C C₁ : ℝ} {n : ℕ} (hB : SWBound C C₁ n) {N : ℕ} (hN : 3 ≤ N)
    (hm : (m₁ : ℝ) ≤ Real.log N ^ C) {v : ZMod m₁} (hv : v ∈ GaussFlat.Ujac m₁) :
    |(cnt m₁ N v : ℝ) - Hyp.li N / Nat.totient m₁| ≤
      C₁ * N / Real.log N ^ (n : ℝ) + (Real.sqrt N + 1) := by
  have hcop : v.val.Coprime m₁ :=
    (GaussFlat.isUnit_iff_coprime_val v).mp (isUnit_of_mem_Ujac hv)
  have h1 := hB N (by exact_mod_cast hN) m₁ v.val (NeZero.pos m₁) hm hcop
  rw [cnt_eq_cntAP hv]
  have ha : (cntAP m₁ v.val N : ℝ) ≤ Hyp.primeCountAP N m₁ v.val := by
    exact_mod_cast cntAP_le m₁ v.val N
  have hb : (Hyp.primeCountAP N m₁ v.val : ℝ) ≤ cntAP m₁ v.val N + ((Nat.sqrt N : ℝ) + 1) := by
    exact_mod_cast primeCountAP_le m₁ v.val N
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have h2 : |(cntAP m₁ v.val N : ℝ) - Hyp.primeCountAP N m₁ v.val| ≤ Real.sqrt N + 1 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  calc |(cntAP m₁ v.val N : ℝ) - Hyp.li N / Nat.totient m₁|
      ≤ |(cntAP m₁ v.val N : ℝ) - Hyp.primeCountAP N m₁ v.val| +
        |(Hyp.primeCountAP N m₁ v.val : ℝ) - Hyp.li N / Nat.totient m₁| := abs_sub_le _ _ _
    _ ≤ (Real.sqrt N + 1) + C₁ * N / Real.log N ^ (n : ℝ) := add_le_add h2 h1
    _ = _ := by ring

lemma card_close {E : ℝ} (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) {N : ℕ}
    (hE : ∀ v ∈ GaussFlat.Ujac m₁, |(cnt m₁ N v : ℝ) - Hyp.li N / Nat.totient m₁| ≤ E) :
    |((Pjac m₁ N).card : ℝ) - Hyp.li N / 2| ≤ (GaussFlat.Ujac m₁).card * E := by
  have hV := card_Ujac_real hsq hodd h1
  have hφ := totient_pos_real h1
  have e : ((Pjac m₁ N).card : ℝ) - Hyp.li N / 2 =
      ∑ v ∈ GaussFlat.Ujac m₁, ((cnt m₁ N v : ℝ) - Hyp.li N / Nat.totient m₁) := by
    rw [Finset.sum_sub_distrib, sum_cnt, Finset.sum_const, nsmul_eq_mul, hV]
    field_simp
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ v ∈ GaussFlat.Ujac m₁, |(cnt m₁ N v : ℝ) - Hyp.li N / Nat.totient m₁|
      ≤ ∑ _v ∈ GaussFlat.Ujac m₁, E := Finset.sum_le_sum hE
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma Dev_le {E : ℝ} (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) {N : ℕ}
    (hE : ∀ v ∈ GaussFlat.Ujac m₁, |(cnt m₁ N v : ℝ) - Hyp.li N / Nat.totient m₁| ≤ E) :
    Dev m₁ N ≤ 2 * (GaussFlat.Ujac m₁).card * E := by
  have hV := card_Ujac_real hsq hodd h1
  have hφ := totient_pos_real h1
  have hVpos : (0 : ℝ) < (GaussFlat.Ujac m₁).card := by rw [hV]; positivity
  have hc := card_close hsq hodd h1 hE
  have hterm : ∀ v ∈ GaussFlat.Ujac m₁,
      |(cnt m₁ N v : ℝ) - ((Pjac m₁ N).card : ℝ) / (GaussFlat.Ujac m₁).card| ≤ 2 * E := by
    intro v hv
    have e : (cnt m₁ N v : ℝ) - ((Pjac m₁ N).card : ℝ) / (GaussFlat.Ujac m₁).card =
        ((cnt m₁ N v : ℝ) - Hyp.li N / Nat.totient m₁) -
          (((Pjac m₁ N).card : ℝ) - Hyp.li N / 2) / (GaussFlat.Ujac m₁).card := by
      rw [hV]; field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h2 : |(((Pjac m₁ N).card : ℝ) - Hyp.li N / 2) / (GaussFlat.Ujac m₁).card| ≤ E := by
      rw [abs_div, abs_of_pos hVpos, div_le_iff₀ hVpos, mul_comm]; exact hc
    linarith [hE v hv]
  unfold Dev
  calc ∑ v ∈ GaussFlat.Ujac m₁,
        |(cnt m₁ N v : ℝ) - ((Pjac m₁ N).card : ℝ) / (GaussFlat.Ujac m₁).card|
      ≤ ∑ _v ∈ GaussFlat.Ujac m₁, 2 * E := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

omit [NeZero m₁] in
lemma card_Ujac_le (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) [NeZero m₁] :
    ((GaussFlat.Ujac m₁).card : ℝ) ≤ m₁ / 2 := by
  rw [card_Ujac_real hsq hodd h1]
  have : (Nat.totient m₁ : ℝ) ≤ m₁ := by exact_mod_cast Nat.totient_le m₁
  linarith

end uniform

/-! ### The uniform estimates -/

section uniform2

lemma aux_eq_core {Q E C₁ L N Ln s : ℝ} (hE : E = C₁ * N / Ln + (s + 1)) (hN : 0 < N)
    (hL : 0 < L) (hLn : 0 < Ln) :
    2 * Q * (Q * E) / (N / (4 * L)) = 8 * C₁ * (Q ^ 2 * L / Ln) + 8 * (Q ^ 2 * L * (s + 1) / N) := by
  subst hE; field_simp; ring

/-- **Uniform core estimate** (Siegel–Walfisz + `li(x) = x/log x + O(x/log² x)`): there are
constants `C₁, C₂ ≥ 0` and a threshold `X₀` such that for `N ≥ X₀` and every odd squarefree
`1 < m₁ ≤ (log N)^C`:
* `| |𝒫*| log N/N − 1/2 | ≤ C₂/log N`;
* `|𝒫*| ≥ N/(4 log N)`;
* `A₀(m₁) · Dev/|𝒫*| ≤ 8C₁/log N + 8 (log N)^{2C+1}(√N + 1)/N`;
* `2m₁ ≤ N`, `|𝒫*| ≥ 2`, `N ≥ 5`. -/
theorem uniform_core (H_SW : Hyp.SiegelWalfisz) {C : ℝ} (hC : 0 < C) :
    ∃ C₁ C₂ X₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ N : ℕ, X₀ ≤ N → ∀ (m₁ : ℕ) [NeZero m₁], 1 < m₁ →
      Odd m₁ → Squarefree m₁ → (m₁ : ℝ) ≤ Real.log N ^ C →
      |((Pjac m₁ N).card : ℝ) * Real.log N / N - 1 / 2| ≤ C₂ / Real.log N ∧
      (N : ℝ) / (4 * Real.log N) ≤ (Pjac m₁ N).card ∧
      A0 m₁ * tdev m₁ N ≤ 8 * C₁ / Real.log N +
        8 * (Real.log N ^ (2 * C + 1) * (Real.sqrt N + 1) / N) ∧
      2 * m₁ ≤ N ∧ 2 ≤ (Pjac m₁ N).card ∧ 5 ≤ N := by
  set n : ℕ := ⌈2 * C⌉₊ + 2 with hn
  have hn2 : 2 * C + 2 ≤ (n : ℝ) := by
    have := Nat.le_ceil (2 * C); simp only [hn]; push_cast; linarith
  obtain ⟨C₁, hC₁, hB⟩ := exists_SWBound H_SW hC n
  obtain ⟨c₀, hc₀⟩ := li_asymp
  set cl := |c₀|
  have hli : ∀ x : ℝ, 3 ≤ x → |Hyp.li x - x / Real.log x| ≤ cl * x / Real.log x ^ 2 := by
    intro x hx
    refine (hc₀ x hx).trans ?_
    have : 0 < Real.log x := Real.log_pos (by linarith)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  set C₂ := (C₁ + 1 + cl) / 2 with hC₂
  have hC₂0 : 0 ≤ C₂ := by have := abs_nonneg c₀; positivity
  have hR2 := (tendsto_logpow_sqrt_div (C + 2)).eventually (ge_mem_nhds zero_lt_one)
  have hR4 := (tendsto_logpow_sqrt_div C).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hR5 := (tendsto_logpow_sqrt_div 1).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hR3 := Real.tendsto_log_atTop.eventually_ge_atTop (4 * C₂)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hR2.and (hR4.and (hR5.and (hR3.and (eventually_ge_atTop (5 : ℝ))))))
  refine ⟨C₁, C₂, X₀, hC₁, hC₂0, fun N hN m₁ _ h1 hodd hsq hm => ?_⟩
  obtain ⟨hr2, hr4, hr5, hr3, hr6⟩ := hX₀ N hN
  -- notation
  have hx5 : (5 : ℝ) ≤ N := hr6
  have hxpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hxpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < Real.log N := by linarith
  set L := Real.log N with hL
  set Q := L ^ C with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hL1.le hC.le
  have hsx : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  -- rpow identities
  have hLC2 : L ^ (C + 2) = Q * L ^ 2 := by
    rw [Real.rpow_add hLpos, Real.rpow_two]
  have hL2C2 : L ^ (2 * C + 2) = Q ^ 2 * L ^ 2 := by
    rw [Real.rpow_add hLpos, Real.rpow_two, show 2 * C = C + C by ring,
      Real.rpow_add hLpos]; ring
  have hL2C1 : L ^ (2 * C + 1) = Q ^ 2 * L := by
    rw [Real.rpow_add hLpos, Real.rpow_one, show 2 * C = C + C by ring,
      Real.rpow_add hLpos]; ring
  have hLn1 : Q * L ^ 2 ≤ L ^ (n : ℝ) := by
    rw [← hLC2]; exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hLn2 : Q ^ 2 * L ^ 2 ≤ L ^ (n : ℝ) := by
    rw [← hL2C2]; exact Real.rpow_le_rpow_of_exponent_le hL1.le hn2
  have hLnpos : 0 < L ^ (n : ℝ) := Real.rpow_pos_of_pos hLpos _
  -- consequences of the thresholds
  rw [hLC2] at hr2
  have hr2' : Q * L ^ 2 * (Real.sqrt N + 1) ≤ N := by
    rw [div_le_iff₀ hxpos, one_mul] at hr2; exact hr2
  have hr4' : 2 * Q ≤ N := by
    rw [div_le_iff₀ hxpos] at hr4
    have : Q ≤ Q * (Real.sqrt N + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith
  have hr5' : 8 * L ≤ N := by
    rw [Real.rpow_one, div_le_iff₀ hxpos] at hr5
    have : L ≤ L * (Real.sqrt N + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith
  -- the class counts
  set E := C₁ * N / L ^ (n : ℝ) + (Real.sqrt N + 1) with hE_def
  have hE : ∀ v ∈ GaussFlat.Ujac m₁, |(cnt m₁ N v : ℝ) - Hyp.li N / Nat.totient m₁| ≤ E :=
    fun v hv => cnt_close hB (by exact_mod_cast (show (3 : ℝ) ≤ N by linarith)) hm hv
  have hV := card_Ujac_le hsq hodd h1
  have hVQ : ((GaussFlat.Ujac m₁).card : ℝ) ≤ Q / 2 := by linarith
  have hE0 : 0 ≤ E := by positivity
  have hcard := card_close hsq hodd h1 hE
  have hQE : Q * E ≤ (C₁ + 1) * N / L ^ 2 := by
    have h1' : Q * (C₁ * N / L ^ (n : ℝ)) ≤ C₁ * N / L ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hLnpos (by positivity)]
      have := mul_le_mul_of_nonneg_left hLn1 (show 0 ≤ C₁ * N by positivity)
      nlinarith
    have h2' : Q * (Real.sqrt N + 1) ≤ N / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc Q * E = Q * (C₁ * N / L ^ (n : ℝ)) + Q * (Real.sqrt N + 1) := by rw [hE_def]; ring
      _ ≤ C₁ * N / L ^ 2 + N / L ^ 2 := add_le_add h1' h2'
      _ = (C₁ + 1) * N / L ^ 2 := by ring
  have hcard2 : |((Pjac m₁ N).card : ℝ) - N / (2 * L)| ≤ C₂ * N / L ^ 2 := by
    have hl := hli N (by linarith)
    have e : ((Pjac m₁ N).card : ℝ) - N / (2 * L) =
        (((Pjac m₁ N).card : ℝ) - Hyp.li N / 2) + (Hyp.li N - N / L) / 2 := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have : ((GaussFlat.Ujac m₁).card : ℝ) * E ≤ Q / 2 * E := mul_le_mul_of_nonneg_right hVQ hE0
    rw [hC₂]
    have hx : (C₁ + 1 + cl) / 2 * N / L ^ 2 =
        (C₁ + 1) * N / L ^ 2 / 2 + cl * N / L ^ 2 / 2 := by ring
    rw [hx]
    have : Q / 2 * E = Q * E / 2 := by ring
    linarith
  -- (a)
  have ha : |((Pjac m₁ N).card : ℝ) * L / N - 1 / 2| ≤ C₂ / L := by
    have e : ((Pjac m₁ N).card : ℝ) * L / N - 1 / 2 =
        (((Pjac m₁ N).card : ℝ) - N / (2 * L)) * (L / N) := by field_simp
    rw [e, abs_mul, abs_of_pos (div_pos hLpos hxpos)]
    calc |((Pjac m₁ N).card : ℝ) - N / (2 * L)| * (L / N) ≤ C₂ * N / L ^ 2 * (L / N) :=
          mul_le_mul_of_nonneg_right hcard2 (by positivity)
      _ = C₂ / L := by field_simp
  -- (b)
  have hu : 1 / 4 ≤ ((Pjac m₁ N).card : ℝ) * L / N := by
    have h4 : C₂ / L ≤ 1 / 4 := by rw [div_le_iff₀ hLpos]; linarith
    have := (abs_le.mp ha).1
    linarith
  have hb : (N : ℝ) / (4 * L) ≤ (Pjac m₁ N).card := by
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ hxpos] at hu
    linarith
  have hPpos : (0 : ℝ) < (Pjac m₁ N).card := lt_of_lt_of_le (by positivity) hb
  -- (c)
  have hA0 : A0 m₁ ≤ 2 * Q := by
    have h := A0_le_sqrt_add_one h1
    have hsm : Real.sqrt m₁ ≤ Real.sqrt Q := Real.sqrt_le_sqrt hm
    have hsQ : Real.sqrt Q ≤ Q := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hDev : Dev m₁ N ≤ Q * E := by
    have := Dev_le hsq hodd h1 hE
    have h2V : 2 * ((GaussFlat.Ujac m₁).card : ℝ) ≤ Q := by linarith
    calc Dev m₁ N ≤ 2 * ((GaussFlat.Ujac m₁).card : ℝ) * E := this
      _ ≤ Q * E := mul_le_mul_of_nonneg_right h2V hE0
  have hc : A0 m₁ * tdev m₁ N ≤ 8 * C₁ / L + 8 * (L ^ (2 * C + 1) * (Real.sqrt N + 1) / N) := by
    have hA0pos := A0_pos h1
    unfold tdev
    have step1 : A0 m₁ * (Dev m₁ N / (Pjac m₁ N).card) ≤ 2 * Q * (Q * E) / (N / (4 * L)) := by
      rw [mul_div_assoc']
      apply div_le_div₀ (by positivity) (mul_le_mul hA0 hDev (Dev_nonneg N) (by positivity))
        (by positivity) hb
    calc A0 m₁ * (Dev m₁ N / (Pjac m₁ N).card) ≤ 2 * Q * (Q * E) / (N / (4 * L)) := step1
      _ = 8 * C₁ * (Q ^ 2 * L / L ^ (n : ℝ)) + 8 * (Q ^ 2 * L * (Real.sqrt N + 1) / N) :=
          aux_eq_core hE_def hxpos hLpos hLnpos
      _ ≤ _ := by
          have hQL : Q ^ 2 * L / L ^ (n : ℝ) ≤ 1 / L := by
            rw [div_le_div_iff₀ hLnpos hLpos]
            calc Q ^ 2 * L * L = Q ^ 2 * L ^ 2 := by ring
              _ ≤ L ^ (n : ℝ) := hLn2
              _ = 1 * L ^ (n : ℝ) := (one_mul _).symm
          rw [hL2C1]
          have := mul_le_mul_of_nonneg_left hQL (show 0 ≤ 8 * C₁ by positivity)
          have e : 8 * C₁ * (1 / L) = 8 * C₁ / L := by ring
          linarith
  refine ⟨ha, hb, hc, ?_, ?_, ?_⟩
  · have : (2 * m₁ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  · have : (2 : ℝ) ≤ (Pjac m₁ N).card := by
      refine le_trans ?_ hb
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast this
  · exact_mod_cast hr6

end uniform2

/-! ### Theorem 1.6 (i)–(iii) and the ratio, uniformly in `m₁ ≤ (log N)^C` -/

section uniform3

lemma K_close {P N L C₂ : ℝ} (hN : 0 < N) (hL : 0 < L) (ha : |P * L / N - 1 / 2| ≤ C₂ / L)
    (hu : 1 / 4 ≤ P * L / N) : |N / (P * L) - 2| ≤ 8 * C₂ / L := by
  set u := P * L / N with hu_def
  have hupos : 0 < u := by linarith
  have hP : 0 < P := by
    by_contra h
    push Not at h
    have : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hL.le) hN.le
    linarith
  have e : N / (P * L) - 2 = -2 * (u - 1 / 2) / u := by
    rw [hu_def]; field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hupos]
  rw [div_le_iff₀ hupos]
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  have hC : 0 ≤ C₂ / L := le_trans (abs_nonneg _) ha
  have : 8 * C₂ / L = 8 * (C₂ / L) := by ring
  rw [this]
  nlinarith

/-- **`thm:construction`(i)** (uniform form, conditional on Siegel–Walfisz):
`K = 2 + O(1/log N)` uniformly for odd squarefree `1 < m₁ ≤ (log N)^C`. -/
theorem K_uniform (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    ∃ c N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ → Squarefree m₁ →
      (m₁ : ℝ) ≤ Real.log N ^ C → |Kdep.Kpar (Pjac m₁ N) N - 2| ≤ c / Real.log N := by
  obtain ⟨C₁, C₂, X₀, hC₁, hC₂, hcore⟩ := uniform_core H_SW hC
  refine ⟨8 * C₂, X₀, fun N hN m₁ h1 hodd hsq hm => ?_⟩
  have : NeZero m₁ := ⟨by omega⟩
  obtain ⟨ha, hb, -, -, -, hN5⟩ := hcore N hN m₁ h1 hodd hsq hm
  have hxpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hu : 1 / 4 ≤ ((Pjac m₁ N).card : ℝ) * Real.log N / N := by
    rw [le_div_iff₀ hxpos]
    rw [div_le_iff₀ (by positivity)] at hb
    linarith
  exact K_close hxpos hL ha hu

/-- Internal form of `thm:construction`(ii)–(iii), uniform, with `ε_N ≥ 0`. -/
theorem cusps_uniform_aux (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ N, 0 ≤ ε N) ∧ ∀ᶠ N : ℕ in atTop,
      ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ → Squarefree m₁ → (m₁ : ℝ) ≤ Real.log N ^ C →
        Kdep.RamareSetting N (Pjac m₁ N) ∧ 2 * m₁ ≤ N ∧
        ∀ x ∈ cuspPts m₁, IsCusp (Pjac m₁ N) (A0 m₁ * (1 + ε N)) x := by
  obtain ⟨C₁, C₂, X₀, hC₁, hC₂, hcore⟩ := uniform_core H_SW hC
  set δ : ℕ → ℝ := fun N => 8 * C₁ / Real.log N +
    8 * (Real.log N ^ (2 * C + 1) * (Real.sqrt N + 1) / N) with hδ_def
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 8 * C₁ / Real.log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := ((tendsto_logpow_sqrt_div (2 * C + 1)).comp tendsto_natCast_atTop_atTop).const_mul 8
    rw [mul_zero] at h2
    have := h1.add h2
    rw [add_zero] at this
    exact this
  have hδ0 : ∀ N : ℕ, 0 ≤ δ N := by
    intro N
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have : 0 ≤ Real.log N ^ (2 * C + 1) := Real.rpow_nonneg hlog _
    simp only [hδ_def]
    positivity
  refine ⟨fun N => 2 * δ N, ?_, fun N => by have := hδ0 N; positivity, ?_⟩
  · have := hδ.const_mul 2; rwa [mul_zero] at this
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop X₀,
    hδ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN hδN
  intro m₁ h1 hodd hsq hm
  have : NeZero m₁ := ⟨by omega⟩
  obtain ⟨-, -, hc, hm2, hP2, hN5⟩ := hcore N hN m₁ h1 hodd hsq hm
  refine ⟨ramareSetting_Pjac hP2, hm2, fun x hx => ?_⟩
  have hA0 := A0_pos h1
  have hb := norm_T_cusp_ge hsq hodd h1 hN5 (subset_refl _) hx
  simp only [sub_self, mul_zero, add_zero] at hb
  have hPpos : (0 : ℝ) < (Pjac m₁ N).card := by exact_mod_cast (by omega : 0 < (Pjac m₁ N).card)
  have hc' : A0 m₁ * tdev m₁ N ≤ δ N := hc
  have hDev : Dev m₁ N ≤ (Pjac m₁ N).card * (δ N / A0 m₁) := by
    have h' : tdev m₁ N ≤ δ N / A0 m₁ := by rw [le_div_iff₀ hA0, mul_comm]; exact hc'
    unfold tdev at h'
    rw [div_le_iff₀ hPpos] at h'
    linarith
  have := isCusp_of_ge (P := Pjac m₁ N) (x := x) hA0 (div_nonneg (hδ0 N) hA0.le)
    (by rw [mul_div_cancel₀ _ hA0.ne']; exact hδN) (by linarith)
  convert this using 2
  field_simp

/-- **`thm:construction`(ii) and (iii)** (uniform form, conditional on Siegel–Walfisz): there is
`ε_N → 0` such that, for all large `N` and all odd squarefree `1 < m₁ ≤ (log N)^C`, `𝒫*` is in
Ramaré's setting, `2m₁ ≤ N` (so the `1/(2m₁)`-spaced cusp points are `1/N`-well spaced), and all
`2φ(m₁)` points `c/m₁`, `c/m₁ + 1/2` are `A₀(m₁)(1 + ε_N)`-cusps. -/
theorem cusps_uniform (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop, ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ →
      Squarefree m₁ → (m₁ : ℝ) ≤ Real.log N ^ C →
        Kdep.RamareSetting N (Pjac m₁ N) ∧ 2 * m₁ ≤ N ∧
        ∀ x ∈ cuspPts m₁, IsCusp (Pjac m₁ N) (A0 m₁ * (1 + ε N)) x := by
  obtain ⟨ε, hε, -, hev⟩ := cusps_uniform_aux H_SW C hC
  exact ⟨ε, hε, hev⟩

lemma ratio_step {g K c L e : ℝ} (hg : 0 ≤ g) (hK : 0 < K) (he : 0 < 1 + e) (hL : 0 < L)
    (hc : 0 ≤ c) (hKc : K ≤ 2 + c / L) :
    (1 - (1 - 1 / ((1 + e) ^ 2 * (1 + c / (2 * L))))) * g ≤ g * (2 / ((1 + e) ^ 2 * K)) := by
  have hb : 0 < 1 + c / (2 * L) := by positivity
  rw [sub_sub_cancel, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : K ≤ 2 * (1 + c / (2 * L)) := by
    have e2 : 2 * (1 + c / (2 * L)) = 2 + c / L := by field_simp
    linarith
  have h2 : 0 < (1 + e) ^ 2 := by positivity
  nlinarith

/-- **`thm:construction`, ratio** (uniform form, conditional on Siegel–Walfisz).  With
`A = A₀(m₁)(1 + ε_N)`: `|X|/(A²K) ≥ (1 − ε'_N)(√m₁ − 1)²/φ(m₁)`, where `ε_N, ε'_N → 0`
uniformly for `m₁ ≤ (log N)^C`.

Deviation from `PLAN.md`: the paper's two `o(1)` terms are two (possibly different) functions
`ε` and `ε'`.  With a *single* function the statement would force
`(1 − ε)(1 + ε)² K ≤ 2`, i.e. a margin `K ≤ 2 − (≍ ε)`, which needs the second-order term of
`li`; the paper does not claim this. -/
theorem ratio_uniform (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    ∃ ε ε' : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ Tendsto ε' atTop (𝓝 0) ∧ (∀ N, 0 ≤ ε N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ → Squarefree m₁ →
        (m₁ : ℝ) ≤ Real.log N ^ C →
        ∃ X : Finset ℝ, X.card = 2 * Nat.totient m₁ ∧ WellSpaced (1 / N) X ∧
          (∀ x ∈ X, IsCusp (Pjac m₁ N) (A0 m₁ * (1 + ε N)) x) ∧
          (1 - ε' N) * ((Real.sqrt m₁ - 1) ^ 2 / Nat.totient m₁) ≤
            X.card / ((A0 m₁ * (1 + ε N)) ^ 2 * Kdep.Kpar (Pjac m₁ N) N) := by
  obtain ⟨ε, hε, hε0, hev⟩ := cusps_uniform_aux H_SW C hC
  obtain ⟨c, N₀, hK⟩ := K_uniform H_SW C hC
  set c' := max c 0
  set ε' : ℕ → ℝ := fun N => 1 - 1 / ((1 + ε N) ^ 2 * (1 + c' / (2 * Real.log N)))
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => c' / (2 * Real.log N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hlog.const_mul_atTop (by norm_num))
    have h2 : Tendsto (fun N : ℕ => (1 + ε N) ^ 2 * (1 + c' / (2 * Real.log N))) atTop
        (𝓝 ((1 + 0) ^ 2 * (1 + 0))) :=
      ((tendsto_const_nhds.add hε).pow 2).mul (tendsto_const_nhds.add h1)
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h2.inv₀ (by norm_num))
    simp only [add_zero, one_pow, mul_one, inv_one, sub_self] at h3
    refine h3.congr (fun N => ?_)
    simp only [ε', one_div]
  refine ⟨ε, ε', hε, hε', hε0, ?_⟩
  filter_upwards [hev, tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀,
    eventually_ge_atTop 2] with N hN hN0 hN2
  intro m₁ h1 hodd hsq hm
  obtain ⟨hset, hm2, hcusp⟩ := hN m₁ h1 hodd hsq hm
  refine ⟨cuspPts m₁, card_cuspPts hodd, wellSpaced_cuspPts_N hodd hm2, hcusp, ?_⟩
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hKb := hK N hN0 m₁ h1 hodd hsq hm
  have hKc : Kdep.Kpar (Pjac m₁ N) N ≤ 2 + c' / Real.log N := by
    have := (abs_le.mp hKb).2
    have : c / Real.log N ≤ c' / Real.log N :=
      div_le_div_of_nonneg_right (le_max_left _ _) hL.le
    linarith
  have hKpos : 0 < Kdep.Kpar (Pjac m₁ N) N := by
    unfold Kdep.Kpar
    have : (2 : ℝ) ≤ (Pjac m₁ N).card := by exact_mod_cast hset.1
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hA0 := A0_pos h1
  have hφ := totient_pos_real h1
  have hg : (Real.sqrt m₁ - 1) ^ 2 / (Nat.totient m₁ : ℝ) = (Nat.totient m₁ : ℝ) / A0 m₁ ^ 2 :=
    (totient_div_A0_sq h1).symm
  have hstep := ratio_step (g := (Nat.totient m₁ : ℝ) / A0 m₁ ^ 2) (by positivity) hKpos
    (by linarith [hε0 N] : 0 < 1 + ε N) hL (le_max_right c 0) hKc
  rw [hg, card_cuspPts hodd]
  refine le_of_le_of_eq hstep ?_
  push_cast
  field_simp

end uniform3

/-! ### The case `m₁ = Q_y` (Step 7) -/

section ratioQy

/-- If `p ∣ m` (`m` odd squarefree, `p` prime) then `A₀(m) ≥ (p − 1)/√p`. -/
lemma A0_ge_of_prime_dvd {m p : ℕ} (hsq : Squarefree m) (hodd : Odd m) (h1 : 1 < m)
    (hp : p.Prime) (hpm : p ∣ m) : ((p : ℝ) - 1) / Real.sqrt p ≤ A0 m := by
  obtain ⟨k, rfl⟩ := hpm
  have hk0 : k ≠ 0 := by rintro rfl; simp at h1
  have hcop : Nat.Coprime p k := Nat.coprime_of_squarefree_mul hsq
  have hk := sqrt_le_totient k (Squarefree.of_mul_right hsq) (Nat.odd_mul.mp hodd).2
  have hm1 : (1 : ℝ) < (p * k : ℕ) := by exact_mod_cast h1
  have hs1 : 0 < Real.sqrt (p * k : ℕ) - 1 := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hm1; linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hk0)
  have hφ : (Nat.totient (p * k) : ℝ) = ((p : ℝ) - 1) * Nat.totient k := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hsm : Real.sqrt (p * k : ℕ) = Real.sqrt p * Real.sqrt k := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    linarith
  unfold A0
  rw [hφ, div_le_div_iff₀ hsp hs1, hsm]
  have : ((p : ℝ) - 1) * (Real.sqrt p * Real.sqrt k - 1) ≤ ((p : ℝ) - 1) * Real.sqrt k * Real.sqrt p := by
    nlinarith
  calc ((p : ℝ) - 1) * (Real.sqrt p * Real.sqrt k - 1)
      ≤ ((p : ℝ) - 1) * Real.sqrt k * Real.sqrt p := this
    _ ≤ ((p : ℝ) - 1) * Nat.totient k * Real.sqrt p := by
        apply mul_le_mul_of_nonneg_right _ hsp.le
        exact mul_le_mul_of_nonneg_left hk hp1

lemma three_le_A0_Qy {y : ℕ} (hy : 11 ≤ y) : 3 ≤ A0 (Qy y) := by
  have h11 : (11 : ℕ).Prime := by norm_num
  have hdvd : 11 ∣ Qy y := Finset.dvd_prod_of_mem _ (mem_Qy_set.mpr ⟨hy, h11, by norm_num⟩)
  have h := A0_ge_of_prime_dvd (Qy_squarefree y) (Qy_odd y) (one_lt_Qy (by omega)) h11 hdvd
  refine le_trans ?_ h
  have hs : 0 < Real.sqrt (11 : ℕ) := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hs]
  have hsq : Real.sqrt (11 : ℕ) ^ 2 = 11 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  push_cast at hsq ⊢
  nlinarith

/-- **Step 7 of `thm:construction`, uniform form** (Siegel–Walfisz + Mertens): there is
`ε₁(N) ≥ 0` with `ε₁(N) → 0` such that, with the cusp level fixed to `A = A₀(Q_y)(1 + ε₁(N))`
(the level of `ratio_uniform`, so `A ≥ A₀(Q_y) ≥ 3`): for every `ε > 0`, all large `y` and all
`N ≥ N₀` with `Q_y ≤ (log N)^C`, the `2φ(Q_y)` points of `cuspPts (Q_y)` form a `1/N`-well spaced
set `X` of `A`-cusps of `𝒫* = Pjac (Q_y) N` with `|X|/(A²K) ≥ (e^γ/2 − ε) log log A`.

(Corrected statement.  An earlier version only asked for *some* `A ≥ 1` and *some* `X`, which made
the statement vacuous: `A = 1`, `X = ∅` satisfy it because `log (log 1) = 0`.  Here `A` is the
construction's level and `|X| = 2φ(Q_y)` is fixed.) -/
theorem ratio_Qy (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird) (C : ℝ)
    (hC : 0 < C) :
    ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧ (∀ N, 0 ≤ ε₁ N) ∧
    ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℕ, ∃ N₀ : ℝ, ∀ y : ℕ, y₀ ≤ y → ∀ N : ℕ, N₀ ≤ N →
      (Qy y : ℝ) ≤ Real.log N ^ C →
      3 ≤ A0 (Qy y) * (1 + ε₁ N) ∧
      ∃ X : Finset ℝ, X.card = 2 * Nat.totient (Qy y) ∧ WellSpaced (1 / N) X ∧
        (∀ x ∈ X, IsCusp (Pjac (Qy y) N) (A0 (Qy y) * (1 + ε₁ N)) x) ∧
        (Real.exp Real.eulerMascheroniConstant / 2 - ε) *
            Real.log (Real.log (A0 (Qy y) * (1 + ε₁ N))) ≤
          X.card / ((A0 (Qy y) * (1 + ε₁ N)) ^ 2 * Kdep.Kpar (Pjac (Qy y) N) N) := by
  obtain ⟨ε₁, ε', hε₁, hε', hε₁0, hev⟩ := ratio_uniform H_SW C hC
  refine ⟨ε₁, hε₁, hε₁0, fun ε hε => ?_⟩
  set eg := Real.exp Real.eulerMascheroniConstant with heg
  have heg0 : 0 < eg := Real.exp_pos _
  set η := min (ε / (2 * eg)) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηe : η * eg ≤ ε / 2 := by
    have : η ≤ ε / (2 * eg) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev.and ((hε₁.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))).and (hε'.eventually (ge_mem_nhds hη0))))
  have hlogy : Tendsto (fun y : ℕ => Real.log y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp (((tendsto_gQ H_Mertens).eventually
    (lt_mem_nhds (by linarith : eg / 2 - ε / 4 < eg / 2))).and
    ((hlogy.eventually_ge_atTop (eg * Real.log 3 / ε)).and (eventually_ge_atTop 11)))
  refine ⟨y₀, N₁, fun y hy N hN hQ => ?_⟩
  obtain ⟨hgy, hly, hy11⟩ := hy₀ y hy
  have hNN : N₁ ≤ N := by exact_mod_cast hN
  obtain ⟨hX, hε1N, hε'N⟩ := hN₁ N hNN
  have h1 := one_lt_Qy (by omega : 3 ≤ y)
  obtain ⟨X, hXc, hXw, hXcusp, hXr⟩ :=
    hX (Qy y) h1 (Qy_odd y) (Qy_squarefree y) hQ
  set m := Qy y
  set A := A0 m * (1 + ε₁ N) with hA
  have hA3 : 3 ≤ A0 m := three_le_A0_Qy hy11
  have hA0pos := A0_pos h1
  have hA0ε : 0 ≤ A0 m * ε₁ N := mul_nonneg hA0pos.le (hε₁0 N)
  have hAexp : A = A0 m + A0 m * ε₁ N := by rw [hA]; ring
  have hA0A : A0 m ≤ A := by linarith
  have hA3' : 3 ≤ A := by linarith
  refine ⟨hA3', X, hXc, hXw, hXcusp, ?_⟩
  have hRHS0 : 0 ≤ (X.card : ℝ) / (A ^ 2 * Kdep.Kpar (Pjac m N) N) := by
    unfold Kdep.Kpar; positivity
  have hlogA : 1 < Real.log A := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hloglogA : 0 < Real.log (Real.log A) := Real.log_pos hlogA
  rcases le_or_gt (eg / 2 - ε) 0 with hc | hc
  · have : (eg / 2 - ε) * Real.log (Real.log A) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc hloglogA.le
    linarith
  -- the main case
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hly0 : 0 < Real.log y := Real.log_pos hy1
  have hAle : A ≤ 2 * A0 m := by
    have : A0 m * ε₁ N ≤ A0 m * 1 := mul_le_mul_of_nonneg_left hε1N hA0pos.le
    linarith
  have hlogA2 : Real.log A ≤ 3 * y := by
    refine le_trans (Real.log_le_log (by linarith) hAle) (log_two_A0_Qy_le (by omega))
  have hll : Real.log (Real.log A) ≤ Real.log 3 + Real.log y := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hgQ : (eg / 2 - ε / 4) * Real.log y ≤ gQ y := by
    rw [lt_div_iff₀ hly0] at hgy; exact hgy.le
  have hgeq : (Real.sqrt m - 1) ^ 2 / (Nat.totient m : ℝ) = gQ y := by
    rw [gQ, totient_div_A0_sq h1]
  rw [hgeq] at hXr
  have hgQ0 : 0 ≤ gQ y := gQ_nonneg y
  have h1η : (1 - η) * gQ y ≤ (1 - ε' N) * gQ y :=
    mul_le_mul_of_nonneg_right (by linarith) hgQ0
  have hmain : (eg / 2 - ε / 2) * Real.log y ≤ (1 - η) * gQ y := by
    have hpos : 0 ≤ eg / 2 - ε / 4 := by linarith
    calc (eg / 2 - ε / 2) * Real.log y ≤ (1 - η) * ((eg / 2 - ε / 4) * Real.log y) := by
          have e1 : (1 - η) * (eg / 2 - ε / 4) = eg / 2 - ε / 4 - η * eg / 2 + η * ε / 4 := by ring
          have e2 : 0 ≤ η * ε := by positivity
          have : eg / 2 - ε / 2 ≤ (1 - η) * (eg / 2 - ε / 4) := by linarith
          have e3 : (1 - η) * ((eg / 2 - ε / 4) * Real.log y) =
              ((1 - η) * (eg / 2 - ε / 4)) * Real.log y := by ring
          rw [e3]
          exact mul_le_mul_of_nonneg_right this hly0.le
      _ ≤ (1 - η) * gQ y := mul_le_mul_of_nonneg_left hgQ (by linarith)
  have hly' : eg * Real.log 3 ≤ ε * Real.log y := by
    rw [div_le_iff₀ hε] at hly; linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  calc (eg / 2 - ε) * Real.log (Real.log A) ≤ (eg / 2 - ε) * (Real.log 3 + Real.log y) :=
        mul_le_mul_of_nonneg_left hll hc.le
    _ ≤ (eg / 2 - ε / 2) * Real.log y := by
        have e1 : (eg / 2 - ε) * (Real.log 3 + Real.log y) =
            eg / 2 * Real.log 3 - ε * Real.log 3 + (eg / 2 - ε) * Real.log y := by ring
        have e2 : (eg / 2 - ε / 2) * Real.log y = (eg / 2 - ε) * Real.log y + ε / 2 * Real.log y := by
          ring
        have e3 : 0 ≤ ε * Real.log 3 := by positivity
        linarith
    _ ≤ (1 - η) * gQ y := hmain
    _ ≤ (1 - ε' N) * gQ y := h1η
    _ ≤ _ := hXr

end ratioQy

/-! ## Part K. `prop:s5-everyA`: every large `A` (finite model) -/

section everyA

/-- `eq:s5-key`: for `n > 1` odd squarefree with `A₀(n) ≤ A`, and `m₂` even coprime to `n`:
`K = 2` and `|Spec_{1/A}(U')|/(A²K) ≥ φ(n)/A²`. -/
lemma key_ineq {n m₂ : ℕ} [NeZero n] [NeZero m₂] (hsq : Squarefree n) (hodd : Odd n)
    (h1 : 1 < n) (hm₂ : Even m₂) (hcop : Nat.Coprime n m₂) {A : ℝ} (hA : A0 n ≤ A) :
    GaussFlat.Kidx (GaussFlat.Ulift n m₂) = 2 ∧
      (Nat.totient n : ℝ) / A ^ 2 ≤
        ((GaussFlat.Spec (GaussFlat.Ulift n m₂) A).card : ℝ) / (A ^ 2 * 2) := by
  refine ⟨GaussFlat.Kidx_Ulift hcop hsq hodd h1, ?_⟩
  have h := GaussFlat.card_Spec_Ulift hcop hsq hodd h1 hm₂ A hA
  have hApos : 0 < A := lt_of_lt_of_le (A0_pos h1) hA
  have h' : (2 * Nat.totient n : ℝ) ≤ (GaussFlat.Spec (GaussFlat.Ulift n m₂) A).card := by
    exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  nlinarith

/-- `φ(m)/A₀(m)² = (m/φ(m))(1 − 1/√m)²`. -/
lemma totient_div_A0_sq' {m : ℕ} (h1 : 1 < m) :
    (Nat.totient m : ℝ) / A0 m ^ 2 =
      ((m : ℝ) / Nat.totient m) * (1 - 1 / Real.sqrt m) ^ 2 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast h1
  have hs : 0 < Real.sqrt m := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hm1; linarith
  have hss : Real.sqrt m ^ 2 = m := Real.sq_sqrt (by linarith)
  have hφ := totient_pos_real h1
  rw [totient_div_A0_sq h1]
  field_simp
  rw [hss]
  ring

/-- The least prime `> y`. -/
def nextP (y : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (y + 1))

lemma nextP_spec (y : ℕ) : y + 1 ≤ nextP y ∧ (nextP y).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (y + 1))

lemma nextP_min {y q : ℕ} (hq : q.Prime) (hyq : y < q) : nextP y ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (y + 1)) ⟨hyq, hq⟩

lemma nextP_le_two_mul {y : ℕ} (hy : y ≠ 0) : nextP y ≤ 2 * y := by
  obtain ⟨p, hp, hyp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul y hy
  exact (nextP_min hp hyp).trans hp2

lemma Qy_nextP {y : ℕ} (hy : 2 ≤ y) : Qy (nextP y) = nextP y * Qy y := by
  obtain ⟨hyP, hP⟩ := nextP_spec y
  have hset : (Nat.primesLE (nextP y)).filter (fun p => 3 ≤ p) =
      insert (nextP y) ((Nat.primesLE y).filter (fun p => 3 ≤ p)) := by
    ext q
    simp only [Finset.mem_insert, mem_Qy_set]
    constructor
    · rintro ⟨hqP, hq, hq3⟩
      by_cases hqy : q ≤ y
      · exact Or.inr ⟨hqy, hq, hq3⟩
      · left; exact le_antisymm hqP (nextP_min hq (by omega))
    · rintro (rfl | ⟨hqy, hq, hq3⟩)
      · exact ⟨le_rfl, hP, by omega⟩
      · exact ⟨by omega, hq, hq3⟩
  have hnot : nextP y ∉ (Nat.primesLE y).filter (fun p => 3 ≤ p) := by
    rw [mem_Qy_set]; omega
  rw [Qy, hset, Finset.prod_insert hnot]
  rfl

/-- For a prime `y' ≥ 3` with `4A² < y'`: `A < A₀(Q_{y'})`. -/
lemma A0_Qy_large {y' : ℕ} (hp : y'.Prime) (h3 : 3 ≤ y') {A : ℝ} (hA : 0 ≤ A)
    (hy : 4 * A ^ 2 < y') : A < A0 (Qy y') := by
  have hdvd : y' ∣ Qy y' := Finset.dvd_prod_of_mem _ (mem_Qy_set.mpr ⟨le_rfl, hp, h3⟩)
  have h := A0_ge_of_prime_dvd (Qy_squarefree y') (Qy_odd y') (one_lt_Qy h3) hp hdvd
  refine lt_of_lt_of_le ?_ h
  have hy3 : (3 : ℝ) ≤ y' := by exact_mod_cast h3
  have hs : 0 < Real.sqrt y' := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt y' * Real.sqrt y' = y' := Real.mul_self_sqrt (by linarith)
  rw [lt_div_iff₀ hs]
  have h2A : 2 * A < Real.sqrt y' := by
    rw [show 2 * A = Real.sqrt ((2 * A) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  nlinarith


lemma everyA_case1 {t A a0 F g : ℝ} (hA0 : 0 < a0) (hF1 : 1 ≤ F) (hF9 : F ≤ 9)
    (hAF : A = F * a0) (hg : t / a0 ^ 2 = g) (hg0 : 0 ≤ g) : (1 / 81) * g ≤ t / A ^ 2 := by
  have hF0 : 0 < F := by linarith
  have e : t / A ^ 2 = g / F ^ 2 := by
    rw [hAF, ← hg]; field_simp
  rw [e]
  have : F ^ 2 ≤ 81 := by nlinarith
  rw [show (1 / 81 : ℝ) * g = g / 81 by ring]
  exact div_le_div_of_nonneg_left hg0 (by positivity) this

lemma everyA_case2_A0 {f P p a b s F : ℝ} (ha : a * a = p) (hb : b * b = P) (hs1 : 1 ≤ s)
    (ha1 : 1 < a) (hab : a ≤ b) (hf : 0 < f) (hF0 : 0 < F) (hp3 : 3 ≤ p)
    (hpF : 9 / 4 * P < p * F ^ 2) :
    f * (P - 1) / (s * b - 1) ≤ F * ((p - 1) * f / (a * s - 1)) := by
  have has1 : 0 < a * s - 1 := by nlinarith
  have hsb1 : 0 < s * b - 1 := by nlinarith
  have hFp : a * b ≤ F * (p - 1) := by
    have hsq1 : (a * b) ^ 2 ≤ (F * (p - 1)) ^ 2 := by
      have e1 : (a * b) ^ 2 = p * P := by rw [mul_pow, sq, sq, ha, hb]
      rw [e1, mul_pow]
      have hp0 : 0 ≤ (p - 1) ^ 2 := sq_nonneg _
      have h1 : 4 * p * (F ^ 2 * (p - 1) ^ 2) ≥ 9 * P * (p - 1) ^ 2 := by nlinarith
      have h3 : 9 * (p - 1) ^ 2 ≥ 4 * p ^ 2 := by nlinarith
      have hP0 : 0 ≤ P := by rw [← hb]; exact mul_self_nonneg b
      have h2 : 9 * P * (p - 1) ^ 2 ≥ 4 * p * (p * P) := by nlinarith
      have h4 : 0 < 4 * p := by linarith
      nlinarith
    exact le_of_sq_le_sq hsq1 (mul_nonneg hF0.le (by linarith))
  have h1 : (P - 1) * (a * s - 1) ≤ a * b * (s * b - 1) := by
    have hba : b * (a * s - 1) ≤ a * (s * b - 1) := by nlinarith
    have hP' : (P - 1) * (a * s - 1) ≤ P * (a * s - 1) := by nlinarith
    calc (P - 1) * (a * s - 1) ≤ P * (a * s - 1) := hP'
      _ = b * (b * (a * s - 1)) := by rw [← hb]; ring
      _ ≤ b * (a * (s * b - 1)) := mul_le_mul_of_nonneg_left hba (by linarith)
      _ = a * b * (s * b - 1) := by ring
  have h2 : a * b * (s * b - 1) ≤ F * (p - 1) * (s * b - 1) :=
    mul_le_mul_of_nonneg_right hFp hsb1.le
  have h3 : f * ((P - 1) * (a * s - 1)) ≤ f * (F * (p - 1) * (s * b - 1)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) hf.le
  rw [mul_div_assoc', div_le_div_iff₀ hsb1 has1]
  calc f * (P - 1) * (a * s - 1) = f * ((P - 1) * (a * s - 1)) := by ring
    _ ≤ f * (F * (p - 1) * (s * b - 1)) := h3
    _ = F * ((p - 1) * f) * (s * b - 1) := by ring

lemma everyA_case2_ratio {f P p F a0 : ℝ} (hf : 0 < f) (hA0 : 0 < a0) (hF0 : 0 < F)
    (hP : 3 ≤ P) (hpF2 : p * F ^ 2 ≤ 9 / 2 * P) :
    (1 / 81) * ((p - 1) * f / a0 ^ 2) ≤ f * (P - 1) / (F * a0) ^ 2 := by
  have hkey2 : (p - 1) * F ^ 2 ≤ 81 * (P - 1) := by
    have : 0 ≤ F ^ 2 := sq_nonneg F
    nlinarith
  have hD : 0 < a0 ^ 2 := by positivity
  rw [mul_pow, show (1 / 81 : ℝ) * ((p - 1) * f / a0 ^ 2) = (p - 1) * f / (81 * a0 ^ 2) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hkey2 (mul_nonneg hf.le hD.le)
  nlinarith


/-- The case `F > 9` of `prop:s5-everyA`: with `P` the prime after `y` and `F = A/A₀(Q_y)`,
`9 < F`, `F² < P`, there is a prime `p₀ ∣ Q_y` with `9P/(4F²) < p₀ ≤ 9P/(2F²)`, and
`n = (Q_y/p₀)·P` satisfies `A₀(n) ≤ A` and `φ(n)/A² ≥ (1/81) φ(Q_y)/A₀(Q_y)²`. -/
lemma everyA_case2 {y : ℕ} (hy13 : 13 ≤ y) {A F : ℝ} (hF9 : 9 < F)
    (hAF : A = F * A0 (Qy y)) (hF2P : F ^ 2 < nextP y) :
    ∃ n : ℕ, 1 < n ∧ Odd n ∧ Squarefree n ∧ A0 n ≤ A ∧
      (1 / 81) * ((Nat.totient (Qy y) : ℝ) / A0 (Qy y) ^ 2) ≤ (Nat.totient n : ℝ) / A ^ 2 := by
  obtain ⟨hyP, hPp⟩ := nextP_spec y
  have hP2y : nextP y ≤ 2 * y := nextP_le_two_mul (by omega)
  have hQ1 : 1 < Qy y := one_lt_Qy (by omega)
  have hA0Q := A0_pos hQ1
  have hF0 : 0 < F := by linarith
  have hPr : (3 : ℝ) ≤ nextP y := by exact_mod_cast (show 3 ≤ nextP y by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 9 / 4 * (nextP y : ℝ) / F ^ 2 := ⟨_, rfl⟩
  have hxgt : 9 / 4 < x := by
    rw [hx, lt_div_iff₀ (by positivity)]; linarith
  have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨p, hp, hfp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
  have hxp : x < p := Nat.lt_of_floor_lt hfp
  have hp2x : (p : ℝ) ≤ 2 * x := by
    have : (p : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hp2
    have := Nat.floor_le (show 0 ≤ x by linarith)
    linarith
  have hp3r : (3 : ℝ) ≤ p := by
    have : (2 : ℝ) < p := by linarith
    have : 2 < p := by exact_mod_cast this
    exact_mod_cast (show 3 ≤ p by omega)
  have hp3 : 3 ≤ p := by exact_mod_cast hp3r
  have hpF2 : (p : ℝ) * F ^ 2 ≤ 9 / 2 * nextP y := by
    have h := hp2x
    rw [hx, show 2 * (9 / 4 * (nextP y : ℝ) / F ^ 2) = 9 / 2 * nextP y / F ^ 2 by ring,
      le_div_iff₀ (by positivity)] at h
    exact h
  have hpF : 9 / 4 * (nextP y : ℝ) < p * F ^ 2 := by
    have h := hxp
    rw [hx, div_lt_iff₀ (by positivity)] at h
    exact h
  have hpy : p ≤ y := by
    have h2 : (p : ℝ) * 81 ≤ 9 / 2 * nextP y := by
      have : (p : ℝ) * 81 ≤ p * F ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have h3 : (nextP y : ℝ) ≤ 2 * y := by exact_mod_cast hP2y
    have : (p : ℝ) ≤ y := by linarith
    exact_mod_cast this
  have hpQ : p ∣ Qy y := Finset.dvd_prod_of_mem _ (mem_Qy_set.mpr ⟨hpy, hp, hp3⟩)
  obtain ⟨Q', hQ'⟩ := hpQ
  have hQ'pos : 0 < Q' := by
    rcases Nat.eq_zero_or_pos Q' with h | h
    · rw [h, mul_zero] at hQ'; omega
    · exact h
  have hcopPQ : Nat.Coprime (nextP y) (Qy y) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    rw [mem_Qy_set] at hq
    exact (Nat.coprime_primes hPp hq.2.1).mpr (by omega)
  have hcoppQ' : Nat.Coprime p Q' := by
    have := Qy_squarefree y; rw [hQ'] at this; exact Nat.coprime_of_squarefree_mul this
  have hcopQ'P : Nat.Coprime Q' (nextP y) :=
    (Nat.Coprime.coprime_dvd_right ⟨p, by rw [hQ']; ring⟩ hcopPQ).symm
  have hnPQ : Q' * nextP y ∣ nextP y * Qy y := ⟨p, by rw [hQ']; ring⟩
  have hQP : Qy (nextP y) = nextP y * Qy y := Qy_nextP (by omega)
  have hnsq : Squarefree (Q' * nextP y) := (hQP ▸ Qy_squarefree (nextP y)).squarefree_of_dvd hnPQ
  have hnodd : Odd (Q' * nextP y) := (hQP ▸ Qy_odd (nextP y)).of_dvd_nat hnPQ
  have hn1 : 1 < Q' * nextP y := by
    have : nextP y ≤ Q' * nextP y := Nat.le_mul_of_pos_left _ hQ'pos
    omega
  -- real notation
  have hf : (0 : ℝ) < Nat.totient Q' := by
    have : 0 < Nat.totient Q' := Nat.totient_pos.mpr hQ'pos
    exact_mod_cast this
  have hpr0 : (0 : ℝ) < p := by linarith
  have hQ'r : (1 : ℝ) ≤ Q' := by exact_mod_cast hQ'pos
  have ha : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hpr0.le
  have hb : Real.sqrt (nextP y) * Real.sqrt (nextP y) = nextP y :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt Q' := by rw [Real.one_le_sqrt]; exact hQ'r
  have ha1 : 1 < Real.sqrt p := GaussFlat.one_lt_sqrt_of_one_lt (by linarith)
  have hab : Real.sqrt p ≤ Real.sqrt (nextP y) := by
    apply Real.sqrt_le_sqrt
    have : (p : ℝ) ≤ y := by exact_mod_cast hpy
    have : (y : ℝ) + 1 ≤ nextP y := by exact_mod_cast hyP
    linarith
  have hφQ : (Nat.totient (Qy y) : ℝ) = ((p : ℝ) - 1) * Nat.totient Q' := by
    rw [hQ', Nat.totient_mul hcoppQ', Nat.totient_prime hp, Nat.cast_mul,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hφn : (Nat.totient (Q' * nextP y) : ℝ) = Nat.totient Q' * ((nextP y : ℝ) - 1) := by
    rw [Nat.totient_mul hcopQ'P, Nat.totient_prime hPp, Nat.cast_mul,
      Nat.cast_sub hPp.one_lt.le, Nat.cast_one]
  have hsQ : Real.sqrt (Qy y) = Real.sqrt p * Real.sqrt Q' := by
    rw [hQ', Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hsn : Real.sqrt (Q' * nextP y : ℕ) = Real.sqrt Q' * Real.sqrt (nextP y) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hA0Qe : A0 (Qy y) = ((p : ℝ) - 1) * Nat.totient Q' / (Real.sqrt p * Real.sqrt Q' - 1) := by
    unfold A0; rw [hφQ, hsQ]
  have hA0ne : A0 (Q' * nextP y) =
      Nat.totient Q' * ((nextP y : ℝ) - 1) / (Real.sqrt Q' * Real.sqrt (nextP y) - 1) := by
    unfold A0; rw [hφn, hsn]
  refine ⟨Q' * nextP y, hn1, hnodd, hnsq, ?_, ?_⟩
  · rw [hA0ne, hAF, hA0Qe]
    exact everyA_case2_A0 ha hb hs1 ha1 hab hf hF0 hp3r hpF
  · rw [hφQ, hφn, hAF]
    exact everyA_case2_ratio hf hA0Q hF0 hPr hpF2

/-- **`prop:s5-everyA`, first inequality** (finite model; no hypothesis).  For every
`A ≥ A₀(Q₁₃)` let `y` be the largest prime with `A₀(Q_y) ≤ A`.  There is an odd squarefree `n > 1`
with `A₀(n) ≤ A` such that for every even `m₂` coprime to `n`, the lifted Jacobi kernel
`U' ⊂ (ℤ/nm₂)ˣ` has `K = 2` and
`|Spec_{1/A}(U')|/(A²K) ≥ (1/81)(Q_y/φ(Q_y))(1 − Q_y^{−1/2})²`.
(Every `m` divisible by `2n` is of the form `n m₂`, see `GaussFlat.decomp_of_squarefree`.) -/
theorem everyA_ratio : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ n y : ℕ, 1 < n ∧ Odd n ∧ Squarefree n ∧
    A0 n ≤ A ∧ y.Prime ∧ A0 (Qy y) ≤ A ∧ (∀ y' : ℕ, y'.Prime → y < y' → A < A0 (Qy y')) ∧
    ∀ m₂ : ℕ, (h₂ : 0 < m₂) → Even m₂ → Nat.Coprime n m₂ → ∀ (hn : 0 < n),
      haveI : NeZero n := ⟨by omega⟩; haveI : NeZero m₂ := ⟨by omega⟩
      GaussFlat.Kidx (GaussFlat.Ulift n m₂) = 2 ∧
      (1 / 81) * ((Qy y : ℝ) / Nat.totient (Qy y)) * (1 - 1 / Real.sqrt (Qy y)) ^ 2 ≤
        ((GaussFlat.Spec (GaussFlat.Ulift n m₂) A).card : ℝ) / (A ^ 2 * 2) := by
  refine ⟨A0 (Qy 13), fun A hA => ?_⟩
  have hA3 : 3 ≤ A := le_trans (three_le_A0_Qy (by norm_num)) hA
  -- the largest prime `y` with `A₀(Q_y) ≤ A`
  set B := ⌈4 * A ^ 2⌉₊ + 1 with hB
  set S := (Finset.range B).filter (fun y => y.Prime ∧ 3 ≤ y ∧ A0 (Qy y) ≤ A) with hS
  have h13 : 13 ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by norm_num, by norm_num, hA⟩
    have : (13 : ℝ) < 4 * A ^ 2 := by nlinarith
    have := Nat.le_ceil (4 * A ^ 2)
    have : (13 : ℝ) < ⌈4 * A ^ 2⌉₊ := by linarith
    have : 13 < ⌈4 * A ^ 2⌉₊ := by exact_mod_cast this
    omega
  set y := S.max' ⟨13, h13⟩ with hy_def
  have hyS : y ∈ S := Finset.max'_mem _ _
  have hy13 : 13 ≤ y := Finset.le_max' _ _ h13
  simp only [hS, Finset.mem_filter, Finset.mem_range] at hyS
  obtain ⟨-, hyp, -, hyA⟩ := hyS
  have hlarger : ∀ y' : ℕ, y'.Prime → y < y' → A < A0 (Qy y') := by
    intro y' hp' hyy'
    by_contra hle
    push Not at hle
    by_cases hB' : y' < B
    · have : y' ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_range]
        exact ⟨hB', hp', by omega, hle⟩
      have := Finset.le_max' S y' this
      omega
    · have h4 : 4 * A ^ 2 < y' := by
        have := Nat.le_ceil (4 * A ^ 2)
        have : (B : ℝ) ≤ y' := by exact_mod_cast (not_lt.mp hB')
        push_cast [hB] at this
        linarith
      exact absurd (A0_Qy_large hp' (by omega) (by linarith) h4) (not_lt.mpr hle)
  -- notation
  set Q := Qy y with hQ
  set P := nextP y with hP
  obtain ⟨hyP, hPp⟩ := nextP_spec y
  have hP2y : P ≤ 2 * y := nextP_le_two_mul (by omega)
  have hQ1 : 1 < Q := one_lt_Qy (by omega)
  have hQsq := Qy_squarefree y
  have hQodd := Qy_odd y
  have hA0Q := A0_pos hQ1
  have hAP : A < A0 (P * Q) := by
    rw [← Qy_nextP (by omega)]; exact hlarger P hPp (by omega)
  set F := A / A0 Q with hF
  have hF1 : 1 ≤ F := by rw [hF, le_div_iff₀ hA0Q, one_mul]; exact hyA
  have hAF : A = F * A0 Q := by rw [hF]; field_simp
  -- `φ(Q)/A² = g(Q)/F²`
  set g := ((Q : ℝ) / Nat.totient Q) * (1 - 1 / Real.sqrt Q) ^ 2 with hg
  have hgdef : (Nat.totient Q : ℝ) / A0 Q ^ 2 = g := totient_div_A0_sq' hQ1
  have hφQ := totient_pos_real hQ1
  -- real square roots
  have hP3 : 3 ≤ P := by omega
  have hPr : (3 : ℝ) ≤ P := by exact_mod_cast hP3
  have hQr : (1 : ℝ) < Q := by exact_mod_cast hQ1
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by linarith)
  have hsPP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt (by linarith)
  have hsQ1 : 1 < Real.sqrt Q := GaussFlat.one_lt_sqrt_of_one_lt hQr
  have hsQQ : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt (by linarith)
  have hsP1 : 1 < Real.sqrt P := GaussFlat.one_lt_sqrt_of_one_lt (by linarith)
  -- `F < √P`, hence `F² < P`
  have hcopPQ : Nat.Coprime P Q := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    rw [mem_Qy_set] at hq
    exact (Nat.coprime_primes hPp hq.2.1).mpr (by omega)
  have hFP : F < Real.sqrt P := by
    have hA0PQ : A0 (P * Q) = ((P : ℝ) - 1) * Nat.totient Q / (Real.sqrt P * Real.sqrt Q - 1) := by
      unfold A0
      rw [Nat.totient_mul hcopPQ, Nat.totient_prime hPp, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hPp.one_lt.le, Nat.cast_one, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hden : 0 < Real.sqrt P * Real.sqrt Q - 1 := by nlinarith
    have hA0Q' : A0 Q = (Nat.totient Q : ℝ) / (Real.sqrt Q - 1) := rfl
    rw [hF, div_lt_iff₀ hA0Q]
    refine lt_of_lt_of_le hAP ?_
    rw [hA0PQ, hA0Q', div_le_iff₀ hden]
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have : ((P : ℝ) - 1) * (Real.sqrt Q - 1) ≤ Real.sqrt P * (Real.sqrt P * Real.sqrt Q - 1) := by
      nlinarith
    nlinarith
  have hF2P : F ^ 2 < P := by
    have : F ^ 2 < Real.sqrt P ^ 2 := by
      exact pow_lt_pow_left₀ hFP (by linarith) (by norm_num)
    rwa [Real.sq_sqrt (by linarith)] at this
  rcases le_or_gt F 9 with hF9 | hF9
  · -- Case `F ≤ 9`: `n = Q_y`.
    refine ⟨Q, y, hQ1, hQodd, hQsq, hyA, hyp, hyA, hlarger, fun m₂ h₂ hm₂ hcop hn => ?_⟩
    have : NeZero Q := ⟨by omega⟩
    have : NeZero m₂ := ⟨by omega⟩
    obtain ⟨hK, hkey⟩ := key_ineq hQsq hQodd hQ1 hm₂ hcop hyA
    refine ⟨hK, le_trans ?_ hkey⟩
    have hg0 : 0 ≤ g := by rw [← hgdef]; positivity
    have hfin : (1 / 81) * g ≤ (Nat.totient Q : ℝ) / A ^ 2 :=
      everyA_case1 hA0Q hF1 hF9 hAF hgdef hg0
    rw [hg] at hfin
    rw [mul_assoc]
    exact hfin
  · -- Case `F > 9`: replace a small prime `p₀ ∣ Q_y` by the next prime `P` (`everyA_case2`).
    obtain ⟨n, hn1, hnodd, hnsq, hA0nA, hfin⟩ := everyA_case2 hy13 hF9 hAF hF2P
    rw [hgdef] at hfin
    refine ⟨n, y, hn1, hnodd, hnsq, hA0nA, hyp, hyA, hlarger, fun m₂ h₂ hm₂ hcop hnpos => ?_⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero m₂ := ⟨by omega⟩
    obtain ⟨hK, hkey⟩ := key_ineq hnsq hnodd hn1 hm₂ hcop hA0nA
    refine ⟨hK, le_trans ?_ hkey⟩
    rw [hg] at hfin
    rw [mul_assoc]
    exact hfin

lemma exp_gamma_gt : 1.64 < Real.exp Real.eulerMascheroniConstant := by
  have h1 : Real.exp (1 / 2) < Real.exp Real.eulerMascheroniConstant :=
    Real.exp_lt_exp.mpr Real.one_half_lt_eulerMascheroniConstant
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_gt_d9
  have h4 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

/-- `log A < 2y` when `y` is a prime and `A < A₀(Q_P)` for the next prime `P`. -/
lemma log_lt_two_y {y : ℕ} (hy : 2 ≤ y) {A : ℝ} (hA : 0 < A) (hAP : A < A0 (Qy (nextP y))) :
    Real.log A < 2 * y := by
  obtain ⟨hyP, hPp⟩ := nextP_spec y
  have hP2y : nextP y ≤ 2 * y := nextP_le_two_mul (by omega)
  have h1 : 1 < Qy (nextP y) := one_lt_Qy (by omega)
  have hm1 : (1 : ℝ) < Qy (nextP y) := by exact_mod_cast h1
  have hle := A0_le_sqrt_add_one h1
  have hs1 : 1 ≤ Real.sqrt (Qy (nextP y)) := by rw [Real.one_le_sqrt]; exact hm1.le
  have hspos : 0 < Real.sqrt (Qy (nextP y)) := by linarith
  have hQ : (Qy (nextP y) : ℝ) ≤ 4 ^ nextP y := by exact_mod_cast Qy_le_four_pow (nextP y)
  have hlogQ : Real.log (Qy (nextP y)) ≤ nextP y * (2 * Real.log 2) := by
    have : Real.log ((4 : ℝ) ^ nextP y) = nextP y * (2 * Real.log 2) := by
      rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [← this]; exact Real.log_le_log (by linarith) hQ
  have hlog2 := Real.log_two_lt_d9
  have hlog20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPr : (nextP y : ℝ) ≤ 2 * y := by exact_mod_cast hP2y
  have hyr : (2 : ℝ) ≤ y := by exact_mod_cast hy
  calc Real.log A < Real.log (2 * Real.sqrt (Qy (nextP y))) :=
        Real.log_lt_log hA (by linarith)
    _ = Real.log 2 + Real.log (Qy (nextP y)) / 2 := by
        rw [Real.log_mul (by norm_num) hspos.ne', Real.log_sqrt (by linarith)]
    _ ≤ Real.log 2 + nextP y * Real.log 2 := by linarith
    _ < 2 * y := by nlinarith

/-- **`prop:s5-everyA`** (finite model, conditional only on Mertens' theorem): for all large `A`
there is an odd squarefree `n > 1` with `A₀(n) ≤ A` such that for every even `m₂` coprime to `n`
the lifted Jacobi kernel satisfies `|Spec_{1/A}(U')|/(A²K) ≥ 0.01 log log A`.  (The paper uses
`θ(t) < 1.01624 t`; `Q ≤ 4^y` is enough since `e^γ/162 > 0.0101`.) -/
theorem everyA (H_Mertens : Hyp.MertensThird) : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ n : ℕ, 1 < n ∧
    Odd n ∧ Squarefree n ∧ A0 n ≤ A ∧ ∀ m₂ : ℕ, (h₂ : 0 < m₂) → Even m₂ → Nat.Coprime n m₂ →
      ∀ (hn : 0 < n), haveI : NeZero n := ⟨by omega⟩; haveI : NeZero m₂ := ⟨by omega⟩
      0.01 * Real.log (Real.log A) ≤
        ((GaussFlat.Spec (GaussFlat.Ulift n m₂) A).card : ℝ) /
          (A ^ 2 * GaussFlat.Kidx (GaussFlat.Ulift n m₂)) := by
  obtain ⟨A₁, hA₁⟩ := everyA_ratio
  have heg := exp_gamma_gt
  have hlogy : Tendsto (fun y : ℕ => Real.log y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (((tendsto_gQ H_Mertens).eventually
    (lt_mem_nhds (by linarith : (0.82 : ℝ) < Real.exp Real.eulerMascheroniConstant / 2))).and
    ((hlogy.eventually_ge_atTop 57).and (eventually_ge_atTop 3)))
  refine ⟨max (max A₁ 3) (Real.exp (2 * Y)), fun A hA => ?_⟩
  have hAA₁ : A₁ ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have hA3 : 3 ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have hAY : Real.exp (2 * Y) ≤ A := le_trans (le_max_right _ _) hA
  obtain ⟨n, y, hn1, hnodd, hnsq, hA0n, hyp, hyA, hlarger, hrat⟩ := hA₁ A hAA₁
  refine ⟨n, hn1, hnodd, hnsq, hA0n, fun m₂ h₂ hm₂ hcop hn => ?_⟩
  obtain ⟨hK, hr⟩ := hrat m₂ h₂ hm₂ hcop hn
  have : NeZero n := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  rw [hK]
  -- `y ≥ Y`
  obtain ⟨hyP, hPp⟩ := nextP_spec y
  have hlogA := log_lt_two_y hyp.two_le (by linarith) (hlarger _ hPp (by omega))
  have hlogAY : 2 * (Y : ℝ) ≤ Real.log A := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hAY
  have hYy : Y ≤ y := by
    have : (Y : ℝ) < y := by linarith
    exact_mod_cast this.le
  obtain ⟨hgy, hly, hy3⟩ := hY y hYy
  have hly0 : 0 < Real.log y := by linarith
  have hgQ : 0.82 * Real.log y ≤ gQ y := by
    rw [lt_div_iff₀ hly0] at hgy; exact hgy.le
  rw [mul_assoc, ← gQ_eq hy3] at hr
  -- `log log A ≤ log 2 + log y`
  have hlogA1 : 1 < Real.log A := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hll : Real.log (Real.log A) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 := Real.log_two_lt_d9
  have h57 : (57 : ℝ) ≤ Real.log y := hly
  calc 0.01 * Real.log (Real.log A) ≤ 0.01 * (Real.log 2 + Real.log y) := by linarith
    _ ≤ 1 / 81 * (0.82 * Real.log y) := by nlinarith
    _ ≤ 1 / 81 * gQ y := by linarith
    _ ≤ _ := hr

end everyA

/-! ## Part L. `rem:s5-exact`: the exact values of `|ĥ_V(b)|` (stretch) -/

section exact

variable {m₁ : ℕ} [NeZero m₁]

omit [NeZero m₁] in
lemma moebius_sq_of_squarefree (hsq : Squarefree m₁) :
    ((ArithmeticFunction.moebius m₁ : ℤ) : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma jac_sq_of_isUnit {b : ZMod m₁} (hb : IsUnit b) : ((GaussFlat.jac m₁ b : ℤ) : ℂ) ^ 2 = 1 := by
  rcases GaussFlat.jac_of_isUnit hb with h | h <;> simp [h]

/-- `(χ(b) τ(χ))² = χ(−1) m₁` for a unit `b`. -/
lemma sq_jac_mul_Gj (hsq : Squarefree m₁) (hodd : Odd m₁) {b : ZMod m₁} (hb : IsUnit b) :
    ((GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1) ^ 2 = (GaussFlat.jac m₁ (-1) : ℂ) * m₁ := by
  rw [mul_pow, jac_sq_of_isUnit hb, one_mul, Gj_one_sq hsq hodd]

lemma two_hhat_eq (hsq : Squarefree m₁) (hodd : Odd m₁) {b : ZMod m₁} (hb : IsUnit b) :
    2 * GaussFlat.hhat (GaussFlat.Ujac m₁) b =
      (((ArithmeticFunction.moebius m₁ : ℤ) : ℝ) : ℂ) + (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1 := by
  rw [hhat_Ujac_eq hsq hodd b hb]
  push_cast
  ring

/-- **`rem:s5-exact`, `m₁ ≡ 3 (mod 4)`.** `χ` is odd, `τ(χ) = ±i√m₁`, and
`|ĥ_V(b)| = √(m₁ + 1)/2` for every `b` with `(b, m₁) = 1`. -/
theorem norm_hhat_Ujac_three (hsq : Squarefree m₁) (hodd : Odd m₁) (hm : m₁ % 4 = 3)
    (b : ZMod m₁) (hb : IsUnit b) :
    ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = Real.sqrt (m₁ + 1) / 2 := by
  set z := (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1
  set μ : ℝ := ((ArithmeticFunction.moebius m₁ : ℤ) : ℝ)
  have hμ : μ ^ 2 = 1 := moebius_sq_of_squarefree hsq
  have hj : GaussFlat.jac m₁ (-1) = -1 := by
    rw [jac_neg_one hodd]
    have : Odd ((m₁ - 1) / 2) := by
      rw [Nat.odd_iff]; omega
    exact this.neg_one_pow
  have hz2 : z ^ 2 = -(m₁ : ℂ) := by
    rw [sq_jac_mul_Gj hsq hodd hb, hj]; push_cast; ring
  have hre : z.re * z.re - z.im * z.im = -(m₁ : ℝ) := by
    have := congrArg Complex.re hz2
    rw [sq, Complex.mul_re] at this
    simpa using this
  have him : z.re * z.im + z.im * z.re = 0 := by
    have := congrArg Complex.im hz2
    rw [sq, Complex.mul_im] at this
    simpa using this
  have hm0 : (0 : ℝ) < m₁ := by exact_mod_cast (NeZero.pos m₁)
  have hzre : z.re = 0 := by
    by_contra h
    have : z.im = 0 := by
      have : 2 * z.re * z.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (by linarith : z.re = 0) h
      · exact h'
    rw [this] at hre
    nlinarith [mul_self_nonneg z.re]
  have hzim : z.im * z.im = m₁ := by rw [hzre] at hre; linarith
  have h2 := two_hhat_eq hsq hodd hb
  have hnorm2 : ‖2 * GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ ^ 2 = m₁ + 1 := by
    rw [h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    rw [hzre, add_zero]
    nlinarith
  have hn : ‖2 * GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = Real.sqrt (m₁ + 1) := by
    rw [← hnorm2, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_mul] at hn
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at hn
  linarith

/-- **`rem:s5-exact`, `m₁ ≡ 1 (mod 4)`.** `χ` is even, `τ(χ) = ±√m₁`, and
`|ĥ_V(b)| ∈ {(√m₁ − 1)/2, (√m₁ + 1)/2}` for every `b` with `(b, m₁) = 1`. -/
theorem norm_hhat_Ujac_one (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁)
    (hm : m₁ % 4 = 1) (b : ZMod m₁) (hb : IsUnit b) :
    ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = (Real.sqrt m₁ - 1) / 2 ∨
      ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = (Real.sqrt m₁ + 1) / 2 := by
  set z := (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1
  set μ : ℝ := ((ArithmeticFunction.moebius m₁ : ℤ) : ℝ)
  have hμ : μ ^ 2 = 1 := moebius_sq_of_squarefree hsq
  have hj : GaussFlat.jac m₁ (-1) = 1 := by
    rw [jac_neg_one hodd]
    have : Even ((m₁ - 1) / 2) := by
      rw [Nat.even_iff]; omega
    exact this.neg_one_pow
  have hz2 : z ^ 2 = (m₁ : ℂ) := by
    rw [sq_jac_mul_Gj hsq hodd hb, hj]; push_cast; ring
  have hre : z.re * z.re - z.im * z.im = (m₁ : ℝ) := by
    have := congrArg Complex.re hz2
    rw [sq, Complex.mul_re] at this
    simpa using this
  have him : z.re * z.im + z.im * z.re = 0 := by
    have := congrArg Complex.im hz2
    rw [sq, Complex.mul_im] at this
    simpa using this
  have hm0 : (0 : ℝ) < m₁ := by exact_mod_cast (NeZero.pos m₁)
  have hzim : z.im = 0 := by
    by_contra h
    have : z.re = 0 := by
      have : 2 * z.re * z.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' h
    rw [this] at hre
    nlinarith [mul_self_nonneg z.im]
  have hzre : z.re * z.re = m₁ := by rw [hzim] at hre; linarith
  have hsm : Real.sqrt m₁ * Real.sqrt m₁ = m₁ := Real.mul_self_sqrt hm0.le
  have hsm1 : 1 < Real.sqrt m₁ := GaussFlat.one_lt_sqrt_of_one_lt (by exact_mod_cast h1)
  have hzre' : z.re = Real.sqrt m₁ ∨ z.re = -Real.sqrt m₁ := by
    have : (z.re - Real.sqrt m₁) * (z.re + Real.sqrt m₁) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hμ' : μ = 1 ∨ μ = -1 := by
    have : (μ - 1) * (μ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have h2 := two_hhat_eq hsq hodd hb
  have h2' : 2 * GaussFlat.hhat (GaussFlat.Ujac m₁) b = ((μ : ℝ) : ℂ) + z := h2
  have hw : 2 * GaussFlat.hhat (GaussFlat.Ujac m₁) b = ((μ + z.re : ℝ) : ℂ) := by
    rw [h2']
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re]
    · simp only [Complex.add_im, Complex.ofReal_im, hzim, add_zero]
  have hn : 2 * ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = |μ + z.re| := by
    have := congrArg norm hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    simpa using this
  rcases hμ' with hμ1 | hμ1 <;> rcases hzre' with hz | hz <;> rw [hμ1, hz] at hn
  · right
    rw [abs_of_pos (by linarith)] at hn; linarith
  · left
    rw [abs_of_neg (by linarith)] at hn; linarith
  · left
    rw [abs_of_pos (by linarith)] at hn; linarith
  · right
    rw [abs_of_neg (by linarith)] at hn; linarith

/-- **`rem:s5-exact`, consequence.** For `m₁ ≡ 3 (mod 4)` all units already lie in
`Spec_{1/A}(V)` for `A ≥ φ(m₁)/√(m₁ + 1)` (slightly smaller than `A₀(m₁)`). -/
theorem units_subset_Spec_three (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁)
    (hm : m₁ % 4 = 3) (A : ℝ) (hA : (Nat.totient m₁ : ℝ) / Real.sqrt (m₁ + 1) ≤ A) :
    (Finset.univ.filter IsUnit : Finset (ZMod m₁)) ⊆ GaussFlat.Spec (GaussFlat.Ujac m₁) A := by
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  simp only [GaussFlat.Spec, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [norm_hhat_Ujac_three hsq hodd hm b hb, card_Ujac_real hsq hodd h1]
  have hφ := totient_pos_real h1
  have hs : 0 < Real.sqrt ((m₁ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hA0 : 0 < (Nat.totient m₁ : ℝ) / Real.sqrt (m₁ + 1) := div_pos hφ hs
  calc (Nat.totient m₁ : ℝ) / 2 / A ≤ (Nat.totient m₁ : ℝ) / 2 /
        ((Nat.totient m₁ : ℝ) / Real.sqrt (m₁ + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hA0 hA
    _ = Real.sqrt (m₁ + 1) / 2 := by field_simp

end exact

/-! ## Part M. `lem:s5-primitive`, general product form (stretch) -/

section prodPrimitive

/-- **`lem:s5-primitive`, general form.** Let `f` be squarefree and, for each prime `p ∣ f`, let
`χ_p` be a non-trivial character modulo `p`.  If `χ(x) = ∏_{p ∣ f} χ_p(x mod p)` for all `x`,
then `χ` is a primitive character modulo `f`. -/
theorem isPrimitive_of_squarefree_prod {f : ℕ} [NeZero f] (hsq : Squarefree f)
    (χp : (p : ℕ) → DirichletCharacter ℂ p) (hnt : ∀ p ∈ f.primeFactors, χp p ≠ 1)
    (χ : DirichletCharacter ℂ f)
    (hχ : ∀ x : ZMod f, χ x = ∏ p ∈ f.primeFactors, χp p (ZMod.cast x)) :
    χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  set d := χ.conductor with hd_def
  have hd : d ∣ f := DirichletCharacter.conductor_dvd_level _
  have hf := DirichletCharacter.factorsThrough_conductor χ
  rw [← hd_def, DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at hf
  by_contra hne
  have hf0 : f ≠ 0 := NeZero.ne f
  obtain ⟨p, hp, hpf, hpd⟩ := exists_prime_not_dvd hf0 hsq hd hne
  have : Fact p.Prime := ⟨hp⟩
  set n := f / p with hn
  have hfpn : f = p * n := (Nat.mul_div_cancel' hpf).symm
  have hcop : Nat.Coprime p n := by
    have := hsq; rw [hfpn] at this; exact Nat.coprime_of_squarefree_mul this
  have hdn : d ∣ n :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm.dvd_of_dvd_mul_left (hfpn ▸ hd)
  have hpmem : p ∈ f.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpf, hf0⟩
  obtain ⟨g, hg⟩ := MulChar.ne_one_iff.mp (hnt p hpmem)
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop (g : ZMod p).val 1
  have hxp : (x : ZMod p) = g := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx1, ZMod.natCast_zmod_val]
  have hxn : (x : ZMod n) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx2, Nat.cast_one]
  have hval : χ (x : ZMod f) = χp p g := by
    rw [hχ, Finset.prod_eq_single p]
    · rw [ZMod.cast_natCast hpf, hxp]
    · intro q hq hqp
      have hqf := Nat.dvd_of_mem_primeFactors hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqn : q ∣ n :=
        Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hqprime hp).mpr hqp) (hfpn ▸ hqf)
      rw [ZMod.cast_natCast hqf]
      have : (x : ZMod q) = 1 := by
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd hqn hx2), Nat.cast_one]
      rw [this, map_one]
    · intro h; exact absurd hpmem h
  have hxcop : Nat.Coprime x f := by
    rw [hfpn, Nat.coprime_mul_iff_right]
    constructor
    · rw [← ZMod.isUnit_iff_coprime, hxp]; exact g.isUnit
    · rw [← ZMod.isUnit_iff_coprime, hxn]; exact isUnit_one
  set u := ZMod.unitOfCoprime x hxcop
  have hu : u ∈ (ZMod.unitsMap hd).ker := by
    rw [MonoidHom.mem_ker, ← Units.val_inj, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast hd, Units.val_one]
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd hdn hx2), Nat.cast_one]
  have h1 := hf hu
  rw [MonoidHom.mem_ker, ← Units.val_inj, MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime,
    Units.val_one, hval] at h1
  exact hg h1

end prodPrimitive

/-! ## Part N. `rem:s5-range` (stretch) -/

section range

lemma fifteen_dvd_Qy {y : ℕ} (hy : 5 ≤ y) : 15 ∣ Qy y := by
  have h3 : 3 ∣ Qy y := Finset.dvd_prod_of_mem _ (mem_Qy_set.mpr ⟨by omega, Nat.prime_three, le_rfl⟩)
  have h5 : 5 ∣ Qy y := Finset.dvd_prod_of_mem _ (mem_Qy_set.mpr ⟨hy, Nat.prime_five, by norm_num⟩)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5

/-- `φ(Q_y) ≤ (8/15) Q_y` for `y ≥ 5`. -/
lemma totient_Qy_le {y : ℕ} (hy : 5 ≤ y) : (Nat.totient (Qy y) : ℝ) ≤ 8 / 15 * Qy y := by
  obtain ⟨R, hR⟩ := fifteen_dvd_Qy hy
  have hcop : Nat.Coprime 15 R := by
    have := Qy_squarefree y; rw [hR] at this; exact Nat.coprime_of_squarefree_mul this
  have h15 : Nat.totient 15 = 8 := by decide
  have hφ : Nat.totient (Qy y) = 8 * Nat.totient R := by rw [hR, Nat.totient_mul hcop, h15]
  have hle : Nat.totient R ≤ R := Nat.totient_le R
  have : 15 * Nat.totient (Qy y) ≤ 8 * Qy y := by rw [hφ, hR]; nlinarith
  have : (15 : ℝ) * Nat.totient (Qy y) ≤ 8 * Qy y := by exact_mod_cast this
  linarith

/-- **`rem:s5-range`.** For `y ≥ 5`, `2 A₀(Q_y)² ≤ 1.04 Q_y`. -/
theorem two_A0_Qy_sq_le {y : ℕ} (hy : 5 ≤ y) : 2 * A0 (Qy y) ^ 2 ≤ 1.04 * Qy y := by
  have hQ15 : 15 ≤ Qy y := Nat.le_of_dvd (Qy_pos y) (fifteen_dvd_Qy hy)
  have hQr : (15 : ℝ) ≤ Qy y := by exact_mod_cast hQ15
  set s := Real.sqrt (Qy y) with hs
  have hss : s * s = Qy y := Real.mul_self_sqrt (by linarith)
  have hs387 : 3.87 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hφ := totient_Qy_le hy
  have hφ0 : (0 : ℝ) ≤ Nat.totient (Qy y) := Nat.cast_nonneg _
  have hs1 : 0 < s - 1 := by linarith
  unfold A0
  rw [← hs, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  have h1 : 2 * (Nat.totient (Qy y) : ℝ) ^ 2 ≤ 2 * (8 / 15 * (s * s)) ^ 2 := by
    rw [hss]; nlinarith
  have h2 : 2 * (8 / 15 * (s * s)) ^ 2 ≤ 1.04 * (s * s) * (s - 1) ^ 2 := by
    have : 0 ≤ s * s := mul_self_nonneg s
    have h3 : 128 / 225 * (s * s) ≤ 1.04 * (s - 1) ^ 2 := by nlinarith
    nlinarith
  rw [← hss] at *
  linarith

/-- For a prime `p`, `A₀(p) = √p + 1`, so `2A₀(p)² = 2p(1 + p^{−1/2})² > 2p` (`rem:s5-range`). -/
theorem A0_prime {p : ℕ} (hp : p.Prime) : A0 p = Real.sqrt p + 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 0 < Real.sqrt p - 1 := by
    have := GaussFlat.one_lt_sqrt_of_one_lt hp1; linarith
  have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
  unfold A0
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one, div_eq_iff hs.ne']
  nlinarith

end range

end

end PaperA.Construction

#print axioms PaperA.Construction.jacobiChar_isPrimitive
#print axioms PaperA.Construction.isPrimitive_of_squarefree_prod
#print axioms PaperA.Construction.jac_neg_one
#print axioms PaperA.Construction.ramSum_eq_moebius
#print axioms PaperA.Construction.Gj_eq
#print axioms PaperA.Construction.norm_Gj_one
#print axioms PaperA.Construction.Gj_one_sq
#print axioms PaperA.Construction.hhat_Ujac_eq
#print axioms PaperA.Construction.mem_Spec_Ulift_two
#print axioms PaperA.Construction.norm_hhat_Ujac_three
#print axioms PaperA.Construction.norm_hhat_Ujac_one
#print axioms PaperA.Construction.units_subset_Spec_three
#print axioms PaperA.Construction.card_cuspPts
#print axioms PaperA.Construction.wellSpaced_cuspPts
#print axioms PaperA.Construction.norm_T_cusp_ge
#print axioms PaperA.Construction.isCusp_of_ge
#print axioms PaperA.Construction.tendsto_cntAP
#print axioms PaperA.Construction.tendsto_card_Pjac
#print axioms PaperA.Construction.K_tendsto_two
#print axioms PaperA.Construction.cusps_fixed
#print axioms PaperA.Construction.ratio_fixed
#print axioms PaperA.Construction.exists_padded
#print axioms PaperA.Construction.Qy_ratio_mertens
#print axioms PaperA.Construction.sqrt_le_totient
#print axioms PaperA.Construction.one_le_A0
#print axioms PaperA.Construction.A0_le_sqrt_add_one
#print axioms PaperA.Construction.cor_s5_monotone'
#print axioms PaperA.Construction.cor_s5_monotone
#print axioms PaperA.Construction.f_lower_bound'
#print axioms PaperA.Construction.f_lower_bound
#print axioms PaperA.Construction.li_eq
#print axioms PaperA.Construction.li_asymp
#print axioms PaperA.Construction.uniform_core
#print axioms PaperA.Construction.K_uniform
#print axioms PaperA.Construction.cusps_uniform
#print axioms PaperA.Construction.ratio_uniform
#print axioms PaperA.Construction.ratio_Qy
#print axioms PaperA.Construction.key_ineq
#print axioms PaperA.Construction.everyA_ratio
#print axioms PaperA.Construction.everyA
#print axioms PaperA.Construction.two_A0_Qy_sq_le
#print axioms PaperA.Construction.A0_prime

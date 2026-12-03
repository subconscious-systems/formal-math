import PaperA.Basic

/-!
# Paper A — the Cauchy–Schwarz cusp inequality (D0)

This file formalizes the dual Cauchy–Schwarz inequality "D0" of the proof file
`numerics/round4-ramare-qrh/PROVE.json` (claim `D0`, lenses `dictionary-note` and
`small-A-cusps`).  STATEMENTS.md does not give D0 its own number or label.  It lives in the
finite residue-class model of Theorem 1.7 (`thm:finite`), where it gives the trivial bound
`|Spec_{1/A}(U')| ≤ A² K · m/φ(m)`; Theorem 1.7 (a)–(c) itself is NOT formalized here.
No audit verdict in PROVE.json concerns D0, so no audit fix applies to this file.

## Setting (finite model)

* `m ≥ 1` (encoded as `[NeZero m]`); no squarefreeness is needed anywhere in this file.
* `psi m : AddChar (ZMod m) ℂ` is Mathlib's `ZMod.stdAddChar`, i.e. `ψ(y) = e(y.val/m)`
  (`psi_apply`); also `ψ(b x) = e(b̃ x̃ / m)` for any integer representatives (`psi_mul_val`).
* `h : ZMod m → ℝ`, `0 ≤ h ≤ 1`, supported on a finset `U` (in the paper `U = (ℤ/m)^*`).
* `hhat h b = ĥ(b) = ∑_x h(x) ψ(bx)`, `mass h = n = ∑_x h(x)`,
  `Spec h A = Spec_{1/A}(h) = {b : ‖ĥ(b)‖ ≥ n/A}`.
* `phase h b = ε_b = conj(ĥ(b))/‖ĥ(b)‖` (unimodular on `Spec h A` when `n, A > 0`:
  `norm_phase_eq_one`), `gfun h S x = g(x) = ∑_{b∈S} ε_b ψ(bx)`.
* `Kdens h = K = φ(m)/n`; `GammaFin h U S = Γ = (φ(m) R)⁻¹ ∑_{x∈U} ‖g(x)‖²`, `R = |S|`.

## Map: Lean theorem ↦ paper statement

* `D0_lower` — D0, first step: `R·n/A ≤ ∑_{x∈U} h(x) Re g(x)`  (in fact
  `∑_{x∈U} h(x) g(x) = ∑_{b∈S} |ĥ(b)|`, `sum_h_mul_g`).
* `D0_sq` — D0, Cauchy–Schwarz step: `(R n/A)² ≤ n ∑_{x∈U} ‖g(x)‖²` (uses `h² ≤ h`).
* `parseval`, `parseval_gfun` — Parseval over all of `ℤ/m`:
  `∑_{x∈ℤ/m} |∑_{b∈S} c_b ψ(bx)|² = m ∑_{b∈S} |c_b|²`, hence `∑_x ‖g x‖² = m R`.
* `sum_norm_gfun_sq_le` — `∑_{x∈U} ‖g(x)‖² ≤ m R`.
* `D0_card_le` — `R ≤ A² m/n`.
* `D0_card_le_K` — `R ≤ A² K (m/φ(m))` with `K = φ(m)/n`.
* `D0_card_le_K_Gamma` — general form `R ≤ A² K Γ` (D0, group form, inequality part).
* `mem_Spec_iff_normalized` — `Spec h A` is the set `Spec_A(h)` of the dictionary-note
  group form, `{b : |E_{x∈U_m} h(x) e(bx/m)| ≥ 1/(AK)}`, after dividing `ĥ` by `φ(m)`.
* `D0_finite_model` — the small-A-cusps statement for `h = 1_{U'}`, `U' ⊆ (ℤ/m)^*`,
  `U' ≠ ∅`, `K = φ(m)/|U'|`: `|Spec_{1/A}(U')| ≤ A² K Γ_m(S,ε)` with
  `Γ_m = E_{x∈(ℤ/m)^*} |g(x)|²/R` (`card_unitsFinset`: `|(ℤ/m)^*| = φ(m)`), and
  `|Spec_{1/A}(U')| ≤ A² K · m/φ(m)`.
* Prime form of D0 (dictionary-note), for any finite `P ⊂ ℕ` and any finite set `X` of
  `A`-cusps (`IsCusp P A x` from `PaperA.Basic`; no spacing is needed), with
  `ε_x = conj(T(x))/|T(x)|`, `g(t) = ∑_{x∈X} ε_x e(xt)`:
  * `D0_prime_lower` — `R|P|/A ≤ ∑_{p∈P} Re g(p)`;
  * `D0_prime_cs` — `(R|P|/A)² ≤ |P| ∑_{p∈P} |g(p)|²`;
  * `D0_prime_card_le` — `R ≤ A² K (log N/N) ∑_{p∈P} |g(p)|²/R`, `K = N/(|P| log N)`, `N > 1`;
  * `D0_prime_card_le_RS` — for `P ⊆ {primes ≤ N}`, `P ≠ ∅`:
    `R ≤ (1 + 3/(2 log N)) A² K Γ^pr_N(X, ε)`, `Γ^pr_N = ∑_{p≤N} |g(p)|²/(π(N) R)`,
    under the explicit hypothesis `H_RS : π(N) < N/log N · (1 + 3/(2 log N))`
    (Rosser–Schoenfeld 1962, Thm 1 (3.2); not in Mathlib, so it is a hypothesis).

## NOT formalized here

* The equality case of D0 (conditions (i)–(iii) of the dictionary-note group form) and
  the coset example showing that equality is attained.
* `Γ_m(S,ε) ≤ Γ*(R)`, the identification of `Γ_m` with the FDS functional (CRT step),
  the Schur-product bound `Γ*(R) ≤ ∏_{i≤R-1} (1 + c_{p_i})`, and the Mertens consequence
  `R ≤ (e^γ + o(1)) A² K log(A² K)`.
* The Rosser–Schoenfeld bound itself (it enters only as the hypothesis `H_RS`; `Final`
  derives `H_RS` from `Hyp.RS62Theorem1Upper`), and any bound for `∑_{p≤N} |g(p)|²` (large sieve
  / Ramaré's inequalities).
* The transfer from the finite model to cusps of prime sets (PNT in APs).
-/

namespace PaperA
namespace CuspCS

open Complex Finset

noncomputable section

variable {m : ℕ} [NeZero m]

/-! ### The additive character and Parseval -/

/-- The standard additive character `ψ(y) = e(y.val / m)` of `ℤ/m` (Mathlib's
`ZMod.stdAddChar`). -/
def psi (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ := ZMod.stdAddChar

/-- `ψ(y) = e(y.val/m)`, with `e = PaperA.eC`. -/
lemma psi_apply (y : ZMod m) : psi m y = eC ((y.val : ℝ) / m) := by
  rw [psi, ZMod.stdAddChar_apply, ZMod.toCircle_apply, eC]
  congr 1
  push_cast
  ring

/-- `ψ(b x) = e(b x / m)` computed with the representatives `b.val, x.val`. -/
lemma psi_mul_val (b x : ZMod m) : psi m (b * x) = eC ((b.val : ℝ) * x.val / m) := by
  have hbx : b * x = ((b.val * x.val : ℕ) : ZMod m) := by
    push_cast
    simp [ZMod.natCast_val, ZMod.cast_id]
  rw [psi, hbx, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, eC]
  congr 1
  push_cast
  ring

lemma norm_psi (y : ZMod m) : ‖psi m y‖ = 1 := by
  rw [psi_apply]; exact norm_eC _

/-- Orthogonality: `∑_x ψ(x c) = m·[c = 0]`. -/
lemma sum_psi_mul (c : ZMod m) :
    ∑ x : ZMod m, psi m (x * c) = if c = 0 then (m : ℂ) else 0 := by
  classical
  unfold psi
  rw [AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar m)]
  simp [ZMod.card]

/-- **Parseval over `ℤ/m`.** `∑_{x∈ℤ/m} |∑_{b∈S} c_b ψ(bx)|² = m ∑_{b∈S} |c_b|²`. -/
theorem parseval (S : Finset (ZMod m)) (c : ZMod m → ℂ) :
    ∑ x : ZMod m, ‖∑ b ∈ S, c b * psi m (b * x)‖ ^ 2 = (m : ℝ) * ∑ b ∈ S, ‖c b‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  have hconj : ∀ x : ZMod m, (starRingEnd ℂ) (∑ b ∈ S, c b * psi m (b * x))
      = ∑ b' ∈ S, (starRingEnd ℂ) (c b') * psi m (-(b' * x)) := by
    intro x
    rw [map_sum]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    rw [map_mul, AddChar.map_neg_eq_conj]
  simp_rw [hconj, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ b ∈ S, ∀ b' ∈ S, ∑ x : ZMod m, c b * psi m (b * x) *
      ((starRingEnd ℂ) (c b') * psi m (-(b' * x)))
      = c b * (starRingEnd ℂ) (c b') * (if b - b' = 0 then (m : ℂ) else 0) := by
    intro b _ b' _
    rw [← sum_psi_mul (b - b'), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : psi m (b * x) * psi m (-(b' * x)) = psi m (x * (b - b')) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc c b * psi m (b * x) * ((starRingEnd ℂ) (c b') * psi m (-(b' * x)))
        = c b * (starRingEnd ℂ) (c b') * (psi m (b * x) * psi m (-(b' * x))) := by ring
      _ = _ := by rw [this]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.sum_comm, Finset.sum_congr rfl (key b hb)]
  simp [sub_eq_zero, mul_ite, Finset.sum_ite_eq, hb]
  ring

/-! ### The finite model: definitions -/

/-- `ĥ(b) = ∑_{x∈ℤ/m} h(x) ψ(bx)`. -/
def hhat (h : ZMod m → ℝ) (b : ZMod m) : ℂ := ∑ x : ZMod m, (h x : ℂ) * psi m (b * x)

/-- `n = ∑_x h(x)` (for `h = 1_{U'}` this is `|U'|`). -/
def mass (h : ZMod m → ℝ) : ℝ := ∑ x : ZMod m, h x

/-- `Spec_{1/A}(h) = {b ∈ ℤ/m : ‖ĥ(b)‖ ≥ n/A}`. -/
def Spec (h : ZMod m → ℝ) (A : ℝ) : Finset (ZMod m) :=
  Finset.univ.filter (fun b => mass h / A ≤ ‖hhat h b‖)

lemma mem_Spec {h : ZMod m → ℝ} {A : ℝ} {b : ZMod m} :
    b ∈ Spec h A ↔ mass h / A ≤ ‖hhat h b‖ := by
  simp [Spec]

/-- The phases `ε_b = conj(ĥ(b))/‖ĥ(b)‖` (equal to `0` if `ĥ(b) = 0`, which does not
happen on `Spec h A` when `n, A > 0`). -/
def phase (h : ZMod m → ℝ) (b : ZMod m) : ℂ :=
  (starRingEnd ℂ) (hhat h b) / (‖hhat h b‖ : ℂ)

/-- `g(x) = ∑_{b∈S} ε_b ψ(bx)`. -/
def gfun (h : ZMod m → ℝ) (S : Finset (ZMod m)) (x : ZMod m) : ℂ :=
  ∑ b ∈ S, phase h b * psi m (b * x)

/-- `K = φ(m)/n`. -/
def Kdens (h : ZMod m → ℝ) : ℝ := (Nat.totient m : ℝ) / mass h

/-- `Γ = (φ(m) R)⁻¹ ∑_{x∈U} ‖g(x)‖²` with `R = |S|`; for `U = (ℤ/m)^*` this is
`E_{x∈U} |g(x)|² / R`. -/
def GammaFin (h : ZMod m → ℝ) (U S : Finset (ZMod m)) : ℝ :=
  (1 / ((Nat.totient m : ℝ) * S.card)) * ∑ x ∈ U, ‖gfun h S x‖ ^ 2

lemma totient_pos_real : (0 : ℝ) < (Nat.totient m : ℝ) := by
  exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))

lemma phase_mul_hhat (h : ZMod m → ℝ) (b : ZMod m) :
    phase h b * hhat h b = (‖hhat h b‖ : ℂ) := by
  by_cases h0 : hhat h b = 0
  · simp [phase, h0]
  · have hn : (‖hhat h b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    rw [phase, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
    ring

lemma norm_phase_le (h : ZMod m → ℝ) (b : ZMod m) : ‖phase h b‖ ≤ 1 := by
  rw [phase, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

/-- On `Spec h A` (with `n > 0`, `A > 0`) the phases are unimodular. -/
lemma norm_phase_eq_one {h : ZMod m → ℝ} {A : ℝ} (hn : 0 < mass h) (hA : 0 < A)
    {b : ZMod m} (hb : b ∈ Spec h A) : ‖phase h b‖ = 1 := by
  have hpos : 0 < ‖hhat h b‖ := lt_of_lt_of_le (div_pos hn hA) (mem_Spec.mp hb)
  rw [phase, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self hpos.ne'

/-- The normalisation of the dictionary-note group form: `b ∈ Spec_{1/A}(h)` iff
`|ĥ(b)/φ(m)| ≥ 1/(AK)`, i.e. `|E_{x∈(ℤ/m)^*} h(x) e(bx/m)| ≥ 1/(AK)` when `h` lives on
the units. -/
lemma mem_Spec_iff_normalized {h : ZMod m → ℝ} {A : ℝ} (hn : 0 < mass h) (hA : 0 < A)
    (b : ZMod m) :
    b ∈ Spec h A ↔ 1 / (A * Kdens h) ≤ ‖hhat h b / (Nat.totient m : ℂ)‖ := by
  have hφ := (totient_pos_real (m := m))
  have e1 : 1 / (A * Kdens h) = (mass h / A) / (Nat.totient m : ℝ) := by
    unfold Kdens
    field_simp
  have e2 : ‖hhat h b / (Nat.totient m : ℂ)‖ = ‖hhat h b‖ / (Nat.totient m : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
  rw [mem_Spec, e1, e2, div_le_div_iff_of_pos_right hφ]

lemma mass_eq_sum_U {h : ZMod m → ℝ} {U : Finset (ZMod m)} (hsupp : ∀ x, x ∉ U → h x = 0) :
    mass h = ∑ x ∈ U, h x := by
  rw [mass]
  exact (Finset.sum_subset (Finset.subset_univ U) (fun x _ hx => hsupp x hx)).symm

lemma hhat_eq_sum_U {h : ZMod m → ℝ} {U : Finset (ZMod m)} (hsupp : ∀ x, x ∉ U → h x = 0)
    (b : ZMod m) : hhat h b = ∑ x ∈ U, (h x : ℂ) * psi m (b * x) := by
  rw [hhat]
  refine (Finset.sum_subset (Finset.subset_univ U) (fun x _ hx => ?_)).symm
  simp [hsupp x hx]

/-! ### D0 in the finite model -/

/-- Key identity: `∑_{x∈U} h(x) g(x) = ∑_{b∈S} |ĥ(b)|`. -/
lemma sum_h_mul_g {h : ZMod m → ℝ} {U : Finset (ZMod m)} (hsupp : ∀ x, x ∉ U → h x = 0)
    (S : Finset (ZMod m)) :
    ∑ x ∈ U, (h x : ℂ) * gfun h S x = ∑ b ∈ S, (‖hhat h b‖ : ℂ) := by
  simp_rw [gfun, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← phase_mul_hhat, hhat_eq_sum_U hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- **D0, first step.** For `S ⊆ Spec_{1/A}(h)`, `R = |S|`:
`R·n/A ≤ ∑_{x∈U} h(x)·Re g(x)`. (Only the support of `h` in `U` is used.) -/
theorem D0_lower {h : ZMod m → ℝ} {U : Finset (ZMod m)} (hsupp : ∀ x, x ∉ U → h x = 0)
    {A : ℝ} {S : Finset (ZMod m)} (hS : S ⊆ Spec h A) :
    (S.card : ℝ) * mass h / A ≤ ∑ x ∈ U, h x * (gfun h S x).re := by
  have hre : ∑ x ∈ U, h x * (gfun h S x).re = ∑ b ∈ S, ‖hhat h b‖ := by
    have := congrArg Complex.re (sum_h_mul_g hsupp S)
    simpa [Complex.re_sum, Complex.re_ofReal_mul] using this
  rw [hre, mul_div_assoc]
  have : ∑ _b ∈ S, mass h / A ≤ ∑ b ∈ S, ‖hhat h b‖ :=
    Finset.sum_le_sum (fun b hb => mem_Spec.mp (hS hb))
  simpa using this

/-- **D0, Cauchy–Schwarz step.** `(R n/A)² ≤ n · ∑_{x∈U} ‖g(x)‖²` for `0 ≤ h ≤ 1`
supported on `U`, `A > 0`. -/
theorem D0_sq {h : ZMod m → ℝ} {U : Finset (ZMod m)} (hsupp : ∀ x, x ∉ U → h x = 0)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1)
    {A : ℝ} (hA : 0 < A) {S : Finset (ZMod m)} (hS : S ⊆ Spec h A) :
    ((S.card : ℝ) * mass h / A) ^ 2 ≤ mass h * ∑ x ∈ U, ‖gfun h S x‖ ^ 2 := by
  have hn : 0 ≤ mass h := Finset.sum_nonneg (fun x _ => h0 x)
  have hlow := D0_lower hsupp hS
  have hpos : 0 ≤ (S.card : ℝ) * mass h / A := by positivity
  calc ((S.card : ℝ) * mass h / A) ^ 2
      ≤ (∑ x ∈ U, h x * (gfun h S x).re) ^ 2 := pow_le_pow_left₀ hpos hlow 2
    _ ≤ (∑ x ∈ U, h x ^ 2) * ∑ x ∈ U, (gfun h S x).re ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ x ∈ U, h x) * ∑ x ∈ U, ‖gfun h S x‖ ^ 2 := by
        apply mul_le_mul
        · refine Finset.sum_le_sum (fun x _ => ?_)
          nlinarith [h0 x, h1 x]
        · refine Finset.sum_le_sum (fun x _ => ?_)
          nlinarith [Complex.sq_norm_sub_sq_re (gfun h S x), sq_nonneg (gfun h S x).im]
        · exact Finset.sum_nonneg (fun x _ => sq_nonneg _)
        · exact Finset.sum_nonneg (fun x _ => h0 x)
    _ = mass h * ∑ x ∈ U, ‖gfun h S x‖ ^ 2 := by rw [mass_eq_sum_U hsupp]

/-- Parseval for `g`: `∑_{x∈ℤ/m} ‖g(x)‖² = m·R` on `Spec h A` (unimodular phases). -/
theorem parseval_gfun {h : ZMod m → ℝ} {A : ℝ} (hn : 0 < mass h) (hA : 0 < A)
    {S : Finset (ZMod m)} (hS : S ⊆ Spec h A) :
    ∑ x : ZMod m, ‖gfun h S x‖ ^ 2 = (m : ℝ) * S.card := by
  unfold gfun
  rw [parseval S (phase h)]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [norm_phase_eq_one hn hA (hS hb)]
  simp

/-- `∑_{x∈U} ‖g(x)‖² ≤ m·R` (Parseval over all of `ℤ/m`; any `U`, any `h`). -/
theorem sum_norm_gfun_sq_le (h : ZMod m → ℝ) (U S : Finset (ZMod m)) :
    ∑ x ∈ U, ‖gfun h S x‖ ^ 2 ≤ (m : ℝ) * S.card := by
  calc ∑ x ∈ U, ‖gfun h S x‖ ^ 2 ≤ ∑ x : ZMod m, ‖gfun h S x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
          (fun x _ _ => sq_nonneg _)
    _ = (m : ℝ) * ∑ b ∈ S, ‖phase h b‖ ^ 2 := parseval S (phase h)
    _ ≤ (m : ℝ) * ∑ _b ∈ S, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum (fun b _ => ?_)
        have := norm_phase_le h b
        have := norm_nonneg (phase h b)
        nlinarith
    _ = (m : ℝ) * S.card := by simp

/-- **D0, trivial consequence.** `R ≤ A² · m/n`. -/
theorem D0_card_le {h : ZMod m → ℝ} {U : Finset (ZMod m)} (hsupp : ∀ x, x ∉ U → h x = 0)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (hn : 0 < mass h)
    {A : ℝ} (hA : 0 < A) {S : Finset (ZMod m)} (hS : S ⊆ Spec h A) :
    (S.card : ℝ) ≤ A ^ 2 * ((m : ℝ) / mass h) := by
  have key := (D0_sq hsupp h0 h1 hA hS).trans
    (mul_le_mul_of_nonneg_left (sum_norm_gfun_sq_le h U S) hn.le)
  set R : ℝ := (S.card : ℝ) with hR
  set n := mass h
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  rcases hR0.lt_or_eq with hRpos | hReq
  · rw [mul_div_assoc', le_div_iff₀ hn]
    have e : (R * n / A) ^ 2 = R * (R * n * n) / A ^ 2 := by ring
    rw [e, div_le_iff₀ (by positivity)] at key
    have : R * (R * n * n) ≤ R * (n * m * A ^ 2) := by nlinarith
    have := le_of_mul_le_mul_left this hRpos
    nlinarith
  · rw [← hReq]; positivity

/-- **D0, trivial consequence, `K`-form.** `R ≤ A² K (m/φ(m))` with `K = φ(m)/n`. -/
theorem D0_card_le_K {h : ZMod m → ℝ} {U : Finset (ZMod m)} (hsupp : ∀ x, x ∉ U → h x = 0)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (hn : 0 < mass h)
    {A : ℝ} (hA : 0 < A) {S : Finset (ZMod m)} (hS : S ⊆ Spec h A) :
    (S.card : ℝ) ≤ A ^ 2 * Kdens h * ((m : ℝ) / Nat.totient m) := by
  have e : A ^ 2 * Kdens h * ((m : ℝ) / Nat.totient m) = A ^ 2 * ((m : ℝ) / mass h) := by
    have := (totient_pos_real (m := m)).ne'
    unfold Kdens
    field_simp
  rw [e]
  exact D0_card_le hsupp h0 h1 hn hA hS

/-- **D0, general form.** `R ≤ A² K Γ` with `K = φ(m)/n` and
`Γ = (φ(m) R)⁻¹ ∑_{x∈U} ‖g(x)‖²`. -/
theorem D0_card_le_K_Gamma {h : ZMod m → ℝ} {U : Finset (ZMod m)}
    (hsupp : ∀ x, x ∉ U → h x = 0)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (hn : 0 < mass h)
    {A : ℝ} (hA : 0 < A) {S : Finset (ZMod m)} (hS : S ⊆ Spec h A) :
    (S.card : ℝ) ≤ A ^ 2 * Kdens h * GammaFin h U S := by
  have key := D0_sq hsupp h0 h1 hA hS
  set R : ℝ := (S.card : ℝ) with hR
  set n := mass h with hn_def
  set Sg := ∑ x ∈ U, ‖gfun h S x‖ ^ 2 with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hφ := (totient_pos_real (m := m))
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  rcases hR0.lt_or_eq with hRpos | hReq
  · have e : A ^ 2 * Kdens h * GammaFin h U S = A ^ 2 * Sg / (n * R) := by
      unfold Kdens GammaFin
      rw [← hR, ← hSg, ← hn_def]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have e2 : (R * n / A) ^ 2 = R * R * n * n / A ^ 2 := by ring
    rw [e2, div_le_iff₀ (by positivity)] at key
    nlinarith
  · rw [← hReq]
    unfold Kdens GammaFin
    positivity

/-! ### The unit group and indicator functions -/

/-- The unit group `(ℤ/m)^*` as a finset of `ℤ/m`. -/
def unitsFinset (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.map ⟨Units.val, Units.val_injective⟩

lemma mem_unitsFinset {x : ZMod m} : x ∈ unitsFinset m ↔ IsUnit x := by
  simp [unitsFinset, IsUnit, eq_comm]

lemma card_unitsFinset : (unitsFinset m).card = Nat.totient m := by
  rw [unitsFinset, Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient]

/-- The indicator function `1_V : ℤ/m → ℝ`. -/
def ind (V : Finset (ZMod m)) (x : ZMod m) : ℝ := if x ∈ V then 1 else 0

lemma mass_ind (V : Finset (ZMod m)) : mass (ind V) = V.card := by
  simp [mass, ind, Finset.sum_ite_mem]

/-- `ĥ(b)` for `h = 1_V` is `∑_{x∈V} ψ(bx)`. -/
lemma hhat_ind (V : Finset (ZMod m)) (b : ZMod m) :
    hhat (ind V) b = ∑ x ∈ V, psi m (b * x) := by
  rw [hhat_eq_sum_U (U := V) (fun x hx => by simp [ind, hx])]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp [ind, hx]

/-- **D0, small-A-cusps form.** Let `∅ ≠ U' ⊆ (ℤ/m)^*`, `K = φ(m)/|U'|`, `A > 0`,
`S = Spec_{1/A}(U') = {b : |∑_{x∈U'} ψ(bx)| ≥ |U'|/A}`, `R = |S|`. Then
`R ≤ A² K Γ_m(S,ε)` with `Γ_m(S,ε) = (φ(m)R)⁻¹ ∑_{x∈(ℤ/m)^*} |g(x)|²`, and
`R ≤ A² K · m/φ(m)`. -/
theorem D0_finite_model {V : Finset (ZMod m)} (hV : V ⊆ unitsFinset m) (hVne : V.Nonempty)
    {A : ℝ} (hA : 0 < A) :
    ((Spec (ind V) A).card : ℝ) ≤ A ^ 2 * ((Nat.totient m : ℝ) / V.card) *
        GammaFin (ind V) (unitsFinset m) (Spec (ind V) A) ∧
    ((Spec (ind V) A).card : ℝ) ≤ A ^ 2 * ((Nat.totient m : ℝ) / V.card) *
        ((m : ℝ) / Nat.totient m) := by
  have hsupp : ∀ x, x ∉ unitsFinset m → ind V x = 0 := by
    intro x hx
    have : x ∉ V := fun h => hx (hV h)
    simp [ind, this]
  have h0 : ∀ x, 0 ≤ ind V x := fun x => by unfold ind; split_ifs <;> norm_num
  have h1 : ∀ x, ind V x ≤ 1 := fun x => by unfold ind; split_ifs <;> norm_num
  have hn : 0 < mass (ind V) := by
    rw [mass_ind]; exact_mod_cast hVne.card_pos
  have hK : Kdens (ind V) = (Nat.totient m : ℝ) / V.card := by rw [Kdens, mass_ind]
  refine ⟨?_, ?_⟩
  · rw [← hK]; exact D0_card_le_K_Gamma hsupp h0 h1 hn hA subset_rfl
  · rw [← hK]; exact D0_card_le_K hsupp h0 h1 hn hA subset_rfl

/-! ### D0, prime form -/

/-- `ε_α = conj(T(α))/|T(α)|` (`0` if `T(α) = 0`). -/
def phaseP (P : Finset ℕ) (α : ℝ) : ℂ := (starRingEnd ℂ) (T P α) / (‖T P α‖ : ℂ)

/-- `g(t) = ∑_{x∈X} ε_x e(x t)`. -/
def gP (P : Finset ℕ) (X : Finset ℝ) (t : ℝ) : ℂ := ∑ x ∈ X, phaseP P x * eC (x * t)

lemma phaseP_mul_T (P : Finset ℕ) (α : ℝ) : phaseP P α * T P α = (‖T P α‖ : ℂ) := by
  by_cases h0 : T P α = 0
  · simp [phaseP, h0]
  · have hn : (‖T P α‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    rw [phaseP, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
    ring

/-- `∑_{p∈P} g(p) = ∑_{x∈X} |T(x)|`. -/
lemma sum_gP (P : Finset ℕ) (X : Finset ℝ) :
    ∑ p ∈ P, gP P X p = ∑ x ∈ X, (‖T P x‖ : ℂ) := by
  simp_rw [gP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← phaseP_mul_T, T, Finset.mul_sum]

/-- **D0, prime form, first step.** If every `x ∈ X` is an `A`-cusp of `P`, then
`R |P|/A ≤ ∑_{p∈P} Re g(p)`, `R = |X|`. -/
theorem D0_prime_lower {P : Finset ℕ} {A : ℝ} {X : Finset ℝ} (hX : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) * P.card / A ≤ ∑ p ∈ P, (gP P X p).re := by
  have hre : ∑ p ∈ P, (gP P X p).re = ∑ x ∈ X, ‖T P x‖ := by
    have := congrArg Complex.re (sum_gP P X)
    simpa [Complex.re_sum] using this
  rw [hre, mul_div_assoc]
  have : ∑ _x ∈ X, (P.card : ℝ) / A ≤ ∑ x ∈ X, ‖T P x‖ :=
    Finset.sum_le_sum (fun x hx => hX x hx)
  simpa using this

/-- **D0, prime form, Cauchy–Schwarz step.** `(R|P|/A)² ≤ |P| ∑_{p∈P} |g(p)|²`. -/
theorem D0_prime_cs {P : Finset ℕ} {A : ℝ} (hA : 0 < A) {X : Finset ℝ}
    (hX : ∀ x ∈ X, IsCusp P A x) :
    ((X.card : ℝ) * P.card / A) ^ 2 ≤ P.card * ∑ p ∈ P, ‖gP P X p‖ ^ 2 := by
  have hpos : 0 ≤ (X.card : ℝ) * P.card / A := by positivity
  calc ((X.card : ℝ) * P.card / A) ^ 2
      ≤ (∑ p ∈ P, (1 : ℝ) * (gP P X p).re) ^ 2 := by
        simp only [one_mul]; exact pow_le_pow_left₀ hpos (D0_prime_lower hX) 2
    _ ≤ (∑ p ∈ P, (1 : ℝ) ^ 2) * ∑ p ∈ P, (gP P X p).re ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (P.card : ℝ) * ∑ p ∈ P, ‖gP P X p‖ ^ 2 := by
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum (fun p _ => ?_)
        nlinarith [Complex.sq_norm_sub_sq_re (gP P X p), sq_nonneg (gP P X p).im]

/-- `K = N/(|P| log N)`. -/
def Kpr (N : ℕ) (P : Finset ℕ) : ℝ := (N : ℝ) / (P.card * Real.log N)

/-- **D0, prime form.** `R ≤ A² K (log N/N) ∑_{p∈P} |g(p)|²/R` for `N > 1`, `P ≠ ∅`. -/
theorem D0_prime_card_le {N : ℕ} (hN : 1 < N) {P : Finset ℕ} (hP : P.Nonempty)
    {A : ℝ} (hA : 0 < A) {X : Finset ℝ} (hX : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) ≤ A ^ 2 * Kpr N P * (Real.log N / N) *
      ((∑ p ∈ P, ‖gP P X p‖ ^ 2) / X.card) := by
  have key := D0_prime_cs hA hX
  set R : ℝ := (X.card : ℝ) with hR
  set Sg := ∑ p ∈ P, ‖gP P X p‖ ^ 2 with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := by positivity
  have e : A ^ 2 * Kpr N P * (Real.log N / N) * (Sg / R) = A ^ 2 * Sg / (P.card * R) := by
    unfold Kpr
    field_simp
  rw [e]
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  rcases hR0.lt_or_eq with hRpos | hReq
  · rw [le_div_iff₀ (by positivity)]
    have e2 : (R * P.card / A) ^ 2 = R * R * P.card * P.card / A ^ 2 := by ring
    rw [e2, div_le_iff₀ (by positivity)] at key
    nlinarith
  · rw [← hReq]; simp

/-- `Γ^pr_N(X, ε) = ∑_{p≤N} |g(p)|² / (π(N) R)`. -/
def GammaPr (N : ℕ) (P : Finset ℕ) (X : Finset ℝ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, ‖gP P X p‖ ^ 2) / ((Nat.primeCounting N : ℝ) * X.card)

/-- **D0, prime form with Rosser–Schoenfeld.** For `∅ ≠ P ⊆ {primes ≤ N}`, `N > 1`, and a
finite set `X` of `A`-cusps of `P`:
`R ≤ (1 + 3/(2 log N)) A² K Γ^pr_N(X, ε)`, assuming the Rosser–Schoenfeld bound `H_RS`. -/
theorem D0_prime_card_le_RS {N : ℕ} (hN : 1 < N) {P : Finset ℕ} (hPN : P ⊆ Nat.primesLE N)
    (hP : P.Nonempty) {A : ℝ} (hA : 0 < A) {X : Finset ℝ} (hX : ∀ x ∈ X, IsCusp P A x)
    (H_RS : (Nat.primeCounting N : ℝ) <
      (N : ℝ) / Real.log N * (1 + 3 / (2 * Real.log N))) :
    (X.card : ℝ) ≤ (1 + 3 / (2 * Real.log N)) * A ^ 2 * Kpr N P * GammaPr N P X := by
  have h1 := D0_prime_card_le hN hP hA hX
  set R : ℝ := (X.card : ℝ) with hR
  set L := Real.log N with hL_def
  set S1 := ∑ p ∈ P, ‖gP P X p‖ ^ 2 with hS1
  set S2 := ∑ p ∈ Nat.primesLE N, ‖gP P X p‖ ^ 2 with hS2
  have hS12 : S1 ≤ S2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hPN (fun x _ _ => sq_nonneg _)
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := by positivity
  have hpi : (0 : ℝ) < Nat.primeCounting N := by
    have : 0 < (Nat.primesLE N).card := (hP.mono hPN).card_pos
    rw [Nat.primesLE_card_eq_primeCounting] at this
    exact_mod_cast this
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  rcases hR0.lt_or_eq with hRpos | hReq
  · -- `c := (1 + 3/(2L)) (N/L) / π(N) ≥ 1` by `H_RS`
    set c := (1 + 3 / (2 * L)) * ((N : ℝ) / L) / Nat.primeCounting N with hc
    have hc1 : 1 ≤ c := by
      rw [hc, le_div_iff₀ hpi, one_mul]
      have : (N : ℝ) / L * (1 + 3 / (2 * L)) = (1 + 3 / (2 * L)) * ((N : ℝ) / L) := by ring
      linarith
    have e : (1 + 3 / (2 * L)) * A ^ 2 * Kpr N P * GammaPr N P X
        = c * (A ^ 2 * Kpr N P * (L / N) * (S2 / R)) := by
      unfold Kpr GammaPr
      rw [← hR, ← hS2, ← hL_def, hc]
      field_simp
    rw [e]
    have h2 : A ^ 2 * Kpr N P * (L / N) * (S1 / R) ≤ A ^ 2 * Kpr N P * (L / N) * (S2 / R) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold Kpr; positivity)
      exact div_le_div_of_nonneg_right hS12 hR0
    have h3 : 0 ≤ A ^ 2 * Kpr N P * (L / N) * (S2 / R) := by
      unfold Kpr; positivity
    calc R ≤ A ^ 2 * Kpr N P * (L / N) * (S1 / R) := h1
      _ ≤ A ^ 2 * Kpr N P * (L / N) * (S2 / R) := h2
      _ = 1 * (A ^ 2 * Kpr N P * (L / N) * (S2 / R)) := (one_mul _).symm
      _ ≤ c * (A ^ 2 * Kpr N P * (L / N) * (S2 / R)) := mul_le_mul_of_nonneg_right hc1 h3
  · have hX0 : (X.card : ℝ) = 0 := by linarith
    rw [← hReq]
    unfold GammaPr
    rw [hX0]
    simp

end

end CuspCS
end PaperA

#print axioms PaperA.CuspCS.parseval
#print axioms PaperA.CuspCS.parseval_gfun
#print axioms PaperA.CuspCS.psi_mul_val
#print axioms PaperA.CuspCS.mem_Spec_iff_normalized
#print axioms PaperA.CuspCS.D0_lower
#print axioms PaperA.CuspCS.D0_sq
#print axioms PaperA.CuspCS.sum_norm_gfun_sq_le
#print axioms PaperA.CuspCS.D0_card_le
#print axioms PaperA.CuspCS.D0_card_le_K
#print axioms PaperA.CuspCS.D0_card_le_K_Gamma
#print axioms PaperA.CuspCS.D0_finite_model
#print axioms PaperA.CuspCS.D0_prime_lower
#print axioms PaperA.CuspCS.D0_prime_cs
#print axioms PaperA.CuspCS.D0_prime_card_le
#print axioms PaperA.CuspCS.D0_prime_card_le_RS

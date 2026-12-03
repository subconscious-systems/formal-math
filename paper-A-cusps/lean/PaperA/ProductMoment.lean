import Mathlib
import PaperA.Basic

/-!
# Paper A — the moment method for CRT product sets (`thm:finite-product`, `lem:moment`)

DRAFT. The informal proofs were produced and audited by AI agents (claim `C6` of the
`K-uniform` lens, and claim `L1` of the `small-A-cusps` lens, in `PROVE.json`); the Lean
statements below are machine-checked, but only the parts listed here.

This file formalizes **Steps 1–2** of the proof of Theorem 1.7(b) (`thm:finite-product`):
the CRT factorisation, per-factor Parseval, the factorised `L^{2s}` moment with the Markov
count, the per-prime bound, and the resulting `K`-form. It also gives the left-hand side of
Lemma `lem:moment` exactly, as a product over the primes.

## Setting
* One factor (`ZMod N`, `N ≥ 1`, any complex additive character `ψ`):
  `hhat1 ψ V t = ∑_{x∈V} ψ(t x)`, `rho1 ψ V t = ‖hhat1 ψ V t‖ / |V|`,
  `lam1 ψ V = max_{t≠0} rho1 ψ V t`. For the standard character `ZMod.stdAddChar`,
  `hhat1 = ∑_{x∈V} e(tx/N)` (`hhat1_std`, using `PaperA.eC`).
* Abstract product: `ι` finite, `G_i = ZMod (p i)`, `V = ∏_i V_i` (`Fintype.piFinset V`),
  `hhat ψ V t = ∑_{x∈V} ∏_i ψ_i(t_i x_i)`, `specProd ψ V A = {t : ‖hhat t‖ ≥ |V|/A}`.
* Residue-class model: `e : ZMod m ≃+* ∀ i, ZMod (p i)` any ring isomorphism (e.g. the CRT
  isomorphism `ZMod.prodEquivPi`), `U = crtSet e V = {x : e x ∈ ∏ V_i}`,
  `hhatZ U b = ∑_{x∈U} e(xb/m)`, `specZ U A = Spec_{1/A}(U) = {b : ‖hhatZ U b‖ ≥ |U|/A}`.

## Map: Lean theorem ↦ paper statement
* (1) `hhat_eq_prod`, `rho_eq_prod`: `ĥ(t) = ∏_i ĥ_i(t_i)` and `|ĥ(t)|/|V| = ∏_i ρ_i(t_i)`
  (proof of `thm:finite-product`, Step 1, "By CRT …"; `L1` step 2).
* (2) `parseval_one`, `parseval_rho`: `∑_t |ĥ_i(t)|² = p_i |V_i|`, i.e. `∑_t ρ_i(t)² = p_i/|V_i|`,
  for every primitive character (Step 2, "using `Σ_t ρ_p² = p/v_p`").
* (3) `card_specProd_le`: `#{t : ‖ĥ(t)‖ ≥ |V|/A} ≤ A^{2s} ∏_i ∑_t ρ_i(t)^{2s}`
  (Step 1, `1_T ≤ (Aρ)^{2s}`), with `moment_prod_eq` the factorised moment identity.
* (4) `moment_one_le`, `moment_one_le_lam1`: `∑_t ρ_i(t)^{2+2δ} ≤ 1 + λ_i^{2δ}(p_i/|V_i| - 1)`
  (Step 2, first display).
* (3)+(4): `card_specProd_le_lam` (abstract product).
* Transfer to `ZMod m`: `crtChar_isPrimitive`, `hhatZ_crt`, `card_specZ_crt`;
  `card_specZ_le_moment` (Step 1 in the paper's model, standard characters `e(tx/p_i)`);
  `card_specZ_le_lam` and `card_spec_crtProduct_le` (Steps 1–2:
  `|Spec_{1/A}(U)| ≤ A^{2+2δ} ∏_i (1 + λ_i^{2δ}(p_i/|V_i| - 1))`, the latter for
  `U = {x mod ∏ p_i : x mod p_i ∈ V_i ∀ i}` with pairwise coprime `p_i`).
* `lem:moment`, left side: `moment_specZ_eq`
  (`∑_b (|ĥ(b)|/|U|)^r = ∏_i ∑_t ρ_i(t)^r`) and `moment_specZ_le`
  (`∑_b (|ĥ(b)|/|U|)^{2+2δ} ≤ K · exp(∑_i max(e_i,0))`).
* End of Step 2: `one_add_eq_kappa_mul` (`σ_p = κ_p r_p`, `r_p = 1 + e_p`),
  `prod_sigma_le_K_exp`, `card_specZ_le_K_exp`
  (`|Spec_{1/A}(U)| ≤ A^{2+2δ} K exp(∑_i e_i⁺)`), `eFac_le_inv`, `eFac_le_lam`
  (`e_p ≤ min(1/(p-1), λ_p^{2δ}/(p-1))`, the second using `w_p = p - v_p ≥ 1`).
* Step 3 pieces: `norm_hhat1_le_compl`, `lam1_le_compl` (bound (B2), `λ_p ≤ w_p/v_p`, here for
  every modulus `N` and every nonempty `V`), `one_sub_rpow_ge` (`1 - λ^{2δ} ≥ δ(1 - λ²)`).

## Generality and conventions
* The moduli `p i` are arbitrary positive integers (primality is not used) and the `V_i` are
  arbitrary nonempty subsets (the paper has `p` prime and `V_p ⊂ (ℤ/p)^*`).
* `Kprod V := ∏_i (p_i - 1)/|V_i|` is a definition. It equals the paper's `K = φ(m)/|U|` when
  the `p_i` are distinct primes, `m = ∏ p_i` and `V_i ⊂ (ℤ/p_i)^*`; that identification is
  NOT formalized here.
* Hypotheses `A > 0`, `s ≥ 0`, `δ ≥ 0` are weaker than the paper's `A ≥ 1`, `s = 1+δ ≥ 1`.
* No analytic input is used: there are no `H_...` hypotheses in this file.

## NOT formalized (precisely)
* Steps 3–7 of the proof of `thm:finite-product`: the bound (B1)
  `λ_p² ≤ 1 - (v-1)(2v-1)/(3p²)`; the case split (NF)/(Z)/(C) for `p ≥ (64/δ)²`; the greedy
  rearrangement; the Mertens-type estimates (M1) (Rosser–Schoenfeld) and (M2); the Chebyshev
  bounds for `θ(Y)`; and the final constant `C` (`= 4600` in the paper).
* Hence the conclusions `|Spec_{1/A}(U)| ≤ C A²K(log 2A + loglog 3K)` of `thm:finite-product`
  and `∑_b (|ĥ(b)|/|U|)^{2+2δ} ≤ e^{O(1)} K max(1/δ, loglog 3K)` of `lem:moment` are NOT proved
  here; only the reduction to `exp(∑_p e_p⁺)` is.
* The audit fixes of claim `C6` (the `p/(p-1)` factor and `1.5/log²Y` in (M2), the additive
  constant ≈ 11.3, the A-dependence of the constant in "(a) for products", the block-model
  extension labelled SKETCH) all concern Steps 6–7 or scope remarks. None of them touches
  Steps 1–2, so none changes a statement in this file.
* Sharpness in `K` (cosets), parts (a) and (c) of Theorem 1.7, and the transfer from residue
  classes to primes (PNT in APs) are not in this file.

**Superseded.**  Steps 3–7, (B1) (`FiniteProduct.lam_sq_le`), (M1)–(M3)
(`FiniteProduct.lem_s6_mertens`), the constants `430` and `4600` (`FiniteProduct.lem_moment`,
`FiniteProduct.thm_finite_product`, under `Hyp.RS62Theorem5`), the `∃ C` forms
(`FiniteProduct.moment_bigO`, `finite_product_bigO`, unconditional) and the identity
`Kprod = φ(m)/|U|` (`FiniteProduct.Kidx_prodSet`) are proved in `FiniteProduct.lean`; there the
greedy rearrangement and the `θ(Y)` bounds are replaced by a cut at
`T = max((64/δ)², 128 log 3K)`.  Theorem 1.7 (a), (c) and the sharpness in `K` are in
`FiniteCoset.lean`.
-/

namespace PaperA.ProductMoment

open Finset

noncomputable section

/-! ## One factor: `ĥ_V(t) = ∑_{x ∈ V} ψ(t x)` on `ZMod N` -/

section OneFactor

variable {N : ℕ}

/-- One-factor Fourier transform `ĥ_V(t) = ∑_{x ∈ V} ψ(t x)`. -/
def hhat1 (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) (t : ZMod N) : ℂ :=
  ∑ x ∈ V, ψ (t * x)

/-- Normalised one-factor transform `ρ_V(t) = ‖ĥ_V(t)‖ / |V|`. -/
def rho1 (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) (t : ZMod N) : ℝ :=
  ‖hhat1 ψ V t‖ / V.card

lemma rho1_nonneg (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) (t : ZMod N) :
    0 ≤ rho1 ψ V t :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

lemma hhat1_zero (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) :
    hhat1 ψ V 0 = V.card := by
  simp [hhat1]

lemma rho1_zero (ψ : AddChar (ZMod N) ℂ) {V : Finset (ZMod N)} (hV : V.Nonempty) :
    rho1 ψ V 0 = 1 := by
  have hc : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  rw [rho1, hhat1_zero, Complex.norm_natCast]
  exact div_self hc.ne'

/-- **Parseval** for one factor: `∑_t ‖ĥ_V(t)‖² = N · |V|` for a primitive character `ψ`. -/
theorem parseval_one [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive) (V : Finset (ZMod N)) :
    ∑ t, ‖hhat1 ψ V t‖ ^ 2 = (N : ℝ) * V.card := by
  have key : ∀ t, ((‖hhat1 ψ V t‖ : ℂ)) ^ 2 = ∑ x ∈ V, ∑ y ∈ V, ψ (t * (x - y)) := by
    intro t
    rw [← Complex.mul_conj', hhat1, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    ring_nf
  apply Complex.ofReal_injective
  push_cast
  rw [sum_congr rfl fun t _ => key t, Finset.sum_comm]
  have inner : ∀ x ∈ V, ∑ t : ZMod N, ∑ y ∈ V, ψ (t * (x - y)) = (N : ℂ) := by
    intro x hx
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
    simp [Finset.sum_ite_eq, hx]
  rw [sum_congr rfl inner]
  simp [mul_comm]

/-- Normalised Parseval: `∑_t ρ_V(t)² = N / |V|`. -/
theorem parseval_rho [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive) {V : Finset (ZMod N)}
    (hV : V.Nonempty) :
    ∑ t, rho1 ψ V t ^ 2 = (N : ℝ) / V.card := by
  have hc : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  simp_rw [rho1, div_pow]
  rw [← Finset.sum_div, parseval_one ψ hψ V]
  field_simp

/-- `λ_V = max_{t ≠ 0} ρ_V(t)` (a supremum over a finite set; `0` if `N = 1`). -/
def lam1 (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) : ℝ :=
  ⨆ t : {t : ZMod N // t ≠ 0}, rho1 ψ V t

lemma rho1_le_lam1 [NeZero N] (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) {t : ZMod N}
    (ht : t ≠ 0) : rho1 ψ V t ≤ lam1 ψ V :=
  le_ciSup (f := fun t : {t : ZMod N // t ≠ 0} => rho1 ψ V t)
    (Set.finite_range _).bddAbove ⟨t, ht⟩

/-- **Per-prime moment bound** (Step 2 of the proof of `thm:finite-product`): for `δ ≥ 0` and
any `λ` with `ρ_V(t) ≤ λ` for all `t ≠ 0`,
`∑_t ρ_V(t)^{2+2δ} ≤ 1 + λ^{2δ} (N/|V| - 1)`. -/
theorem moment_one_le [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive)
    {V : Finset (ZMod N)} (hV : V.Nonempty) {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : ∀ t, t ≠ 0 → rho1 ψ V t ≤ lam) :
    ∑ t, rho1 ψ V t ^ (2 + 2 * δ) ≤ 1 + lam ^ (2 * δ) * ((N : ℝ) / V.card - 1) := by
  have h0 : (0 : ZMod N) ∈ (univ : Finset (ZMod N)) := mem_univ _
  have hpar := parseval_rho ψ hψ hV
  rw [← Finset.add_sum_erase _ _ h0, rho1_zero ψ hV] at hpar
  rw [← Finset.add_sum_erase _ _ h0, rho1_zero ψ hV, Real.one_rpow]
  have hrest : ∑ t ∈ univ.erase (0 : ZMod N), rho1 ψ V t ^ 2 = (N : ℝ) / V.card - 1 := by
    linarith
  rw [← hrest, Finset.mul_sum]
  gcongr with t ht
  have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
  have hr := rho1_nonneg ψ V t
  rw [Real.rpow_add' hr (by positivity), Real.rpow_two, mul_comm]
  gcongr
  exact hlam t ht0

/-- Per-prime moment bound with the actual `λ_V = max_{t≠0} ρ_V(t)`. -/
theorem moment_one_le_lam1 [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive)
    {V : Finset (ZMod N)} (hV : V.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ t, rho1 ψ V t ^ (2 + 2 * δ) ≤ 1 + lam1 ψ V ^ (2 * δ) * ((N : ℝ) / V.card - 1) :=
  moment_one_le ψ hψ hV hδ fun _ ht => rho1_le_lam1 ψ V ht

/-- (B2 of the proof, generalised) For primitive `ψ` and `t ≠ 0`: `‖ĥ_V(t)‖ ≤ N - |V|`,
because the complete sum `∑_x ψ(t x)` vanishes. -/
theorem norm_hhat1_le_compl [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive)
    (V : Finset (ZMod N)) {t : ZMod N} (ht : t ≠ 0) :
    ‖hhat1 ψ V t‖ ≤ (N : ℝ) - V.card := by
  have hfull : ∑ x : ZMod N, ψ (t * x) = 0 := by
    simp_rw [mul_comm t]
    rw [AddChar.sum_mulShift _ hψ]
    simp [ht]
  have hsplit : hhat1 ψ V t = -∑ x ∈ Vᶜ, ψ (t * x) := by
    rw [hhat1, eq_neg_iff_add_eq_zero, Finset.sum_add_sum_compl, hfull]
  rw [hsplit, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [AddChar.norm_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl,
    ZMod.card]
  rw [Nat.cast_sub]
  simpa [ZMod.card] using Finset.card_le_univ V

/-- Consequently `λ_V ≤ (N - |V|) / |V|` (the bound `λ_p ≤ w_p / v_p`). -/
theorem lam1_le_compl [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive)
    {V : Finset (ZMod N)} (hV : V.Nonempty) :
    lam1 ψ V ≤ ((N : ℝ) - V.card) / V.card := by
  have hc : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hle : (V.card : ℝ) ≤ N := by
    have := Finset.card_le_univ V
    rw [ZMod.card] at this
    exact_mod_cast this
  refine Real.iSup_le (fun t => ?_) (div_nonneg (by linarith) hc.le)
  exact div_le_div_of_nonneg_right (norm_hhat1_le_compl ψ hψ V t.2) hc.le

/-- The standard character is `e(j/N)`: `stdAddChar j = eC (j.val / N)`. -/
lemma stdAddChar_eq_eC [NeZero N] (j : ZMod N) :
    (ZMod.stdAddChar j : ℂ) = eC ((j.val : ℝ) / N) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, eC]
  congr 1
  push_cast
  ring

/-- With the standard character, `ĥ_V(t) = ∑_{x ∈ V} e(t x / N)` (the paper's `V̂_p(t)`). -/
lemma hhat1_std [NeZero N] (V : Finset (ZMod N)) (t : ZMod N) :
    hhat1 ZMod.stdAddChar V t = ∑ x ∈ V, eC (((t * x).val : ℝ) / N) := by
  simp only [hhat1, stdAddChar_eq_eC]

end OneFactor

/-! ## The product setting `V = ∏_i V_i ⊂ ∏_i ZMod (p i)` -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ} [∀ i, NeZero (p i)]

/-- Product transform `ĥ(t) = ∑_{x ∈ V} ∏_i ψ_i(t_i x_i)`, `V = ∏_i V_i` (`Fintype.piFinset`). -/
def hhat (ψ : ∀ i, AddChar (ZMod (p i)) ℂ) (V : ∀ i, Finset (ZMod (p i)))
    (t : ∀ i, ZMod (p i)) : ℂ :=
  ∑ x ∈ Fintype.piFinset V, ∏ i, ψ i (t i * x i)

/-- The large spectrum `{t : ‖ĥ(t)‖ ≥ |V| / A}` of the product set. -/
def specProd (ψ : ∀ i, AddChar (ZMod (p i)) ℂ) (V : ∀ i, Finset (ZMod (p i))) (A : ℝ) :
    Finset (∀ i, ZMod (p i)) :=
  univ.filter fun t => ((Fintype.piFinset V).card : ℝ) / A ≤ ‖hhat ψ V t‖

omit [∀ i, NeZero (p i)] in
/-- **(1) Factorisation**: `ĥ(t) = ∏_i ĥ_i(t_i)`. -/
theorem hhat_eq_prod (ψ : ∀ i, AddChar (ZMod (p i)) ℂ) (V : ∀ i, Finset (ZMod (p i)))
    (t : ∀ i, ZMod (p i)) :
    hhat ψ V t = ∏ i, hhat1 (ψ i) (V i) (t i) := by
  simp only [hhat, hhat1]
  rw [Finset.prod_univ_sum]

omit [∀ i, NeZero (p i)] in
lemma card_piFinset_real (V : ∀ i, Finset (ZMod (p i))) :
    ((Fintype.piFinset V).card : ℝ) = ∏ i, ((V i).card : ℝ) := by
  rw [Fintype.card_piFinset]
  push_cast
  rfl

omit [∀ i, NeZero (p i)] in
/-- Normalised factorisation: `‖ĥ(t)‖ / |V| = ∏_i ρ_i(t_i)`. -/
theorem rho_eq_prod (ψ : ∀ i, AddChar (ZMod (p i)) ℂ) (V : ∀ i, Finset (ZMod (p i)))
    (t : ∀ i, ZMod (p i)) :
    ‖hhat ψ V t‖ / (Fintype.piFinset V).card = ∏ i, rho1 (ψ i) (V i) (t i) := by
  rw [hhat_eq_prod, norm_prod, card_piFinset_real, ← Finset.prod_div_distrib]
  rfl

/-- **Factorised moment identity**: `∑_t (‖ĥ(t)‖/|V|)^{r} = ∏_i ∑_{t_i} ρ_i(t_i)^{r}`. -/
theorem moment_prod_eq (ψ : ∀ i, AddChar (ZMod (p i)) ℂ) (V : ∀ i, Finset (ZMod (p i)))
    (r : ℝ) :
    ∑ t, (‖hhat ψ V t‖ / (Fintype.piFinset V).card) ^ r
      = ∏ i, ∑ u, rho1 (ψ i) (V i) u ^ r := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [rho_eq_prod, Real.finsetProd_rpow _ _ (fun i _ => rho1_nonneg _ _ _)]

/-- **(3) Moment (Markov) count**: for `A > 0`, `s ≥ 0` and all `V_i` nonempty,
`#{t : ‖ĥ(t)‖ ≥ |V|/A} ≤ A^{2s} ∏_i ∑_{t_i} ρ_i(t_i)^{2s}`. -/
theorem card_specProd_le (ψ : ∀ i, AddChar (ZMod (p i)) ℂ) {V : ∀ i, Finset (ZMod (p i))}
    (hV : ∀ i, (V i).Nonempty) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    ((specProd ψ V A).card : ℝ) ≤ A ^ (2 * s) * ∏ i, ∑ u, rho1 (ψ i) (V i) u ^ (2 * s) := by
  have hpos : (0 : ℝ) < (Fintype.piFinset V).card := by
    rw [card_piFinset_real]
    exact Finset.prod_pos fun i _ => by exact_mod_cast (hV i).card_pos
  set c : ℝ := ((Fintype.piFinset V).card : ℝ) with hc
  have hterm : ∀ t ∈ specProd ψ V A, (1 : ℝ) ≤ A ^ (2 * s) * (‖hhat ψ V t‖ / c) ^ (2 * s) := by
    intro t ht
    rw [specProd, mem_filter] at ht
    have h1 : 1 ≤ A * (‖hhat ψ V t‖ / c) := by
      rw [mul_div_assoc', le_div_iff₀ hpos, one_mul]
      have := ht.2
      rw [div_le_iff₀ hA] at this
      linarith
    rw [← Real.mul_rpow hA.le (div_nonneg (norm_nonneg _) hpos.le)]
    exact Real.one_le_rpow h1 (by positivity)
  calc ((specProd ψ V A).card : ℝ) = ∑ t ∈ specProd ψ V A, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ specProd ψ V A, A ^ (2 * s) * (‖hhat ψ V t‖ / c) ^ (2 * s) := sum_le_sum hterm
    _ ≤ ∑ t, A ^ (2 * s) * (‖hhat ψ V t‖ / c) ^ (2 * s) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro t _ _
        have := Real.rpow_nonneg (div_nonneg (norm_nonneg (hhat ψ V t)) hpos.le) (2 * s)
        have := Real.rpow_nonneg hA.le (2 * s)
        positivity
    _ = A ^ (2 * s) * ∏ i, ∑ u, rho1 (ψ i) (V i) u ^ (2 * s) := by
        rw [← Finset.mul_sum, hc, moment_prod_eq]

/-- **(3)+(4) combined** (Steps 1–2 of the proof of `thm:finite-product`): for primitive `ψ_i`,
nonempty `V_i`, `A > 0` and `δ ≥ 0`,
`#{t : ‖ĥ(t)‖ ≥ |V|/A} ≤ A^{2+2δ} ∏_i (1 + λ_i^{2δ} (p_i/|V_i| - 1))`,
with `λ_i = max_{t ≠ 0} ρ_i(t)`. -/
theorem card_specProd_le_lam (ψ : ∀ i, AddChar (ZMod (p i)) ℂ) (hψ : ∀ i, (ψ i).IsPrimitive)
    {V : ∀ i, Finset (ZMod (p i))} (hV : ∀ i, (V i).Nonempty) {A δ : ℝ} (hA : 0 < A)
    (hδ : 0 ≤ δ) :
    ((specProd ψ V A).card : ℝ)
      ≤ A ^ (2 + 2 * δ) * ∏ i, (1 + lam1 (ψ i) (V i) ^ (2 * δ) * ((p i : ℝ) / (V i).card - 1)) := by
  have h := card_specProd_le ψ hV hA (s := 1 + δ) (by linarith)
  have e2 : (2 : ℝ) * (1 + δ) = 2 + 2 * δ := by ring
  rw [e2] at h
  refine h.trans ?_
  gcongr with i _
  · exact fun i _ => Finset.sum_nonneg fun u _ => Real.rpow_nonneg (rho1_nonneg _ _ _) _
  · exact moment_one_le_lam1 (ψ i) (hψ i) (hV i) hδ

end Product

/-! ## Primitive characters of `ZMod N` and invariance of the moments -/

section Primitive

variable {N : ℕ} [NeZero N]

/-- Every complex additive character of `ZMod N` is `t ↦ e(c t / N)` for some `c`. -/
lemma exists_eq_mulShift_std (ψ : AddChar (ZMod N) ℂ) :
    ∃ c : ZMod N, ψ = (ZMod.stdAddChar (N := N)).mulShift c := by
  have hinj : Function.Injective (AddChar.mulShift (ZMod.stdAddChar (N := N))) :=
    AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar N)
  have hbij : Function.Bijective (AddChar.mulShift (ZMod.stdAddChar (N := N))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [AddChar.card_eq]⟩
  obtain ⟨c, hc⟩ := hbij.2 ψ
  exact ⟨c, hc.symm⟩

lemma hhat1_mulShift (c : ZMod N) (V : Finset (ZMod N)) (t : ZMod N) :
    hhat1 ((ZMod.stdAddChar (N := N)).mulShift c) V t = hhat1 ZMod.stdAddChar V (c * t) := by
  simp [hhat1, mul_assoc]

/-- For a primitive `ψ = e(c · / N)`, multiplication by `c` is a bijection of `ZMod N`. -/
lemma bijective_mul_of_primitive {c : ZMod N}
    (hψ : ((ZMod.stdAddChar (N := N)).mulShift c).IsPrimitive) :
    Function.Bijective (fun t : ZMod N => c * t) := by
  have hc : ∀ t : ZMod N, c * t = 0 → t = 0 := by
    intro t h
    by_contra ht
    apply hψ ht
    ext x
    simp [AddChar.mulShift_apply, ← mul_assoc, h]
  have hinj : Function.Injective (fun t : ZMod N => c * t) := fun a b hab => by
    have := hc (a - b) (by simp only at hab; rw [mul_sub, hab, sub_self])
    exact sub_eq_zero.mp this
  exact hinj.bijective_of_finite

/-- The moments `∑_t ρ_V(t)^r` do not depend on the choice of primitive character. -/
theorem sum_rho1_primitive_eq_std (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive)
    (V : Finset (ZMod N)) (r : ℝ) :
    ∑ t, rho1 ψ V t ^ r = ∑ t, rho1 ZMod.stdAddChar V t ^ r := by
  obtain ⟨c, rfl⟩ := exists_eq_mulShift_std ψ
  have hbij := bijective_mul_of_primitive hψ
  simp only [rho1, hhat1_mulShift]
  exact hbij.sum_comp (fun u => (‖hhat1 ZMod.stdAddChar V u‖ / V.card) ^ r)

/-- For primitive `ψ`, `ρ^ψ_V(t) ≤ λ_V` (the standard-character `λ`) for every `t ≠ 0`. -/
theorem rho1_primitive_le_lam1_std (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive)
    (V : Finset (ZMod N)) {t : ZMod N} (ht : t ≠ 0) :
    rho1 ψ V t ≤ lam1 ZMod.stdAddChar V := by
  obtain ⟨c, rfl⟩ := exists_eq_mulShift_std ψ
  have hbij := bijective_mul_of_primitive hψ
  have hct : c * t ≠ 0 := by
    intro h
    apply ht
    apply hbij.1
    simp only [mul_zero]
    exact h
  simp only [rho1, hhat1_mulShift]
  exact rho1_le_lam1 ZMod.stdAddChar V hct

end Primitive

/-! ## Transfer to the residue-class model `U ⊂ ZMod m` via a CRT isomorphism -/

section CRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ} [∀ i, NeZero (p i)]
variable {m : ℕ} [NeZero m]

lemma addChar_map_sum {G : Type*} [AddCommMonoid G] (ψ : AddChar G ℂ) {κ : Type*}
    (s : Finset κ) (f : κ → G) : ψ (∑ k ∈ s, f k) = ∏ k ∈ s, ψ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The character on the `i`-th CRT coordinate induced by `e(· / m)`. -/
def crtChar (e : ZMod m ≃+* ∀ i, ZMod (p i)) (i : ι) : AddChar (ZMod (p i)) ℂ :=
  (ZMod.stdAddChar (N := m)).compAddMonoidHom
    ((e.symm.toAddEquiv.toAddMonoidHom).comp (AddMonoidHom.single (fun i => ZMod (p i)) i))

omit [Fintype ι] [∀ i, NeZero (p i)] in
lemma crtChar_apply (e : ZMod m ≃+* ∀ i, ZMod (p i)) (i : ι) (a : ZMod (p i)) :
    crtChar e i a = ZMod.stdAddChar (e.symm (Pi.single i a)) := rfl

omit [∀ i, NeZero (p i)] in
/-- CRT factorisation of the character: `e(x/m) = ∏_i ψ_i(x mod p_i)`. -/
lemma std_symm_eq_prod (e : ZMod m ≃+* ∀ i, ZMod (p i)) (y : ∀ i, ZMod (p i)) :
    ZMod.stdAddChar (e.symm y) = ∏ i, crtChar e i (y i) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, addChar_map_sum]
  rfl

omit [Fintype ι] [∀ i, NeZero (p i)] in
/-- Each coordinate character `crtChar e i` is primitive. -/
lemma crtChar_isPrimitive (e : ZMod m ≃+* ∀ i, ZMod (p i)) (i : ι) :
    (crtChar e i).IsPrimitive := by
  intro a ha h
  have key : AddChar.mulShift (ZMod.stdAddChar (N := m)) (e.symm (Pi.single i a)) = 1 := by
    ext w
    rw [AddChar.mulShift_apply, one_apply]
    have hw : e.symm (Pi.single i a) * w = e.symm (Pi.single i (a * (e w) i)) := by
      rw [Pi.single_mul_left, map_mul, RingEquiv.symm_apply_apply]
    rw [hw, ← crtChar_apply, ← AddChar.mulShift_apply, h, one_apply]
  have h0 : e.symm (Pi.single i a) = 0 := by
    by_contra hne
    exact ZMod.isPrimitive_stdAddChar m hne key
  have h1 : Pi.single i a = (0 : ∀ i, ZMod (p i)) := by
    simpa using congrArg e h0
  apply ha
  simpa using congrFun h1 i

/-- The residue-class product set `U = {x ∈ ZMod m : e(x) ∈ ∏_i V_i}`. -/
def crtSet (e : ZMod m ≃+* ∀ i, ZMod (p i)) (V : ∀ i, Finset (ZMod (p i))) : Finset (ZMod m) :=
  univ.filter fun x => e x ∈ Fintype.piFinset V

/-- `ĥ_U(b) = ∑_{x ∈ U} e(x b / m)`. -/
def hhatZ (U : Finset (ZMod m)) (b : ZMod m) : ℂ :=
  ∑ x ∈ U, ZMod.stdAddChar (x * b)

/-- `Spec_{1/A}(U) = {b ∈ ZMod m : ‖ĥ_U(b)‖ ≥ |U| / A}`. -/
def specZ (U : Finset (ZMod m)) (A : ℝ) : Finset (ZMod m) :=
  univ.filter fun b => (U.card : ℝ) / A ≤ ‖hhatZ U b‖

omit [∀ i, NeZero (p i)] in
lemma card_crtSet (e : ZMod m ≃+* ∀ i, ZMod (p i)) (V : ∀ i, Finset (ZMod (p i))) :
    (crtSet e V).card = (Fintype.piFinset V).card :=
  Finset.card_equiv e.toEquiv (fun x => by simp [crtSet])

omit [∀ i, NeZero (p i)] in
/-- CRT transfer: `ĥ_U(b) = ĥ(e b)` for the coordinate characters `crtChar e i`. -/
lemma hhatZ_crt (e : ZMod m ≃+* ∀ i, ZMod (p i)) (V : ∀ i, Finset (ZMod (p i)))
    (b : ZMod m) : hhatZ (crtSet e V) b = hhat (crtChar e) V (e b) := by
  unfold hhatZ hhat
  refine Finset.sum_equiv e.toEquiv (fun x => by simp [crtSet]) (fun x _ => ?_)
  have : (∏ i, crtChar e i ((e b) i * (e.toEquiv x) i))
      = ∏ i, crtChar e i ((e b * e x) i) := rfl
  rw [this, ← std_symm_eq_prod, ← map_mul, RingEquiv.symm_apply_apply, mul_comm]

lemma card_specZ_crt (e : ZMod m ≃+* ∀ i, ZMod (p i)) (V : ∀ i, Finset (ZMod (p i))) (A : ℝ) :
    (specZ (crtSet e V) A).card = (specProd (crtChar e) V A).card :=
  Finset.card_equiv e.toEquiv (fun b => by
    simp [specZ, specProd, hhatZ_crt, card_crtSet])

/-- **`thm:finite-product`, Step 1 (moment count) in the residue-class model.**
For a CRT product set `U ⊂ ZMod m` with nonempty fibres `V_i`, `A > 0`, `s ≥ 0`:
`|Spec_{1/A}(U)| ≤ A^{2s} ∏_i ∑_{t ∈ ZMod p_i} ρ_i(t)^{2s}`, with
`ρ_i(t) = |∑_{x ∈ V_i} e(tx/p_i)| / |V_i|` (standard characters). -/
theorem card_specZ_le_moment (e : ZMod m ≃+* ∀ i, ZMod (p i)) {V : ∀ i, Finset (ZMod (p i))}
    (hV : ∀ i, (V i).Nonempty) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    ((specZ (crtSet e V) A).card : ℝ)
      ≤ A ^ (2 * s) * ∏ i, ∑ u, rho1 ZMod.stdAddChar (V i) u ^ (2 * s) := by
  rw [card_specZ_crt]
  have h := card_specProd_le (crtChar e) hV hA hs
  rwa [Finset.prod_congr rfl fun i _ =>
    sum_rho1_primitive_eq_std _ (crtChar_isPrimitive e i) (V i) (2 * s)] at h

/-- **`thm:finite-product`, Steps 1–2 in the residue-class model.**
For a CRT product set `U ⊂ ZMod m` with nonempty fibres `V_i`, `A > 0`, `δ ≥ 0`:
`|Spec_{1/A}(U)| ≤ A^{2+2δ} ∏_i (1 + λ_i^{2δ} (p_i/|V_i| - 1))`, where
`λ_i = max_{t ≠ 0} |∑_{x ∈ V_i} e(tx/p_i)| / |V_i|`. -/
theorem card_specZ_le_lam (e : ZMod m ≃+* ∀ i, ZMod (p i)) {V : ∀ i, Finset (ZMod (p i))}
    (hV : ∀ i, (V i).Nonempty) {A δ : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ) :
    ((specZ (crtSet e V) A).card : ℝ)
      ≤ A ^ (2 + 2 * δ) *
        ∏ i, (1 + lam1 ZMod.stdAddChar (V i) ^ (2 * δ) * ((p i : ℝ) / (V i).card - 1)) := by
  rw [card_specZ_crt]
  have h := card_specProd_le (crtChar e) hV hA (s := 1 + δ) (by linarith)
  have e2 : (2 : ℝ) * (1 + δ) = 2 + 2 * δ := by ring
  rw [e2] at h
  refine h.trans ?_
  gcongr with i _
  · exact fun i _ => Finset.sum_nonneg fun u _ => Real.rpow_nonneg (rho1_nonneg _ _ _) _
  · exact moment_one_le (crtChar e i) (crtChar_isPrimitive e i) (hV i) hδ
      fun _ ht => rho1_primitive_le_lam1_std _ (crtChar_isPrimitive e i) _ ht

omit [DecidableEq ι] in
instance neZero_prod_moduli : NeZero (∏ i, p i) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (p i)⟩

lemma crtSet_prodEquivPi (hcop : Pairwise (Function.onFun Nat.Coprime p)) (V : ∀ i, Finset (ZMod (p i))) :
    crtSet (ZMod.prodEquivPi p hcop) V
      = univ.filter fun x : ZMod (∏ i, p i) => ∀ i, (ZMod.cast x : ZMod (p i)) ∈ V i := by
  ext x
  simp [crtSet, ZMod.castHom_apply]

/-- **`thm:finite-product`, Steps 1–2, for the Chinese-remainder isomorphism.**
Let `p_i` be pairwise coprime, `m = ∏ p_i`, `∅ ≠ V_i ⊂ ZMod p_i`, and
`U = {x ∈ ZMod m : x mod p_i ∈ V_i for all i}`. Then for `A > 0` and `δ ≥ 0`
`#{b ∈ ZMod m : |∑_{x∈U} e(xb/m)| ≥ |U|/A} ≤ A^{2+2δ} ∏_i (1 + λ_i^{2δ} (p_i/|V_i| - 1))`. -/
theorem card_spec_crtProduct_le (hcop : Pairwise (Function.onFun Nat.Coprime p))
    {V : ∀ i, Finset (ZMod (p i))} (hV : ∀ i, (V i).Nonempty) {A δ : ℝ} (hA : 0 < A)
    (hδ : 0 ≤ δ) :
    ((specZ (univ.filter fun x : ZMod (∏ i, p i) => ∀ i, (ZMod.cast x : ZMod (p i)) ∈ V i)
        A).card : ℝ)
      ≤ A ^ (2 + 2 * δ) *
        ∏ i, (1 + lam1 ZMod.stdAddChar (V i) ^ (2 * δ) * ((p i : ℝ) / (V i).card - 1)) := by
  rw [← crtSet_prodEquivPi hcop V]
  exact card_specZ_le_lam _ hV hA hδ

end CRT

/-! ## The `K`-normalised form `R ≤ A^{2+2δ} K exp(∑ e_p⁺)` (end of Step 2) -/

section KForm

variable {N : ℕ}

lemma norm_hhat1_le_card [NeZero N] (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) (t : ZMod N) :
    ‖hhat1 ψ V t‖ ≤ V.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply]

lemma rho1_le_one [NeZero N] (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) (t : ZMod N) :
    rho1 ψ V t ≤ 1 := by
  rcases V.eq_empty_or_nonempty with h | h
  · simp [rho1, h]
  · have hc : (0 : ℝ) < V.card := by exact_mod_cast h.card_pos
    rw [rho1, div_le_one hc]
    exact norm_hhat1_le_card ψ V t

lemma lam1_nonneg (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) : 0 ≤ lam1 ψ V :=
  Real.iSup_nonneg fun _ => rho1_nonneg _ _ _

lemma lam1_le_one [NeZero N] (ψ : AddChar (ZMod N) ℂ) (V : Finset (ZMod N)) : lam1 ψ V ≤ 1 :=
  Real.iSup_le (fun _ => rho1_le_one _ _ _) zero_le_one

/-- `e = [1 - w (1 - λ^{2δ})] / (N - 1)` with `w = N - |V|` (the paper's `e_p`). -/
def eFac (N : ℕ) (v lam δ : ℝ) : ℝ :=
  (1 - ((N : ℝ) - v) * (1 - lam ^ (2 * δ))) / ((N : ℝ) - 1)

/-- `1 + λ^{2δ}(N/v - 1) = ((N-1)/v) (1 + e)`, i.e. `σ_p = κ_p r_p`, `r_p = 1 + e_p`. -/
lemma one_add_eq_kappa_mul (hN : 2 ≤ N) {v : ℝ} (hv : 0 < v) (lam δ : ℝ) :
    1 + lam ^ (2 * δ) * ((N : ℝ) / v - 1) = ((N : ℝ) - 1) / v * (1 + eFac N v lam δ) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold eFac
  field_simp
  ring

/-- `e ≤ 1/(N-1)` (uses `0 ≤ λ ≤ 1`, `v ≤ N`). -/
lemma eFac_le_inv (hN : 2 ≤ N) {v lam δ : ℝ} (hv : v ≤ N) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hδ : 0 ≤ δ) : eFac N v lam δ ≤ 1 / ((N : ℝ) - 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hx : lam ^ (2 * δ) ≤ 1 := Real.rpow_le_one hl0 hl1 (by positivity)
  unfold eFac
  apply div_le_div_of_nonneg_right _ hN1.le
  nlinarith

/-- `e ≤ λ^{2δ}/(N-1)` when `w = N - v ≥ 1` (e.g. `0 ∉ V`). -/
lemma eFac_le_lam (hN : 2 ≤ N) {v lam δ : ℝ} (hw : v + 1 ≤ N) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hδ : 0 ≤ δ) : eFac N v lam δ ≤ lam ^ (2 * δ) / ((N : ℝ) - 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hx : lam ^ (2 * δ) ≤ 1 := Real.rpow_le_one hl0 hl1 (by positivity)
  unfold eFac
  apply div_le_div_of_nonneg_right _ hN1.le
  nlinarith

/-- Concavity step of the proof: `1 - λ^{2δ} ≥ δ (1 - λ²)` for `0 ≤ λ`, `0 ≤ δ ≤ 1`. -/
lemma one_sub_rpow_ge {lam δ : ℝ} (hl0 : 0 ≤ lam) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ * (1 - lam ^ 2) ≤ 1 - lam ^ (2 * δ) := by
  have h := rpow_one_add_le_one_add_mul_self (s := lam ^ 2 - 1) (by nlinarith) hδ0 hδ1
  have e1 : (1 + (lam ^ 2 - 1)) = lam ^ 2 := by ring
  have e3 : lam ^ (2 * δ) = (lam ^ 2) ^ δ := by rw [Real.rpow_mul hl0, Real.rpow_two]
  rw [e1] at h
  rw [e3]
  have e2 : δ * (lam ^ 2 - 1) = -(δ * (1 - lam ^ 2)) := by ring
  rw [e2] at h
  linarith

end KForm

section KFormCRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ} [∀ i, NeZero (p i)]
variable {m : ℕ} [NeZero m]

/-- `K = ∏_i (p_i - 1)/|V_i|`. When every `p_i` is prime, the `p_i` are distinct, `m = ∏ p_i`
and `V_i ⊂ (ZMod p_i)ˣ`, this is `φ(m)/|U|`, the paper's `K`. -/
def Kprod (V : ∀ i, Finset (ZMod (p i))) : ℝ := ∏ i, ((p i : ℝ) - 1) / (V i).card

omit [DecidableEq ι] in
/-- `∏_i σ_i ≤ K · exp(∑_i max(e_i, 0))`, where `σ_i = 1 + λ_i^{2δ}(p_i/|V_i| - 1)` and
`λ_i = max_{t≠0} ρ_i(t)` (standard characters), for `p_i ≥ 2` and nonempty `V_i`. -/
theorem prod_sigma_le_K_exp {V : ∀ i, Finset (ZMod (p i))} (hV : ∀ i, (V i).Nonempty)
    (hp : ∀ i, 2 ≤ p i) (δ : ℝ) :
    ∏ i, (1 + lam1 ZMod.stdAddChar (V i) ^ (2 * δ) * ((p i : ℝ) / (V i).card - 1))
      ≤ Kprod V *
        Real.exp (∑ i, max (eFac (p i) (V i).card (lam1 ZMod.stdAddChar (V i)) δ) 0) := by
  have hvpos : ∀ i, (0 : ℝ) < (V i).card := fun i => by exact_mod_cast (hV i).card_pos
  have hvle : ∀ i, ((V i).card : ℝ) ≤ p i := fun i => by
    have := Finset.card_le_univ (V i)
    rw [ZMod.card] at this
    exact_mod_cast this
  have hp1 : ∀ i, (0 : ℝ) < (p i : ℝ) - 1 := fun i => by
    have : (2 : ℝ) ≤ p i := by exact_mod_cast hp i
    linarith
  simp_rw [fun i => one_add_eq_kappa_mul (hp i) (hvpos i) (lam1 ZMod.stdAddChar (V i)) δ]
  rw [Finset.prod_mul_distrib, Real.exp_sum]
  have hK : 0 ≤ Kprod V := Finset.prod_nonneg fun i _ => div_nonneg (hp1 i).le (hvpos i).le
  rw [show Kprod V = ∏ x, ((p x : ℝ) - 1) / (V x).card from rfl] at hK ⊢
  refine mul_le_mul_of_nonneg_left ?_ hK
  apply Finset.prod_le_prod₀
  · intro i _
    -- `1 + e_i = σ_i / κ_i ≥ 0`
    have hl0 := lam1_nonneg ZMod.stdAddChar (V i)
    have hσ : 0 ≤ 1 + lam1 ZMod.stdAddChar (V i) ^ (2 * δ) * ((p i : ℝ) / (V i).card - 1) := by
      have h1 : 0 ≤ (p i : ℝ) / (V i).card - 1 := by
        rw [sub_nonneg, le_div_iff₀ (hvpos i), one_mul]
        exact hvle i
      have h2 := Real.rpow_nonneg hl0 (2 * δ)
      positivity
    rw [one_add_eq_kappa_mul (hp i) (hvpos i)] at hσ
    exact nonneg_of_mul_nonneg_right (by linarith) (div_pos (hp1 i) (hvpos i))
  · intro i _
    calc 1 + eFac (p i) (V i).card (lam1 ZMod.stdAddChar (V i)) δ
        ≤ Real.exp (eFac (p i) (V i).card (lam1 ZMod.stdAddChar (V i)) δ) := by
          linarith [Real.add_one_le_exp (eFac (p i) (V i).card (lam1 ZMod.stdAddChar (V i)) δ)]
      _ ≤ Real.exp (max (eFac (p i) (V i).card (lam1 ZMod.stdAddChar (V i)) δ) 0) :=
          Real.exp_le_exp.mpr (le_max_left _ _)

/-- **`thm:finite-product`, end of Step 2**: with `λ_i = max_{t≠0} ρ_i(t)` (standard
characters), `e_i = [1 - (p_i - |V_i|)(1 - λ_i^{2δ})]/(p_i - 1)` and `p_i ≥ 2`,
`|Spec_{1/A}(U)| ≤ A^{2+2δ} · K · exp(∑_i max(e_i, 0))`. -/
theorem card_specZ_le_K_exp (e : ZMod m ≃+* ∀ i, ZMod (p i)) {V : ∀ i, Finset (ZMod (p i))}
    (hV : ∀ i, (V i).Nonempty) (hp : ∀ i, 2 ≤ p i) {A δ : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ) :
    ((specZ (crtSet e V) A).card : ℝ)
      ≤ A ^ (2 + 2 * δ) * Kprod V *
        Real.exp (∑ i, max (eFac (p i) (V i).card (lam1 ZMod.stdAddChar (V i)) δ) 0) := by
  refine (card_specZ_le_lam e hV hA hδ).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (prod_sigma_le_K_exp hV hp δ) (Real.rpow_nonneg hA.le _)

/-- **Factorised moment identity in the residue-class model** (left side of `lem:moment`):
`∑_{b ∈ ZMod m} (‖ĥ_U(b)‖/|U|)^r = ∏_i ∑_{t ∈ ZMod p_i} ρ_i(t)^r` (standard characters). -/
theorem moment_specZ_eq (e : ZMod m ≃+* ∀ i, ZMod (p i)) (V : ∀ i, Finset (ZMod (p i)))
    (r : ℝ) :
    ∑ b, (‖hhatZ (crtSet e V) b‖ / (crtSet e V).card) ^ r
      = ∏ i, ∑ t, rho1 ZMod.stdAddChar (V i) t ^ r := by
  have h1 : ∑ b, (‖hhatZ (crtSet e V) b‖ / (crtSet e V).card) ^ r
      = ∑ t, (‖hhat (crtChar e) V t‖ / (Fintype.piFinset V).card) ^ r :=
    Fintype.sum_equiv e.toEquiv _ _ (fun b => by simp [hhatZ_crt, card_crtSet])
  rw [h1, moment_prod_eq]
  exact Finset.prod_congr rfl fun i _ =>
    sum_rho1_primitive_eq_std _ (crtChar_isPrimitive e i) (V i) r

/-- **`lem:moment`, the part proved here (Steps 1–2)**: for a CRT product set with nonempty
fibres, `p_i ≥ 2` and `δ ≥ 0`,
`∑_b (‖ĥ_U(b)‖/|U|)^{2+2δ} ≤ ∏_i (1 + λ_i^{2δ}(p_i/|V_i| - 1)) ≤ K · exp(∑_i max(e_i, 0))`.
The remaining estimate `exp(∑ e_i⁺) ≤ e^{O(1)} max(1/δ, loglog 3K)` (Steps 3–7) is NOT
formalized. -/
theorem moment_specZ_le (e : ZMod m ≃+* ∀ i, ZMod (p i)) {V : ∀ i, Finset (ZMod (p i))}
    (hV : ∀ i, (V i).Nonempty) (hp : ∀ i, 2 ≤ p i) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ b, (‖hhatZ (crtSet e V) b‖ / (crtSet e V).card) ^ (2 + 2 * δ)
      ≤ Kprod V *
        Real.exp (∑ i, max (eFac (p i) (V i).card (lam1 ZMod.stdAddChar (V i)) δ) 0) := by
  rw [moment_specZ_eq]
  refine le_trans ?_ (prod_sigma_le_K_exp hV hp δ)
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun u _ =>
    Real.rpow_nonneg (rho1_nonneg _ _ _) _) fun i _ => ?_
  exact moment_one_le_lam1 _ (ZMod.isPrimitive_stdAddChar (p i)) (hV i) hδ

end KFormCRT

end

end PaperA.ProductMoment

#print axioms PaperA.ProductMoment.hhat_eq_prod
#print axioms PaperA.ProductMoment.rho_eq_prod
#print axioms PaperA.ProductMoment.parseval_one
#print axioms PaperA.ProductMoment.parseval_rho
#print axioms PaperA.ProductMoment.moment_prod_eq
#print axioms PaperA.ProductMoment.card_specProd_le
#print axioms PaperA.ProductMoment.moment_one_le
#print axioms PaperA.ProductMoment.moment_one_le_lam1
#print axioms PaperA.ProductMoment.card_specProd_le_lam
#print axioms PaperA.ProductMoment.hhat1_std
#print axioms PaperA.ProductMoment.crtChar_isPrimitive
#print axioms PaperA.ProductMoment.hhatZ_crt
#print axioms PaperA.ProductMoment.card_specZ_le_moment
#print axioms PaperA.ProductMoment.card_specZ_le_lam
#print axioms PaperA.ProductMoment.card_spec_crtProduct_le
#print axioms PaperA.ProductMoment.moment_specZ_eq
#print axioms PaperA.ProductMoment.moment_specZ_le
#print axioms PaperA.ProductMoment.card_specZ_le_K_exp
#print axioms PaperA.ProductMoment.eFac_le_inv
#print axioms PaperA.ProductMoment.eFac_le_lam
#print axioms PaperA.ProductMoment.lam1_le_compl
#print axioms PaperA.ProductMoment.one_sub_rpow_ge

import PaperA.Hypotheses
import PaperA.GaussFlat
import PaperA.ProductMoment

/-!
# Paper A — product sets: Lemma `lem:moment` and Theorem 1.7(b) (`thm:finite-product`)

Paper: `paper/sections/s6-finite.tex`, §6.3 (`ssec:s6-product`).  This module completes the
formalization started in `ProductMoment.lean` (Steps 1–2 of the proof): it proves
`lem:s6-local`(iii), the case split (NF)/(Z)/(C), `lem:s6-mertens`, the numerical bound
`∑_p 1/(p(p−1)) < 0.7732`, `lem:moment` with the constant `430`, and `thm:finite-product` with
the constant `4600`.  It also proves both statements with an absolute constant, with no
Rosser–Schoenfeld input, from Mertens' second theorem.

## Setting
* `m` squarefree, `[NeZero m]`.  `V : (p : ℕ) → Finset (ZMod p)`, and `ProdHyp m V` means
  `∅ ≠ V_p ⊂ (ℤ/p)^*` for every `p ∣ m` (written `(V p).Nonempty ∧ 0 ∉ V p`).
* `prodSet m V = {x ∈ (ℤ/m)ˣ : x mod p ∈ V_p for all p ∣ m}` (the paper's `𝒰`).
* `GaussFlat.hhat U b = ∑_{x∈U} e(bx/m)`, `GaussFlat.Spec U A = Spec_{1/A}(U)`,
  `GaussFlat.Kidx U = φ(m)/|U| = K`.
* `e_p = ef p (V p) δ = [1 − w_p(1 − λ_p^{2δ})]/(p − 1)`, where `λ_p = lamP p (V p)
  = max_{t≢0} |∑_{x∈V_p} e(tx/p)|/|V_p|` (`ProductMoment.lam1` for the standard character).
* `L(T, δ) = Lpl T δ = log⁺(1/(δ log T))`.

## Map: Lean theorem ↦ paper statement

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `card_prodSet` | `|𝒰| = ∏_{p∣m} |V_p|` | §6.3, from `eq:s5-product` | — |
| `Kidx_prodSet` | `K = ∏_{p∣m} (p−1)/|V_p|` | §6.3 | — |
| `moment_le_Kidx_exp` | `∑_b (|ĥ(b)|/|𝒰|)^{2+2δ} ≤ K exp(∑_{p∣m} e_p⁺)` | `lem:moment`, Steps 1–2 | — |
| `lam_sq_le`, `lam1_sq_le` | `ρ_V(t)² ≤ 1 − (v−1)(2v−1)/(3p²)` for `t ≢ 0`, hence for `λ²` | `lem:s6-local`(iii) | — |
| `kappa_ge_of_bad`, `kappa_ge_of_ef` | for `p > (64/δ)²`: if `e_p > g(p) = (4/p)^δ/(p−1)` then `κ_p ≥ p^{1/4}` | `lem:moment`, Step 3, cases (NF), (Z), (C) | — |
| `sum_inv_p_mul_pred_lt` | `∑_{p≤x} 1/(p(p−1)) < 0.7732` for every `x` | §6.3, before `lem:s6-mertens` | — |
| `lem_s6_mertens` | (M1) `∑_{p≤Y} 1/(p−1) ≤ log log Y + 1.05`; (M2) `∑_{Y<p≤Z} p^{−1−δ} ≤ L + 0.4`; (M3) `∑_{Y<p≤Z} (4/p)^δ/(p−1) ≤ L + 2.75` (`Y ≥ 4096`, `0 < δ ≤ 1`, every `Z ≥ Y`) | `lem:s6-mertens` (`eq:s6-M1`–`eq:s6-M3`) | `H_RS5` |
| `moment_core` | (M1), (M3) with constants `c_A, c_B` ⟹ moment `≤ e^{c_A+c_B+1/200}·8.32·K max(1/δ, loglog 3K)` | `lem:moment`, Steps 3–5 | — (abstract) |
| `lem_moment` | `∑_b (|ĥ(b)|/|𝒰|)^{2+2δ} ≤ 430 K max(1/δ, loglog 3K)`, `0 < δ ≤ 1` | `lem:moment` | `H_RS5` |
| `thm_finite_product` | `|Spec_{1/A}(𝒰)| ≤ 4600 A²K(log 2A + loglog 3K)`, `A ≥ 1` | `thm:finite-product` (Thm 1.7(b)), `C = 4600` | `H_RS5` |
| `moment_bigO` | `∃ C, ∀ m 𝒰 δ, moment ≤ C K max(1/δ, loglog 3K)` | `lem:moment` with `e^{O(1)}` (as in §1) | `H_Classical_mertens2` |
| `finite_product_bigO` | `∃ C, ∀ m 𝒰 A ≥ 1, |Spec_{1/A}(𝒰)| ≤ C A²K(log 2A + loglog 3K)` | `thm:finite-product` (absolute `C`) | `H_Classical_mertens2` |
| `spec_le_A4`, `sum_norm_hhat_pow_four`, `energy_le` | `|Spec_{1/A}(𝒰)| ≤ 430 A⁴K max(1, loglog 3K)`; `∑_b |ĥ(b)|⁴ = m E(𝒰)`; `E(𝒰) ≤ 430 |𝒰|³ (φ(m)/m) max(1, loglog 3K)` | `rem:s6-energy` | `H_RS5` |

Hypotheses: `H_RS5 : Hyp.RS62Theorem5` (Rosser–Schoenfeld, Theorem 5, defined in
`Hypotheses.lean`) and `H_Classical_mertens2 : Interface.Mertens2BigO` (Mertens' second theorem
with `O(1)` error, to be supplied by `Classical.mertens2_bigO`).

## Deviations from `PLAN.md` and from the paper (all in the direction of *fewer* hypotheses)
* **Step 4 of the proof of `lem:moment` is replaced.**  The paper uses a greedy rearrangement and
  bounds `Y` with the Rosser–Schoenfeld bounds for `θ` (RS62 Theorem 9 and Theorem 4 (3.16)).  Here
  we cut instead at `T = max((64/δ)², 128 log 3K)`.  Primes `p ≤ T` contribute at most
  `∑_{p≤T} 1/(p−1)` (M1).  Primes `p > T` contribute at most `g(p)` (M3), except those of case
  (C) with `e_p > g(p)`.  Those have `κ_p ≥ p^{1/4}`, so their number is at most
  `4 log K / log T`, and their total contribution is at most `4 log K/((T−1) log T) ≤ 1/200`
  (`moment_core`).  This gives `e^{3.805} · 8.32 < 381 ≤ 430`, so the paper's constants `430`
  and `4600` are kept.  Consequently:
  - `lem_moment` and `thm_finite_product` take only `H_RS5`.  `PLAN.md` also lists
    `H_RS9 : Hyp.RS62Theorem9` and `H_RS4 : Hyp.RS62Theorem4Lower`; they are not needed, and
    were dropped to avoid unused hypotheses.  The theorems proved are therefore stronger than
    the planned ones.
  - `moment_bigO` and `finite_product_bigO` take only `H_Classical_mertens2`.
    `H_Classical_thetaLower : Interface.ThetaLowerLinear` is not needed and was dropped.
* `lam_sq_le` does not assume `0 ∉ V` (`lem:s6-local`(iii) holds for every nonempty `V`).
* (M2), (M3) are stated, as in `PLAN.md`, for every finite truncation `Y < p ≤ Z`; the paper's
  infinite sums are their suprema.  The RS62 bound used is the published one, with
  `1/(2 log² x)` on both sides (see `Hyp.RS62Theorem5`).
* `sum_inv_p_mul_pred_lt` is proved for every truncation `p ≤ x`.  The proof combines a
  kernel-checked computation over `p ≤ 10⁴` (`certificate_sum`, `decide +kernel`, trial division
  by `2,…,100`) with the bound `1/19998` for the odd `k > 10⁴`.  The paper's computation goes up
  to `10⁷`; the margin here is `3·10⁻⁶`.

Every proof is complete and adds no axioms; the only finite computation is checked by the
kernel (`decide +kernel`).
-/

namespace PaperA.FiniteProduct

open Finset

noncomputable section

/-! ## Product sets, `|U| = ∏ v_p`, `K = ∏ κ_p`, and the reduction to `exp(∑ e_p⁺)` -/

def prodSet (m : ℕ) [NeZero m] (V : (p : ℕ) → Finset (ZMod p)) : Finset (ZMod m) :=
  Finset.univ.filter (fun x => IsUnit x ∧ ∀ p ∈ m.primeFactors, (ZMod.cast x : ZMod p) ∈ V p)

def ProdHyp (m : ℕ) (V : (p : ℕ) → Finset (ZMod p)) : Prop :=
  ∀ p ∈ m.primeFactors, (V p).Nonempty ∧ (0 : ZMod p) ∉ V p

/-- The index type `{p // p ∈ m.primeFactors}` and its moduli. -/
abbrev PF (m : ℕ) := {p // p ∈ m.primeFactors}

instance neZero_PF (m : ℕ) (i : PF m) : NeZero (i : ℕ) :=
  ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩

lemma pairwise_coprime_PF (m : ℕ) :
    Pairwise (Function.onFun Nat.Coprime (fun i : PF m => (i : ℕ))) := by
  intro i j hij
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.2)
    (Nat.prime_of_mem_primeFactors j.2)).2 (fun h => hij (Subtype.ext h))

lemma prod_PF {m : ℕ} (hsq : Squarefree m) : m = ∏ i : PF m, (i : ℕ) := by
  rw [Finset.prod_coe_sort m.primeFactors (fun p => p), Nat.prod_primeFactors_of_squarefree hsq]

/-- The CRT isomorphism `ZMod m ≃+* ∏_{p ∣ m} ZMod p` for squarefree `m`. -/
def crtE {m : ℕ} (hsq : Squarefree m) : ZMod m ≃+* ∀ i : PF m, ZMod (i : ℕ) :=
  (ZMod.ringEquivCongr (prod_PF hsq)).trans (ZMod.prodEquivPi _ (pairwise_coprime_PF m))

lemma castHom_ringEquivCongr {m n d : ℕ} (h : m = n) (hd : d ∣ n) (x : ZMod m) :
    ZMod.castHom hd (ZMod d) (ZMod.ringEquivCongr h x) = ZMod.cast x := by
  subst h
  rw [ZMod.ringEquivCongr_refl_apply, ZMod.castHom_apply]

lemma crtE_apply {m : ℕ} (hsq : Squarefree m) (x : ZMod m) (i : PF m) :
    crtE hsq x i = (ZMod.cast x : ZMod (i : ℕ)) := by
  simp only [crtE, RingEquiv.trans_apply, ZMod.prodEquivPi_apply]
  exact castHom_ringEquivCongr _ _ x

lemma isUnit_of_cast_ne_zero {m : ℕ} [NeZero m] (x : ZMod m)
    (h : ∀ p ∈ m.primeFactors, (ZMod.cast x : ZMod p) ≠ 0) : IsUnit x := by
  have hx : x = ((x.val : ℕ) : ZMod m) := (ZMod.natCast_zmod_val x).symm
  rw [hx, ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun k hk hkx hkm => ?_
  have hkm' : k ∈ m.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hk, hkm, NeZero.ne m⟩
  apply h k hkm'
  have : NeZero k := ⟨hk.ne_zero⟩
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact hkx

/-- Under `ProdHyp`, `prodSet` is the CRT product set of ProductMoment. -/
lemma prodSet_eq_crtSet {m : ℕ} [NeZero m] (hsq : Squarefree m) {V : (p : ℕ) → Finset (ZMod p)}
    (hV : ProdHyp m V) :
    prodSet m V = ProductMoment.crtSet (crtE hsq) (fun i : PF m => V i) := by
  ext x
  simp only [prodSet, ProductMoment.crtSet, mem_filter, mem_univ, true_and,
    Fintype.mem_piFinset, crtE_apply]
  constructor
  · rintro ⟨-, h⟩ i
    exact h i i.2
  · intro h
    refine ⟨isUnit_of_cast_ne_zero x fun p hp h0 => ?_, fun p hp => h ⟨p, hp⟩⟩
    have := h ⟨p, hp⟩
    simp only at this
    rw [h0] at this
    exact (hV p hp).2 this

theorem card_prodSet {m : ℕ} [NeZero m] (hsq : Squarefree m) {V : (p : ℕ) → Finset (ZMod p)}
    (hV : ProdHyp m V) : (prodSet m V).card = ∏ p ∈ m.primeFactors, (V p).card := by
  rw [prodSet_eq_crtSet hsq hV, ProductMoment.card_crtSet, Fintype.card_piFinset,
    Finset.prod_coe_sort m.primeFactors (fun p => (V p).card)]

lemma totient_squarefree {m : ℕ} (hsq : Squarefree m) :
    (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq]
  have hm : m ≠ 0 := hsq.ne_zero
  rw [Nat.div_self (Nat.pos_of_ne_zero hm), one_mul, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).one_le
  push_cast [this]
  ring

theorem Kidx_prodSet {m : ℕ} [NeZero m] (hsq : Squarefree m) {V : (p : ℕ) → Finset (ZMod p)}
    (hV : ProdHyp m V) :
    GaussFlat.Kidx (prodSet m V) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) / (V p).card := by
  rw [GaussFlat.Kidx, card_prodSet hsq hV, totient_squarefree hsq, Nat.cast_prod,
    Finset.prod_div_distrib]

/-- `λ_p = max_{t≠0} |∑_{x∈V} e(tx/p)|/|V|` (ProductMoment's `lam1` for the standard character;
the junk value `0` for `p = 0` is never used). -/
def lamP (p : ℕ) (V : Finset (ZMod p)) : ℝ :=
  if h : p = 0 then 0 else
    haveI : NeZero p := ⟨h⟩
    ProductMoment.lam1 ZMod.stdAddChar V

lemma lamP_eq (p : ℕ) [NeZero p] (V : Finset (ZMod p)) :
    lamP p V = ProductMoment.lam1 ZMod.stdAddChar V := by
  simp only [lamP, NeZero.ne p, ↓reduceDIte]

/-- `ef p V δ = e_p`, the paper's quantity `[1 − w_p (1 − λ_p^{2δ})]/(p − 1)`. -/
def ef (p : ℕ) (V : Finset (ZMod p)) (δ : ℝ) : ℝ :=
  ProductMoment.eFac p V.card (lamP p V) δ

lemma hhat_eq_hhatZ {m : ℕ} [NeZero m] (U : Finset (ZMod m)) (b : ZMod m) :
    GaussFlat.hhat U b = ProductMoment.hhatZ U b := by
  simp only [GaussFlat.hhat, ProductMoment.hhatZ, mul_comm]

/-- **`lem:moment`, Steps 1–2 for `prodSet`**: the moment is at most `K · exp(∑_{p∣m} e_p⁺)`. -/
theorem moment_le_Kidx_exp {m : ℕ} [NeZero m] (hsq : Squarefree m)
    {V : (p : ℕ) → Finset (ZMod p)} (hV : ProdHyp m V) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ b : ZMod m, (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ (2 + 2 * δ) ≤
      GaussFlat.Kidx (prodSet m V) *
        Real.exp (∑ p ∈ m.primeFactors, max (ef p (V p) δ) 0) := by
  have h := ProductMoment.moment_specZ_le (crtE hsq) (V := fun i : PF m => V i)
    (fun i => (hV i i.2).1) (fun i => (Nat.prime_of_mem_primeFactors i.2).two_le) hδ
  rw [← prodSet_eq_crtSet hsq hV] at h
  simp_rw [hhat_eq_hhatZ]
  refine h.trans (le_of_eq ?_)
  congr 1
  · rw [Kidx_prodSet hsq hV, ProductMoment.Kprod]
    exact Finset.prod_coe_sort m.primeFactors (fun p => ((p : ℝ) - 1) / (V p).card)
  · congr 1
    rw [← Finset.sum_coe_sort m.primeFactors (fun p => max (ef p (V p) δ) 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ef, lamP_eq]

/-! ## `lem:s6-local`(iii) -/

/-- Circular distance of `j ∈ ZMod N` to `0`: `min(j, N − j)` for the representative `j.val`. -/
def cd {N : ℕ} (j : ZMod N) : ℕ := min j.val (N - j.val)

lemma card_cd_le {N : ℕ} [NeZero N] (D : ℕ) :
    ((univ : Finset (ZMod N)).filter (fun j => cd j ≤ D)).card ≤ 2 * D + 1 := by
  have hsub : ((univ : Finset (ZMod N)).filter (fun j => cd j ≤ D)).image ZMod.val ⊆
      range (D + 1) ∪ Ico (N - D) N := by
    intro a ha
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    have hlt := ZMod.val_lt j
    simp only [cd] at hj
    simp only [mem_union, mem_range, mem_Ico]
    omega
  have hinj : Set.InjOn ZMod.val (((univ : Finset (ZMod N)).filter (fun j => cd j ≤ D)) : Set _) :=
    fun a _ b _ h => ZMod.val_injective N h
  rw [← card_image_of_injOn hinj]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  simp only [card_range, Nat.card_Ico]
  omega

/-- For any finite set `S ⊂ ZMod N` with `n` elements: `∑_{j∈S} cd(j)² ≥ (n−1)n(2n−1)/24`
(the circular distances to `0` take each value at most twice). -/
lemma sum_cd_sq_ge {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    ((S.card : ℝ) - 1) * S.card * (2 * S.card - 1) / 24 ≤ ∑ j ∈ S, ((cd j : ℕ) : ℝ) ^ 2 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst hS; simp
    obtain ⟨j0, hj0, hmax⟩ := S.exists_max_image (fun j => cd j) hS
    have hcard : S.card ≤ 2 * cd j0 + 1 := by
      refine le_trans (card_le_card ?_) (card_cd_le (N := N) (cd j0))
      intro j hj
      simp only [mem_filter, mem_univ, true_and]
      exact hmax j hj
    have hlt : S.erase j0 ⊂ S := erase_ssubset hj0
    have h1 := ih _ hlt
    rw [card_erase_of_mem hj0] at h1
    rw [← add_sum_erase _ _ hj0]
    have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have hc : (S.card : ℝ) ≤ 2 * cd j0 + 1 := by exact_mod_cast hcard
    have e : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub hS.card_pos]; simp
    rw [e] at h1
    have hD : ((S.card : ℝ) - 1) / 2 ≤ (cd j0 : ℝ) := by linarith
    have hD0 : 0 ≤ ((S.card : ℝ) - 1) / 2 := by linarith
    have hsq : (((S.card : ℝ) - 1) / 2) ^ 2 ≤ (cd j0 : ℝ) ^ 2 := pow_le_pow_left₀ hD0 hD 2
    nlinarith

/-- `‖1 − ψ(j)‖ ≥ 4 cd(j)/N` for the standard character `ψ` of `ZMod N`. -/
lemma norm_one_sub_std_ge {N : ℕ} [NeZero N] (j : ZMod N) :
    4 * (cd j : ℝ) / N ≤ ‖1 - (ZMod.stdAddChar j : ℂ)‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hj := ZMod.val_lt j
  have hjr : (j.val : ℝ) < N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have key : ‖1 - (ZMod.stdAddChar j : ℂ)‖ = 2 * Real.sin (Real.pi * j.val / N) := by
    rw [ProductMoment.stdAddChar_eq_eC, eC, norm_sub_rev]
    have : (2 * ↑Real.pi * Complex.I * ((((j.val : ℝ) / N : ℝ)) : ℂ)) =
        Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    have hx : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
    rw [hx, abs_of_nonneg]
    have h1 : 0 ≤ 2 * Real.sin (Real.pi * j.val / N) := by
      have : 0 ≤ Real.sin (Real.pi * j.val / N) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · positivity
        · rw [div_le_iff₀ hN]; nlinarith [Real.pi_pos]
      linarith
    exact h1
  rw [key]
  -- case split on which branch of `min` is active
  rcases le_total j.val (N - j.val) with h | h
  · have hcd : cd j = j.val := by simp [cd, h]
    rw [hcd]
    have hhalf : (2 : ℝ) * j.val ≤ N := by
      have : 2 * j.val ≤ N := by omega
      exact_mod_cast this
    have hle : Real.pi * j.val / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hN]; nlinarith [Real.pi_pos]
    have := Real.mul_le_sin (by positivity) hle
    have e : 2 / Real.pi * (Real.pi * j.val / N) = 2 * j.val / N := by
      field_simp
    rw [e] at this
    have : 4 * (j.val : ℝ) / N = 2 * (2 * j.val / N) := by ring
    linarith
  · have hcd : cd j = N - j.val := by simp [cd, h]
    rw [hcd]
    have hsub : ((N - j.val : ℕ) : ℝ) = N - j.val := by
      rw [Nat.cast_sub hj.le]
    rw [hsub]
    have hhalf : (N : ℝ) ≤ 2 * j.val := by
      have : N ≤ 2 * j.val := by omega
      exact_mod_cast this
    have hle : Real.pi * (N - j.val) / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hN]; nlinarith [Real.pi_pos]
    have hpos : 0 ≤ Real.pi * (N - j.val) / N := by
      apply div_nonneg _ hN.le
      have : (0 : ℝ) ≤ N - j.val := by linarith
      positivity
    have := Real.mul_le_sin hpos hle
    have e : 2 / Real.pi * (Real.pi * (N - j.val) / N) = 2 * (N - j.val) / N := by
      field_simp
    rw [e] at this
    have hs : Real.sin (Real.pi * j.val / N) = Real.sin (Real.pi * (N - j.val) / N) := by
      have : Real.pi * (N - j.val) / N = Real.pi - Real.pi * j.val / N := by
        field_simp
      rw [this, Real.sin_pi_sub]
    rw [hs]
    have : 4 * ((N : ℝ) - j.val) / N = 2 * (2 * (N - j.val) / N) := by ring
    linarith

/-- `∑_{x,y∈V} ‖z_x − z_y‖² = 2|V|² − 2‖∑ z_x‖²` for unit vectors `z_x`. -/
lemma sum_sum_norm_sub_sq {α : Type*} (V : Finset α) (z : α → ℂ) (hz : ∀ x, ‖z x‖ = 1) :
    ∑ x ∈ V, ∑ y ∈ V, ‖z x - z y‖ ^ 2 = 2 * (V.card : ℝ) ^ 2 - 2 * ‖∑ x ∈ V, z x‖ ^ 2 := by
  have hn : ∀ x, Complex.normSq (z x) = 1 := fun x => by
    rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  simp_rw [Complex.sq_norm, Complex.normSq_sub, hn]
  have hS : Complex.normSq (∑ x ∈ V, z x) =
      ∑ x ∈ V, ∑ y ∈ V, (z x * (starRingEnd ℂ) (z y)).re := by
    rw [← Complex.re_add_im (∑ x ∈ V, z x)]
    rw [Complex.normSq_apply]
    simp only [Complex.re_add_im]
    have : (∑ x ∈ V, z x) * (starRingEnd ℂ) (∑ x ∈ V, z x) =
        ∑ x ∈ V, ∑ y ∈ V, z x * (starRingEnd ℂ) (z y) := by
      rw [map_sum, Finset.sum_mul_sum]
    have h2 := congrArg Complex.re this
    rw [Complex.mul_conj] at h2
    simp only [Complex.ofReal_re, Complex.re_sum] at h2
    rw [Complex.normSq_apply] at h2
    rw [h2]
  rw [hS]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- **`lem:s6-local`(iii)**: for a prime `p`, `∅ ≠ V ⊂ ZMod p` and `t ≢ 0`,
`(|∑_{x∈V} e(tx/p)|/|V|)² ≤ 1 − (|V|−1)(2|V|−1)/(3p²)`. -/
theorem lam_sq_le (p : ℕ) [Fact p.Prime] (V : Finset (ZMod p)) (hV : V.Nonempty)
    (t : ZMod p) (ht : t ≠ 0) :
    (‖∑ x ∈ V, ZMod.stdAddChar (t * x)‖ / V.card) ^ 2 ≤
      1 - ((V.card : ℝ) - 1) * (2 * V.card - 1) / (3 * (p : ℝ) ^ 2) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hv : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  set z : ZMod p → ℂ := fun x => (ZMod.stdAddChar (t * x) : ℂ) with hzdef
  have hz : ∀ x, ‖z x‖ = 1 := fun x => by simp [hzdef]
  have hid := sum_sum_norm_sub_sq V z hz
  -- lower bound for each row
  have hrow : ∀ x ∈ V, 16 / (p : ℝ) ^ 2 * (((V.card : ℝ) - 1) * V.card * (2 * V.card - 1) / 24)
      ≤ ∑ y ∈ V, ‖z x - z y‖ ^ 2 := by
    intro x _
    have hinj : Set.InjOn (fun y => t * (y - x)) (V : Set (ZMod p)) := by
      intro a _ b _ hab
      simp only at hab
      have := mul_left_cancel₀ ht hab
      exact sub_left_inj.mp this
    have hcd := sum_cd_sq_ge (V.image fun y => t * (y - x))
    rw [card_image_of_injOn hinj, sum_image hinj] at hcd
    have hterm : ∀ y ∈ V, 16 / (p : ℝ) ^ 2 * ((cd (t * (y - x)) : ℕ) : ℝ) ^ 2 ≤
        ‖z x - z y‖ ^ 2 := by
      intro y _
      have hzy : z y = z x * ZMod.stdAddChar (t * (y - x)) := by
        simp only [hzdef]
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      have : ‖z x - z y‖ = ‖1 - (ZMod.stdAddChar (t * (y - x)) : ℂ)‖ := by
        rw [hzy, show z x - z x * ZMod.stdAddChar (t * (y - x)) =
          z x * (1 - ZMod.stdAddChar (t * (y - x))) by ring, norm_mul, hz, one_mul]
      rw [this]
      have hb := norm_one_sub_std_ge (t * (y - x))
      have h4 : 0 ≤ 4 * ((cd (t * (y - x)) : ℕ) : ℝ) / p := by positivity
      have := pow_le_pow_left₀ h4 hb 2
      calc 16 / (p : ℝ) ^ 2 * ((cd (t * (y - x)) : ℕ) : ℝ) ^ 2
          = (4 * ((cd (t * (y - x)) : ℕ) : ℝ) / p) ^ 2 := by field_simp; ring
        _ ≤ _ := this
    calc 16 / (p : ℝ) ^ 2 * (((V.card : ℝ) - 1) * V.card * (2 * V.card - 1) / 24)
        ≤ 16 / (p : ℝ) ^ 2 * ∑ y ∈ V, ((cd (t * (y - x)) : ℕ) : ℝ) ^ 2 := by
          gcongr
      _ = ∑ y ∈ V, 16 / (p : ℝ) ^ 2 * ((cd (t * (y - x)) : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hterm
  have htot := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul, hid] at htot
  -- conclude
  rw [div_pow, div_le_iff₀ (by positivity)]
  have e : (1 - ((V.card : ℝ) - 1) * (2 * V.card - 1) / (3 * (p : ℝ) ^ 2)) * (V.card : ℝ) ^ 2 =
      (V.card : ℝ) ^ 2 - (V.card : ℝ) * (16 / (p : ℝ) ^ 2 *
        (((V.card : ℝ) - 1) * V.card * (2 * V.card - 1) / 24)) / 2 := by
    field_simp; ring
  rw [e]
  simp only [hzdef] at htot
  linarith

/-! ## Step 3 of `lem:moment`: the case split (NF)/(Z)/(C) -/

/-- Algebra of case (C): from `(v−1)(2v−1)δ < 6r⁴`, `δr² > 64`, `r ≥ 8` we get `rv ≤ r⁴ − 1`. -/
lemma caseC_alg {r v δ : ℝ} (hr8 : 8 ≤ r) (hv1 : 1 ≤ v) (hδ : 0 < δ) (hδr : 64 < δ * r ^ 2)
    (hq : (v - 1) * (2 * v - 1) * δ < 6 * r ^ 4) : r * v ≤ r ^ 4 - 1 := by
  have hr0 : 0 < r := by linarith
  have hsq : 64 * (v - 1) ^ 2 < 3 * r ^ 6 := by
    have h2v : 2 * (v - 1) ^ 2 ≤ (v - 1) * (2 * v - 1) := by
      have e : (v - 1) * (2 * v - 1) = 2 * (v - 1) ^ 2 + (v - 1) := by ring
      rw [e]; linarith
    have h5 : 2 * (v - 1) ^ 2 * δ < 6 * r ^ 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2v hδ.le) hq
    have h6 : 2 * (v - 1) ^ 2 * (δ * r ^ 2) < 6 * r ^ 6 := by
      have := mul_lt_mul_of_pos_right h5 (by positivity : (0 : ℝ) < r ^ 2)
      calc 2 * (v - 1) ^ 2 * (δ * r ^ 2) = 2 * (v - 1) ^ 2 * δ * r ^ 2 := by ring
        _ < 6 * r ^ 4 * r ^ 2 := this
        _ = 6 * r ^ 6 := by ring
    have h7 : 2 * (v - 1) ^ 2 * 64 ≤ 2 * (v - 1) ^ 2 * (δ * r ^ 2) :=
      mul_le_mul_of_nonneg_left hδr.le (by positivity)
    linarith
  have hrv : r * (v - 1) < r ^ 4 / 4 := by
    have h1 : (r * (v - 1)) ^ 2 < (r ^ 4 / 4) ^ 2 := by
      have e1 : (r * (v - 1)) ^ 2 = r ^ 2 * (v - 1) ^ 2 := by ring
      have e2 : (r ^ 4 / 4) ^ 2 = r ^ 2 * (r ^ 6 / 16) := by ring
      rw [e1, e2]
      have hr2 : 0 < r ^ 2 := by positivity
      apply mul_lt_mul_of_pos_left _ hr2
      have : 0 < r ^ 6 := by positivity
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have hr3 : 512 * r ≤ r ^ 4 := by
    have h1 : 64 ≤ r ^ 2 := by nlinarith
    have h2 : 512 ≤ r ^ 3 := by nlinarith
    have : r ^ 4 = r ^ 3 * r := by ring
    rw [this]; nlinarith
  have : r * v = r * (v - 1) + r := by ring
  rw [this]
  linarith

/-- **Step 3 of `lem:moment`** (cases (NF), (Z), (C)), in real-variable form.  Let
`p > (64/δ)²`, `1 ≤ v ≤ p − 1`, `0 ≤ λ ≤ 1`, `λ ≤ (p−v)/v` (`lem:s6-local`(ii)) and
`λ² ≤ 1 − (v−1)(2v−1)/(3p²)` (`lem:s6-local`(iii)).  If
`e = [1 − (p−v)(1 − λ^{2δ})]/(p−1)` exceeds `g(p) = (4/p)^δ/(p−1)`, then we are in case (C)
with `e > 0`, and `κ = (p−1)/v ≥ p^{1/4}`. -/
lemma kappa_ge_of_bad {p v lam δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hP : (64 / δ) ^ 2 < p)
    (hv1 : 1 ≤ v) (hvp : v ≤ p - 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hc : lam ≤ (p - v) / v) (hd : lam ^ 2 ≤ 1 - (v - 1) * (2 * v - 1) / (3 * p ^ 2))
    (hbad : (4 / p) ^ δ / (p - 1) < (1 - (p - v) * (1 - lam ^ (2 * δ))) / (p - 1)) :
    p ^ ((1 : ℝ) / 4) ≤ (p - 1) / v := by
  have h64 : (64 : ℝ) ≤ 64 / δ := by
    rw [le_div_iff₀ hδ]; nlinarith
  have hp4096 : (4096 : ℝ) < p := by nlinarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hv0 : 0 < v := by linarith
  -- `r = p^{1/4}`, `r² = √p`, `r⁴ = p`
  set r : ℝ := p ^ ((1 : ℝ) / 4) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hr4 : r ^ 4 = p := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have h64r : 64 / δ < r ^ 2 := by
    have h1 : (64 / δ) ^ 2 < (r ^ 2) ^ 2 := by rw [← pow_mul]; norm_num; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have hr8 : 8 ≤ r := by
    have : (64 : ℝ) < r ^ 2 := lt_of_le_of_lt h64 h64r
    nlinarith
  have hδr : 64 < δ * r ^ 2 := by
    rw [div_lt_iff₀ hδ] at h64r; linarith
  -- rpow facts
  have hx1 : lam ^ (2 * δ) ≤ 1 := Real.rpow_le_one hl0 hl1 (by positivity)
  have hx0 : 0 ≤ lam ^ (2 * δ) := Real.rpow_nonneg hl0 _
  have hconc := ProductMoment.one_sub_rpow_ge hl0 hδ.le hδ1
  have hg0 : 0 < (4 / p) ^ δ / (p - 1) := div_pos (Real.rpow_pos_of_pos (by positivity) _) hp1
  have hnum : 0 < 1 - (p - v) * (1 - lam ^ (2 * δ)) := by
    have := lt_trans hg0 hbad
    rwa [div_pos_iff_of_pos_right hp1] at this
  by_cases hNF : p - v ≤ r ^ 2
  · -- case (NF): `λ ≤ 2/√p`, so `e ≤ g`
    exfalso
    have hvge : p - r ^ 2 ≤ v := by linarith
    have hpr : r ^ 2 * r ^ 2 = p := by rw [← hr4]; ring
    have hlam : lam ≤ 2 / r ^ 2 := by
      refine hc.trans ?_
      rw [div_le_div_iff₀ hv0 (by positivity)]
      nlinarith
    have hlam2 : lam ^ 2 ≤ 4 / p := by
      have := pow_le_pow_left₀ hl0 hlam 2
      calc lam ^ 2 ≤ (2 / r ^ 2) ^ 2 := this
        _ = 4 / p := by rw [← hpr]; field_simp; ring
    have hrp : lam ^ (2 * δ) ≤ (4 / p) ^ δ := by
      rw [Real.rpow_mul hl0, Real.rpow_two]
      exact Real.rpow_le_rpow (by positivity) hlam2 hδ.le
    have hw : 1 ≤ p - v := by linarith
    have : 1 - (p - v) * (1 - lam ^ (2 * δ)) ≤ (4 / p) ^ δ := by nlinarith
    have := div_le_div_of_nonneg_right this hp1.le
    linarith
  by_cases hZ : p / 2 ≤ v
  · -- case (Z): `e ≤ 0`
    exfalso
    have hq : p ^ 2 / 4 ≤ (v - 1) * (2 * v - 1) := by nlinarith
    have hlam2 : lam ^ 2 ≤ 11 / 12 := by
      have : (1 : ℝ) / 12 ≤ (v - 1) * (2 * v - 1) / (3 * p ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    have h12 : δ / 12 ≤ 1 - lam ^ (2 * δ) := by nlinarith
    have hw : r ^ 2 < p - v := lt_of_not_ge hNF
    have : 1 < (p - v) * (1 - lam ^ (2 * δ)) := by
      have h1 : r ^ 2 * (δ / 12) ≤ (p - v) * (1 - lam ^ (2 * δ)) := by
        apply mul_le_mul hw.le h12 (by positivity) (by linarith)
      nlinarith
    linarith
  · -- case (C)
    have hv2 : v < p / 2 := lt_of_not_ge hZ
    have hw : p / 2 < p - v := by linarith
    have hX0 : 0 ≤ (v - 1) * (2 * v - 1) := mul_nonneg (by linarith) (by linarith)
    have hY0 : 0 ≤ δ * ((v - 1) * (2 * v - 1) / (3 * p ^ 2)) :=
      mul_nonneg hδ.le (div_nonneg hX0 (by positivity))
    have h1 : δ * ((v - 1) * (2 * v - 1) / (3 * p ^ 2)) ≤ 1 - lam ^ (2 * δ) := by
      have : (v - 1) * (2 * v - 1) / (3 * p ^ 2) ≤ 1 - lam ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left this hδ.le).trans hconc
    have hprod : (p - v) * (δ * ((v - 1) * (2 * v - 1) / (3 * p ^ 2))) < 1 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ p - v)
      linarith
    have hq : (v - 1) * (2 * v - 1) * δ < 6 * p := by
      have h3 : (p / 2) * (δ * ((v - 1) * (2 * v - 1) / (3 * p ^ 2))) < 1 := by
        have := mul_le_mul_of_nonneg_right hw.le hY0
        linarith
      have e : (p / 2) * (δ * ((v - 1) * (2 * v - 1) / (3 * p ^ 2))) =
          (v - 1) * (2 * v - 1) * δ / (6 * p) := by field_simp; ring
      rw [e, div_lt_one (by positivity)] at h3
      exact h3
    rw [le_div_iff₀ hv0, ← hr4]
    rw [← hr4] at hq
    exact caseC_alg hr8 hv1 hδ hδr hq

/-! ## The numerical bound `∑_{p ≤ x} 1/(p(p−1)) < 0.7732` -/

/-- Trial division by `2, …, 100`: every prime passes (`trial100_of_prime`). -/
def trial100 (k : ℕ) : Bool :=
  2 ≤ k && (List.range 101).all (fun d => d < 2 || k ≤ d || k % d != 0)

lemma trial100_of_prime {p : ℕ} (hp : p.Prime) : trial100 p = true := by
  simp only [trial100, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_cases hd2 : d < 2
  · exact Or.inl (Or.inl hd2)
  by_cases hpd : p ≤ d
  · exact Or.inl (Or.inr hpd)
  right
  intro hmod
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- Kernel-checked certificate: `∑_{2 ≤ k ≤ 10⁴, trial100 k} (⌊10¹²/(k(k−1))⌋ + 1) = 773146853449`. -/
theorem certificate_sum :
    (∑ k ∈ (range 10001).filter (fun k => trial100 k = true),
      (10 ^ 12 / (k * (k - 1)) + 1)) ≤ 773146853449 := by
  decide +kernel

lemma inv_le_cert {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ ((10 ^ 12 / (k * (k - 1)) + 1 : ℕ) : ℝ) / 10 ^ 12 := by
  have hD : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hlt : 10 ^ 12 < (10 ^ 12 / (k * (k - 1)) + 1) * (k * (k - 1)) := by
    have := Nat.lt_div_mul_add (a := 10 ^ 12) hD
    rw [add_mul, one_mul]; exact this
  have hcast : (k : ℝ) * ((k : ℝ) - 1) = ((k * (k - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  rw [hcast, div_le_div_iff₀ (by exact_mod_cast hD) (by positivity), one_mul]
  exact_mod_cast hlt.le

lemma inv_mul_pred_nonneg (k : ℕ) : 0 ≤ (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    apply div_nonneg zero_le_one
    exact mul_nonneg (by linarith) (by linarith)

/-- Telescoping over odd numbers: `∑_{J₀ ≤ j < M} 1/((2j+1)(2j)) ≤ 1/(2(2J₀−1))`. -/
lemma sum_odd_tele (J0 : ℕ) (hJ0 : 1 ≤ J0) :
    ∀ M, J0 ≤ M → ∑ j ∈ Ico J0 M, (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ))) ≤
      1 / (2 * (2 * J0 - 1)) - 1 / (2 * (2 * (M : ℝ) - 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top hM]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hJ0 hM)
    have key : (1 : ℝ) / ((2 * (M : ℝ) + 1) * (2 * (M : ℝ))) ≤
        1 / (2 * (2 * (M : ℝ) - 1)) - 1 / (2 * (2 * ((M + 1 : ℕ) : ℝ) - 1)) := by
      push_cast
      rw [div_sub_div _ _ (by nlinarith) (by nlinarith), div_le_div_iff₀ (by nlinarith)
        (by nlinarith)]
      nlinarith
    linarith

/-- The tail over odd `k > 10⁴`. -/
lemma sum_odd_tail (n : ℕ) :
    ∑ k ∈ (Ioc 10000 n).filter Odd, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / 19998 := by
  have hinj : Set.InjOn (fun k : ℕ => k / 2) (((Ioc 10000 n).filter Odd : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    obtain ⟨_, ⟨a', rfl⟩⟩ := ha
    obtain ⟨_, ⟨b', rfl⟩⟩ := hb
    omega
  have hrw : ∀ k ∈ (Ioc 10000 n).filter Odd, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
      (fun j : ℕ => (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ)))) (k / 2) := by
    intro k hk
    simp only [mem_filter] at hk
    obtain ⟨_, ⟨a, rfl⟩⟩ := hk
    have : (2 * a + 1) / 2 = a := by omega
    simp only [this]
    push_cast; ring_nf
  rw [Finset.sum_congr rfl hrw, ← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ)))) hinj]
  have hsub : ((Ioc 10000 n).filter Odd).image (fun k : ℕ => (k / 2 : ℕ)) ⊆ Ico 5000 (n + 5000) := by
    intro j hj
    simp only [mem_image, mem_filter, mem_Ioc] at hj
    obtain ⟨k, ⟨⟨hk1, hk2⟩, ⟨a, rfl⟩⟩, rfl⟩ := hj
    simp only [mem_Ico]
    omega
  calc ∑ j ∈ ((Ioc 10000 n).filter Odd).image (fun k : ℕ => (k / 2 : ℕ)), (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ)))
      ≤ ∑ j ∈ Ico 5000 (n + 5000), (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro j _ _
        positivity
    _ ≤ 1 / (2 * (2 * ((5000 : ℕ) : ℝ) - 1)) - 1 / (2 * (2 * ((n + 5000 : ℕ) : ℝ) - 1)) :=
        sum_odd_tele 5000 (by norm_num) (n + 5000) (by omega)
    _ ≤ 1 / 19998 := by
        have : 0 ≤ 1 / (2 * (2 * ((n + 5000 : ℕ) : ℝ) - 1)) := by
          apply div_nonneg zero_le_one; push_cast; nlinarith
        norm_num at this ⊢
        linarith

/-- **`∑_p 1/(p(p−1)) < 0.7732`** (paper, `ssec:s6-product`), for every finite truncation:
a kernel-checked computation over `p ≤ 10⁴` and the bound `1/(2·9999)` for the odd `k > 10⁴`. -/
theorem sum_inv_p_mul_pred_lt (x : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p * (p - 1)) < 0.7732 := by
  set n := ⌊x⌋₊
  set f : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) with hf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Nat.primesLE n) (fun p => p ≤ 10000) f
  have h1 : ∑ p ∈ (Nat.primesLE n).filter (fun p => p ≤ 10000), f p ≤ 773146853449 / 10 ^ 12 := by
    have hsub : (Nat.primesLE n).filter (fun p => p ≤ 10000) ⊆
        (range 10001).filter (fun k => trial100 k = true) := by
      intro p hp
      simp only [mem_filter, Nat.mem_primesLE] at hp
      simp only [mem_filter, mem_range]
      exact ⟨by omega, trial100_of_prime hp.1.2⟩
    calc ∑ p ∈ (Nat.primesLE n).filter (fun p => p ≤ 10000), f p
        ≤ ∑ k ∈ (range 10001).filter (fun k => trial100 k = true), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => inv_mul_pred_nonneg k)
      _ ≤ ∑ k ∈ (range 10001).filter (fun k => trial100 k = true),
            ((10 ^ 12 / (k * (k - 1)) + 1 : ℕ) : ℝ) / 10 ^ 12 := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [mem_filter, trial100, Bool.and_eq_true, decide_eq_true_eq] at hk
          exact inv_le_cert hk.2.1
      _ = ((∑ k ∈ (range 10001).filter (fun k => trial100 k = true),
            (10 ^ 12 / (k * (k - 1)) + 1) : ℕ) : ℝ) / 10 ^ 12 := by
          rw [Nat.cast_sum, Finset.sum_div]
      _ ≤ 773146853449 / 10 ^ 12 := by
          gcongr
          exact_mod_cast certificate_sum
  have h2 : ∑ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ 10000), f p ≤ 1 / 19998 := by
    have hsub : (Nat.primesLE n).filter (fun p => ¬ p ≤ 10000) ⊆ (Ioc 10000 n).filter Odd := by
      intro p hp
      simp only [mem_filter, Nat.mem_primesLE] at hp
      simp only [mem_filter, mem_Ioc]
      refine ⟨⟨by omega, hp.1.1⟩, hp.1.2.odd_of_ne_two (by omega)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => inv_mul_pred_nonneg k)).trans
      (sum_odd_tail n)
  have : ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p * (p - 1)) = ∑ p ∈ Nat.primesLE n, f p := rfl
  rw [this, ← hsplit]
  have : (773146853449 : ℝ) / 10 ^ 12 + 1 / 19998 < 0.7732 := by norm_num
  linarith

/-! ## Mertens-type sums over primes (`lem:s6-mertens`) -/

lemma cast_le_of_mem_primesLE {p : ℕ} {Z : ℝ} (hp : p ∈ Nat.primesLE ⌊Z⌋₊) : (p : ℝ) ≤ Z := by
  rw [Nat.mem_primesLE] at hp
  have h1 : 0 < ⌊Z⌋₊ := lt_of_lt_of_le hp.2.pos hp.1
  have hZ : 0 ≤ Z := by have := Nat.floor_pos.1 h1; linarith
  exact (Nat.le_floor_iff hZ).1 hp.1

/-- `∑_{x < p ≤ y} f(p) = ∑_{p ≤ y} f(p) − ∑_{p ≤ x} f(p)`. -/
lemma sum_primesLE_filter_lt (f : ℕ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x < p), f p =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, f p - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p := by
  have h := Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊y⌋₊) (fun p : ℕ => x < p) f
  have he : (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => ¬ x < (p : ℝ)) = Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    constructor
    · rintro ⟨⟨_, hp⟩, hpx⟩
      exact ⟨Nat.le_floor hpx, hp⟩
    · rintro ⟨hpx, hp⟩
      have : (p : ℝ) ≤ x := (Nat.le_floor_iff hx).1 hpx
      exact ⟨⟨Nat.le_floor (this.trans hxy), hp⟩, this⟩
  rw [he] at h
  linarith

/-- Abstract Mertens-2 increment bound: `∑_{x<p≤y} 1/p ≤ log(log y/log x) + E` for
`4096 ≤ x ≤ y`. -/
def PrimeSumBound (E : ℝ) : Prop :=
  ∀ x y : ℝ, 4096 ≤ x → x ≤ y →
    ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x < p), (1 : ℝ) / p ≤
      Real.log (Real.log y / Real.log x) + E

lemma log_4096_eq : Real.log 4096 = 12 * Real.log 2 := by
  rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num

lemma log_4096_gt : 8.3177 < Real.log 4096 := by
  rw [log_4096_eq]; have := Real.log_two_gt_d9; linarith

lemma log_4096_lt : Real.log 4096 < 8.3178 := by
  rw [log_4096_eq]; have := Real.log_two_lt_d9; linarith

lemma primeSumBound_RS5 (H : Hyp.RS62Theorem5) : PrimeSumBound (1 / Real.log 4096 ^ 2) := by
  obtain ⟨B, -, hlow, hup⟩ := H
  intro x y hx hxy
  have hx1 : 1 < x := by linarith
  have hy : 286 ≤ y := by linarith
  have h4 := log_4096_gt
  have hlx : Real.log 4096 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hly : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hlx0 : 0 < Real.log x := by linarith
  have hly0 : 0 < Real.log y := by linarith
  rw [sum_primesLE_filter_lt _ (by linarith) hxy]
  have h1 := hlow x hx1
  have h2 := hup y hy
  rw [Real.log_div hly0.ne' hlx0.ne']
  have hx2 : 1 / (2 * Real.log x ^ 2) ≤ 1 / (2 * Real.log 4096 ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := pow_le_pow_left₀ (by linarith) hlx 2
    linarith
  have hy2 : 1 / (2 * Real.log y ^ 2) ≤ 1 / (2 * Real.log 4096 ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := pow_le_pow_left₀ (by linarith) (hlx.trans hly) 2
    linarith
  have : 1 / (2 * Real.log 4096 ^ 2) + 1 / (2 * Real.log 4096 ^ 2) = 1 / Real.log 4096 ^ 2 := by
    ring
  linarith

lemma primeSumBound_M2 (H : Interface.Mertens2BigO) : ∃ E : ℝ, 0 ≤ E ∧ PrimeSumBound E := by
  obtain ⟨C, hC⟩ := H
  refine ⟨2 * C, ?_, ?_⟩
  · have := hC 2 le_rfl
    have := abs_nonneg (∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (1 : ℝ) / p - Real.log (Real.log 2))
    linarith
  · intro x y hx hxy
    have hlx0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hly0 : 0 < Real.log y := Real.log_pos (by linarith)
    rw [sum_primesLE_filter_lt _ (by linarith) hxy, Real.log_div hly0.ne' hlx0.ne']
    have h1 := abs_le.1 (hC x (by linarith))
    have h2 := abs_le.1 (hC y (by linarith))
    linarith

lemma rpow_neg_one_add_le {p x δ : ℝ} (hx : 0 < x) (hxp : x ≤ p) (hδ : 0 ≤ δ) :
    p ^ (-(1 + δ)) ≤ x ^ (-δ) * (1 / p) := by
  have hp : 0 < p := lt_of_lt_of_le hx hxp
  calc p ^ (-(1 + δ)) = p ^ (-δ) * (1 / p) := by
        rw [show -(1 + δ) = -δ + -1 by ring, Real.rpow_add hp, Real.rpow_neg_one, one_div]
    _ ≤ x ^ (-δ) * (1 / p) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hxp (by linarith))
          (by positivity)

/-- Dyadic blocks `(x^{2^j}, x^{2^{j+1}}]`. -/
lemma block_sum {E : ℝ} (hS : PrimeSumBound E) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ J : ℕ, ∀ x Z : ℝ, 4096 ≤ x → Z ≤ x ^ (2 ^ J) →
      ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => x < p), (p : ℝ) ^ (-(1 + δ)) ≤
        (Real.log 2 + E) * ∑ j ∈ range J, (x ^ (-δ)) ^ (2 ^ j) := by
  intro J
  induction J with
  | zero =>
    intro x Z hx hZ
    simp only [pow_zero, pow_one] at hZ
    rw [Finset.sum_eq_zero]
    · simp
    intro p hp
    simp only [mem_filter] at hp
    exact absurd (lt_of_lt_of_le hp.2 (cast_le_of_mem_primesLE hp.1)) (not_lt.2 hZ)
  | succ J ih =>
    intro x Z hx hZ
    have hx0 : 0 < x := by linarith
    have hx2 : 4096 ≤ x ^ 2 := by nlinarith
    have hxx : x ≤ x ^ 2 := by nlinarith
    have hZ' : Z ≤ (x ^ 2) ^ (2 ^ J) := by rw [← pow_mul, ← pow_succ']; exact hZ
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => x < p)) (fun p : ℕ => (p : ℝ) ≤ x ^ 2)
      (fun p : ℕ => (p : ℝ) ^ (-(1 + δ)))
    rw [← hsplit, Finset.filter_filter, Finset.filter_filter]
    have h1 : ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => x < p ∧ (p : ℝ) ≤ x ^ 2),
        (p : ℝ) ^ (-(1 + δ)) ≤ x ^ (-δ) * (Real.log 2 + E) := by
      calc _ ≤ ∑ p ∈ (Nat.primesLE ⌊x ^ 2⌋₊).filter (fun p : ℕ => x < p),
              (p : ℝ) ^ (-(1 + δ)) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [mem_filter, Nat.mem_primesLE] at hp ⊢
              exact ⟨⟨Nat.le_floor hp.2.2, hp.1.2⟩, hp.2.1⟩
            · intro p _ _
              exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ ≤ ∑ p ∈ (Nat.primesLE ⌊x ^ 2⌋₊).filter (fun p : ℕ => x < p),
              x ^ (-δ) * (1 / (p : ℝ)) := by
            apply sum_le_sum
            intro p hp
            simp only [mem_filter] at hp
            exact rpow_neg_one_add_le hx0 hp.2.le hδ
        _ = x ^ (-δ) * ∑ p ∈ (Nat.primesLE ⌊x ^ 2⌋₊).filter (fun p : ℕ => x < p),
              (1 / (p : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ x ^ (-δ) * (Real.log (Real.log (x ^ 2) / Real.log x) + E) := by
            gcongr
            exact hS x (x ^ 2) hx hxx
        _ = x ^ (-δ) * (Real.log 2 + E) := by
            have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
            rw [Real.log_pow]
            congr 3
            field_simp
            norm_num
    have h2 : ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => x < p ∧ ¬ (p : ℝ) ≤ x ^ 2),
        (p : ℝ) ^ (-(1 + δ)) ≤
          (Real.log 2 + E) * ∑ j ∈ range J, ((x ^ 2) ^ (-δ)) ^ (2 ^ j) := by
      refine le_trans (le_of_eq ?_) (ih (x ^ 2) Z hx2 hZ')
      congr 1
      apply Finset.filter_congr
      intro p _
      constructor
      · rintro ⟨_, h⟩; exact lt_of_not_ge h
      · intro h; exact ⟨lt_of_le_of_lt hxx h, not_le.2 h⟩
    have hpow : (x ^ 2) ^ (-δ) = (x ^ (-δ)) ^ 2 := by
      rw [sq, sq, Real.mul_rpow hx0.le hx0.le]
    rw [hpow] at h2
    simp_rw [← pow_mul, ← pow_succ'] at h2
    rw [Finset.sum_range_succ', pow_zero, pow_one, mul_add]
    linarith

lemma two_mul_succ_le_two_pow (j : ℕ) : 2 * (j + 1) ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

lemma exp_neg_one_lt : Real.exp (-1) < 0.3679 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  have := Real.exp_one_gt_d9
  linarith

/-- `∑_{j<J} a^{2^j} ≤ 21/40` for `0 ≤ a ≤ e^{−1}` (`e^{−1} + e^{−2}/(1 − e^{−2}) = 0.5244…`). -/
lemma sum_pow_two_pow_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.exp (-1)) (J : ℕ) :
    ∑ j ∈ range J, a ^ (2 ^ j) ≤ 21 / 40 := by
  have ha' : a < 0.3679 := lt_of_le_of_lt ha exp_neg_one_lt
  have ha1 : a ≤ 1 := by linarith
  have hr : a ^ 2 < 1 := by nlinarith
  rcases J with _ | J
  · norm_num
  rw [Finset.sum_range_succ', pow_zero, pow_one]
  have h1 : ∑ j ∈ range J, a ^ (2 ^ (j + 1)) ≤ ∑ j ∈ range J, (a ^ 2) ^ (j + 1) := by
    apply sum_le_sum
    intro j _
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha0 ha1 (two_mul_succ_le_two_pow j)
  have h2 : ∑ j ∈ range J, (a ^ 2) ^ (j + 1) ≤ a ^ 2 / (1 - a ^ 2) := by
    have e : ∑ j ∈ range J, (a ^ 2) ^ (j + 1) = a ^ 2 * ∑ j ∈ range J, (a ^ 2) ^ j := by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [e, geom_sum_eq hr.ne, le_div_iff₀ (by linarith)]
    have hpos : 0 ≤ (a ^ 2) ^ J := by positivity
    have e2 : a ^ 2 * (((a ^ 2) ^ J - 1) / (a ^ 2 - 1)) * (1 - a ^ 2) =
        a ^ 2 * (1 - (a ^ 2) ^ J) := by
      field_simp [show a ^ 2 - 1 ≠ 0 by linarith]
      ring
    rw [e2]
    nlinarith
  have h3 : a ^ 2 / (1 - a ^ 2) ≤ 0.13536 / (1 - 0.13536) := by
    have hsq : a ^ 2 ≤ 0.13536 := by nlinarith
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have : (0.3679 : ℝ) + 0.13536 / (1 - 0.13536) ≤ 21 / 40 := by norm_num
  linarith

/-- `L(T, δ) = log⁺(1/(δ log T))`. -/
def Lpl (T δ : ℝ) : ℝ := max 0 (Real.log (1 / (δ * Real.log T)))

lemma Lpl_nonneg (T δ : ℝ) : 0 ≤ Lpl T δ := le_max_left _ _

/-- **(M2), abstract form**: `∑_{T<p≤Z} p^{−1−δ} ≤ L + E + (log 2 + E)·21/40`. -/
lemma M2_abstract {E : ℝ} (hS : PrimeSumBound E) (hE : 0 ≤ E) {T δ Z : ℝ} (hT : 4096 ≤ T)
    (hδ : 0 < δ) :
    ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p), (p : ℝ) ^ (-(1 + δ)) ≤
      Lpl T δ + E + (Real.log 2 + E) * (21 / 40) := by
  set Z0 := max T (Real.exp (1 / δ)) with hZ0
  have hTZ0 : T ≤ Z0 := le_max_left _ _
  have hZ0e : Real.exp (1 / δ) ≤ Z0 := le_max_right _ _
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p)) (fun p : ℕ => (p : ℝ) ≤ Z0)
    (fun p : ℕ => (p : ℝ) ^ (-(1 + δ)))
  rw [← hsplit, Finset.filter_filter, Finset.filter_filter]
  -- part 1
  have h1 : ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p ∧ (p : ℝ) ≤ Z0),
      (p : ℝ) ^ (-(1 + δ)) ≤ Lpl T δ + E := by
    calc _ ≤ ∑ p ∈ (Nat.primesLE ⌊Z0⌋₊).filter (fun p : ℕ => T < p), (1 : ℝ) / p := by
          refine le_trans (sum_le_sum_of_subset_of_nonneg (t := (Nat.primesLE ⌊Z0⌋₊).filter
            (fun p : ℕ => T < p)) ?_ ?_) (sum_le_sum fun p hp => ?_)
          · intro p hp
            simp only [mem_filter, Nat.mem_primesLE] at hp ⊢
            exact ⟨⟨Nat.le_floor hp.2.2, hp.1.2⟩, hp.2.1⟩
          · intro p _ _
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _
          · simp only [mem_filter] at hp
            have hp1 : (1 : ℝ) ≤ p := by
              have := (Nat.mem_primesLE.1 hp.1).2.one_lt
              exact_mod_cast this.le
            have := rpow_neg_one_add_le zero_lt_one hp1 hδ.le
            rwa [Real.one_rpow, one_mul] at this
      _ ≤ Real.log (Real.log Z0 / Real.log T) + E := hS T Z0 hT hTZ0
      _ ≤ Lpl T δ + E := by
          gcongr
          rcases le_total (Real.exp (1 / δ)) T with h | h
          · rw [hZ0, max_eq_left h, div_self hlT.ne', Real.log_one]
            exact Lpl_nonneg T δ
          · rw [hZ0, max_eq_right h, Real.log_exp, div_div]
            exact le_max_right _ _
  -- part 2
  have h2 : ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p ∧ ¬ (p : ℝ) ≤ Z0),
      (p : ℝ) ^ (-(1 + δ)) ≤ (Real.log 2 + E) * (21 / 40) := by
    have hZ01 : 1 < Z0 := by linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt Z hZ01
    have hJ : Z ≤ Z0 ^ (2 ^ n) :=
      hn.le.trans (pow_le_pow_right₀ hZ01.le Nat.lt_two_pow_self.le)
    have hb := block_sum hS hδ.le n Z0 Z (le_trans hT hTZ0) hJ
    have heq : (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p ∧ ¬ (p : ℝ) ≤ Z0) =
        (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => Z0 < p) := by
      apply Finset.filter_congr
      intro p _
      constructor
      · rintro ⟨_, h⟩; exact lt_of_not_ge h
      · intro h; exact ⟨lt_of_le_of_lt hTZ0 h, not_le.2 h⟩
    rw [heq]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_
      (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith))
    apply sum_pow_two_pow_le (Real.rpow_nonneg (by linarith) _)
    calc Z0 ^ (-δ) ≤ (Real.exp (1 / δ)) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hZ0e (by linarith)
      _ = Real.exp (-1) := by
          rw [← Real.exp_mul]; congr 1; field_simp
  linarith

/-- `∑_{a < n ≤ b} 1/(n(n−1)) = 1/a − 1/b`. -/
lemma sum_Ioc_inv_mul_pred (a : ℕ) (ha : 1 ≤ a) :
    ∀ b, a ≤ b → ∑ n ∈ Ioc a b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / a - 1 / b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top hb, ih]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast le_trans ha hb
    have key : (1 : ℝ) / (((b + 1 : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) - 1)) =
        1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
      push_cast
      rw [show (b : ℝ) + 1 - 1 = b by ring]
      field_simp
      ring
    rw [key]
    ring

lemma delta_Lpl_le {T δ : ℝ} (hT : 3 ≤ T) (hδ : 0 < δ) : δ * Lpl T δ ≤ 1 / Real.exp 1 := by
  unfold Lpl
  rcases le_total (Real.log (1 / (δ * Real.log T))) 0 with h | h
  · rw [max_eq_left h, mul_zero]; positivity
  · rw [max_eq_right h]
    have hlT : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have h1 : Real.log (1 / (δ * Real.log T)) ≤ Real.log (1 / δ) := by
      apply Real.log_le_log (by positivity)
      apply one_div_le_one_div_of_le hδ
      nlinarith
    have h2 : Real.log (1 / δ) ≤ (1 / δ) / Real.exp 1 := by
      have := Real.log_le_sub_one_of_pos (x := (1 / δ) / Real.exp 1) (by positivity)
      rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at this
      linarith
    calc δ * Real.log (1 / (δ * Real.log T)) ≤ δ * ((1 / δ) / Real.exp 1) := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2) hδ.le
      _ = 1 / Real.exp 1 := by field_simp

/-- **(M3), abstract form**: `∑_{T<p≤Z} (4/p)^δ/(p−1) ≤ L + 4c + 3/e` with
`c = E + (log 2 + E)·21/40 + 1/4096`. -/
lemma M3_abstract {E : ℝ} (hS : PrimeSumBound E) (hE : 0 ≤ E) {T δ Z : ℝ} (hT : 4096 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p), (4 / (p : ℝ)) ^ δ / (p - 1) ≤
      Lpl T δ + 4 * (E + (Real.log 2 + E) * (21 / 40) + 1 / 4096) + 3 / Real.exp 1 := by
  set F := (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p) with hF
  have h4 : (4 : ℝ) ^ δ ≤ 1 + 3 * δ := by
    have := rpow_one_add_le_one_add_mul_self (s := 3) (by norm_num) hδ.le hδ1
    norm_num at this; linarith
  have hterm : ∀ p ∈ F, (4 / (p : ℝ)) ^ δ / (p - 1) ≤
      (1 + 3 * δ) * ((p : ℝ) ^ (-(1 + δ)) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    simp only [hF, mem_filter, Nat.mem_primesLE] at hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.2.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < p - 1 := by linarith
    have hpd : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hpd0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp0.le _
    have e1 : (4 / (p : ℝ)) ^ δ = 4 ^ δ * (p : ℝ) ^ (-δ) := by
      rw [Real.div_rpow (by norm_num) hp0.le, Real.rpow_neg hp0.le, div_eq_mul_inv]
    have e2 : (p : ℝ) ^ (-(1 + δ)) = (p : ℝ) ^ (-δ) / p := by
      rw [show -(1 + δ) = -δ + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [e1, e2]
    have h4' : 0 ≤ (4 : ℝ) ^ δ := Real.rpow_nonneg (by norm_num) _
    have key : (p : ℝ) ^ (-δ) / (p - 1) ≤ (p : ℝ) ^ (-δ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) ^ (-δ) / (p - 1) = (p : ℝ) ^ (-δ) / p + (p : ℝ) ^ (-δ) / (p * (p - 1)) := by
        field_simp; ring
      rw [this]
      gcongr
    calc 4 ^ δ * (p : ℝ) ^ (-δ) / (p - 1) = 4 ^ δ * ((p : ℝ) ^ (-δ) / (p - 1)) := by ring
      _ ≤ 4 ^ δ * ((p : ℝ) ^ (-δ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left key h4'
      _ ≤ (1 + 3 * δ) * ((p : ℝ) ^ (-δ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply mul_le_mul_of_nonneg_right h4
          have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
          positivity
  have htail : ∑ p ∈ F, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 4096 := by
    have hT0 : 4096 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
    by_cases hZT : ⌊T⌋₊ ≤ ⌊Z⌋₊
    · have hsub : F ⊆ Ioc ⌊T⌋₊ ⌊Z⌋₊ := by
        intro p hp
        simp only [hF, mem_filter, Nat.mem_primesLE] at hp
        simp only [mem_Ioc]
        refine ⟨?_, hp.1.1⟩
        have : (⌊T⌋₊ : ℝ) < p := lt_of_le_of_lt (Nat.floor_le (by linarith)) hp.2
        exact_mod_cast this
      have hnn : ∀ n ∈ Ioc ⌊T⌋₊ ⌊Z⌋₊, n ∉ F → 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        intro n hn _
        simp only [mem_Ioc] at hn
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        apply div_nonneg zero_le_one; nlinarith
      refine (sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
      rw [sum_Ioc_inv_mul_pred _ (by omega) _ hZT]
      have : (4096 : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hT0
      have h0 : 0 ≤ 1 / (⌊Z⌋₊ : ℝ) := by positivity
      have : 1 / (⌊T⌋₊ : ℝ) ≤ 1 / 4096 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    · have hF0 : F = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        simp only [hF, mem_filter, Nat.mem_primesLE] at hp
        have : (⌊T⌋₊ : ℝ) < p := lt_of_le_of_lt (Nat.floor_le (by linarith)) hp.2
        have : ⌊T⌋₊ < p := by exact_mod_cast this
        omega
      rw [hF0]; simp
  have hM2 := M2_abstract hS hE hT hδ (Z := Z)
  have hL := delta_Lpl_le (by linarith : (3 : ℝ) ≤ T) hδ
  have hL0 := Lpl_nonneg T δ
  set c := E + (Real.log 2 + E) * (21 / 40) + 1 / 4096 with hc
  have hc0 : 0 ≤ c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have : 0 ≤ (Real.log 2 + E) * (21 / 40) := by positivity
    linarith
  calc ∑ p ∈ F, (4 / (p : ℝ)) ^ δ / (p - 1)
      ≤ ∑ p ∈ F, (1 + 3 * δ) * ((p : ℝ) ^ (-(1 + δ)) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        sum_le_sum hterm
    _ = (1 + 3 * δ) * (∑ p ∈ F, (p : ℝ) ^ (-(1 + δ)) +
          ∑ p ∈ F, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 + 3 * δ) * (Lpl T δ + c) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [hc]; linarith
    _ = Lpl T δ + c + 3 * (δ * Lpl T δ) + 3 * δ * c := by ring
    _ ≤ Lpl T δ + c + 3 * (1 / Real.exp 1) + 3 * c := by
        have : 3 * δ * c ≤ 3 * c := by nlinarith
        linarith
    _ = Lpl T δ + 4 * c + 3 / Real.exp 1 := by ring

/-! ## Per-prime facts: `1 ≤ v_p ≤ p − 1`, `0 ≤ λ_p ≤ 1`, `λ_p ≤ w_p/v_p`, (iii) -/

/-- `λ_V² ≤ 1 − (v−1)(2v−1)/(3p²)` for `λ_V = max_{t≠0} ρ_V(t)` (from `lam_sq_le`). -/
lemma lam1_sq_le (p : ℕ) [Fact p.Prime] (V : Finset (ZMod p)) (hV : V.Nonempty) :
    ProductMoment.lam1 ZMod.stdAddChar V ^ 2 ≤
      1 - ((V.card : ℝ) - 1) * (2 * V.card - 1) / (3 * (p : ℝ) ^ 2) := by
  set B := 1 - ((V.card : ℝ) - 1) * (2 * V.card - 1) / (3 * (p : ℝ) ^ 2) with hBdef
  have hrho : ∀ t : ZMod p, t ≠ 0 → ProductMoment.rho1 ZMod.stdAddChar V t ^ 2 ≤ B :=
    fun t ht => lam_sq_le p V hV t ht
  have hB : 0 ≤ B := le_trans (sq_nonneg _) (hrho 1 one_ne_zero)
  have hle : ProductMoment.lam1 ZMod.stdAddChar V ≤ Real.sqrt B := by
    apply Real.iSup_le _ (Real.sqrt_nonneg _)
    intro t
    exact (Real.le_sqrt (ProductMoment.rho1_nonneg _ _ _) hB).2 (hrho t.1 t.2)
  calc ProductMoment.lam1 ZMod.stdAddChar V ^ 2 ≤ Real.sqrt B ^ 2 :=
        pow_le_pow_left₀ (ProductMoment.lam1_nonneg _ _) hle 2
    _ = B := Real.sq_sqrt hB

lemma card_le_pred {p : ℕ} [NeZero p] {V : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ V) :
    V.card ≤ p - 1 := by
  have hsub : V ⊆ univ.erase 0 := fun x hx => mem_erase.2 ⟨fun h => h0 (h ▸ hx), mem_univ _⟩
  have := card_le_card hsub
  rwa [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this

/-- All per-prime facts used in Steps 3–4. -/
lemma prime_facts {p : ℕ} (hp : p.Prime) {V : Finset (ZMod p)} (hV : V.Nonempty)
    (h0 : (0 : ZMod p) ∉ V) :
    1 ≤ (V.card : ℝ) ∧ (V.card : ℝ) ≤ p - 1 ∧ 0 ≤ lamP p V ∧ lamP p V ≤ 1 ∧
      lamP p V ≤ ((p : ℝ) - V.card) / V.card ∧
      lamP p V ^ 2 ≤ 1 - ((V.card : ℝ) - 1) * (2 * V.card - 1) / (3 * (p : ℝ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [lamP_eq]
  have hc := card_le_pred h0
  refine ⟨by exact_mod_cast hV.card_pos, ?_, ProductMoment.lam1_nonneg _ _,
    ProductMoment.lam1_le_one _ _,
    ProductMoment.lam1_le_compl _ (ZMod.isPrimitive_stdAddChar p) hV, lam1_sq_le p V hV⟩
  have h1 := hp.one_le
  have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
  rw [← this]; exact_mod_cast hc

lemma ef_le_inv {p : ℕ} (hp : p.Prime) {V : Finset (ZMod p)} (hV : V.Nonempty)
    (h0 : (0 : ZMod p) ∉ V) {δ : ℝ} (hδ : 0 ≤ δ) : ef p V δ ≤ 1 / ((p : ℝ) - 1) := by
  obtain ⟨-, hvp, hl0, hl1, -, -⟩ := prime_facts hp hV h0
  exact ProductMoment.eFac_le_inv hp.two_le (by linarith) hl0 hl1 hδ

lemma kappa_ge_of_ef {p : ℕ} (hp : p.Prime) {V : Finset (ZMod p)} (hV : V.Nonempty)
    (h0 : (0 : ZMod p) ∉ V) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hP : (64 / δ) ^ 2 < p)
    (hbad : (4 / (p : ℝ)) ^ δ / ((p : ℝ) - 1) < ef p V δ) :
    (p : ℝ) ^ ((1 : ℝ) / 4) ≤ ((p : ℝ) - 1) / V.card := by
  obtain ⟨hv1, hvp, hl0, hl1, hc, hd⟩ := prime_facts hp hV h0
  exact kappa_ge_of_bad hδ hδ1 hP hv1 hvp hl0 hl1 hc hd hbad

/-! ## `lem:s6-mertens` (explicit, from Rosser–Schoenfeld Theorem 5) -/

lemma inv_pred_eq {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℝ) / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma sum_inv_pred_eq (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p + ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p * (p - 1)) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p hp => inv_pred_eq (Nat.mem_primesLE.1 hp).2.two_le

/-- (M1) from RS62 Theorem 5 and `∑ 1/(p(p−1)) < 0.7732`. -/
theorem M1_RS5 (H : Hyp.RS62Theorem5) {Y : ℝ} (hY : 4096 ≤ Y) :
    ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p - 1) ≤ Real.log (Real.log Y) + 1.05 := by
  obtain ⟨B, hB, -, hup⟩ := H
  rw [sum_inv_pred_eq]
  have h1 := hup Y (by linarith)
  have h2 := sum_inv_p_mul_pred_lt Y
  have hl : Real.log 4096 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have h4 := log_4096_gt
  have h3 : 1 / (2 * Real.log Y ^ 2) ≤ 1 / (2 * 8.3177 ^ 2) := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have h5 : (1 : ℝ) / (2 * 8.3177 ^ 2) < 0.0073 := by norm_num
  linarith

/-- (M1) with an absolute constant, from Mertens' second theorem (`Interface.Mertens2BigO`). -/
theorem M1_bigO (H : Interface.Mertens2BigO) : ∃ a : ℝ, ∀ Y : ℝ, 4096 ≤ Y →
    ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p - 1) ≤ Real.log (Real.log Y) + a := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C + 0.7732, fun Y hY => ?_⟩
  rw [sum_inv_pred_eq]
  have h1 := (abs_le.1 (hC Y (by linarith))).2
  have h2 := sum_inv_p_mul_pred_lt Y
  linarith

lemma E_RS5_le : 1 / Real.log 4096 ^ 2 ≤ 0.014455 := by
  have h4 := log_4096_gt
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma M2_const_RS5 :
    1 / Real.log 4096 ^ 2 + (Real.log 2 + 1 / Real.log 4096 ^ 2) * (21 / 40) ≤ 0.3862 := by
  have := E_RS5_le
  have := Real.log_two_lt_d9
  nlinarith

lemma three_div_e_lt : 3 / Real.exp 1 < 1.10364 := by
  rw [div_lt_iff₀ (Real.exp_pos 1)]
  have := Real.exp_one_gt_d9
  linarith

/-- **`lem:s6-mertens`** (conditional on [RS62, Theorem 5]): for `Y ≥ 4096`, `0 < δ ≤ 1`,
`L = log⁺(1/(δ log Y))`: (M1) `∑_{p≤Y} 1/(p−1) ≤ log log Y + 1.05`; (M2), (M3) for every finite
truncation `Y < p ≤ Z`. -/
theorem lem_s6_mertens (H_RS5 : Hyp.RS62Theorem5) (Y δ : ℝ) (hY : 4096 ≤ Y) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    let L := max 0 (Real.log (1 / (δ * Real.log Y)))
    ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p - 1) ≤ Real.log (Real.log Y) + 1.05 ∧
    (∀ Z ≥ Y, ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => Y < p), (p : ℝ) ^ (-(1 + δ)) ≤
      L + 0.4) ∧
    (∀ Z ≥ Y, ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => Y < p),
      (4 / (p : ℝ)) ^ δ / (p - 1) ≤ L + 2.75) := by
  intro L
  have hS := primeSumBound_RS5 H_RS5
  have hE : 0 ≤ 1 / Real.log 4096 ^ 2 := by positivity
  refine ⟨M1_RS5 H_RS5 hY, fun Z _ => ?_, fun Z _ => ?_⟩
  · have := M2_abstract hS hE hY hδ (Z := Z)
    have := M2_const_RS5
    change _ ≤ Lpl Y δ + 0.4
    linarith
  · have := M3_abstract hS hE hY hδ hδ1 (Z := Z)
    have := M2_const_RS5
    have := three_div_e_lt
    change _ ≤ Lpl Y δ + 2.75
    linarith

/-- (M3) with an absolute constant, from `Interface.Mertens2BigO`. -/
theorem M3_bigO (H : Interface.Mertens2BigO) : ∃ b : ℝ, ∀ T δ Z : ℝ, 4096 ≤ T → 0 < δ →
    δ ≤ 1 → T ≤ Z →
    ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p), (4 / (p : ℝ)) ^ δ / (p - 1) ≤
      Lpl T δ + b := by
  obtain ⟨E, hE, hS⟩ := primeSumBound_M2 H
  exact ⟨4 * (E + (Real.log 2 + E) * (21 / 40) + 1 / 4096) + 3 / Real.exp 1,
    fun T δ Z hT hδ hδ1 _ => by
      have := M3_abstract hS hE hT hδ hδ1 (Z := Z)
      linarith⟩

/-! ## Steps 4–5 of `lem:moment`: from the per-prime bounds to `C K max(1/δ, loglog 3K)` -/

lemma logT_mul_exp_Lpl_le {T δ : ℝ} (hT : 1 < T) (hδ : 0 < δ) :
    Real.log T * Real.exp (Lpl T δ) ≤ max (Real.log T) (1 / δ) := by
  have hlT : 0 < Real.log T := Real.log_pos hT
  unfold Lpl
  rcases le_total (Real.log (1 / (δ * Real.log T))) 0 with h | h
  · rw [max_eq_left h, Real.exp_zero, mul_one]; exact le_max_left _ _
  · rw [max_eq_right h, Real.exp_log (by positivity)]
    have : Real.log T * (1 / (δ * Real.log T)) = 1 / δ := by field_simp
    rw [this]; exact le_max_right _ _

lemma log_le_eight {δ K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 1 ≤ K) :
    max (Real.log (max ((64 / δ) ^ 2) (128 * Real.log (3 * K)))) (1 / δ) ≤
      8.32 * max (1 / δ) (Real.log (Real.log (3 * K))) := by
  set M := max (1 / δ) (Real.log (Real.log (3 * K))) with hM
  have hM1 : 1 / δ ≤ M := le_max_left _ _
  have hM2 : Real.log (Real.log (3 * K)) ≤ M := le_max_right _ _
  have hδ' : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hl2 := Real.log_two_lt_d9
  have hl3 : 1 < Real.log (3 * K) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hlogδ : Real.log (1 / δ) ≤ 1 / δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  apply max_le _ (by linarith)
  rcases le_total ((64 / δ) ^ 2) (128 * Real.log (3 * K)) with h | h
  · rw [max_eq_right h, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    rw [this]
    nlinarith
  · rw [max_eq_left h, Real.log_pow, show (64 : ℝ) / δ = 64 * (1 / δ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    rw [this]
    push_cast
    nlinarith

/-- **Core of `lem:moment`** (Steps 3–5, with a modified Step 4).  Assume (M1) and (M3) in the
abstract forms `∑_{p≤T} 1/(p−1) ≤ log log T + c_A` and `∑_{T<p≤Z} (4/p)^δ/(p−1) ≤ L(T,δ) + c_B`
for all `T ≥ 4096`.  Then for every squarefree `m`, product set `U` and `0 < δ ≤ 1`,
`∑_b (|ĥ(b)|/|U|)^{2+2δ} ≤ e^{c_A + c_B + 1/200} · 8.32 · K · max(1/δ, log log 3K)`.

Step 4 differs from the paper: instead of the greedy rearrangement and the Chebyshev bounds for
`θ(Y)`, we cut at `T = max((64/δ)², 128 log 3K)`; the primes `p > T` of case (C) with `e_p > 0`
have `κ_p ≥ p^{1/4}`, hence contribute at most `4 log K/((T−1) log T) ≤ 1/200`. -/
theorem moment_core {cA cB : ℝ}
    (hM1 : ∀ T : ℝ, 4096 ≤ T →
      ∑ p ∈ Nat.primesLE ⌊T⌋₊, (1 : ℝ) / (p - 1) ≤ Real.log (Real.log T) + cA)
    (hM3 : ∀ T δ Z : ℝ, 4096 ≤ T → 0 < δ → δ ≤ 1 → T ≤ Z →
      ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => T < p), (4 / (p : ℝ)) ^ δ / (p - 1) ≤
        Lpl T δ + cB)
    (m : ℕ) [NeZero m] (hsq : Squarefree m) (V : (p : ℕ) → Finset (ZMod p))
    (hV : ProdHyp m V) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ b : ZMod m, (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ (2 + 2 * δ) ≤
      Real.exp (cA + cB + 1 / 200) * 8.32 * GaussFlat.Kidx (prodSet m V) *
        max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  set F := m.primeFactors with hF
  set K := GaussFlat.Kidx (prodSet m V) with hKdef
  have hK : K = ∏ p ∈ F, ((p : ℝ) - 1) / (V p).card := Kidx_prodSet hsq hV
  have hprime : ∀ p ∈ F, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfacts := fun p (hp : p ∈ F) => prime_facts (hprime p hp) (hV p hp).1 (hV p hp).2
  have hkap : ∀ p ∈ F, 1 ≤ ((p : ℝ) - 1) / (V p).card := by
    intro p hp
    obtain ⟨hv1, hvp, -⟩ := hfacts p hp
    rw [le_div_iff₀ (by linarith)]; linarith
  have hK1 : 1 ≤ K := by
    rw [hK]; exact Finset.one_le_prod₀ hkap
  have hK0 : 0 < K := by linarith
  have hlogK : Real.log K = ∑ p ∈ F, Real.log (((p : ℝ) - 1) / (V p).card) := by
    rw [hK, Real.log_prod]
    intro p hp; have := hkap p hp; positivity
  -- the cut-off `T`
  set T := max ((64 / δ) ^ 2) (128 * Real.log (3 * K)) with hTdef
  have hP0 : (64 / δ) ^ 2 ≤ T := le_max_left _ _
  have hQ : 128 * Real.log (3 * K) ≤ T := le_max_right _ _
  have h64 : (64 : ℝ) ≤ 64 / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have hT : 4096 ≤ T := le_trans (by nlinarith) hP0
  have hlT : 8.3177 < Real.log T :=
    lt_of_lt_of_le log_4096_gt (Real.log_le_log (by norm_num) hT)
  set g : ℕ → ℝ := fun p => (4 / (p : ℝ)) ^ δ / ((p : ℝ) - 1) with hg
  set Bad := F.filter (fun p : ℕ => T < (p : ℝ) ∧ g p < ef p (V p) δ) with hBad
  -- per-prime decomposition of `e_p⁺`
  have hper : ∀ p ∈ F, max (ef p (V p) δ) 0 ≤
      (if (p : ℝ) ≤ T then 1 / ((p : ℝ) - 1) else 0) + (if T < (p : ℝ) then g p else 0) +
        (if p ∈ Bad then 1 / ((p : ℝ) - 1) else 0) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have hinv : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
    have hg0 : 0 ≤ g p := by
      simp only [hg]
      apply div_nonneg (Real.rpow_nonneg (by positivity) _); linarith
    have hle := ef_le_inv (hprime p hp) (hV p hp).1 (hV p hp).2 hδ.le
    have hmax : max (ef p (V p) δ) 0 ≤ 1 / ((p : ℝ) - 1) := max_le hle hinv
    by_cases hpT : (p : ℝ) ≤ T
    · rw [ite_eq_left hpT, ite_eq_right (not_lt.2 hpT)]
      have : 0 ≤ (if p ∈ Bad then 1 / ((p : ℝ) - 1) else 0) := by split_ifs <;> linarith
      linarith
    · have hTp : T < p := lt_of_not_ge hpT
      rw [ite_eq_right hpT, ite_eq_left hTp, zero_add]
      by_cases hb : g p < ef p (V p) δ
      · have hmem : p ∈ Bad := by simp only [hBad, mem_filter]; exact ⟨hp, hTp, hb⟩
        rw [ite_eq_left hmem]; linarith
      · have hmem : p ∉ Bad := by
          simp only [hBad, mem_filter, not_and]; intro _ _; exact hb
        rw [ite_eq_right hmem, add_zero]
        exact max_le (le_of_not_gt hb) hg0
  have hsum : ∑ p ∈ F, max (ef p (V p) δ) 0 ≤
      ∑ p ∈ F.filter (fun p : ℕ => (p : ℝ) ≤ T), 1 / ((p : ℝ) - 1) +
        ∑ p ∈ F.filter (fun p : ℕ => T < (p : ℝ)), g p + ∑ p ∈ Bad, 1 / ((p : ℝ) - 1) := by
    refine (sum_le_sum hper).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_filter, sum_filter]
    congr 1
    rw [hBad, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter, hp, true_and]
  -- (i) primes `p ≤ T`
  have hi : ∑ p ∈ F.filter (fun p : ℕ => (p : ℝ) ≤ T), 1 / ((p : ℝ) - 1) ≤
      Real.log (Real.log T) + cA := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM1 T hT)
    · intro p hp
      simp only [mem_filter] at hp
      exact Nat.mem_primesLE.2 ⟨Nat.le_floor hp.2, hprime p hp.1⟩
    · intro p hp _
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
      apply div_nonneg zero_le_one; linarith
  -- (ii) primes `p > T`, weight `g`
  have hii : ∑ p ∈ F.filter (fun p : ℕ => T < (p : ℝ)), g p ≤ Lpl T δ + cB := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := (Nat.primesLE ⌊max T (m : ℝ)⌋₊).filter
      (fun p : ℕ => T < p)) ?_ ?_) (hM3 T δ _ hT hδ hδ1 (le_max_left _ _))
    · intro p hp
      simp only [mem_filter] at hp ⊢
      refine ⟨Nat.mem_primesLE.2 ⟨Nat.le_floor ?_, hprime p hp.1⟩, hp.2⟩
      have : (p : ℝ) ≤ m := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m))
          (Nat.dvd_of_mem_primeFactors hp.1)
      exact this.trans (le_max_right _ _)
    · intro p hp _
      simp only [mem_filter, Nat.mem_primesLE] at hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.2.two_le
      simp only [hg]
      apply div_nonneg (Real.rpow_nonneg (by positivity) _); linarith
  -- (iii) the bad primes of case (C)
  have hiii : ∑ p ∈ Bad, 1 / ((p : ℝ) - 1) ≤ 1 / 200 := by
    set c := 4 / ((T - 1) * Real.log T) with hc
    have hc0 : 0 < c := by
      apply div_pos (by norm_num); apply mul_pos <;> linarith
    have hb : ∀ p ∈ Bad, 1 / ((p : ℝ) - 1) ≤ c * Real.log (((p : ℝ) - 1) / (V p).card) := by
      intro p hp
      simp only [hBad, mem_filter] at hp
      obtain ⟨hpF, hTp, hgp⟩ := hp
      have hkg := kappa_ge_of_ef (hprime p hpF) (hV p hpF).1 (hV p hpF).2 hδ hδ1
        (lt_of_le_of_lt hP0 hTp) hgp
      have hp0 : (0 : ℝ) < p := by linarith
      have hlog : Real.log T / 4 ≤ Real.log (((p : ℝ) - 1) / (V p).card) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hp0 _) hkg
        rw [Real.log_rpow hp0] at h1
        have h2 : Real.log T ≤ Real.log p := Real.log_le_log (by linarith) hTp.le
        linarith
      have h1 : 1 / ((p : ℝ) - 1) ≤ 1 / (T - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : 1 / (T - 1) = c * (Real.log T / 4) := by
        rw [hc]; field_simp
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog hc0.le)
    have hsub : Bad ⊆ F := filter_subset _ _
    calc ∑ p ∈ Bad, 1 / ((p : ℝ) - 1)
        ≤ ∑ p ∈ Bad, c * Real.log (((p : ℝ) - 1) / (V p).card) := sum_le_sum hb
      _ = c * ∑ p ∈ Bad, Real.log (((p : ℝ) - 1) / (V p).card) := by rw [mul_sum]
      _ ≤ c * Real.log K := by
          rw [hlogK]
          apply mul_le_mul_of_nonneg_left _ hc0.le
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          exact Real.log_nonneg (hkap p hp)
      _ ≤ c * (T / 128) := by
          apply mul_le_mul_of_nonneg_left _ hc0.le
          have : Real.log K ≤ Real.log (3 * K) := Real.log_le_log hK0 (by linarith)
          linarith
      _ ≤ 1 / 200 := by
          rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by apply mul_pos <;> linarith)
            (by norm_num)]
          nlinarith
  -- Step 5
  have hS : ∑ p ∈ F, max (ef p (V p) δ) 0 ≤
      Real.log (Real.log T) + Lpl T δ + (cA + cB + 1 / 200) := by linarith
  have hlT0 : 0 < Real.log T := by linarith
  have hmain := moment_le_Kidx_exp hsq hV hδ.le
  have hexp : Real.exp (∑ p ∈ F, max (ef p (V p) δ) 0) ≤
      Real.exp (cA + cB + 1 / 200) * 8.32 * max (1 / δ) (Real.log (Real.log (3 * K))) := by
    calc Real.exp (∑ p ∈ F, max (ef p (V p) δ) 0)
        ≤ Real.exp (Real.log (Real.log T) + Lpl T δ + (cA + cB + 1 / 200)) :=
          Real.exp_le_exp.2 hS
      _ = Real.log T * Real.exp (Lpl T δ) * Real.exp (cA + cB + 1 / 200) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hlT0]
      _ ≤ max (Real.log T) (1 / δ) * Real.exp (cA + cB + 1 / 200) :=
          mul_le_mul_of_nonneg_right (logT_mul_exp_Lpl_le (by linarith) hδ)
            (Real.exp_pos _).le
      _ ≤ (8.32 * max (1 / δ) (Real.log (Real.log (3 * K)))) * Real.exp (cA + cB + 1 / 200) :=
          mul_le_mul_of_nonneg_right (log_le_eight hδ hδ1 hK1) (Real.exp_pos _).le
      _ = _ := by ring
  calc _ ≤ K * Real.exp (∑ p ∈ F, max (ef p (V p) δ) 0) := hmain
    _ ≤ K * (Real.exp (cA + cB + 1 / 200) * 8.32 * max (1 / δ) (Real.log (Real.log (3 * K)))) :=
        mul_le_mul_of_nonneg_left hexp hK0.le
    _ = _ := by ring

/-! ## `lem:moment` and `thm:finite-product` -/

lemma exp_const_le : Real.exp (1.05 + 2.75 + 1 / 200) * 8.32 ≤ 430 := by
  have h1 : Real.exp (1.05 + 2.75 + 1 / 200) = Real.exp 4 / Real.exp 0.195 := by
    rw [← Real.exp_sub]; norm_num
  have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : 1.195 ≤ Real.exp 0.195 := by
    have := Real.add_one_le_exp 0.195; linarith
  have h4 := Real.exp_one_lt_d9
  have h5 : Real.exp 1 ^ 4 < 2.7182818286 ^ 4 :=
    pow_lt_pow_left₀ h4 (Real.exp_pos 1).le (by norm_num)
  rw [h1, h2, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

lemma one_le_Kidx_prodSet {m : ℕ} [NeZero m] (hsq : Squarefree m)
    {V : (p : ℕ) → Finset (ZMod p)} (hV : ProdHyp m V) : 1 ≤ GaussFlat.Kidx (prodSet m V) := by
  rw [Kidx_prodSet hsq hV]
  apply Finset.one_le_prod₀
  intro p hp
  obtain ⟨hv1, hvp, -⟩ := prime_facts (Nat.prime_of_mem_primeFactors hp) (hV p hp).1 (hV p hp).2
  rw [le_div_iff₀ (by linarith)]; linarith

lemma prodSet_nonempty {m : ℕ} [NeZero m] (hsq : Squarefree m)
    {V : (p : ℕ) → Finset (ZMod p)} (hV : ProdHyp m V) : (prodSet m V).Nonempty := by
  rw [← Finset.card_pos, card_prodSet hsq hV]
  exact Finset.prod_pos fun p hp => (hV p hp).1.card_pos

/-- **`lem:moment`** (conditional on [RS62, Theorem 5] only): for `m` squarefree, a product set
`U = prodSet m V` and `0 < δ ≤ 1`,
`∑_{b ∈ ℤ/m} (|ĥ(b)|/|U|)^{2+2δ} ≤ 430 K max(1/δ, log log 3K)`, uniformly in `m` and the `V_p`. -/
theorem lem_moment (H_RS5 : Hyp.RS62Theorem5) (m : ℕ) [NeZero m] (hsq : Squarefree m)
    (V : (p : ℕ) → Finset (ZMod p)) (hV : ProdHyp m V) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ b : ZMod m, (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ (2 + 2 * δ) ≤
      430 * GaussFlat.Kidx (prodSet m V) *
        max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  have h := moment_core (cA := 1.05) (cB := 2.75) (fun T hT => M1_RS5 H_RS5 hT)
    (fun T δ Z hT hδ hδ1 hTZ => (lem_s6_mertens H_RS5 T δ hT hδ hδ1).2.2 Z hTZ)
    m hsq V hV δ hδ hδ1
  refine h.trans ?_
  have hK := one_le_Kidx_prodSet hsq hV
  have hM : 0 ≤ max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) :=
    le_trans (by positivity) (le_max_left _ _)
  rw [mul_assoc, mul_assoc (430 : ℝ)]
  exact mul_le_mul_of_nonneg_right exp_const_le (mul_nonneg (by linarith) hM)

/-- Explicit constant for the unconditional moment bound (`moment_bigO`). -/
theorem moment_bigO_explicit (H_Classical_mertens2 : Interface.Mertens2BigO) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ V, ProdHyp m V →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∑ b : ZMod m, (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ (2 + 2 * δ) ≤
          C * GaussFlat.Kidx (prodSet m V) *
            max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  obtain ⟨a, ha⟩ := M1_bigO H_Classical_mertens2
  obtain ⟨b, hb⟩ := M3_bigO H_Classical_mertens2
  exact ⟨Real.exp (a + b + 1 / 200) * 8.32, by positivity,
    fun m _ hsq V hV δ hδ hδ1 => moment_core ha hb m hsq V hV δ hδ hδ1⟩

/-- **`lem:moment` with an absolute constant** (no Rosser–Schoenfeld input): from Mertens'
second theorem in the form `∑_{p≤x} 1/p = log log x + O(1)` (`Interface.Mertens2BigO`). -/
theorem moment_bigO (H_Classical_mertens2 : Interface.Mertens2BigO) :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ V, ProdHyp m V → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∑ b : ZMod m, (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ (2 + 2 * δ) ≤
        C * GaussFlat.Kidx (prodSet m V) *
          max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  obtain ⟨C, -, hC⟩ := moment_bigO_explicit H_Classical_mertens2
  exact ⟨C, hC⟩

/-- Markov: `|Spec_{1/A}(U)| ≤ A^s ∑_b (|ĥ(b)|/|U|)^s` for `A > 0`, `s ≥ 0`. -/
lemma card_Spec_le_moment {m : ℕ} [NeZero m] (U : Finset (ZMod m)) (hU : U.Nonempty)
    {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    ((GaussFlat.Spec U A).card : ℝ) ≤
      A ^ s * ∑ b : ZMod m, (‖GaussFlat.hhat U b‖ / U.card) ^ s := by
  have hc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hterm : ∀ b ∈ GaussFlat.Spec U A,
      (1 : ℝ) ≤ A ^ s * (‖GaussFlat.hhat U b‖ / U.card) ^ s := by
    intro b hb
    simp only [GaussFlat.Spec, mem_filter] at hb
    have h1 : 1 ≤ A * (‖GaussFlat.hhat U b‖ / U.card) := by
      rw [mul_div_assoc', le_div_iff₀ hc, one_mul]
      have := hb.2
      rw [div_le_iff₀ hA] at this
      linarith
    rw [← Real.mul_rpow hA.le (div_nonneg (norm_nonneg _) hc.le)]
    exact Real.one_le_rpow h1 hs
  calc ((GaussFlat.Spec U A).card : ℝ) = ∑ b ∈ GaussFlat.Spec U A, (1 : ℝ) := by simp
    _ ≤ ∑ b ∈ GaussFlat.Spec U A, A ^ s * (‖GaussFlat.hhat U b‖ / U.card) ^ s :=
        sum_le_sum hterm
    _ ≤ ∑ b, A ^ s * (‖GaussFlat.hhat U b‖ / U.card) ^ s := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro b _ _
        exact mul_nonneg (Real.rpow_nonneg hA.le _)
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hc.le) _)
    _ = A ^ s * ∑ b : ZMod m, (‖GaussFlat.hhat U b‖ / U.card) ^ s := by rw [mul_sum]

/-- Proof of `thm:finite`(b) from a moment bound: with `δ = 1/(1 + log A)`,
`|Spec_{1/A}(U)| ≤ (C e²/log 2) A² K (log 2A + log log 3K)`. -/
theorem spec_of_moment {C : ℝ} (hC : 0 ≤ C) {m : ℕ} [NeZero m] (U : Finset (ZMod m))
    (hU : U.Nonempty) (hK1 : 1 ≤ GaussFlat.Kidx U)
    (hmom : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∑ b : ZMod m, (‖GaussFlat.hhat U b‖ / U.card) ^ (2 + 2 * δ) ≤
        C * GaussFlat.Kidx U * max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx U))))
    (A : ℝ) (hA : 1 ≤ A) :
    ((GaussFlat.Spec U A).card : ℝ) ≤
      C * Real.exp 2 / Real.log 2 * A ^ 2 * GaussFlat.Kidx U *
        (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx U))) := by
  set K := GaussFlat.Kidx U
  have hA0 : 0 < A := by linarith
  have hx : 0 ≤ Real.log A := Real.log_nonneg hA
  set δ := 1 / (1 + Real.log A) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one (by linarith)]; linarith
  have hinv : 1 / δ = 1 + Real.log A := by rw [hδdef]; field_simp
  have hy : 0 < Real.log (Real.log (3 * K)) := by
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog2A : Real.log (2 * A) = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA0.ne'
  have h1 := card_Spec_le_moment U hU hA0 (s := 2 + 2 * δ) (by positivity)
  have h2 := hmom δ hδ hδ1
  rw [hinv] at h2
  -- `A^{2+2δ} ≤ e² A²`
  have hApow : A ^ (2 + 2 * δ) ≤ Real.exp 2 * A ^ 2 := by
    rw [Real.rpow_add hA0, Real.rpow_two, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.rpow_def_of_pos hA0]
    apply Real.exp_le_exp.2
    rw [hδdef]
    rw [show Real.log A * (2 * (1 / (1 + Real.log A))) = 2 * (Real.log A / (1 + Real.log A)) by
      ring]
    have : Real.log A / (1 + Real.log A) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  -- `max(1 + log A, log log 3K) ≤ (log 2A + log log 3K)/log 2`
  have hmax : max (1 + Real.log A) (Real.log (Real.log (3 * K))) ≤
      (Real.log (2 * A) + Real.log (Real.log (3 * K))) / Real.log 2 := by
    rw [le_div_iff₀ (by linarith), hlog2A]
    rcases le_total (1 + Real.log A) (Real.log (Real.log (3 * K))) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hmom0 : 0 ≤ ∑ b : ZMod m, (‖GaussFlat.hhat U b‖ / U.card) ^ (2 + 2 * δ) :=
    sum_nonneg fun b _ => Real.rpow_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) _
  have hK0 : 0 ≤ K := by linarith
  calc ((GaussFlat.Spec U A).card : ℝ)
      ≤ A ^ (2 + 2 * δ) * ∑ b : ZMod m, (‖GaussFlat.hhat U b‖ / U.card) ^ (2 + 2 * δ) := h1
    _ ≤ (Real.exp 2 * A ^ 2) * (C * K * ((Real.log (2 * A) + Real.log (Real.log (3 * K))) /
          Real.log 2)) := by
        apply mul_le_mul hApow _ hmom0 (by positivity)
        refine h2.trans ?_
        exact mul_le_mul_of_nonneg_left hmax (mul_nonneg hC hK0)
    _ = C * Real.exp 2 / Real.log 2 * A ^ 2 * K *
          (Real.log (2 * A) + Real.log (Real.log (3 * K))) := by ring

lemma const_4600 : 430 * Real.exp 2 / Real.log 2 ≤ 4600 := by
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 := Real.exp_one_lt_d9
  have h5 : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 :=
    pow_lt_pow_left₀ h4 (Real.exp_pos 1).le (by norm_num)
  have hl2 := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith), h2]
  nlinarith

/-- **Theorem 1.7(b), `thm:finite-product`** (conditional on [RS62, Theorem 5] only):
`|Spec_{1/A}(U)| ≤ 4600 A² K (log 2A + log log 3K)` for every squarefree `m`, every product set
`U = prodSet m V` and every `A ≥ 1`. -/
theorem thm_finite_product (H_RS5 : Hyp.RS62Theorem5) (m : ℕ) [NeZero m] (hsq : Squarefree m)
    (V : (p : ℕ) → Finset (ZMod p)) (hV : ProdHyp m V) (A : ℝ) (hA : 1 ≤ A) :
    ((GaussFlat.Spec (prodSet m V) A).card : ℝ) ≤
      4600 * A ^ 2 * GaussFlat.Kidx (prodSet m V) *
        (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  have hK1 := one_le_Kidx_prodSet hsq hV
  have h := spec_of_moment (C := 430) (by norm_num) (prodSet m V) (prodSet_nonempty hsq hV) hK1
    (fun δ hδ hδ1 => lem_moment H_RS5 m hsq V hV δ hδ hδ1) A hA
  refine h.trans ?_
  have hy : 0 ≤ Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))) := by
    have h1 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))) := by
      apply Real.log_nonneg
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hAK : 0 ≤ A ^ 2 * GaussFlat.Kidx (prodSet m V) *
      (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
    have : 0 ≤ GaussFlat.Kidx (prodSet m V) := by linarith
    positivity
  have := mul_le_mul_of_nonneg_right const_4600 hAK
  calc 430 * Real.exp 2 / Real.log 2 * A ^ 2 * GaussFlat.Kidx (prodSet m V) *
        (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))
      = 430 * Real.exp 2 / Real.log 2 * (A ^ 2 * GaussFlat.Kidx (prodSet m V) *
        (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))) := by ring
    _ ≤ 4600 * (A ^ 2 * GaussFlat.Kidx (prodSet m V) *
        (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))) := this
    _ = _ := by ring

/-- **Theorem 1.7(b) with an absolute constant** (no Rosser–Schoenfeld input), from Mertens'
second theorem (`Interface.Mertens2BigO`). -/
theorem finite_product_bigO (H_Classical_mertens2 : Interface.Mertens2BigO) :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ V, ProdHyp m V → ∀ A : ℝ, 1 ≤ A →
      ((GaussFlat.Spec (prodSet m V) A).card : ℝ) ≤
        C * A ^ 2 * GaussFlat.Kidx (prodSet m V) *
          (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  obtain ⟨C, hC, hmom⟩ := moment_bigO_explicit H_Classical_mertens2
  refine ⟨C * Real.exp 2 / Real.log 2, fun m _ hsq V hV A hA => ?_⟩
  exact spec_of_moment hC (prodSet m V) (prodSet_nonempty hsq hV) (one_le_Kidx_prodSet hsq hV)
    (fun δ hδ hδ1 => hmom m hsq V hV δ hδ hδ1) A hA

/-! ## `rem:s6-energy`: the case `δ = 1` -/

/-- Fourth-moment Markov bound (`rem:s6-energy`): `|Spec_{1/A}(𝒰)| ≤ 430 A⁴ K max(1, loglog 3K)`. -/
theorem spec_le_A4 (H_RS5 : Hyp.RS62Theorem5) (m : ℕ) [NeZero m] (hsq : Squarefree m)
    (V : (p : ℕ) → Finset (ZMod p)) (hV : ProdHyp m V) (A : ℝ) (hA : 0 < A) :
    ((GaussFlat.Spec (prodSet m V) A).card : ℝ) ≤
      430 * A ^ 4 * GaussFlat.Kidx (prodSet m V) *
        max 1 (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  have h1 := card_Spec_le_moment (prodSet m V) (prodSet_nonempty hsq hV) hA
    (s := 2 + 2 * 1) (by norm_num)
  have h2 := lem_moment H_RS5 m hsq V hV 1 one_pos le_rfl
  have e : A ^ ((2 : ℝ) + 2 * 1) = A ^ 4 := by
    rw [show ((2 : ℝ) + 2 * 1) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at h1
  rw [div_one] at h2
  calc _ ≤ A ^ 4 * ∑ b : ZMod m,
        (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ ((2 : ℝ) + 2 * 1) := h1
    _ ≤ A ^ 4 * (430 * GaussFlat.Kidx (prodSet m V) *
        max 1 (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Additive energy `E(U) = #{(x₁,x₂,x₃,x₄) ∈ U⁴ : x₁ + x₂ = x₃ + x₄}`. -/
def energy {m : ℕ} (U : Finset (ZMod m)) : ℕ :=
  (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- Orthogonality (`rem:s6-energy`): `∑_b |ĥ(b)|⁴ = m E(U)`. -/
theorem sum_norm_hhat_pow_four {m : ℕ} [NeZero m] (U : Finset (ZMod m)) :
    ∑ b : ZMod m, ‖GaussFlat.hhat U b‖ ^ 4 = (m : ℝ) * energy U := by
  have hψ := ZMod.isPrimitive_stdAddChar m
  have key : ∀ b : ZMod m, ((‖GaussFlat.hhat U b‖ ^ 4 : ℝ) : ℂ) =
      ∑ x1 ∈ U, ∑ x2 ∈ U, ∑ x3 ∈ U, ∑ x4 ∈ U,
        ZMod.stdAddChar (b * (x3 + x4 - (x1 + x2))) := by
    intro b
    have hc : (starRingEnd ℂ) (GaussFlat.hhat U b) =
        ∑ y ∈ U, (ZMod.stdAddChar (-(b * y)) : ℂ) := by
      rw [GaussFlat.hhat, map_sum]
      exact sum_congr rfl fun y _ => (AddChar.map_neg_eq_conj _ _).symm
    have h4 : ((‖GaussFlat.hhat U b‖ ^ 4 : ℝ) : ℂ) =
        GaussFlat.hhat U b * GaussFlat.hhat U b *
          ((starRingEnd ℂ) (GaussFlat.hhat U b) * (starRingEnd ℂ) (GaussFlat.hhat U b)) := by
      have := Complex.mul_conj' (GaussFlat.hhat U b)
      push_cast
      rw [show ((‖GaussFlat.hhat U b‖ : ℂ)) ^ 4 = (((‖GaussFlat.hhat U b‖ : ℂ)) ^ 2) ^ 2 by ring,
        ← this]
      ring
    rw [h4, hc, GaussFlat.hhat]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ =>
      sum_congr rfl fun x4 _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, key]
  rw [Finset.sum_comm]
  have inner : ∀ x1 x2 x3 x4 : ZMod m,
      ∑ b : ZMod m, (ZMod.stdAddChar (b * (x3 + x4 - (x1 + x2))) : ℂ) =
        if x1 + x2 = x3 + x4 then (m : ℂ) else 0 := by
    intro x1 x2 x3 x4
    rw [AddChar.sum_mulShift _ hψ, ZMod.card]
    by_cases h : x1 + x2 = x3 + x4
    · rw [ite_eq_left (sub_eq_zero.2 h.symm), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (sub_eq_zero.1 h').symm), ite_eq_right h]
      simp
  simp_rw [Finset.sum_comm (s := (univ : Finset (ZMod m)))]
  simp only [inner]
  rw [energy, Finset.card_filter]
  push_cast
  simp only [Finset.sum_product, Finset.mul_sum]
  refine sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => sum_congr rfl fun x3 _ =>
    sum_congr rfl fun x4 _ => ?_
  split_ifs <;> simp

/-- **`rem:s6-energy`**: `E(𝒰) ≤ 430 |𝒰|³ (φ(m)/m) max(1, loglog 3K)` for product sets. -/
theorem energy_le (H_RS5 : Hyp.RS62Theorem5) (m : ℕ) [NeZero m] (hsq : Squarefree m)
    (V : (p : ℕ) → Finset (ZMod p)) (hV : ProdHyp m V) :
    (energy (prodSet m V) : ℝ) ≤
      430 * ((prodSet m V).card : ℝ) ^ 3 * ((Nat.totient m : ℝ) / m) *
        max 1 (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V)))) := by
  have h2 := lem_moment H_RS5 m hsq V hV 1 one_pos le_rfl
  have hc : (0 : ℝ) < (prodSet m V).card := by
    exact_mod_cast (prodSet_nonempty hsq hV).card_pos
  set U := prodSet m V
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [div_one] at h2
  have e : ∀ b : ZMod m, (‖GaussFlat.hhat U b‖ / U.card) ^ ((2 : ℝ) + 2 * 1) =
      ‖GaussFlat.hhat U b‖ ^ 4 / (U.card : ℝ) ^ 4 := by
    intro b
    rw [show ((2 : ℝ) + 2 * 1) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
  simp only [e, ← Finset.sum_div, sum_norm_hhat_pow_four] at h2
  rw [div_le_iff₀ (by positivity)] at h2
  set M := max 1 (Real.log (Real.log (3 * GaussFlat.Kidx U)))
  have hK : GaussFlat.Kidx U * (U.card : ℝ) = Nat.totient m := by
    rw [GaussFlat.Kidx]; field_simp
  have h3 : (energy U : ℝ) ≤ 430 * GaussFlat.Kidx U * M * (U.card : ℝ) ^ 4 / m :=
    (le_div_iff₀' hm).2 h2
  calc (energy U : ℝ) ≤ 430 * GaussFlat.Kidx U * M * (U.card : ℝ) ^ 4 / m := h3
    _ = 430 * (U.card : ℝ) ^ 3 * ((GaussFlat.Kidx U * U.card) / m) * M := by ring
    _ = _ := by rw [hK]


end

end PaperA.FiniteProduct

#print axioms PaperA.FiniteProduct.card_prodSet
#print axioms PaperA.FiniteProduct.Kidx_prodSet
#print axioms PaperA.FiniteProduct.moment_le_Kidx_exp
#print axioms PaperA.FiniteProduct.lam_sq_le
#print axioms PaperA.FiniteProduct.lam1_sq_le
#print axioms PaperA.FiniteProduct.kappa_ge_of_bad
#print axioms PaperA.FiniteProduct.kappa_ge_of_ef
#print axioms PaperA.FiniteProduct.certificate_sum
#print axioms PaperA.FiniteProduct.sum_inv_p_mul_pred_lt
#print axioms PaperA.FiniteProduct.M2_abstract
#print axioms PaperA.FiniteProduct.M3_abstract
#print axioms PaperA.FiniteProduct.M1_RS5
#print axioms PaperA.FiniteProduct.lem_s6_mertens
#print axioms PaperA.FiniteProduct.moment_core
#print axioms PaperA.FiniteProduct.lem_moment
#print axioms PaperA.FiniteProduct.moment_bigO
#print axioms PaperA.FiniteProduct.card_Spec_le_moment
#print axioms PaperA.FiniteProduct.spec_of_moment
#print axioms PaperA.FiniteProduct.thm_finite_product
#print axioms PaperA.FiniteProduct.finite_product_bigO
#print axioms PaperA.FiniteProduct.spec_le_A4
#print axioms PaperA.FiniteProduct.sum_norm_hhat_pow_four
#print axioms PaperA.FiniteProduct.energy_le

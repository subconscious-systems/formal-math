import PaperA.Basic

/-!
# Paper A — the case `A = 1` (Proposition `prop:Aone`, structural part)

This file formalizes the **elementary, structural part** of Proposition 1.5
(`\label{prop:Aone}`) of Paper A: the description of the `1`-cusps of a finite set of
natural numbers, `𝒞(𝒫^*, 1) = (1/g)ℤ/ℤ`, and the count `R_δ(𝒫^*, 1) = g`, where
`g = gcd(𝒫^* − 𝒫^*)`.

Throughout, `P : Finset ℕ` is an arbitrary finite set of natural numbers (no primality is used),
`T P α = ∑_{p ∈ P} e(α p)` and `IsCusp P A α ↔ ‖T P α‖ ≥ |P| / A` are as in `PaperA.Basic`.
For a fixed base point `p₀ ∈ P` we put
`gcdDiff P p₀ = gcd_{p ∈ P} |p − p₀|` (a `Finset.gcd` in `ℕ`); this is the paper's
`g = gcd(𝒫^* − 𝒫^*)`, and `gcdDiff_indep` shows it does not depend on `p₀ ∈ P`.

## Map from Lean theorems to the paper

* `PaperA.norm_T_le_card` : `‖T P α‖ ≤ |P|` (triangle inequality; so `IsCusp P 1 α` means
  equality).
* `PaperA.norm_T_eq_card_iff` : `‖T P α‖ = |P| ↔ ∀ p p' ∈ P, α (p − p') ∈ ℤ`
  (equality case of the triangle inequality: all `e(αp)` are equal). Proof of
  `prop:Aone`, first bullet, step 1 (claim `A1 (i)` of the source proofs). No hypothesis on `P`
  is needed (for `P = ∅` both sides hold).
* `PaperA.isCusp_one_iff_norm_eq` : `IsCusp P 1 α ↔ ‖T P α‖ = |P|`.
* `PaperA.isCusp_one_iff` : for `p₀ ∈ P`,
  `IsCusp P 1 α ↔ ∃ k : ℤ, α * gcdDiff P p₀ = k`, i.e. `𝒞(P, 1) = (1/g)ℤ` (mod 1 this is
  `(1/g)ℤ/ℤ`). This is `prop:Aone`, first bullet, first half. The hypothesis `g > 0` asked for in
  the task is **not needed**: if `g = 0` then `P = {p₀}` and both sides are always true.
  `PaperA.isCusp_one_iff_of_pos` is the literal requested form (with the redundant `0 < g`), and
  `PaperA.isCusp_one_iff_eq_div` is the form `α = k / g`.
* `PaperA.gcdDiff_indep` : `gcdDiff P p₀ = gcdDiff P p₁` for `p₀, p₁ ∈ P`.
* `PaperA.card_le_gcdDiff_of_wellSpaced` : for `δ > 0` and `g > 0`, every `δ`-well-spaced finite
  set `X ⊂ ℝ` of `1`-cusps has `|X| ≤ g`. (Upper bound `R_δ(P,1) ≤ g`.)
* `PaperA.exists_wellSpaced_cusps` : for `g > 0` and `0 < δ ≤ 1/g` there is a `δ`-well-spaced
  set of exactly `g` many `1`-cusps, namely `{j/g : 0 ≤ j < g}`. (Lower bound `R_δ(P,1) ≥ g`.)
  Together: `R_δ(P,1) = g` for every `0 < δ ≤ 1/g`.
* `PaperA.gcdDiff_pos_le` : if `p₁ ∈ P`, `p₁ ≠ p₀`, then `0 < g ≤ |p₁ − p₀|`.
* `PaperA.rsp_one_eq_gcdDiff` : **`R(𝒫^*,1) = g`** in the paper's normalisation `δ = 1/N`:
  if every element of `P` is `≤ N` and `|P| ≥ 2` (this covers `𝒫^* ⊂ [√N, N]`, `|𝒫^*| ≥ 2`),
  then every `1/N`-well-spaced finite set of `1`-cusps has at most `g` elements and some such set
  has exactly `g` elements. This is `prop:Aone`, first bullet, second half. Since `Basic` does
  not define `R_δ` as a maximum, the equality `R = g` is stated as this pair (upper bound for
  every admissible `X`, attained by an explicit `X`).

## What is NOT formalized (in this file)

* The second bullet of `prop:Aone` (`(e^γ + o(1)) K log log K`) is not in this file; it is
  `Kdep2.prop_Aone_ii_upper` / `prop_Aone_ii_lower` (under `Hyp.SiegelWalfisz`; Mertens' third
  theorem is proved in `Mertens3.lean`), restated as `Final.prop_Aone_ii`.  `rem:Kdep-BT` is
  `Kdep2.rem_Kdep_BT` (under `Hyp.BrunTitchmarshMV`).
* Claims `A1 (ii)`–`(iii)` of the source proofs (`g ≤ 2K log N`, `φ(g)` bounds) are not in this
  file; `lem:Kdep-gcd` is `Kdep2.gcdDiff_coprime`, `gcdDiff_lt`, `gcdDiff_lt_K`.
* Points of `𝕋 = ℝ/ℤ` are modelled by real representatives; "`𝒞(P,1) = (1/g)ℤ/ℤ`" is the
  statement about representatives `α ∈ ℝ` (`isCusp_one_iff`), and the count of cusps modulo `1`
  is the pair of statements above, not a statement about a quotient type.
* No analytic hypotheses `H_...` occur in this file: everything here is unconditional and uses
  no primality (it holds for every finite `P ⊂ ℕ`).
-/

namespace PaperA

open Complex Finset

noncomputable section

/-- `e(x) = e(y)` iff `x − y ∈ ℤ`. -/
lemma eC_eq_eC_iff (x y : ℝ) : eC x = eC y ↔ ∃ k : ℤ, x - y = k := by
  unfold eC
  rw [Complex.exp_eq_exp_iff_exists_int]
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    have : ((x - y : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h2
      push_cast
      linear_combination hn
    exact ⟨n, by exact_mod_cast this⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hx : x = y + k := by linarith
    rw [hx]
    push_cast
    ring

/-- Triangle inequality: `‖T P α‖ ≤ |P|`. -/
theorem norm_T_le_card (P : Finset ℕ) (α : ℝ) : ‖T P α‖ ≤ (P.card : ℝ) := by
  unfold T
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eC]

/-- **Equality case** (`prop:Aone`, step 1): `‖T P α‖ = |P|` iff all `e(αp)`, `p ∈ P`, are
equal, i.e. iff `α (p − p') ∈ ℤ` for all `p, p' ∈ P`. -/
theorem norm_T_eq_card_iff (P : Finset ℕ) (α : ℝ) :
    ‖T P α‖ = (P.card : ℝ) ↔ ∀ p ∈ P, ∀ p' ∈ P, ∃ k : ℤ, α * ((p : ℝ) - p') = k := by
  have hsum : ∑ p ∈ P, ‖eC (α * p)‖ = (P.card : ℝ) := by simp [norm_eC]
  constructor
  · intro h
    have h' : ‖∑ p ∈ P, eC (α * p)‖ = ∑ p ∈ P, ‖eC (α * p)‖ := by
      rw [hsum]; exact h
    obtain ⟨c, hc⟩ := norm_sum_eq_iff_exists_smul.1 h'
    intro p hp p' hp'
    have e1 := hc p hp
    have e2 := hc p' hp'
    rw [norm_eC, one_smul] at e1 e2
    obtain ⟨k, hk⟩ := (eC_eq_eC_iff _ _).1 (e1.trans e2.symm)
    exact ⟨k, by rw [mul_sub]; exact hk⟩
  · intro h
    rcases P.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · simp [T]
    have hconst : ∀ p ∈ P, eC (α * p) = eC (α * p0) := by
      intro p hp
      obtain ⟨k, hk⟩ := h p hp p0 hp0
      exact (eC_eq_eC_iff _ _).2 ⟨k, by rw [← mul_sub]; exact hk⟩
    unfold T
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, norm_mul, norm_eC]
    simp

/-- `α` is a `1`-cusp iff `‖T P α‖ = |P|`. -/
theorem isCusp_one_iff_norm_eq (P : Finset ℕ) (α : ℝ) :
    IsCusp P 1 α ↔ ‖T P α‖ = (P.card : ℝ) := by
  unfold IsCusp
  rw [div_one]
  constructor
  · intro h
    exact le_antisymm (norm_T_le_card P α) h
  · intro h
    rw [h]

/-- `g = gcd_{p ∈ P} |p − p₀|`, the paper's `gcd(𝒫^* − 𝒫^*)` computed from a base point
`p₀ ∈ P`. -/
def gcdDiff (P : Finset ℕ) (p0 : ℕ) : ℕ := P.gcd (fun p => Int.natAbs ((p : ℤ) - p0))

/-- The set of `n : ℕ` with `α n ∈ ℤ` is closed under `Finset.gcd` (Bézout). -/
lemma int_mul_gcd_of_forall (α : ℝ) (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ p ∈ s, ∃ m : ℤ, α * (f p : ℝ) = m) :
    ∃ m : ℤ, α * ((s.gcd f : ℕ) : ℝ) = m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.gcd_insert]
    obtain ⟨m1, h1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨m2, h2⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    have hb := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
    refine ⟨m1 * Nat.gcdA (f a) (s.gcd f) + m2 * Nat.gcdB (f a) (s.gcd f), ?_⟩
    have hcast : ((GCDMonoid.gcd (f a) (s.gcd f) : ℕ) : ℝ)
        = (((Nat.gcd (f a) (s.gcd f) : ℕ) : ℤ) : ℝ) := by
      rfl
    rw [hcast, hb]
    push_cast
    rw [← h1, ← h2]
    ring

/-- `gcdDiff P p₀` divides every difference `p − p'` with `p, p' ∈ P`. -/
lemma gcdDiff_dvd_sub (P : Finset ℕ) (p0 : ℕ) {p p' : ℕ} (hp : p ∈ P) (hp' : p' ∈ P) :
    ((gcdDiff P p0 : ℕ) : ℤ) ∣ (p : ℤ) - p' := by
  have d1 : ((gcdDiff P p0 : ℕ) : ℤ) ∣ (p : ℤ) - p0 := by
    apply Int.natCast_dvd.2
    unfold gcdDiff
    exact Finset.gcd_dvd (f := fun q : ℕ => Int.natAbs ((q : ℤ) - p0)) hp
  have d2 : ((gcdDiff P p0 : ℕ) : ℤ) ∣ (p' : ℤ) - p0 := by
    apply Int.natCast_dvd.2
    unfold gcdDiff
    exact Finset.gcd_dvd (f := fun q : ℕ => Int.natAbs ((q : ℤ) - p0)) hp'
  have := dvd_sub d1 d2
  have e : ((p : ℤ) - p0) - ((p' : ℤ) - p0) = (p : ℤ) - p' := by ring
  rwa [e] at this

/-- The paper's `g` does not depend on the base point `p₀ ∈ P`. -/
theorem gcdDiff_indep (P : Finset ℕ) {p0 p1 : ℕ} (hp0 : p0 ∈ P) (hp1 : p1 ∈ P) :
    gcdDiff P p0 = gcdDiff P p1 := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro p hp
    exact Int.natCast_dvd.1 (gcdDiff_dvd_sub P p0 hp hp1)
  · apply Finset.dvd_gcd
    intro p hp
    exact Int.natCast_dvd.1 (gcdDiff_dvd_sub P p1 hp hp0)

/-- **`prop:Aone`, first bullet**: the `1`-cusps of `P` are exactly `α ∈ (1/g)ℤ`,
`g = gcd(P − P)`. (No hypothesis `g > 0` is needed.) -/
theorem isCusp_one_iff (P : Finset ℕ) {p0 : ℕ} (hp0 : p0 ∈ P) (α : ℝ) :
    IsCusp P 1 α ↔ ∃ k : ℤ, α * (gcdDiff P p0 : ℝ) = k := by
  rw [isCusp_one_iff_norm_eq, norm_T_eq_card_iff]
  constructor
  · intro h
    apply int_mul_gcd_of_forall
    intro p hp
    obtain ⟨k, hk⟩ := h p hp p0 hp0
    have hc : ((Int.natAbs ((p : ℤ) - p0) : ℕ) : ℝ) = |(p : ℝ) - p0| := by
      rw [Nat.cast_natAbs]
      push_cast
      rfl
    rw [hc]
    rcases abs_choice ((p : ℝ) - p0) with habs | habs
    · exact ⟨k, by rw [habs]; exact hk⟩
    · exact ⟨-k, by rw [habs]; push_cast; linarith⟩
  · rintro ⟨k, hk⟩ p hp p' hp'
    obtain ⟨c, hc⟩ := gcdDiff_dvd_sub P p0 hp hp'
    refine ⟨k * c, ?_⟩
    have hc' : ((p : ℝ) - p') = (gcdDiff P p0 : ℝ) * c := by
      have := congrArg (Int.cast : ℤ → ℝ) hc
      push_cast at this
      linarith
    rw [hc', ← mul_assoc, hk]
    push_cast
    ring

/-- The literal form requested: with `g > 0`, the `1`-cusps are exactly `α` with `α g ∈ ℤ`. -/
theorem isCusp_one_iff_of_pos (P : Finset ℕ) {p0 : ℕ} (hp0 : p0 ∈ P)
    (_hg : 0 < gcdDiff P p0) (α : ℝ) :
    IsCusp P 1 α ↔ ∃ k : ℤ, α * (gcdDiff P p0 : ℝ) = k :=
  isCusp_one_iff P hp0 α

/-- With `g > 0`: `IsCusp P 1 α ↔ α ∈ (1/g)ℤ`, written as `α = k / g`. -/
theorem isCusp_one_iff_eq_div (P : Finset ℕ) {p0 : ℕ} (hp0 : p0 ∈ P)
    (hg : 0 < gcdDiff P p0) (α : ℝ) :
    IsCusp P 1 α ↔ ∃ k : ℤ, α = k / (gcdDiff P p0 : ℝ) := by
  have hg' : (gcdDiff P p0 : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [isCusp_one_iff P hp0]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk]; field_simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; field_simp⟩

/-- `distZ` vanishes on integers. -/
lemma distZ_intCast (n : ℤ) : distZ (n : ℝ) = 0 := by
  simp [distZ, round_intCast]

/-- **Upper bound `R_δ(P,1) ≤ g`**: for `δ > 0`, a `δ`-well-spaced finite set of `1`-cusps has
at most `g` elements. -/
theorem card_le_gcdDiff_of_wellSpaced (P : Finset ℕ) {p0 : ℕ} (hp0 : p0 ∈ P)
    (hg : 0 < gcdDiff P p0) {δ : ℝ} (hδ : 0 < δ) (X : Finset ℝ)
    (hX : ∀ x ∈ X, IsCusp P 1 x) (hW : WellSpaced δ X) :
    X.card ≤ gcdDiff P p0 := by
  set g := gcdDiff P p0 with hgdef
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  -- the residue of the integer `x g` modulo `g`
  let f : ℝ → ℕ := fun x => Int.toNat (⌊x * (g : ℝ)⌋ % (g : ℤ))
  have hfl : ∀ x ∈ X, ((⌊x * (g : ℝ)⌋ : ℤ) : ℝ) = x * g := by
    intro x hx
    obtain ⟨k, hk⟩ := (isCusp_one_iff P hp0 x).1 (hX x hx)
    rw [hk, Int.floor_intCast]
  have hmaps : ∀ x ∈ X, f x ∈ Finset.range g := by
    intro x _
    simp only [Finset.mem_range, f]
    have h1 : 0 ≤ ⌊x * (g : ℝ)⌋ % (g : ℤ) := Int.emod_nonneg _ hgZ.ne'
    have h2 : ⌊x * (g : ℝ)⌋ % (g : ℤ) < g := Int.emod_lt_of_pos _ hgZ
    omega
  have hinj : Set.InjOn f X := by
    intro x hx x' hx' hxx
    by_contra hne
    have h1 : 0 ≤ ⌊x * (g : ℝ)⌋ % (g : ℤ) := Int.emod_nonneg _ hgZ.ne'
    have h1' : 0 ≤ ⌊x' * (g : ℝ)⌋ % (g : ℤ) := Int.emod_nonneg _ hgZ.ne'
    have hmod : ⌊x * (g : ℝ)⌋ % (g : ℤ) = ⌊x' * (g : ℝ)⌋ % (g : ℤ) := by
      simp only [f] at hxx
      omega
    have hdvd : (g : ℤ) ∣ ⌊x * (g : ℝ)⌋ - ⌊x' * (g : ℝ)⌋ := by
      have := Int.ModEq.dvd (n := (g : ℤ)) hmod.symm
      exact this
    obtain ⟨c, hc⟩ := hdvd
    have hxc : x - x' = (c : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hc
      push_cast at this
      rw [hfl x hx, hfl x' hx'] at this
      have : (x - x') * g = c * g := by linarith
      exact mul_right_cancel₀ hgR.ne' this
    have := hW x hx x' hx' hne
    rw [hxc, distZ_intCast] at this
    linarith
  calc X.card ≤ (Finset.range g).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = g := Finset.card_range g

/-- The `g` points `j/g`, `0 ≤ j < g`. -/
def cuspGrid (g : ℕ) : Finset ℝ := (Finset.range g).image (fun j : ℕ => (j : ℝ) / g)

/-- **Lower bound `R_δ(P,1) ≥ g`**: for `g > 0` and `0 < δ ≤ 1/g`, the `g` points `j/g`
(`0 ≤ j < g`) are `1`-cusps, pairwise distinct, and `δ`-well-spaced modulo `1`. -/
theorem exists_wellSpaced_cusps (P : Finset ℕ) {p0 : ℕ} (hp0 : p0 ∈ P)
    (hg : 0 < gcdDiff P p0) {δ : ℝ} (hδ : δ ≤ 1 / (gcdDiff P p0 : ℝ)) :
    (cuspGrid (gcdDiff P p0)).card = gcdDiff P p0 ∧
      (∀ x ∈ cuspGrid (gcdDiff P p0), IsCusp P 1 x) ∧
      WellSpaced δ (cuspGrid (gcdDiff P p0)) := by
  set g := gcdDiff P p0 with hgdef
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨?_, ?_, ?_⟩
  · unfold cuspGrid
    rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    intro a b hab
    simp only at hab
    have : (a : ℝ) = b := by
      field_simp at hab
      exact hab
    exact_mod_cast this
  · intro x hx
    unfold cuspGrid at hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [isCusp_one_iff P hp0]
    exact ⟨j, by rw [← hgdef, Int.cast_natCast]; field_simp⟩
  · intro x hx x' hx' hne
    unfold cuspGrid at hx hx'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hx'
    rw [Finset.mem_range] at hj hj'
    have hjj : (j : ℤ) ≠ j' := by
      intro h
      apply hne
      have : j = j' := by exact_mod_cast h
      rw [this]
    refine le_trans hδ ?_
    unfold distZ
    set r := round ((j : ℝ) / g - (j' : ℝ) / g)
    have key : (j : ℝ) / g - (j' : ℝ) / g - r = (((j : ℤ) - j' - r * g : ℤ) : ℝ) / g := by
      push_cast
      field_simp
    rw [key]
    have hne0 : ((j : ℤ) - j' - r * g : ℤ) ≠ 0 := by
      intro h0
      -- then `g ∣ j - j'` with `|j - j'| < g`, forcing `j = j'`
      have hjg : (j : ℤ) < g := by exact_mod_cast hj
      have hjg' : (j' : ℤ) < g := by exact_mod_cast hj'
      have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
      have e : (j : ℤ) - j' = r * g := by linarith
      rcases lt_trichotomy r 0 with hr | hr | hr
      · have : r * (g : ℤ) ≤ -g := by nlinarith
        omega
      · rw [hr] at e
        omega
      · have : (g : ℤ) ≤ r * g := by nlinarith
        omega
    have h1 : (1 : ℝ) ≤ |(((j : ℤ) - j' - r * g : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |((j : ℤ) - j' - r * g : ℤ)| := Int.one_le_abs hne0
      exact_mod_cast this
    rw [abs_div, abs_of_pos hgR]
    exact div_le_div_of_nonneg_right h1 hgR.le

/-- If `P` has two distinct elements then `g > 0` and `g ≤ |p₁ − p₀|`. -/
lemma gcdDiff_pos_le (P : Finset ℕ) {p0 p1 : ℕ} (hp1 : p1 ∈ P) (hne : p1 ≠ p0) :
    0 < gcdDiff P p0 ∧ gcdDiff P p0 ≤ Int.natAbs ((p1 : ℤ) - p0) := by
  have hpos : 0 < Int.natAbs ((p1 : ℤ) - p0) := by
    apply Int.natAbs_pos.2
    omega
  have hdvd : gcdDiff P p0 ∣ Int.natAbs ((p1 : ℤ) - p0) := by
    unfold gcdDiff
    exact Finset.gcd_dvd (f := fun q : ℕ => Int.natAbs ((q : ℤ) - p0)) hp1
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hpos, Nat.le_of_dvd hpos hdvd⟩

/-- **`prop:Aone`, `R(𝒫^*,1) = g`**, in the paper's normalisation `δ = 1/N`: let `P` be a finite
set of natural numbers `≤ N` with `|P| ≥ 2` (e.g. `𝒫^* ⊂ [√N, N]`), `p₀ ∈ P`,
`g = gcdDiff P p₀`. Then every `1/N`-well-spaced finite set of `1`-cusps has at most `g`
elements, and some `1/N`-well-spaced set of `1`-cusps has exactly `g` elements. -/
theorem rsp_one_eq_gcdDiff (N : ℕ) (P : Finset ℕ) (hPN : ∀ p ∈ P, p ≤ N)
    (hcard : 2 ≤ P.card) {p0 : ℕ} (hp0 : p0 ∈ P) :
    (∀ X : Finset ℝ, (∀ x ∈ X, IsCusp P 1 x) → WellSpaced (1 / (N : ℝ)) X →
        X.card ≤ gcdDiff P p0) ∧
      ∃ X : Finset ℝ, (∀ x ∈ X, IsCusp P 1 x) ∧ WellSpaced (1 / (N : ℝ)) X ∧
        X.card = gcdDiff P p0 := by
  obtain ⟨p1, hp1, hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) p0
  obtain ⟨hgpos, hgle⟩ := gcdDiff_pos_le P hp1 hne
  have h0N := hPN p0 hp0
  have h1N := hPN p1 hp1
  have hgN : gcdDiff P p0 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hgR : (0 : ℝ) < gcdDiff P p0 := by exact_mod_cast hgpos
  refine ⟨fun X hX hW => card_le_gcdDiff_of_wellSpaced P hp0 hgpos (by positivity) X hX hW, ?_⟩
  have hδ : 1 / (N : ℝ) ≤ 1 / (gcdDiff P p0 : ℝ) := by
    apply one_div_le_one_div_of_le hgR
    exact_mod_cast hgN
  obtain ⟨hc, hcusp, hW⟩ := exists_wellSpaced_cusps P hp0 hgpos hδ
  exact ⟨cuspGrid (gcdDiff P p0), hcusp, hW, hc⟩

end

end PaperA

#print axioms PaperA.norm_T_eq_card_iff
#print axioms PaperA.isCusp_one_iff
#print axioms PaperA.isCusp_one_iff_of_pos
#print axioms PaperA.isCusp_one_iff_eq_div
#print axioms PaperA.gcdDiff_indep
#print axioms PaperA.card_le_gcdDiff_of_wellSpaced
#print axioms PaperA.exists_wellSpaced_cusps
#print axioms PaperA.rsp_one_eq_gcdDiff

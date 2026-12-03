import PaperA.Basic

/-!
# Paper A — flat Gauss sums: the finite model of Theorem 1.6 (Theorem 1.7 (c))

Status: DRAFT (as the whole paper). The statements below are checked by Lean/Mathlib
with no `sorry` and no extra axioms. The analytic transfer to primes is *not* in this file.
This file formalizes the finite model only (Theorem 1.7 (c) and the finite form of the ratio
of Theorem 1.6). The proofs follow PROVE.json, lens `small-A-cusps`, claims L1 and Q1
(audit: Q1 correct; L1 re-derived by the Q1 audit).

## Notation

* `m ≥ 1`, `ψ_m = ZMod.stdAddChar : ZMod m → ℂ`, `ψ_m(j) = exp(2πi j/m)`
  (`stdAddChar_eq_eC`: `ψ_m(j) = PaperA.eC (j.val / m)`).
* `hhat U b = ∑_{x ∈ U} ψ_m(b x)` is the paper's `ĥ(b) = ∑_{x ∈ U'} e(xb/m)`
  (`hhat_eq_eC` rewrites it literally with `PaperA.eC (x b / m)`).
* `Spec U A = {b ∈ ℤ/m : ‖ĥ(b)‖ ≥ |U|/A}` is the paper's `Spec_{1/A}(U')`.
* `Kidx U = φ(m)/|U|` is the paper's `K`.
* `ramSum b = ∑_{x ∈ (ℤ/m)ˣ} ψ_m(b x)` (Ramanujan sum `c_m(b)`).
* `jac m x = J(x | m)` (Mathlib's Jacobi symbol of a representative). Mathlib defines it as the
  product of Legendre symbols over the prime factors of `m` with multiplicity. For `m` odd and
  squarefree this is the paper's `χ = ∏_{p ∣ m} (·/p)`. Lean checks the CRT form
  (`jac_mul`, `jac_prime`). `Ujac m = {x : χ(x) = 1} = ker χ`. For a prime `p`,
  `Ujac p = Uquad p` (`Ujac_prime`).
* `Gj m b = ∑_x χ(x) ψ_m(b x)` (the twisted Gauss sum `χ(b) τ(χ)`).
* `crtProd U₁ U₂ ⊆ ℤ/(m₁m₂)` is the CRT product set `{x : x mod m₁ ∈ U₁, x mod m₂ ∈ U₂}`.

## Map: Lean theorem ↦ paper statement

Prime case (`m₁ = p` an odd prime, `U' = ` quadratic residues, PROVE.json `small-A-cusps` Q1):
* `card_Uquad`            : `2 |U'| = p − 1` (so `|U'| = (p−1)/2`, `card_Uquad'`).
* `hhat_Uquad`            : `ĥ(b) = (−1 + χ(b) g)/2` for `b ≠ 0`, `g` the Gauss sum (Q1 step 4).
* `norm_gauss`            : `‖g‖ = √p`, i.e. `|g|² = p` (`normSq_gauss`).
* `norm_hhat_Uquad_ge`    : `‖ĥ(b)‖ ≥ (√p − 1)/2` for all `p − 1` nonzero `b` (Q1 step 5).
* `card_Spec_Uquad`       : `|Spec_{1/A}(U')| ≥ p − 1` for `A ≥ A₀ = (p−1)/(√p−1)`.
* `Kidx_Uquad`            : `K = 2`.
* `ratio_Uquad`           : `|Spec_{1/A₀}(U')|/(A₀² K) ≥ (√p − 1)²/(2(p−1))`.

Composite case (`m₁ > 1` odd squarefree, `χ` the Jacobi character, `U' = ker χ ⊆ (ℤ/m₁)ˣ`):
* `sum_crt`               : CRT factorisation of twisted sums (PROVE.json L1 steps 1–3).
* `norm_Gj`               : `‖∑_x χ(x) ψ(bx)‖ = √m₁` for every unit `b`
                            (Gauss-sum multiplicativity over CRT, in norm form).
* `norm_ramSum`           : `‖c_{m}(b)‖ = 1` for every unit `b`, `m` squarefree.
* `card_Ujac`             : `2 |U'| = φ(m₁)`;  `Kidx_Ujac` : `K = 2`.
* `norm_hhat_Ujac_ge`     : `‖ĥ(b)‖ ≥ (√m₁ − 1)/2` for every unit `b` (Q1 step 5).
* `card_Spec_Ujac`        : `|Spec_{1/A}(U')| ≥ φ(m₁)` for `A ≥ A₀(m₁) = φ(m₁)/(√m₁ − 1)`.
* `ratio_Ujac`            : `|Spec_{1/A₀}(U')|/(A₀² K) ≥ (√m₁ − 1)²/(2 φ(m₁))`.

Lift to `m = m₁ m₂` (Theorem 1.7 (c), `\label{thm:finite}`, and the finite model of
Theorem 1.6, `\label{thm:construction}`; PROVE.json L1 (i), (ii) and Q1):
* `hhat_crtProd`, `card_crtProd`, `card_Spec_crtProd` : L1 (i):
  `ĥ_{U₁×U₂}(b) = ĥ₁(b u₁) ĥ₂(b u₂)`, `|U₁×U₂| = |U₁||U₂|`,
  `|Spec_{1/(A₁A₂)}(U₁×U₂)| ≥ |Spec_{1/A₁}(U₁)| · |Spec_{1/A₂}(U₂)|` (for `A₂ > 0`).
* `two_le_card_Spec_units` : L1 (ii) for `m₂` even: `b₂ ∈ {0, m₂/2}` lie in `Spec_1((ℤ/m₂)ˣ)`
  (`ramSum_half`: `c_{m₂}(m₂/2) = −φ(m₂)`).
* `Ulift_eq`               : `Ulift m₁ m₂ = {x ∈ (ℤ/m)ˣ : χ(x mod m₁) = 1}` with `m = m₁ m₂`.
* `card_Ulift`, `Kidx_Ulift` : `2|U'| = φ(m)` and `K = 2` for this `U'`.
* `card_Spec_Ulift`        : `|Spec_{1/A}(U')| ≥ 2 φ(m₁)` for `A ≥ A₀(m₁)`  — Theorem 1.7 (c).
* `ratio_Ulift`            : `|Spec_{1/A₀}(U')|/(A₀² K) ≥ (√m₁ − 1)²/φ(m₁)`  — the finite-model
                             form of the ratio in Theorem 1.6 / Q1.
* `decomp_of_squarefree`   : every squarefree `m` with `2 m₁ ∣ m` is `m₁ · m₂` with `m₂` even and
                             `gcd(m₁, m₂) = 1`; so the `m₁ * m₂` statements cover every such `m`.
  (The lift theorems only need `m₂` even, `m₂ ≠ 0` and `gcd(m₁,m₂) = 1`.)

## NOT formalized here (precisely)

(Every item below except the last is now proved in a later module: the transfer to primes and
the `Q_y` asymptotics in `Construction.lean` (`K_uniform`, `cusps_uniform`, `ratio_uniform`,
`ratio_Qy`, `cor_s5_monotone'`, `f_lower_bound'`, under `Hyp.SiegelWalfisz` where uniformity in
`m₁` is needed); `c_m(b) = μ(m)` as `Construction.ramSum_eq_moebius`; primitivity and
`τ(χ)² = χ(−1) m₁` as `Construction.jacobiChar_isPrimitive`, `Construction.Gj_one_sq`; the
`m₁ ≡ 3 mod 4` threshold as `Construction.units_subset_Spec_three`; Theorem 1.7 (a), (b) and the
sharpness in `K` in `FiniteCoset.lean` and `FiniteProduct.lean`.  See `Final.lean`.)

* The transfer from the finite model to primes in Theorem 1.6 (i)–(iii) (`K = 2 + O(1/log N)`,
  the cusp property of `c/m₁` and `c/m₁ + 1/2` for `A = A₀(1+o(1))`, `1/(2m₁)`-spacing):
  it needs Siegel–Walfisz uniformly for `m₁ ≤ (log N)^C`, which Mathlib lacks. No `H_` hypothesis
  appears in this file because nothing analytic is used.
* The asymptotics for `m₁ = Q_y = ∏_{3 ≤ p ≤ y} p`: `(√m₁−1)²/φ(m₁) = (e^γ/2 + o(1)) loglog A₀`
  (Mertens, PNT/Chebyshev), and the Corollary on `f(u) ≥ (e^γ/2 − o(1)) log u`.
* The exact value `c_{m}(b) = μ(m)` of the Ramanujan sum: only `‖c_m(b)‖ = 1` (`b` a unit,
  `m` squarefree) is proved, which is all the lower bound uses.
* The exact value `τ(χ) = ε √m₁` and primitivity of `χ` are not proved; the proof bypasses
  primitivity by factoring the twisted sum over CRT and using `gaussSum_sq` at each prime.
* The sharpness-in-`K` remark of Theorem 1.7 (cosets of the kernel of reduction mod a primorial),
  and parts (a), (b) of Theorem 1.7.
* Exactness of the threshold. All Spec theorems are lower bounds valid for every `A ≥ A₀`.
  `A₀ = φ(m₁)/(√m₁ − 1)` is a sufficient value, not the exact threshold. The Q1 audit, nit 1,
  notes that when `χ` is odd the exact value is `|ĥ| = √(m₁+1)/2`, so the cusps appear already
  at `φ(m₁)/√(m₁+1)`. This file neither uses nor proves that.
-/

namespace PaperA.GaussFlat

open Complex Finset

noncomputable section

/-! ## Definitions and the basic identity -/

section defs

variable {m : ℕ} [NeZero m]

/-- `ĥ(b) = ∑_{x ∈ U} ψ_m(b x)`, `ψ_m = ZMod.stdAddChar`, i.e. `ψ_m(j) = e(j/m)`. -/
def hhat (U : Finset (ZMod m)) (b : ZMod m) : ℂ := ∑ x ∈ U, ZMod.stdAddChar (b * x)

/-- `Spec_{1/A}(U) = {b ∈ ℤ/m : |ĥ(b)| ≥ |U|/A}`. -/
def Spec (U : Finset (ZMod m)) (A : ℝ) : Finset (ZMod m) :=
  univ.filter (fun b => (U.card : ℝ) / A ≤ ‖hhat U b‖)

/-- The index `K = φ(m)/|U|`. -/
def Kidx (U : Finset (ZMod m)) : ℝ := (Nat.totient m : ℝ) / U.card

/-- The Ramanujan sum `c_m(b) = ∑_{x ∈ (ℤ/m)ˣ} ψ_m(b x)`. -/
def ramSum (b : ZMod m) : ℂ :=
  ∑ x : ZMod m, (1 : MulChar (ZMod m) ℂ) x * ZMod.stdAddChar (b * x)

lemma stdAddChar_eq_eC (j : ZMod m) : ZMod.stdAddChar j = eC ((j.val : ℝ) / m) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, eC]
  congr 1
  push_cast
  ring

/-- `ĥ(b) = ∑_{x ∈ U} e(x b / m)` literally, with the paper's `e = PaperA.eC`. -/
lemma hhat_eq_eC (U : Finset (ZMod m)) (b : ZMod m) :
    hhat U b = ∑ x ∈ U, eC (((x.val * b.val : ℕ) : ℝ) / m) := by
  unfold hhat
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (b * x : ZMod m) = ((x.val * b.val : ℕ) : ZMod m) := by
    push_cast [ZMod.natCast_zmod_val]; ring
  rw [hx, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, eC]
  congr 1
  push_cast
  ring

/-- Basic identity: if `χ` is `0` on non-units and `±1` on units, then
`2 ĥ_{χ=1}(b) = c_m(b) + ∑_x χ(x) ψ(bx)`. -/
lemma two_mul_hhat_filter (χ : ZMod m → ℤ)
    (h0 : ∀ x, ¬ IsUnit x → χ x = 0) (h1 : ∀ x, IsUnit x → χ x = 1 ∨ χ x = -1)
    (b : ZMod m) :
    2 * hhat (univ.filter (fun x => χ x = 1)) b =
      ramSum b + ∑ x, (χ x : ℂ) * ZMod.stdAddChar (b * x) := by
  unfold hhat ramSum
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · rcases h1 x hx with h | h
    · simp [MulChar.one_apply hx, h]; ring
    · simp [MulChar.one_apply hx, h]
  · simp [MulChar.map_nonunit _ hx, h0 x hx]

lemma hhat_zero (U : Finset (ZMod m)) : hhat U 0 = U.card := by
  simp [hhat]

lemma card_filter_isUnit : ((univ : Finset (ZMod m)).filter IsUnit).card = Nat.totient m := by
  classical
  rw [← ZMod.card_units_eq_totient]
  have : (univ : Finset (ZMod m)).filter IsUnit =
      univ.map ⟨((↑) : (ZMod m)ˣ → ZMod m), Units.val_injective⟩ := by
    ext x; simp [IsUnit, eq_comm]
  rw [this, Finset.card_map, Finset.card_univ]

lemma ramSum_zero : ramSum (0 : ZMod m) = Nat.totient m := by
  classical
  unfold ramSum
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
  rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]

lemma hhat_units (b : ZMod m) : hhat ((univ : Finset (ZMod m)).filter IsUnit) b = ramSum b := by
  unfold hhat ramSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · simp [hx, MulChar.one_apply hx]
  · simp [hx, MulChar.map_nonunit _ hx]

lemma hhat_eq_sum_ite (U : Finset (ZMod m)) (b : ZMod m) :
    hhat U b = ∑ x, (if x ∈ U then (1 : ℂ) else 0) * ZMod.stdAddChar (b * x) := by
  simp only [hhat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- From `2h = R + G` with `‖R‖ = 1` we get `‖h‖ ≥ (‖G‖ − 1)/2`. -/
lemma norm_ge_of_two_mul {h R G : ℂ} (e : 2 * h = R + G) (hR : ‖R‖ = 1) :
    (‖G‖ - 1) / 2 ≤ ‖h‖ := by
  have hG : G = 2 * h - R := by rw [e]; ring
  have := norm_sub_le (2 * h) R
  rw [← hG, norm_mul, hR] at this
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at this
  linarith

/-- Real-number bookkeeping: `|U|/A ≤ (s−1)/2` when `2|U| = φ` and `A ≥ φ/(s−1)`. -/
lemma div_le_half_of_A0 {c φ s A : ℝ} (hφ : 0 < φ) (hc : 2 * c = φ) (hs : 1 < s)
    (hA : φ / (s - 1) ≤ A) : c / A ≤ (s - 1) / 2 := by
  have hs' : 0 < s - 1 := by linarith
  have hA0 : 0 < φ / (s - 1) := div_pos hφ hs'
  have hApos : 0 < A := lt_of_lt_of_le hA0 hA
  rw [div_le_iff₀ hApos]
  have : φ ≤ A * (s - 1) := by rwa [div_le_iff₀ hs'] at hA
  nlinarith

/-- Real-number bookkeeping for the ratio `|Spec|/(A₀² K)` with `K = 2`, `A₀ = φ/(s−1)`. -/
lemma ratio_aux {N φ s k : ℝ} (hφ : 0 < φ) (hs : 1 < s) (hN : k * φ ≤ N) :
    k * (s - 1) ^ 2 / (2 * φ) ≤ N / ((φ / (s - 1)) ^ 2 * 2) := by
  have hs' : 0 < s - 1 := by linarith
  have e : (φ / (s - 1)) ^ 2 * 2 = 2 * φ ^ 2 / (s - 1) ^ 2 := by field_simp
  rw [e, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : k * (s - 1) ^ 2 * (2 * φ ^ 2) = (k * φ) * ((s - 1) ^ 2 * (2 * φ)) := by ring
  rw [this]
  have hpos : 0 ≤ (s - 1) ^ 2 * (2 * φ) := by positivity
  nlinarith

/-- Generic Spec bound: every `b ∈ S` with `‖ĥ(b)‖ ≥ (s−1)/2` is in `Spec_{1/A}(U)` for
`A ≥ φ(m)/(s−1)`, provided `2|U| = φ(m)`. -/
lemma subset_Spec {U : Finset (ZMod m)} {A s : ℝ} (S : Finset (ZMod m))
    (hS : ∀ b ∈ S, (s - 1) / 2 ≤ ‖hhat U b‖) (hU : 2 * U.card = Nat.totient m) (hs : 1 < s)
    (hA : (Nat.totient m : ℝ) / (s - 1) ≤ A) : S ⊆ Spec U A := by
  intro b hb
  simp only [Spec, Finset.mem_filter, Finset.mem_univ, true_and]
  refine le_trans ?_ (hS b hb)
  have hφ : (0 : ℝ) < Nat.totient m := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  exact div_le_half_of_A0 hφ (by exact_mod_cast hU) hs hA

end defs

/-! ## Chinese remainder theorem: factorisation of twisted sums (PROVE.json L1, steps 1–3) -/

section crt

lemma crt_apply {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    ZMod.chineseRemainder h x = (ZMod.cast x, ZMod.cast x) := by
  have hd : m.lcm n ∣ m * n := Nat.lcm_dvd (dvd_mul_right m n) (dvd_mul_left n m)
  have : ((ZMod.chineseRemainder h : ZMod (m * n) ≃+* ZMod m × ZMod n) :
      ZMod (m * n) →+* ZMod m × ZMod n) = ZMod.castHom hd (ZMod m × ZMod n) :=
    RingHom.ext_zmod _ _
  have hx := congrArg (fun f : ZMod (m * n) →+* ZMod m × ZMod n => f x) this
  simp only [RingEquiv.coe_toRingHom, ZMod.castHom_apply] at hx
  rw [hx]
  ext
  · exact Prod.fst_zmod_cast x
  · exact Prod.snd_zmod_cast x

/-- `ψ_d(y mod d) = ψ_N(k y)` when `N = d k`. -/
lemma stdAddChar_cast_of_eq {d N k : ℕ} [NeZero d] [NeZero N] (hN : N = d * k) (y : ZMod N) :
    ZMod.stdAddChar (ZMod.cast y : ZMod d) = ZMod.stdAddChar ((k : ZMod N) * y) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = (j : ZMod N) := ⟨y.val, (ZMod.natCast_zmod_val y).symm⟩
  rw [ZMod.cast_natCast (hN ▸ dvd_mul_right d k), ← Nat.cast_mul,
    ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hk : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; exact NeZero.ne N (by simpa using hN)
    exact Nat.cast_ne_zero.mpr this
  congr 1
  subst hN
  push_cast
  field_simp

variable {m n : ℕ} [NeZero m] [NeZero n]

lemma bezout_zmod (h : m.Coprime n) :
    ((n : ZMod (m * n)) * (((n : ZMod m)⁻¹).val : ZMod (m * n)) +
      (m : ZMod (m * n)) * (((m : ZMod n)⁻¹).val : ZMod (m * n))) = 1 := by
  have key : n * ((n : ZMod m)⁻¹).val + m * ((m : ZMod n)⁻¹).val ≡ 1 [MOD m * n] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
    constructor
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one n h.symm]
      ring
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one m h]
      ring
  rw [← ZMod.natCast_eq_natCast_iff] at key
  push_cast at key
  exact key

/-- CRT splitting of the additive character: `e(x/(mn)) = e(x u₁/m) e(x u₂/n)`,
`u₁ = n⁻¹ mod m`, `u₂ = m⁻¹ mod n`. -/
lemma stdAddChar_crt (h : m.Coprime n) (x : ZMod (m * n)) :
    ZMod.stdAddChar x = ZMod.stdAddChar ((n : ZMod m)⁻¹ * ZMod.cast x) *
      ZMod.stdAddChar ((m : ZMod n)⁻¹ * ZMod.cast x) := by
  set a : ℕ := ((n : ZMod m)⁻¹).val
  set c : ℕ := ((m : ZMod n)⁻¹).val
  have h1 : (n : ZMod m)⁻¹ * ZMod.cast x = ZMod.cast ((a : ZMod (m * n)) * x) := by
    rw [ZMod.cast_mul (dvd_mul_right m n), ZMod.cast_natCast (dvd_mul_right m n),
      ZMod.natCast_zmod_val]
  have h2 : (m : ZMod n)⁻¹ * ZMod.cast x = ZMod.cast ((c : ZMod (m * n)) * x) := by
    rw [ZMod.cast_mul (dvd_mul_left n m), ZMod.cast_natCast (dvd_mul_left n m),
      ZMod.natCast_zmod_val]
  rw [h1, h2, stdAddChar_cast_of_eq (k := n) rfl, stdAddChar_cast_of_eq (k := m) (mul_comm m n),
    ← AddChar.map_add_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, bezout_zmod h, one_mul]

/-- **CRT factorisation.** For `f : ℤ/m → ℂ`, `g : ℤ/n → ℂ`, `gcd(m,n) = 1`:
`∑_{x mod mn} f(x) g(x) e(bx/(mn)) = (∑_y f(y) e(u₁ b y/m)) (∑_z g(z) e(u₂ b z/n))`. -/
lemma sum_crt (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ) (b : ZMod (m * n)) :
    ∑ x : ZMod (m * n), f (ZMod.cast x) * g (ZMod.cast x) * ZMod.stdAddChar (b * x) =
      (∑ y : ZMod m, f y * ZMod.stdAddChar ((n : ZMod m)⁻¹ * ZMod.cast b * y)) *
      (∑ z : ZMod n, g z * ZMod.stdAddChar ((m : ZMod n)⁻¹ * ZMod.cast b * z)) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ (fun x => ?_)
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, crt_apply]
  rw [stdAddChar_crt h (b * x), ZMod.cast_mul (dvd_mul_right m n),
    ZMod.cast_mul (dvd_mul_left n m), mul_assoc ((n : ZMod m)⁻¹), mul_assoc ((m : ZMod n)⁻¹)]
  ring

lemma isUnit_iff_coprime_val {k : ℕ} [NeZero k] (x : ZMod k) : IsUnit x ↔ x.val.Coprime k := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

lemma isUnit_mul_iff (x : ZMod (m * n)) :
    IsUnit x ↔ IsUnit (ZMod.cast x : ZMod m) ∧ IsUnit (ZMod.cast x : ZMod n) := by
  rw [isUnit_iff_coprime_val, Nat.coprime_mul_iff_right, ZMod.cast_eq_val, ZMod.cast_eq_val,
    ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]

lemma one_char_mul (x : ZMod (m * n)) :
    (1 : MulChar (ZMod (m * n)) ℂ) x =
      (1 : MulChar (ZMod m) ℂ) (ZMod.cast x) * (1 : MulChar (ZMod n) ℂ) (ZMod.cast x) := by
  by_cases hx : IsUnit x
  · have := (isUnit_mul_iff x).mp hx
    rw [MulChar.one_apply hx, MulChar.one_apply this.1, MulChar.one_apply this.2, one_mul]
  · rw [MulChar.map_nonunit _ hx]
    have : ¬ (IsUnit (ZMod.cast x : ZMod m) ∧ IsUnit (ZMod.cast x : ZMod n)) :=
      fun h' => hx ((isUnit_mul_iff x).mpr h')
    rcases not_and_or.mp this with h' | h'
    · rw [MulChar.map_nonunit _ h', zero_mul]
    · rw [MulChar.map_nonunit _ h', mul_zero]

lemma ramSum_mul (h : m.Coprime n) (b : ZMod (m * n)) :
    ramSum b = ramSum ((n : ZMod m)⁻¹ * ZMod.cast b) * ramSum ((m : ZMod n)⁻¹ * ZMod.cast b) := by
  unfold ramSum
  rw [← sum_crt h (fun y => (1 : MulChar (ZMod m) ℂ) y) (fun z => (1 : MulChar (ZMod n) ℂ) z) b]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [one_char_mul]

lemma isUnit_inv_mul_cast (h : m.Coprime n) {b : ZMod (m * n)} (hb : IsUnit b) :
    IsUnit ((n : ZMod m)⁻¹ * ZMod.cast b) ∧ IsUnit ((m : ZMod n)⁻¹ * ZMod.cast b) := by
  have hb' := (isUnit_mul_iff b).mp hb
  refine ⟨IsUnit.mul ?_ hb'.1, IsUnit.mul ?_ hb'.2⟩
  · exact IsUnit.of_mul_eq_one_right _ (ZMod.coe_mul_inv_eq_one n h.symm)
  · exact IsUnit.of_mul_eq_one_right _ (ZMod.coe_mul_inv_eq_one m h)

end crt

/-! ## The prime case: `m₁ = p` an odd prime, `U' =` quadratic residues -/

section prime

variable (p : ℕ) [Fact p.Prime]

/-- The quadratic character of `ℤ/p`, as a `ℂ`-valued multiplicative character. -/
def chiC : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiC_apply (x : ZMod p) : chiC p x = ((quadraticChar (ZMod p) x : ℤ) : ℂ) := by
  simp [chiC, MulChar.ringHomComp_apply]

/-- The Gauss sum `g = ∑_x χ(x) e(x/p)`. -/
def gauss : ℂ := gaussSum (chiC p) ZMod.stdAddChar

/-- `U' = {x ∈ (ℤ/p)ˣ : χ(x) = 1}`, the quadratic residues. -/
def Uquad : Finset (ZMod p) := univ.filter (fun x => quadraticChar (ZMod p) x = 1)

lemma chiC_ne_one (hp2 : p ≠ 2) : chiC p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

lemma chiC_isQuadratic : (chiC p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _

/-- `g² = χ(−1) p` (Mathlib's `gaussSum_sq`). -/
lemma gauss_sq (hp2 : p ≠ 2) : gauss p ^ 2 = chiC p (-1) * p := by
  rw [gauss, gaussSum_sq (chiC_ne_one p hp2) (chiC_isQuadratic p) (ZMod.isPrimitive_stdAddChar p),
    ZMod.card]

lemma norm_chiC_of_ne_zero {x : ZMod p} (hx : x ≠ 0) : ‖chiC p x‖ = 1 := by
  rcases quadraticChar_dichotomy hx with h | h <;> simp [chiC_apply, h]

/-- `|g|² = p`. -/
theorem normSq_gauss (hp2 : p ≠ 2) : ‖gauss p‖ ^ 2 = p := by
  rw [← norm_pow, gauss_sq p hp2, norm_mul, norm_chiC_of_ne_zero p (neg_ne_zero.mpr one_ne_zero)]
  simp

/-- `|g| = √p`. -/
theorem norm_gauss (hp2 : p ≠ 2) : ‖gauss p‖ = Real.sqrt p := by
  rw [← normSq_gauss p hp2, Real.sqrt_sq (norm_nonneg _)]

/-- `∑_x χ(x) e(bx/p) = χ(b) g` for `b ≠ 0`. -/
lemma quadSum_eq (b : ZMod p) (hb : b ≠ 0) :
    ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) * ZMod.stdAddChar (b * x) =
      chiC p b * gauss p := by
  have := gaussSum_mulShift_eq (chiC p) ZMod.stdAddChar (Units.mk0 b hb)
  rw [(chiC_isQuadratic p).inv] at this
  simp only [Units.val_mk0] at this
  rw [gauss, ← this, gaussSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.mulShift_apply, chiC_apply]

lemma quadSum_zero (hp2 : p ≠ 2) :
    ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) = 0 := by
  rw [← Int.cast_sum, quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n]), Int.cast_zero]

/-- `c_p(b) = −1` for `b ≠ 0`. -/
lemma ramSum_prime (b : ZMod p) (hb : b ≠ 0) : ramSum b = -1 := by
  have hψ : ZMod.stdAddChar.mulShift b ≠ 1 := ZMod.isPrimitive_stdAddChar p hb
  rw [← gaussSum_one_left hψ, gaussSum]
  unfold ramSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.mulShift_apply]

lemma two_mul_hhat_Uquad (b : ZMod p) :
    2 * hhat (Uquad p) b = ramSum b +
      ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) * ZMod.stdAddChar (b * x) :=
  two_mul_hhat_filter (fun x => quadraticChar (ZMod p) x)
    (fun x hx => by
      have : x = 0 := by
        by_contra h
        exact hx (isUnit_iff_ne_zero.mpr h)
      simp [this])
    (fun x hx => quadraticChar_dichotomy hx.ne_zero) b

/-- `2 |U'| = p − 1`. -/
theorem card_Uquad (hp2 : p ≠ 2) : 2 * (Uquad p).card = p - 1 := by
  have h := two_mul_hhat_Uquad p 0
  simp only [hhat_zero, ramSum_zero, zero_mul, AddChar.map_zero_eq_one, mul_one] at h
  rw [quadSum_zero p hp2, add_zero, Nat.totient_prime Fact.out] at h
  exact_mod_cast h

/-- `|U'| = (p − 1)/2`. -/
theorem card_Uquad' (hp2 : p ≠ 2) : (Uquad p).card = (p - 1) / 2 := by
  have := card_Uquad p hp2
  omega

/-- **Prime case, exact formula.** For `b ≠ 0`, `ĥ(b) = (−1 + χ(b) g)/2`. -/
theorem hhat_Uquad (b : ZMod p) (hb : b ≠ 0) :
    hhat (Uquad p) b = (-1 + chiC p b * gauss p) / 2 := by
  have h := two_mul_hhat_Uquad p b
  rw [ramSum_prime p b hb, quadSum_eq p b hb] at h
  rw [← h]
  ring

/-- **Prime case, flatness.** `‖ĥ(b)‖ ≥ (√p − 1)/2` for all `p − 1` nonzero `b`. -/
theorem norm_hhat_Uquad_ge (hp2 : p ≠ 2) (b : ZMod p) (hb : b ≠ 0) :
    (Real.sqrt p - 1) / 2 ≤ ‖hhat (Uquad p) b‖ := by
  have h := two_mul_hhat_Uquad p b
  rw [ramSum_prime p b hb, quadSum_eq p b hb] at h
  have := norm_ge_of_two_mul h (by simp)
  rwa [norm_mul, norm_chiC_of_ne_zero p hb, norm_gauss p hp2, one_mul] at this

lemma one_lt_sqrt_of_one_lt {x : ℝ} (hx : 1 < x) : 1 < Real.sqrt x := by
  have := Real.sqrt_lt_sqrt zero_le_one hx
  rwa [Real.sqrt_one] at this

/-- **Prime case, spectrum.** `|Spec_{1/A}(U')| ≥ p − 1` for every `A ≥ A₀ = (p−1)/(√p − 1)`. -/
theorem card_Spec_Uquad (hp2 : p ≠ 2) (A : ℝ)
    (hA : ((p - 1 : ℕ) : ℝ) / (Real.sqrt p - 1) ≤ A) :
    p - 1 ≤ (Spec (Uquad p) A).card := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hφ : Nat.totient p = p - 1 := Nat.totient_prime Fact.out
  have hsub : (univ : Finset (ZMod p)).filter (· ≠ 0) ⊆ Spec (Uquad p) A := by
    refine subset_Spec _ (fun b hb => ?_) (by rw [hφ]; exact card_Uquad p hp2)
      (one_lt_sqrt_of_one_lt hp1) (by rw [hφ]; exact hA)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact norm_hhat_Uquad_ge p hp2 b hb
  have hcard : ((univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
    rw [Finset.filter_ne' univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **Prime case, index.** `K = φ(p)/|U'| = 2`. -/
theorem Kidx_Uquad (hp2 : p ≠ 2) : Kidx (Uquad p) = 2 := by
  have h := card_Uquad p hp2
  have hpos : 0 < (Uquad p).card := by
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  unfold Kidx
  rw [Nat.totient_prime Fact.out, ← h, div_eq_iff (by exact_mod_cast hpos.ne')]
  push_cast
  ring

/-- **Prime case, ratio.** `|Spec_{1/A₀}(U')|/(A₀² K) ≥ (√p − 1)²/(2(p−1))`, `A₀ = (p−1)/(√p−1)`. -/
theorem ratio_Uquad (hp2 : p ≠ 2) :
    (Real.sqrt p - 1) ^ 2 / (2 * ((p - 1 : ℕ) : ℝ)) ≤
      ((Spec (Uquad p) (((p - 1 : ℕ) : ℝ) / (Real.sqrt p - 1))).card : ℝ) /
        ((((p - 1 : ℕ) : ℝ) / (Real.sqrt p - 1)) ^ 2 * Kidx (Uquad p)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hφ : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  rw [Kidx_Uquad p hp2]
  have hN := card_Spec_Uquad p hp2 _ le_rfl
  have := ratio_aux (k := 1) hφ (one_lt_sqrt_of_one_lt hp1)
    (N := ((Spec (Uquad p) (((p - 1 : ℕ) : ℝ) / (Real.sqrt p - 1))).card : ℝ))
    (by rw [one_mul]; exact_mod_cast hN)
  simpa using this

end prime

/-! ## The composite case: `m₁` odd squarefree, `χ` the Jacobi character -/

section jacobi

/-- `χ(x) = J(x | m)`, the Jacobi symbol of a representative; for squarefree odd `m` this is
`∏_{p ∣ m} (x/p)`. -/
def jac (m : ℕ) (x : ZMod m) : ℤ := jacobiSym (x.val : ℤ) m

/-- `U' = ker χ = {x ∈ (ℤ/m)ˣ : χ(x) = 1}`. -/
def Ujac (m : ℕ) [NeZero m] : Finset (ZMod m) := univ.filter (fun x => jac m x = 1)

/-- The twisted sum `G(b) = ∑_x χ(x) e(bx/m)`. -/
def Gj (m : ℕ) [NeZero m] (b : ZMod m) : ℂ :=
  ∑ x : ZMod m, ((jac m x : ℤ) : ℂ) * ZMod.stdAddChar (b * x)

lemma jac_eq_zero_of_not_isUnit {m : ℕ} [NeZero m] {x : ZMod m} (hx : ¬ IsUnit x) :
    jac m x = 0 := by
  rw [jac, jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
  rw [isUnit_iff_coprime_val] at hx
  exact hx

lemma jac_of_isUnit {m : ℕ} [NeZero m] {x : ZMod m} (hx : IsUnit x) :
    jac m x = 1 ∨ jac m x = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_natCast_natCast]
  exact (isUnit_iff_coprime_val x).mp hx

lemma jac_mul {k l : ℕ} [NeZero k] [NeZero l] (x : ZMod (k * l)) :
    jac (k * l) x = jac k (ZMod.cast x) * jac l (ZMod.cast x) := by
  have hk : (ZMod.cast x : ZMod k).val = x.val % k := by rw [ZMod.cast_eq_val, ZMod.val_natCast]
  have hl : (ZMod.cast x : ZMod l).val = x.val % l := by rw [ZMod.cast_eq_val, ZMod.val_natCast]
  unfold jac
  rw [jacobiSym.mul_right, hk, hl, Int.natCast_mod, Int.natCast_mod, ← jacobiSym.mod_left,
    ← jacobiSym.mod_left]

lemma jac_prime (p : ℕ) [Fact p.Prime] (x : ZMod p) : jac p x = quadraticChar (ZMod p) x := by
  rw [jac, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- Consistency: for a prime `p` the Jacobi kernel is the set of quadratic residues, so the
composite-case theorems specialise to the prime case. -/
lemma Ujac_prime (p : ℕ) [Fact p.Prime] : Ujac p = Uquad p := by
  ext x
  simp [Ujac, Uquad, jac_prime]

lemma Gj_mul {k l : ℕ} [NeZero k] [NeZero l] (h : k.Coprime l) (b : ZMod (k * l)) :
    Gj (k * l) b = Gj k ((l : ZMod k)⁻¹ * ZMod.cast b) * Gj l ((k : ZMod l)⁻¹ * ZMod.cast b) := by
  unfold Gj
  rw [← sum_crt h (fun y => ((jac k y : ℤ) : ℂ)) (fun z => ((jac l z : ℤ) : ℂ)) b]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [jac_mul]
  push_cast
  ring

lemma Gj_prime (p : ℕ) [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) : Gj p c = chiC p c * gauss p := by
  unfold Gj
  simp_rw [jac_prime]
  exact quadSum_eq p c hc

lemma Gj_prime_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Gj p 0 = 0 := by
  unfold Gj
  simp only [jac_prime, zero_mul, AddChar.map_zero_eq_one, mul_one]
  exact quadSum_zero p hp2

/-- Peel off the least prime factor of a squarefree `m > 1`. -/
lemma exists_prime_mul {m : ℕ} (hsq : Squarefree m) (h1 : m ≠ 1) (hm0 : m ≠ 0) :
    ∃ p n, p.Prime ∧ m = p * n ∧ p.Coprime n ∧ n < m ∧ 0 < n := by
  have hp := Nat.minFac_prime h1
  have hdvd := Nat.minFac_dvd m
  refine ⟨m.minFac, m / m.minFac, hp, (Nat.mul_div_cancel' hdvd).symm, ?_, ?_, ?_⟩
  · rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have : m.minFac * m.minFac ∣ m := by
      calc m.minFac * m.minFac ∣ m.minFac * (m / m.minFac) := Nat.mul_dvd_mul_left _ hd
      _ = m := Nat.mul_div_cancel' hdvd
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq _ this))
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
  · exact Nat.div_pos (Nat.minFac_le (Nat.pos_of_ne_zero hm0)) (Nat.minFac_pos m)

/-- **Ramanujan sums at units have modulus one** (`m` squarefree): `‖c_m(b)‖ = 1`.
(In fact `c_m(b) = μ(m)`; only the modulus is needed.) -/
theorem norm_ramSum : ∀ (m : ℕ) [NeZero m], Squarefree m →
    ∀ b : ZMod m, IsUnit b → ‖ramSum b‖ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro _ hsq b hb
  by_cases h1 : m = 1
  · subst h1
    have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    rw [ramSum, Fintype.sum_subsingleton _ 0, MulChar.one_apply (isUnit_of_subsingleton _)]
    simp
  · obtain ⟨p, n, hp, rfl, hcop, hlt, hpos⟩ := exists_prime_mul hsq h1 (NeZero.ne m)
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero n := ⟨hpos.ne'⟩
    have hu := isUnit_inv_mul_cast hcop hb
    rw [ramSum_mul hcop, norm_mul, ramSum_prime p _ hu.1.ne_zero,
      ih n hlt (Squarefree.of_mul_right hsq) _ hu.2]
    simp

/-- **Flatness of the twisted Gauss sum** (Gauss-sum multiplicativity over CRT, norm form):
for `m` odd squarefree and every unit `b`, `‖∑_x χ(x) e(bx/m)‖ = √m`. -/
theorem norm_Gj : ∀ (m : ℕ) [NeZero m], Squarefree m → Odd m →
    ∀ b : ZMod m, IsUnit b → ‖Gj m b‖ = Real.sqrt m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro _ hsq hodd b hb
  by_cases h1 : m = 1
  · subst h1
    have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    rw [Gj, Fintype.sum_subsingleton _ 0]
    simp [jac]
  · obtain ⟨p, n, hp, rfl, hcop, hlt, hpos⟩ := exists_prime_mul hsq h1 (NeZero.ne m)
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero n := ⟨hpos.ne'⟩
    have hodd' := Nat.odd_mul.mp hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.mpr even_two) hodd'.1
    have hu := isUnit_inv_mul_cast hcop hb
    rw [Gj_mul hcop, norm_mul, Gj_prime p _ hu.1.ne_zero, norm_mul,
      norm_chiC_of_ne_zero p hu.1.ne_zero, norm_gauss p hp2,
      ih n hlt (Squarefree.of_mul_right hsq) hodd'.2 _ hu.2, one_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg p)]

/-- `∑_x χ(x) = 0` for `m > 1` odd squarefree (so `χ` is nontrivial). -/
theorem Gj_zero {m : ℕ} [NeZero m] (hsq : Squarefree m) (hodd : Odd m) (h1 : 1 < m) :
    Gj m 0 = 0 := by
  obtain ⟨p, n, hp, rfl, hcop, -, hpos⟩ := exists_prime_mul hsq h1.ne' (NeZero.ne m)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨hpos.ne'⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) (Nat.odd_mul.mp hodd).1
  rw [Gj_mul hcop]
  simp only [ZMod.cast_zero, mul_zero]
  rw [Gj_prime_zero p hp2, zero_mul]

variable {m : ℕ} [NeZero m]

lemma two_mul_hhat_Ujac (b : ZMod m) : 2 * hhat (Ujac m) b = ramSum b + Gj m b :=
  two_mul_hhat_filter (jac m) (fun _ hx => jac_eq_zero_of_not_isUnit hx)
    (fun _ hx => jac_of_isUnit hx) b

/-- **Composite case, size.** `2 |ker χ| = φ(m₁)`. -/
theorem card_Ujac (hsq : Squarefree m) (hodd : Odd m) (h1 : 1 < m) :
    2 * (Ujac m).card = Nat.totient m := by
  have h := two_mul_hhat_Ujac (m := m) 0
  rw [hhat_zero, ramSum_zero, Gj_zero hsq hodd h1, add_zero] at h
  exact_mod_cast h

/-- **Composite case, index.** `K = 2`. -/
theorem Kidx_Ujac (hsq : Squarefree m) (hodd : Odd m) (h1 : 1 < m) : Kidx (Ujac m) = 2 := by
  have h := card_Ujac hsq hodd h1
  have hpos : 0 < (Ujac m).card := by
    have : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
    omega
  unfold Kidx
  rw [← h, div_eq_iff (by exact_mod_cast hpos.ne')]
  push_cast
  ring

/-- **Composite case, flatness.** `‖ĥ(b)‖ ≥ (√m₁ − 1)/2` for every unit `b`. -/
theorem norm_hhat_Ujac_ge (hsq : Squarefree m) (hodd : Odd m) (b : ZMod m) (hb : IsUnit b) :
    (Real.sqrt m - 1) / 2 ≤ ‖hhat (Ujac m) b‖ := by
  have := norm_ge_of_two_mul (two_mul_hhat_Ujac b) (norm_ramSum m hsq b hb)
  rwa [norm_Gj m hsq hodd b hb] at this

/-- **Composite case, spectrum.** `|Spec_{1/A}(ker χ)| ≥ φ(m₁)` for `A ≥ A₀ = φ(m₁)/(√m₁ − 1)`. -/
theorem card_Spec_Ujac (hsq : Squarefree m) (hodd : Odd m) (h1 : 1 < m) (A : ℝ)
    (hA : (Nat.totient m : ℝ) / (Real.sqrt m - 1) ≤ A) :
    Nat.totient m ≤ (Spec (Ujac m) A).card := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast h1
  have hsub : (univ : Finset (ZMod m)).filter IsUnit ⊆ Spec (Ujac m) A := by
    refine subset_Spec _ (fun b hb => ?_) (card_Ujac hsq hodd h1)
      (one_lt_sqrt_of_one_lt hm1) hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact norm_hhat_Ujac_ge hsq hodd b hb
  rw [← card_filter_isUnit]
  exact Finset.card_le_card hsub

/-- **Composite case, ratio.** `|Spec_{1/A₀}|/(A₀² K) ≥ (√m₁ − 1)²/(2 φ(m₁))`. -/
theorem ratio_Ujac (hsq : Squarefree m) (hodd : Odd m) (h1 : 1 < m) :
    (Real.sqrt m - 1) ^ 2 / (2 * (Nat.totient m : ℝ)) ≤
      ((Spec (Ujac m) ((Nat.totient m : ℝ) / (Real.sqrt m - 1))).card : ℝ) /
        (((Nat.totient m : ℝ) / (Real.sqrt m - 1)) ^ 2 * Kidx (Ujac m)) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast h1
  have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [Kidx_Ujac hsq hodd h1]
  have hN := card_Spec_Ujac hsq hodd h1 _ le_rfl
  have := ratio_aux (k := 1) hφ (one_lt_sqrt_of_one_lt hm1)
    (N := ((Spec (Ujac m) ((Nat.totient m : ℝ) / (Real.sqrt m - 1))).card : ℝ))
    (by rw [one_mul]; exact_mod_cast hN)
  simpa using this

end jacobi

/-! ## CRT product sets and the lift to `m = m₁ m₂` (PROVE.json L1 (i), (ii)) -/

section lift

variable {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]

/-- The CRT product set `U₁ × U₂ = {x mod m₁m₂ : x mod m₁ ∈ U₁, x mod m₂ ∈ U₂}`. -/
def crtProd (U₁ : Finset (ZMod m₁)) (U₂ : Finset (ZMod m₂)) : Finset (ZMod (m₁ * m₂)) :=
  univ.filter (fun x => (ZMod.cast x : ZMod m₁) ∈ U₁ ∧ (ZMod.cast x : ZMod m₂) ∈ U₂)

/-- L1 (i): `ĥ_{U₁×U₂}(b) = ĥ₁(u₁ b) ĥ₂(u₂ b)`. -/
theorem hhat_crtProd (h : m₁.Coprime m₂) (U₁ : Finset (ZMod m₁)) (U₂ : Finset (ZMod m₂))
    (b : ZMod (m₁ * m₂)) :
    hhat (crtProd U₁ U₂) b =
      hhat U₁ ((m₂ : ZMod m₁)⁻¹ * ZMod.cast b) * hhat U₂ ((m₁ : ZMod m₂)⁻¹ * ZMod.cast b) := by
  rw [hhat_eq_sum_ite, hhat_eq_sum_ite, hhat_eq_sum_ite,
    ← sum_crt h (fun y => if y ∈ U₁ then (1 : ℂ) else 0) (fun z => if z ∈ U₂ then (1 : ℂ) else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [crtProd, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h₁ : (ZMod.cast x : ZMod m₁) ∈ U₁ <;> by_cases h₂ : (ZMod.cast x : ZMod m₂) ∈ U₂ <;>
    simp [h₁, h₂]

/-- L1 (i): `|U₁ × U₂| = |U₁| |U₂|`. -/
theorem card_crtProd (h : m₁.Coprime m₂) (U₁ : Finset (ZMod m₁)) (U₂ : Finset (ZMod m₂)) :
    (crtProd U₁ U₂).card = U₁.card * U₂.card := by
  have := hhat_crtProd h U₁ U₂ 0
  simp only [ZMod.cast_zero, mul_zero, hhat_zero] at this
  exact_mod_cast this

/-- L1 (i): `|Spec_{1/(A₁A₂)}(U₁×U₂)| ≥ |Spec_{1/A₁}(U₁)| · |Spec_{1/A₂}(U₂)|`. -/
theorem card_Spec_crtProd (h : m₁.Coprime m₂) (U₁ : Finset (ZMod m₁)) (U₂ : Finset (ZMod m₂))
    {A₁ A₂ : ℝ} (hA₂ : 0 < A₂) :
    (Spec U₁ A₁).card * (Spec U₂ A₂).card ≤ (Spec (crtProd U₁ U₂) (A₁ * A₂)).card := by
  rw [← Finset.card_product]
  let f : ZMod m₁ × ZMod m₂ → ZMod (m₁ * m₂) := fun s =>
    (ZMod.chineseRemainder h).symm ((m₂ : ZMod m₁) * s.1, (m₁ : ZMod m₂) * s.2)
  have hcast : ∀ s, (ZMod.cast (f s) : ZMod m₁) = (m₂ : ZMod m₁) * s.1 ∧
      (ZMod.cast (f s) : ZMod m₂) = (m₁ : ZMod m₂) * s.2 := by
    intro s
    have := crt_apply h (f s)
    rw [RingEquiv.apply_symm_apply] at this
    exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
  have hu₁ : ∀ y : ZMod m₁, (m₂ : ZMod m₁)⁻¹ * ((m₂ : ZMod m₁) * y) = y := by
    intro y
    rw [← mul_assoc, mul_comm ((m₂ : ZMod m₁)⁻¹), ZMod.coe_mul_inv_eq_one m₂ h.symm, one_mul]
  have hu₂ : ∀ y : ZMod m₂, (m₁ : ZMod m₂)⁻¹ * ((m₁ : ZMod m₂) * y) = y := by
    intro y
    rw [← mul_assoc, mul_comm ((m₁ : ZMod m₂)⁻¹), ZMod.coe_mul_inv_eq_one m₁ h, one_mul]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_product] at hs
    rw [Finset.mem_coe]
    simp only [Spec, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [hhat_crtProd h, (hcast s).1, (hcast s).2, hu₁, hu₂, norm_mul, card_crtProd h,
      Nat.cast_mul, mul_div_mul_comm]
    exact mul_le_mul hs.1 hs.2 (by positivity) (norm_nonneg _)
  · intro s _ t _ hst
    have h1 := hcast s
    have h2 := hcast t
    rw [show f s = f t from hst] at h1
    have e1 : (m₂ : ZMod m₁) * s.1 = (m₂ : ZMod m₁) * t.1 := h1.1.symm.trans h2.1
    have e2 : (m₁ : ZMod m₂) * s.2 = (m₁ : ZMod m₂) * t.2 := h1.2.symm.trans h2.2
    ext
    · rw [← hu₁ s.1, e1, hu₁]
    · rw [← hu₂ s.2, e2, hu₂]

/-- For `m₂` even and `x` a unit mod `m₂`: `e((m₂/2) x / m₂) = −1`. -/
lemma stdAddChar_half_mul_unit (hm₂ : Even m₂) {x : ZMod m₂} (hx : IsUnit x) :
    ZMod.stdAddChar (((m₂ / 2 : ℕ) : ZMod m₂) * x) = -1 := by
  obtain ⟨k, hk⟩ := hm₂
  have hk2 : m₂ / 2 = k := by omega
  have hodd : Odd x.val := by
    have hc := (isUnit_iff_coprime_val x).mp hx
    have : x.val.Coprime 2 := Nat.Coprime.coprime_dvd_right ⟨k, by omega⟩ hc
    exact Nat.coprime_two_right.mp this
  obtain ⟨j, hj⟩ := hodd
  have hx' : (((m₂ / 2 : ℕ) : ZMod m₂) * x) = ((k * x.val : ℕ) : ZMod m₂) := by
    rw [hk2]; push_cast [ZMod.natCast_zmod_val]; ring
  have hk0 : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; exact NeZero.ne m₂ (by omega)
    exact_mod_cast this
  rw [hx', ZMod.stdAddChar_apply, ZMod.toCircle_natCast, hj]
  have e : 2 * (Real.pi : ℂ) * I * ((k * (2 * j + 1) : ℕ) : ℂ) / (m₂ : ℂ) =
      (j : ℂ) * (2 * Real.pi * I) + Real.pi * I := by
    rw [hk]; push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
    Complex.exp_pi_mul_I]

/-- L1 (ii) for `m₂` even: `c_{m₂}(m₂/2) = −φ(m₂)`. -/
lemma ramSum_half (hm₂ : Even m₂) : ramSum ((m₂ / 2 : ℕ) : ZMod m₂) = -(Nat.totient m₂ : ℂ) := by
  classical
  unfold ramSum
  have : ∀ x : ZMod m₂, (1 : MulChar (ZMod m₂) ℂ) x *
      ZMod.stdAddChar (((m₂ / 2 : ℕ) : ZMod m₂) * x) = -((1 : MulChar (ZMod m₂) ℂ) x) := by
    intro x
    by_cases hx : IsUnit x
    · rw [stdAddChar_half_mul_unit hm₂ hx]; ring
    · rw [MulChar.map_nonunit _ hx]; ring
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_neg_distrib,
    MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]

/-- L1 (ii): for `m₂` even, `0` and `m₂/2` lie in `Spec_1((ℤ/m₂)ˣ)`, so it has at least 2 points. -/
theorem two_le_card_Spec_units (hm₂ : Even m₂) :
    2 ≤ (Spec ((univ : Finset (ZMod m₂)).filter IsUnit) 1).card := by
  have ht : ((m₂ / 2 : ℕ) : ZMod m₂) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by have := NeZero.ne m₂; omega)] at this
    obtain ⟨k, hk⟩ := hm₂
    have := NeZero.ne m₂
    omega
  have hsub : ({0, ((m₂ / 2 : ℕ) : ZMod m₂)} : Finset (ZMod m₂)) ⊆
      Spec ((univ : Finset (ZMod m₂)).filter IsUnit) 1 := by
    intro b hb
    simp only [Spec, Finset.mem_filter, Finset.mem_univ, true_and, div_one]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [hhat_zero]; simp
    · rw [Finset.mem_singleton.mp hb, hhat_units, ramSum_half hm₂, card_filter_isUnit]
      simp
  rw [← Finset.card_pair (Ne.symm ht)]
  exact Finset.card_le_card hsub

/-- The lifted kernel `U' = {x ∈ (ℤ/m₁m₂)ˣ : χ(x mod m₁) = 1}`. -/
def Ulift (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] : Finset (ZMod (m₁ * m₂)) :=
  crtProd (Ujac m₁) ((univ : Finset (ZMod m₂)).filter IsUnit)

lemma Ulift_eq (x : ZMod (m₁ * m₂)) :
    x ∈ Ulift m₁ m₂ ↔ IsUnit x ∧ jac m₁ (ZMod.cast x) = 1 := by
  simp only [Ulift, crtProd, Ujac, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(isUnit_mul_iff x).mpr ⟨?_, h2⟩, h1⟩
    by_contra hn
    rw [jac_eq_zero_of_not_isUnit hn] at h1
    exact absurd h1 (by norm_num)
  · rintro ⟨h1, h2⟩
    exact ⟨h2, ((isUnit_mul_iff x).mp h1).2⟩

/-- `2 |U'| = φ(m₁m₂)` for the lifted kernel. -/
theorem card_Ulift (h : m₁.Coprime m₂) (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    2 * (Ulift m₁ m₂).card = Nat.totient (m₁ * m₂) := by
  rw [Ulift, card_crtProd h, card_filter_isUnit, ← mul_assoc, card_Ujac hsq hodd h1,
    Nat.totient_mul h]

/-- **Theorem 1.7 (c), index.** `K = 2` for the lifted kernel. -/
theorem Kidx_Ulift (h : m₁.Coprime m₂) (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    Kidx (Ulift m₁ m₂) = 2 := by
  have hc := card_Ulift (m₂ := m₂) h hsq hodd h1
  have hpos : 0 < (Ulift m₁ m₂).card := by
    have : 0 < Nat.totient (m₁ * m₂) :=
      Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (m₁ * m₂)))
    omega
  unfold Kidx
  rw [← hc, div_eq_iff (by exact_mod_cast hpos.ne')]
  push_cast
  ring

/-- **Theorem 1.7 (c), spectrum.** For `m₁ > 1` odd squarefree, `m₂` even with
`gcd(m₁, m₂) = 1`, and every `A ≥ A₀(m₁) = φ(m₁)/(√m₁ − 1)`:
`|Spec_{1/A}(U')| ≥ 2 φ(m₁)`. -/
theorem card_Spec_Ulift (h : m₁.Coprime m₂) (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁)
    (hm₂ : Even m₂) (A : ℝ) (hA : (Nat.totient m₁ : ℝ) / (Real.sqrt m₁ - 1) ≤ A) :
    2 * Nat.totient m₁ ≤ (Spec (Ulift m₁ m₂) A).card := by
  have hprod := card_Spec_crtProd h (Ujac m₁) ((univ : Finset (ZMod m₂)).filter IsUnit)
    (A₁ := A) one_pos
  rw [mul_one] at hprod
  have h₁ := card_Spec_Ujac hsq hodd h1 A hA
  have h₂ := two_le_card_Spec_units hm₂
  calc 2 * Nat.totient m₁ ≤ (Spec (Ujac m₁) A).card *
        (Spec ((univ : Finset (ZMod m₂)).filter IsUnit) 1).card := by
          rw [mul_comm]; exact Nat.mul_le_mul h₁ h₂
    _ ≤ (Spec (Ulift m₁ m₂) A).card := hprod

/-- **Theorem 1.6, finite model ratio** (PROVE.json Q1):
`|Spec_{1/A₀}(U')|/(A₀² K) ≥ (√m₁ − 1)²/φ(m₁)`. -/
theorem ratio_Ulift (h : m₁.Coprime m₂) (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁)
    (hm₂ : Even m₂) :
    (Real.sqrt m₁ - 1) ^ 2 / (Nat.totient m₁ : ℝ) ≤
      ((Spec (Ulift m₁ m₂) ((Nat.totient m₁ : ℝ) / (Real.sqrt m₁ - 1))).card : ℝ) /
        (((Nat.totient m₁ : ℝ) / (Real.sqrt m₁ - 1)) ^ 2 * Kidx (Ulift m₁ m₂)) := by
  have hm1 : (1 : ℝ) < m₁ := by exact_mod_cast h1
  have hφ : (0 : ℝ) < Nat.totient m₁ := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [Kidx_Ulift h hsq hodd h1]
  have hN := card_Spec_Ulift h hsq hodd h1 hm₂ _ le_rfl
  have := ratio_aux (k := 2) hφ (one_lt_sqrt_of_one_lt hm1)
    (N := ((Spec (Ulift m₁ m₂) ((Nat.totient m₁ : ℝ) / (Real.sqrt m₁ - 1))).card : ℝ))
    (by exact_mod_cast hN)
  have e : 2 * (Real.sqrt m₁ - 1) ^ 2 / (2 * (Nat.totient m₁ : ℝ)) =
      (Real.sqrt m₁ - 1) ^ 2 / (Nat.totient m₁ : ℝ) := by
    field_simp
  rw [← e]
  exact this

end lift

/-- Every squarefree `m` with `2 m₁ ∣ m` (`m₁` odd) is `m₁ · m₂` with `m₂ = m/m₁` even and
coprime to `m₁`; hence the `m₁ * m₂` theorems above cover "any squarefree `m` divisible by `2m₁`". -/
theorem decomp_of_squarefree {m m₁ : ℕ} (hsq : Squarefree m) (hd : 2 * m₁ ∣ m) (hodd : Odd m₁) :
    m = m₁ * (m / m₁) ∧ m₁.Coprime (m / m₁) ∧ Even (m / m₁) := by
  have hd1 : m₁ ∣ m := dvd_trans (dvd_mul_left m₁ 2) hd
  have he : m = m₁ * (m / m₁) := (Nat.mul_div_cancel' hd1).symm
  refine ⟨he, ?_, ?_⟩
  · rw [he] at hsq
    exact Nat.coprime_of_squarefree_mul hsq
  · have h2 : 2 ∣ m₁ * (m / m₁) := he ▸ dvd_trans (dvd_mul_right 2 m₁) hd
    have hc : Nat.Coprime 2 m₁ := Nat.coprime_two_left.mpr hodd
    exact even_iff_two_dvd.mpr (hc.dvd_of_dvd_mul_left h2)

end

end PaperA.GaussFlat

#print axioms PaperA.GaussFlat.hhat_Uquad
#print axioms PaperA.GaussFlat.normSq_gauss
#print axioms PaperA.GaussFlat.card_Uquad
#print axioms PaperA.GaussFlat.norm_hhat_Uquad_ge
#print axioms PaperA.GaussFlat.card_Spec_Uquad
#print axioms PaperA.GaussFlat.Kidx_Uquad
#print axioms PaperA.GaussFlat.ratio_Uquad
#print axioms PaperA.GaussFlat.sum_crt
#print axioms PaperA.GaussFlat.norm_ramSum
#print axioms PaperA.GaussFlat.norm_Gj
#print axioms PaperA.GaussFlat.card_Ujac
#print axioms PaperA.GaussFlat.Kidx_Ujac
#print axioms PaperA.GaussFlat.norm_hhat_Ujac_ge
#print axioms PaperA.GaussFlat.card_Spec_Ujac
#print axioms PaperA.GaussFlat.ratio_Ujac
#print axioms PaperA.GaussFlat.hhat_crtProd
#print axioms PaperA.GaussFlat.card_Spec_crtProd
#print axioms PaperA.GaussFlat.two_le_card_Spec_units
#print axioms PaperA.GaussFlat.Kidx_Ulift
#print axioms PaperA.GaussFlat.card_Spec_Ulift
#print axioms PaperA.GaussFlat.ratio_Ulift
#print axioms PaperA.GaussFlat.decomp_of_squarefree

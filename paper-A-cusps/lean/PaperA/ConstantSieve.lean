import PaperA.Hypotheses

/-!
# Paper A — the sieve-weight side of Theorem 1.3 (`s4-constant.tex`, §4.2 and §4.4)

Ramaré's enveloping sieve with an unsifted part, case `τ = 1` (`subsec:const-sieve`), its
weights `w_q`, the exponent `η(z₀)`, the facts (F), (C) and the dyadic off-diagonal lemma
(`subsec:const-dyadic`), packaged as the interface `PaperA.Interface.SieveMajorantPackage`
used by `ConstantMain.lean`.

**Everything in this file is unconditional**: no literature hypothesis (`PaperA.Hyp.*`) and no
interface hypothesis is used by the main results.  The van Lint–Richert inequality
(`lem:const-weights` (v)), which `PLAN.md` allowed as the interface argument `H_Classical_vLR`,
is proved here (`vanLint_richert`); so `sieveMajorantPackage` has **no** `H_Classical_vLR`
argument.  The conditional variants `sieveMajorantPackage_of_vLR` and `G_ge_of_vLR` (taking
`H_Classical_vLR`) are kept for the integration recipe of `PLAN.md`.

## Definitions (exactly those of `PLAN.md` §4.6)

`G z z0 = G(z; z₀) = Shared.Gsv 1 z z0`; `lam z z0 d = λ_d`; `beta z z0 n = β(n)`;
`w z z0 q = w_q` (the double sum `eq:const-wq`); `Qset z z0 = 𝒬(z₀, z)`;
`ramanujanC q n = c_q(n)`; `etaF x = F(x)`; `eta z0 = η(z₀) = sup_{p ≥ z₀} F(p)`.
For `lem:const-Ra31`: `phi2 m = φ₂(m) = ∏_{p∣m}(p−2)`; `xi q y = ξ_q(y)` (the ordered
factorisations `q = q₁q₂q₃` are enumerated as `q₃ ∣ q`, `q₁ ∣ q/q₃`, `q₂ = q/q₃/q₁`);
`Gbracket z z0 q = G_{[q]}` (the weight `μ²(ℓ)` is the `Squarefree ℓ` filter, as in
`Shared.Gsv`).  Auxiliary: `Uset z z0` (primes `≤ z²` coprime to `P(z₀)`), `yS A = ∏_{p∈A} 1/(p−1)`,
`ell` (local factors), `arcSet` (the fractions counted in `lem:const-dyadic`).

## Main results

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `lam_support` | `λ_d ≠ 0 → 1 ≤ d ≤ z`, `d` squarefree, `(d, P(z₀)) = 1` | §4.2 (after `eq:const-lambda`) | none |
| `w_eq_zero_of_not_mem` | `w_q = 0` for `q ∉ 𝒬` | §4.2 (after `eq:const-wq`) | `1 ≤ q` |
| `indicator_eq_sum_ramanujanC` | `d·1_{d∣n} = ∑_{q∣d} c_q(n)` | `lem:prelim-ramanujan` (iv) | `1 ≤ d` |
| `beta_expansion` | `β(n) = ∑_{q∈𝒬} w_q c_q(n)` for all `n ∈ ℤ` | `eq:const-beta` | none |
| `master_formula` | `G² w_q = ∑_{L,B₁,B₂} 1_{…} y(L) y(B₁) y(B₂) ∏_{p∣q} ℓ_p` (subset form of Ramaré's closed form) | proof of `lem:const-Ra31` | `1 ≤ z`, `q ∈ 𝒬` |
| `w_closed_form` | `w_q = μ(q)/(φ(q) G) · G_{[q]}/G` | `lem:const-Ra31` ([Ra26, Lemma 3.1], `τ = 1`) | `1 ≤ z`, `q ∈ 𝒬` |
| `etaF_pos`, `etaF_antitone` | `F > 0` and `F` non-increasing on `(2, ∞)` | `lem:const-eta` (a) | none |
| `eta_eq_etaF_least_prime` | `η(z₀) = F(p*)`, `p*` the least prime `≥ z₀` | `lem:const-eta` (a) | `3 ≤ z₀` |
| `eta_antitone` | `η` is non-increasing | `lem:const-eta` (a) | none |
| `eta_le` | `η(z₀) ≤ log 3.19 / log z₀` and `η(z₀) ≤ 0.4838` | `lem:const-eta` (b) | `8 ≤ z₀` |
| `eta_mul_log_le` | `η(z₀) log z₀ ≤ 1.161` | `lem:const-eta` (b) | `8 ≤ z₀` |
| `eta_tendsto_zero` | `η(z₀) → 0` | `lem:const-eta` (b) | none |
| `prime_bound_eta` | `(3p−4)/(p−1)² ≤ p^{−1+η(z₀)}` for primes `p ≥ z₀` | `lem:const-eta` (c) | `3 ≤ z₀` |
| `w_one` | `w₁ = 1/G` | `lem:const-weights` (i) | `1 ≤ z` |
| `beta_nonneg`, `beta_prime` | `β ≥ 0`; `β(p) = 1` for primes `p > z` | `lem:const-weights` (i) | `1 ≤ z` (for `beta_prime`) |
| `G_sq_w_prime`, `Gp_le_G` | `G² w_p = −p/(p−1)² G_p(z/p)`; `(p/(p−1)) G_p(z/p) ≤ G` | proof of `lem:const-weights` (ii) | `1 ≤ z` |
| `w_prime_bounds` | `−1/(p−1) ≤ G w_p ≤ 0` for primes `p ∈ 𝒬` | `lem:const-weights` (ii) ([Ra26, Lemma 5.1]) | `1 ≤ z` |
| `abs_Gw_le_prod` | `|G w_q| ≤ ∏_{p∣q} (3p−4)/(p−1)²` | `lem:const-weights` (iii) | `1 ≤ z` |
| `abs_Gw_le_rpow` | `|G w_q| ≤ q^{−1+η(z₀)}` | `lem:const-weights` (iii) | `1 ≤ z`, `3 ≤ z₀` |
| `abs_Gw_le_inv` | `|G w_q| ≤ 1/(z₀−1)` for `q > 1` | `lem:const-weights` (iv) | `1 ≤ z`, `8 ≤ z₀` |
| `vanLint_richert`, `G_ge` | `V(z₀) H(z) ≤ G(z; z₀)` | `lem:const-weights` (v) | `2 ≤ z₀`, `1 ≤ z` |
| `log_le_Hharm`, `G_ge_log` | `log z ≤ H(z)`; `V(z₀) log z ≤ V(z₀) H(z) ≤ G` | `lem:const-weights` (v) | `2 ≤ z₀`, `1 ≤ z` |
| `farey_spacing` | distinct reduced `a/D ≠ a'/D'` have `‖a/D − a'/D'‖ ≥ 1/(DD')` | §4.4, fact (F) | none |
| `card_in_arc` | points pairwise `≥ σ` apart in an arc of length `ℓ`: `#< 1 + ℓ/σ` | §4.4, fact (C) | `σ > 0`, `ℓ ≥ 0` |
| `dyadic` | `∑_{q∈𝒬,q>1} ∑_{r∣M} |G w_q|/φ(r) · #{…} ≤ 1/(z₀−1) + E` (general `M ∣ P(z₀)`) | `lem:const-dyadic` | `8 ≤ z₀`, `1 ≤ z`, `M ∣ P(z₀)`, `0 < δ' ≤ 1/2`, `1 ≤ Q₁`, `2δ'(MQ₁)² ≤ 1` |
| `dyadic_one` | the case `M = 1`, in the form of the interface | `lem:const-dyadic`, `M = 1` | as above |
| `sieveMajorantPackage` | `∀ z₀ z, 8 ≤ z₀ → 1 ≤ z → Interface.SieveMajorantPackage z₀ z` | interface for `prop:const-explicit` | none |
| `xi_eq_of_le`, `abs_xi_le` | `ξ_q(y) = q/φ(q)` for `y ≥ q`; `|ξ_q(y)| ≤ ∏_{p∣q}(3p−4)/(p−1)` | [Ra26, (3.6)] = `eq:prelim-xi` (stretch) | `q` squarefree |
| `ramare_lemma41` | `G(z/q) ≤ (q/φ(q)) G_q(z/q) ≤ G(z)` | [Ra26, Lemma 4.1], `τ = 1` (`rem:const-Ramare-lemmas`, stretch) | `1 ≤ z`, `q ≥ 1` squarefree, `(q, P(z₀)) = 1` |

## Deviations from the paper (all named here)

* The paper's standing assumption `z ≥ 1` of `lem:const-weights` appears as the explicit
  hypothesis `1 ≤ z` (in `PLAN.md` some signatures left it implicit).  No hypothesis on `z₀` is
  needed in (i)–(iii) (the paper assumes `z₀ ≥ 2`), so these statements are slightly stronger.
* `lem:const-eta` (a): we prove that `F` is positive and **non-increasing** on `(2, ∞)`
  (`etaF_pos`, `etaF_antitone`); strict monotonicity, which is not used, is not formalized.
* `lem:const-eta` (b): the strict bound `η(z₀) < 1.161/log z₀` is stated as
  `η(z₀) · log z₀ ≤ 1.161`; the value `η(8) = log 3.19 / log 11 = 0.48376…` is used only through
  `η(z₀) ≤ log 3.19 / log 11 ≤ 164/339 ≤ 0.4838` (certificate `3.19³³⁹ ≤ 11¹⁶⁴`).
* `card_in_arc` (fact (C)) is stated for an indexed finite family of real representatives with
  pairwise distance `≥ σ` in `ℝ/ℤ`; it needs only `ℓ ≥ 0` (the paper assumes `0 < ℓ ≤ 1`).
  `farey_spacing` (fact (F)) gives `1/(DD')`, which implies the paper's `D⁻²`.
* `ramare_lemma41` is proved for all squarefree `q ≥ 1` coprime to `P(z₀)` (no restriction
  `q ≤ z²`).
* Not formalized: the comparisons with [Ra26, Lemmas 4.2, 4.4, 5.2–5.4] in
  `rem:const-Ramare-lemmas` (the paper does not use them).

## Method

All identities for `w_q` are proved through one combinatorial normal form: every `d` in the
support of `λ` and every `q ∈ 𝒬` is `∏_{p∈D} p` for a set `D` of primes in `Uset z z0`, the sums
over `d ≤ z` become sums over subsets (`sum_sqfree_eq_sum_powerset`), `λ_d` takes Selberg's
diagonal form (`lam_prod_eq`), and the coefficient sum
`∑_{D₁ ⊆ A₁, D₂ ⊆ A₂, Q ⊆ D₁ ∪ D₂} (−1)^{|D₁|+|D₂|} ∏_{D₁∩D₂} p` factors over primes
(`coeff_sum_eq_prod`, via `sum_powerset_prod_ite₂`).  This gives `master_formula`, from which
(i)–(iv), `lem:const-Ra31` and `(3.6)` follow.
-/

namespace PaperA

namespace ConstantSieve

open Finset

noncomputable section

/-! ## Definitions -/

/-- `G = G(z; z₀)`. -/
def G (z z0 : ℝ) : ℝ := Shared.Gsv 1 z z0

/-- `λ_d` (`eq:const-lambda`, `τ = 1`). -/
def lam (z z0 : ℝ) (d : ℕ) : ℝ :=
  if Nat.Coprime d (Shared.primorialBelow z0) then
    (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / Nat.totient d) *
      Shared.Gsv d (z / d) z0 / G z z0
  else 0

/-- `β(n) = (∑_{d ∣ n} λ_d)²`. -/
def beta (z z0 : ℝ) (n : ℤ) : ℝ :=
  (∑ d ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ n), lam z z0 d) ^ 2

/-- `w_q` (`eq:const-wq`). -/
def w (z z0 : ℝ) (q : ℕ) : ℝ :=
  ∑ d₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ d₂ ∈ Finset.Icc 1 ⌊z⌋₊,
    if q ∣ Nat.lcm d₁ d₂ then lam z z0 d₁ * lam z z0 d₂ / Nat.lcm d₁ d₂ else 0

/-- `𝒬(z₀, z)`. -/
def Qset (z z0 : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊z ^ 2⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q (Shared.primorialBelow z0))

/-- The Ramanujan sum `c_q(n)`. -/
def ramanujanC (q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), eC ((a : ℝ) * n / q)

/-- `F(x) = log(x(3x−4)/(x−1)²)/log x`. -/
def etaF (x : ℝ) : ℝ := Real.log (x * (3 * x - 4) / (x - 1) ^ 2) / Real.log x

/-- `η(z₀) = max_{p ≥ z₀} F(p)` (`def:const-eta`). -/
def eta (z0 : ℝ) : ℝ := sSup ((fun p : ℕ => etaF p) '' {p : ℕ | p.Prime ∧ z0 ≤ p})

/-! ## Products of finite sets of primes -/

section PrimeSets

variable {s t : Finset ℕ}

lemma prod_primes_pos (hs : ∀ p ∈ s, p.Prime) : 0 < ∏ p ∈ s, p :=
  Finset.prod_pos fun p hp => (hs p hp).pos

lemma prod_primes_ne_zero (hs : ∀ p ∈ s, p.Prime) : ∏ p ∈ s, p ≠ 0 :=
  (prod_primes_pos hs).ne'

lemma squarefree_prod_primes (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
  rwa [Nat.primeFactors_prod hs] at h

lemma prod_primes_dvd_iff (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ s, p) ∣ (∏ p ∈ t, p) ↔ s ⊆ t := by
  constructor
  · intro h
    have := Nat.primeFactors_mono h (prod_primes_ne_zero ht)
    rwa [Nat.primeFactors_prod hs, Nat.primeFactors_prod ht] at this
  · intro h
    exact Finset.prod_dvd_prod_of_subset _ _ _ h

lemma moebius_prod_primes (hs : ∀ p ∈ s, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1) ^ s.card := by
  rw [ArithmeticFunction.IsMultiplicative.map_prod_of_prime
    ArithmeticFunction.isMultiplicative_moebius s hs]
  rw [Finset.prod_congr rfl (fun p hp => ArithmeticFunction.moebius_apply_prime (hs p hp))]
  simp

lemma totient_prod_primes (hs : ∀ p ∈ s, p.Prime) :
    ((Nat.totient (∏ p ∈ s, p) : ℕ) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hpa (hs' p hp)).2 (fun h => ha (h ▸ hp))
    rw [Nat.totient_mul hcop, Nat.cast_mul, ih hs', Nat.totient_prime hpa,
      Nat.cast_sub hpa.one_le]
    simp

lemma lcm_prod_primes (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) :
    Nat.lcm (∏ p ∈ s, p) (∏ p ∈ t, p) = ∏ p ∈ s ∪ t, p := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)
  · apply Finset.prod_primes_dvd
    · intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact (hs p h).prime
      · exact (ht p h).prime
    · intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact (Finset.dvd_prod_of_mem _ h).trans (Nat.dvd_lcm_left _ _)
      · exact (Finset.dvd_prod_of_mem _ h).trans (Nat.dvd_lcm_right _ _)

/-- Transfer: a sum over squarefree `ℓ ≤ Y` whose prime factors lie in `W` is a sum over subsets
of `W`. -/
lemma sum_sqfree_eq_sum_powerset {R : Type*} [AddCommMonoid R] (W : Finset ℕ)
    (hW : ∀ p ∈ W, p.Prime) (Y : ℝ) (f : ℕ → R) :
    ∑ ℓ ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun ℓ => Squarefree ℓ ∧ ℓ.primeFactors ⊆ W), f ℓ =
      ∑ L ∈ W.powerset, if ((∏ p ∈ L, p : ℕ) : ℝ) ≤ Y then f (∏ p ∈ L, p) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun ℓ => ℓ.primeFactors) (fun L => ∏ p ∈ L, p) ?_ ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hℓ.2.2, ?_⟩
    rw [Nat.prod_primeFactors_of_squarefree hℓ.2.1]
    have h1 : (ℓ : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hℓ.1.2
    have hY : 0 ≤ Y := by
      by_contra hY
      push Not at hY
      rw [Nat.floor_of_nonpos hY.le, Nat.cast_zero] at h1
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.1.1
      linarith
    exact h1.trans (Nat.floor_le hY)
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_powerset] at hL
    have hLp : ∀ p ∈ L, p.Prime := fun p hp => hW p (hL.1 hp)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨prod_primes_pos hLp, ?_⟩, squarefree_prod_primes hLp, ?_⟩
    · exact Nat.le_floor hL.2
    · rw [Nat.primeFactors_prod hLp]; exact hL.1
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ
    exact Nat.prod_primeFactors_of_squarefree hℓ.2.1
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_powerset] at hL
    exact Nat.primeFactors_prod fun p hp => hW p (hL.1 hp)
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ
    rw [Nat.prod_primeFactors_of_squarefree hℓ.2.1]

end PrimeSets



section Powerset

variable {R : Type*} [CommRing R]

/-- One-subset expansion of a product. -/
lemma sum_powerset_prod_ite (V : Finset ℕ) (a b : ℕ → R) :
    ∑ B ∈ V.powerset, ∏ p ∈ V, (if p ∈ B then a p else b p) = ∏ p ∈ V, (a p + b p) := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert x V hx ih =>
    rw [Finset.sum_powerset_insert hx, Finset.prod_insert hx]
    have h1 : ∀ B ∈ V.powerset, ∏ p ∈ insert x V, (if p ∈ B then a p else b p) =
        b x * ∏ p ∈ V, (if p ∈ B then a p else b p) := by
      intro B hB
      rw [Finset.prod_insert hx]
      have : x ∉ B := fun h => hx (Finset.mem_powerset.1 hB h)
      simp [this]
    have h2 : ∀ B ∈ V.powerset, ∏ p ∈ insert x V, (if p ∈ insert x B then a p else b p) =
        a x * ∏ p ∈ V, (if p ∈ B then a p else b p) := by
      intro B hB
      rw [Finset.prod_insert hx]
      simp only [Finset.mem_insert, true_or, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have : p ≠ x := fun h => hx (h ▸ hp)
      simp [this]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

/-- Two-subset expansion of a product. -/
lemma sum_powerset_prod_ite₂ (V : Finset ℕ) (a b c d : ℕ → R) :
    ∑ B₁ ∈ V.powerset, ∑ B₂ ∈ V.powerset, ∏ p ∈ V,
      (if p ∈ B₁ then (if p ∈ B₂ then a p else b p) else (if p ∈ B₂ then c p else d p)) =
      ∏ p ∈ V, (a p + b p + c p + d p) := by
  have h : ∀ B₁ ∈ V.powerset, ∑ B₂ ∈ V.powerset, ∏ p ∈ V,
      (if p ∈ B₁ then (if p ∈ B₂ then a p else b p) else (if p ∈ B₂ then c p else d p)) =
      ∏ p ∈ V, (if p ∈ B₁ then a p + b p else c p + d p) := by
    intro B₁ _
    have e1 : ∏ p ∈ V, (if p ∈ B₁ then a p + b p else c p + d p) =
        ∏ p ∈ V, ((if p ∈ B₁ then a p else c p) + (if p ∈ B₁ then b p else d p)) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      split_ifs <;> rfl
    rw [e1, ← sum_powerset_prod_ite]
    refine Finset.sum_congr rfl fun B₂ _ => Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h, sum_powerset_prod_ite]
  refine Finset.prod_congr rfl fun p _ => ?_
  ring

/-- Splitting the subsets of `U` along `D ⊆ U`. -/
lemma sum_powerset_split {M : Type*} [AddCommMonoid M] (U D : Finset ℕ) (hD : D ⊆ U)
    (f : Finset ℕ → M) :
    ∑ A ∈ U.powerset, f A = ∑ L ∈ (U \ D).powerset, ∑ B ∈ D.powerset, f (L ∪ B) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun A => (A \ D, A ∩ D)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_product, Finset.mem_powerset] at hA ⊢
    exact ⟨Finset.sdiff_subset_sdiff hA le_rfl, Finset.inter_subset_right⟩
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset (hx.1.trans Finset.sdiff_subset) (hx.2.trans hD)
  · intro A _
    exact Finset.sdiff_union_inter A D
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    obtain ⟨L, B⟩ := x
    simp only at hx ⊢
    have hLD : Disjoint L D := Finset.disjoint_of_subset_left hx.1 Finset.sdiff_disjoint
    ext1
    · simp only
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hLD,
        Finset.sdiff_eq_empty_iff_subset.2 hx.2, Finset.union_empty]
    · simp only
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hLD,
        Finset.empty_union, Finset.inter_eq_left.2 hx.2]
  · intro A _
    simp only
    rw [Finset.sdiff_union_inter]

/-- Sum over the supersets of `D` inside `U`. -/
lemma sum_powerset_supset {M : Type*} [AddCommMonoid M] (U D : Finset ℕ) (hD : D ⊆ U)
    (f : Finset ℕ → M) :
    ∑ A ∈ U.powerset, (if D ⊆ A then f A else 0) = ∑ L ∈ (U \ D).powerset, f (L ∪ D) := by
  rw [sum_powerset_split U D hD]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hLD : Disjoint L D :=
    Finset.disjoint_of_subset_left (Finset.mem_powerset.1 hL) Finset.sdiff_disjoint
  have : ∀ B ∈ D.powerset, (if D ⊆ L ∪ B then f (L ∪ B) else 0) =
      if B = D then f (L ∪ D) else 0 := by
    intro B hB
    have hBD := Finset.mem_powerset.1 hB
    by_cases h : B = D
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hsub
      apply h
      apply Finset.Subset.antisymm hBD
      intro x hx
      rcases Finset.mem_union.1 (hsub hx) with h1 | h1
      · exact absurd hx (Finset.disjoint_left.1 hLD h1)
      · exact h1
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp

end Powerset

/-! ## The set of sieving primes and the subset form of `G`, `λ_d`, `w_q` -/

section Universe

variable {z z0 : ℝ}

/-- The primes `p ≤ z²` coprime to `P(z₀)` (i.e. `p ≥ z₀`).  Every `d ≤ z` in the support of
`λ` and every `q ∈ 𝒬(z₀, z)` is a product of a subset of `Uset z z0`. -/
def Uset (z z0 : ℝ) : Finset ℕ :=
  (Finset.range (⌊z ^ 2⌋₊ + 1)).filter
    (fun p => p.Prime ∧ Nat.Coprime p (Shared.primorialBelow z0))

lemma mem_Uset {p : ℕ} :
    p ∈ Uset z z0 ↔ p ≤ ⌊z ^ 2⌋₊ ∧ p.Prime ∧ Nat.Coprime p (Shared.primorialBelow z0) := by
  simp [Uset]

lemma prime_of_mem_Uset {p : ℕ} (h : p ∈ Uset z z0) : p.Prime := (mem_Uset.1 h).2.1

lemma primorialBelow_pos (z0 : ℝ) : 0 < Shared.primorialBelow z0 :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.1 hp).2.pos

/-- `y(A) = ∏_{p ∈ A} 1/(p − 1) = 1/φ(∏_{p∈A} p)`. -/
def yS (A : Finset ℕ) : ℝ := ∏ p ∈ A, ((p : ℝ) - 1)⁻¹

lemma floor_le_floor_sq (hz : 1 ≤ z) : ⌊z⌋₊ ≤ ⌊z ^ 2⌋₊ := Nat.floor_le_floor (by nlinarith)

lemma coprime_iff_primeFactors_subset (hz : 1 ≤ z) {D : Finset ℕ} (hD : D ⊆ Uset z z0)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓz : ℓ ≤ ⌊z⌋₊) :
    Nat.Coprime ℓ ((∏ p ∈ D, p) * Shared.primorialBelow z0) ↔
      ℓ.primeFactors ⊆ Uset z z0 \ D := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => prime_of_mem_Uset (hD hp)
  constructor
  · intro h p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hcop := Nat.Coprime.coprime_dvd_left hpd h
    rw [Finset.mem_sdiff, mem_Uset]
    refine ⟨⟨?_, hpp, Nat.Coprime.coprime_mul_left_right hcop⟩, ?_⟩
    · exact (Nat.le_of_dvd (by omega) hpd).trans (hℓz.trans (floor_le_floor_sq hz))
    · intro hpD
      have h1 : Nat.Coprime p (∏ p ∈ D, p) := Nat.Coprime.coprime_mul_right_right hcop
      have := Nat.Coprime.eq_one_of_dvd h1 (Finset.dvd_prod_of_mem _ hpD)
      exact hpp.one_lt.ne' this
  · intro h
    have hne : (∏ p ∈ D, p) * Shared.primorialBelow z0 ≠ 0 :=
      Nat.mul_ne_zero (prod_primes_ne_zero hDp) (primorialBelow_pos z0).ne'
    rw [← Nat.disjoint_primeFactors (by omega) hne,
      Nat.primeFactors_mul (prod_primes_ne_zero hDp) (primorialBelow_pos z0).ne',
      Nat.primeFactors_prod hDp, Finset.disjoint_left]
    intro p hp hp2
    have h1 := h hp
    rw [Finset.mem_sdiff, mem_Uset] at h1
    rcases Finset.mem_union.1 hp2 with h2 | h2
    · exact h1.2 h2
    · have := Nat.Coprime.eq_one_of_dvd h1.1.2.2 (Nat.dvd_of_mem_primeFactors h2)
      exact h1.1.2.1.one_lt.ne' this

lemma inv_totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (1 : ℝ) / (Nat.totient (∏ p ∈ s, p) : ℝ) = yS s := by
  rw [totient_prod_primes hs, yS, one_div, Finset.prod_inv_distrib]

/-- `G_d(Y; z₀)` for `d = ∏_{p∈D} p`, `Y ≤ z`, as a sum over subsets of `Uset \ D`. -/
lemma Gsv_eq_sum (hz : 1 ≤ z) {D : Finset ℕ} (hD : D ⊆ Uset z z0) {Y : ℝ} (hY : Y ≤ z) :
    Shared.Gsv (∏ p ∈ D, p) Y z0 =
      ∑ L ∈ (Uset z z0 \ D).powerset, if ∏ p ∈ L, (p : ℝ) ≤ Y then yS L else 0 := by
  unfold Shared.Gsv
  have hfl : ⌊Y⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor hY
  rw [Finset.filter_congr (q := fun ℓ => Squarefree ℓ ∧ ℓ.primeFactors ⊆ Uset z z0 \ D)]
  · rw [sum_sqfree_eq_sum_powerset]
    · refine Finset.sum_congr rfl fun L hL => ?_
      have hLp : ∀ p ∈ L, p.Prime := fun p hp =>
        prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hp))
      rw [inv_totient_prod_primes hLp]
      push_cast
      rfl
    · intro p hp
      exact prime_of_mem_Uset (Finset.sdiff_subset hp)
  · intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    rw [coprime_iff_primeFactors_subset hz hD hℓ.1 (hℓ.2.trans hfl)]

lemma G_eq_sum (hz : 1 ≤ z) :
    G z z0 = ∑ A ∈ (Uset z z0).powerset, if ∏ p ∈ A, (p : ℝ) ≤ z then yS A else 0 := by
  have h := Gsv_eq_sum (z0 := z0) hz (D := ∅) (Finset.empty_subset _) (le_refl z)
  simp only [Finset.prod_empty, Finset.sdiff_empty] at h
  exact h

lemma yS_nonneg {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) : 0 ≤ yS A :=
  Finset.prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hA p hp).two_le
    exact inv_nonneg.2 (by linarith)

lemma yS_union {A B : Finset ℕ} (h : Disjoint A B) : yS (A ∪ B) = yS A * yS B := by
  rw [yS, Finset.prod_union h]; rfl

lemma one_le_G (hz : 1 ≤ z) : 1 ≤ G z z0 := by
  rw [G_eq_sum hz]
  have h0 : (∅ : Finset ℕ) ∈ (Uset z z0).powerset := Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ h0]
  have : (if ∏ p ∈ (∅ : Finset ℕ), (p : ℝ) ≤ z then yS ∅ else 0) = 1 := by
    simp [yS, hz]
  rw [this]
  have : 0 ≤ ∑ A ∈ (Uset z z0).powerset.erase ∅,
      (if ∏ p ∈ A, (p : ℝ) ≤ z then yS A else 0) := by
    refine Finset.sum_nonneg fun A hA => ?_
    have hA' := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hA)
    split_ifs
    · exact yS_nonneg fun p hp => prime_of_mem_Uset (hA' hp)
    · exact le_rfl
  linarith

lemma G_pos (hz : 1 ≤ z) : 0 < G z z0 := lt_of_lt_of_le one_pos (one_le_G hz)

/-- `Γ(D) = ∑_{D ⊆ A ⊆ U, ∏A ≤ z} y(A)`. -/
def Gam (z z0 : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ A ∈ (Uset z z0).powerset, if D ⊆ A then (if ∏ p ∈ A, (p : ℝ) ≤ z then yS A else 0) else 0

/-- `λ_d` for `d = ∏_{p∈D} p` (Selberg's diagonal form). -/
lemma lam_prod_eq (hz : 1 ≤ z) {D : Finset ℕ} (hD : D ⊆ Uset z z0) :
    lam z z0 (∏ p ∈ D, p) =
      (-1) ^ D.card * (∏ p ∈ D, (p : ℝ)) * Gam z z0 D / G z z0 := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => prime_of_mem_Uset (hD hp)
  have hcop : Nat.Coprime (∏ p ∈ D, p) (Shared.primorialBelow z0) :=
    Nat.Coprime.prod_left fun p hp => (mem_Uset.1 (hD hp)).2.2
  have hpos : (0 : ℝ) < ∏ p ∈ D, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hDp p hp).pos
  have hd1 : (1 : ℝ) ≤ ∏ p ∈ D, (p : ℝ) := by
    have h := prod_primes_pos hDp
    have h' : (1 : ℝ) ≤ ((∏ p ∈ D, p : ℕ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hzd : z / (∏ p ∈ D, (p : ℝ)) ≤ z := by
    rw [div_le_iff₀ hpos]; nlinarith
  unfold lam
  rw [ite_eq_left hcop, moebius_prod_primes hDp]
  push_cast
  rw [totient_prod_primes hDp]
  have hG := Gsv_eq_sum (z0 := z0) hz hD hzd
  rw [hG]
  have key : yS D * (∑ L ∈ (Uset z z0 \ D).powerset,
      if ∏ p ∈ L, (p : ℝ) ≤ z / ∏ p ∈ D, (p : ℝ) then yS L else 0) =
      ∑ L ∈ (Uset z z0 \ D).powerset,
        (if ∏ p ∈ L ∪ D, (p : ℝ) ≤ z then yS (L ∪ D) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hLD : Disjoint L D :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.1 hL) Finset.sdiff_disjoint
    rw [Finset.prod_union hLD, yS_union hLD]
    simp only [le_div_iff₀ hpos]
    split_ifs <;> ring
  have hphi : (∏ p ∈ D, (p : ℝ)) / ∏ p ∈ D, ((p : ℝ) - 1) = (∏ p ∈ D, (p : ℝ)) * yS D := by
    rw [yS, Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [Gam, sum_powerset_supset _ _ hD, ← key, hphi]
  ring

end Universe
/-! ## Support of `λ`, and `w_q` as a sum over subsets -/

section Support

variable {z z0 : ℝ}

/-- `λ_d ≠ 0` only for squarefree `1 ≤ d ≤ z` coprime to `P(z₀)`. -/
theorem lam_support {d : ℕ} (h : lam z z0 d ≠ 0) :
    1 ≤ d ∧ (d : ℝ) ≤ z ∧ Squarefree d ∧ Nat.Coprime d (Shared.primorialBelow z0) := by
  unfold lam at h
  split_ifs at h with hcop
  · have hd0 : d ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨Nat.one_le_iff_ne_zero.2 hd0, ?_, ?_, hcop⟩
    · by_contra hdz
      push Not at hdz
      apply h
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hfl : ⌊z / (d : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 ((div_lt_one hdpos).2 hdz)
      have : Shared.Gsv d (z / d) z0 = 0 := by
        unfold Shared.Gsv
        rw [hfl]
        simp
      rw [this]
      simp
    · by_contra hsq
      apply h
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  · exact absurd rfl h

/-- Transfer of a sum over `d ≤ z` supported on squarefree `d` coprime to `P(z₀)`. -/
lemma sum_Icc_eq_sum_Uset (hz : 1 ≤ z) (F : ℕ → ℝ)
    (hF : ∀ d, F d ≠ 0 → (d : ℝ) ≤ z ∧ Squarefree d ∧
      Nat.Coprime d (Shared.primorialBelow z0)) :
    ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, F d = ∑ D ∈ (Uset z z0).powerset, F (∏ p ∈ D, p) := by
  rw [← Finset.sum_filter_of_ne (p := fun d => Squarefree d ∧ d.primeFactors ⊆ Uset z z0)]
  · rw [sum_sqfree_eq_sum_powerset _ (fun p hp => prime_of_mem_Uset hp)]
    refine Finset.sum_congr rfl fun D _ => ?_
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hF _ (Ne.symm hne)).1
  · intro d hd hne
    obtain ⟨_, hsq, hcop⟩ := hF d hne
    rw [Finset.mem_Icc] at hd
    refine ⟨hsq, fun p hp => ?_⟩
    rw [mem_Uset]
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨?_, Nat.prime_of_mem_primeFactors hp, Nat.Coprime.coprime_dvd_left hpd hcop⟩
    exact (Nat.le_of_dvd (by omega) hpd).trans (hd.2.trans (floor_le_floor_sq hz))

lemma lam_ne_zero_props {d : ℕ} (h : lam z z0 d ≠ 0) :
    (d : ℝ) ≤ z ∧ Squarefree d ∧ Nat.Coprime d (Shared.primorialBelow z0) :=
  (lam_support h).2

lemma mem_Qset {q : ℕ} : q ∈ Qset z z0 ↔
    (1 ≤ q ∧ q ≤ ⌊z ^ 2⌋₊) ∧ Squarefree q ∧ Nat.Coprime q (Shared.primorialBelow z0) := by
  simp [Qset]

lemma primeFactors_subset_Uset {q : ℕ} (hq : q ∈ Qset z z0) : q.primeFactors ⊆ Uset z z0 := by
  rw [mem_Qset] at hq
  intro p hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  rw [mem_Uset]
  exact ⟨(Nat.le_of_dvd (by omega) hpd).trans hq.1.2, Nat.prime_of_mem_primeFactors hp,
    Nat.Coprime.coprime_dvd_left hpd hq.2.2⟩

/-- `w_q` as a double sum over subsets of `Uset`. -/
lemma w_eq_sum_subsets (hz : 1 ≤ z) {q : ℕ} (hq : q ∈ Qset z z0) :
    w z z0 q = ∑ D₁ ∈ (Uset z z0).powerset, ∑ D₂ ∈ (Uset z z0).powerset,
      if q.primeFactors ⊆ D₁ ∪ D₂ then
        lam z z0 (∏ p ∈ D₁, p) * lam z z0 (∏ p ∈ D₂, p) / ∏ p ∈ D₁ ∪ D₂, (p : ℝ) else 0 := by
  have hsq : Squarefree q := (mem_Qset.1 hq).2.1
  unfold w
  rw [sum_Icc_eq_sum_Uset hz]
  · refine Finset.sum_congr rfl fun D₁ hD₁ => ?_
    rw [sum_Icc_eq_sum_Uset hz]
    · refine Finset.sum_congr rfl fun D₂ hD₂ => ?_
      have h1 : ∀ p ∈ D₁, p.Prime := fun p hp =>
        prime_of_mem_Uset (Finset.mem_powerset.1 hD₁ hp)
      have h2 : ∀ p ∈ D₂, p.Prime := fun p hp =>
        prime_of_mem_Uset (Finset.mem_powerset.1 hD₂ hp)
      have h12 : ∀ p ∈ D₁ ∪ D₂, p.Prime := fun p hp => by
        rcases Finset.mem_union.1 hp with h | h
        · exact h1 p h
        · exact h2 p h
      rw [lcm_prod_primes h1 h2]
      have hdvd : q ∣ ∏ p ∈ D₁ ∪ D₂, p ↔ q.primeFactors ⊆ D₁ ∪ D₂ := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact prod_primes_dvd_iff (fun p hp => Nat.prime_of_mem_primeFactors hp) h12
      simp only [hdvd]
      push_cast
      rfl
    · intro d hd
      have : lam z z0 d ≠ 0 := by
        intro h0
        apply hd
        split_ifs <;> simp [h0]
      exact lam_ne_zero_props this
  · intro d hd
    obtain ⟨d₂, _, hd₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have : lam z z0 d ≠ 0 := by
      intro h0
      apply hd₂
      split_ifs <;> simp [h0]
    exact lam_ne_zero_props this

end Support

/-! ## The master formula for `G² w_q` -/

section Master

variable {z z0 : ℝ}

/-- `c(A) = 1_{∏A ≤ z} y(A)`. -/
def cA (z : ℝ) (A : Finset ℕ) : ℝ := if ∏ p ∈ A, (p : ℝ) ≤ z then yS A else 0

/-- The local factor `ℓ_p = p·1_{p∈A₁∩A₂} − 1_{p∈A₁} − 1_{p∈A₂} + 1_{p∉Q}` of the
coefficient sum `S(A₁, A₂; Q)`. -/
def ell (Q A₁ A₂ : Finset ℕ) (p : ℕ) : ℝ :=
  (if p ∈ A₁ ∧ p ∈ A₂ then (p : ℝ) else 0) + (if p ∈ A₁ then -1 else 0) +
    (if p ∈ A₂ then -1 else 0) + (if p ∈ Q then 0 else 1)

lemma sum_comm4 {M : Type*} [AddCommMonoid M] (s t : Finset (Finset ℕ))
    (f : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → M) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, ∑ d ∈ t, f a b c d =
      ∑ c ∈ t, ∑ d ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b c d := by
  calc _ = ∑ a ∈ s, ∑ c ∈ t, ∑ b ∈ s, ∑ d ∈ t, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ a ∈ s, ∑ c ∈ t, ∑ d ∈ t, ∑ b ∈ s, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        exact Finset.sum_comm
    _ = ∑ c ∈ t, ∑ a ∈ s, ∑ d ∈ t, ∑ b ∈ s, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ t, ∑ d ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b c d := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact Finset.sum_comm

/-- Expanding `Γ(D₁) Γ(D₂)` and exchanging the order of summation. -/
lemma sum_Gam_Gam (X : Finset ℕ → Finset ℕ → ℝ) :
    ∑ D₁ ∈ (Uset z z0).powerset, ∑ D₂ ∈ (Uset z z0).powerset,
        X D₁ D₂ * Gam z z0 D₁ * Gam z z0 D₂ =
      ∑ A₁ ∈ (Uset z z0).powerset, ∑ A₂ ∈ (Uset z z0).powerset, cA z A₁ * cA z A₂ *
        ∑ D₁ ∈ (Uset z z0).powerset, ∑ D₂ ∈ (Uset z z0).powerset,
          (if D₁ ⊆ A₁ then (if D₂ ⊆ A₂ then X D₁ D₂ else 0) else 0) := by
  have e1 : ∀ D₁ D₂, X D₁ D₂ * Gam z z0 D₁ * Gam z z0 D₂ =
      ∑ A₁ ∈ (Uset z z0).powerset, ∑ A₂ ∈ (Uset z z0).powerset,
        cA z A₁ * cA z A₂ * (if D₁ ⊆ A₁ then (if D₂ ⊆ A₂ then X D₁ D₂ else 0) else 0) := by
    intro D₁ D₂
    rw [Gam, Gam, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₂ _ => ?_
    unfold cA
    split_ifs <;> ring
  simp_rw [e1]
  rw [sum_comm4]
  refine Finset.sum_congr rfl fun A₁ _ => Finset.sum_congr rfl fun A₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D₁ _ => ?_
  rw [Finset.mul_sum]

lemma prod_ite_neg_one {U D : Finset ℕ} (hD : D ⊆ U) :
    ∏ p ∈ U, (if p ∈ D then (-1 : ℝ) else 1) = (-1) ^ D.card := by
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hD, Finset.prod_const]

/-- The summand of `S(A₁, A₂; Q)` as a product of local factors. -/
lemma summand_eq_prod {U Q A₁ A₂ D₁ D₂ : Finset ℕ} (hQ : Q ⊆ U) (hD₁ : D₁ ⊆ U)
    (hD₂ : D₂ ⊆ U) :
    (if D₁ ⊆ A₁ then (if D₂ ⊆ A₂ then
        (if Q ⊆ D₁ ∪ D₂ then (-1 : ℝ) ^ (D₁.card + D₂.card) * ∏ p ∈ D₁ ∩ D₂, (p : ℝ) else 0)
        else 0) else 0) =
      ∏ p ∈ U, (if p ∈ D₁ then
        (if p ∈ D₂ then (if p ∈ A₁ ∧ p ∈ A₂ then (p : ℝ) else 0) else
          (if p ∈ A₁ then -1 else 0))
        else (if p ∈ D₂ then (if p ∈ A₂ then -1 else 0) else (if p ∈ Q then 0 else 1))) := by
  by_cases h1 : D₁ ⊆ A₁
  · by_cases h2 : D₂ ⊆ A₂
    · by_cases h3 : Q ⊆ D₁ ∪ D₂
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
        have : ∀ p ∈ U, (if p ∈ D₁ then
            (if p ∈ D₂ then (if p ∈ A₁ ∧ p ∈ A₂ then (p : ℝ) else 0) else
              (if p ∈ A₁ then -1 else 0))
            else (if p ∈ D₂ then (if p ∈ A₂ then -1 else 0) else (if p ∈ Q then 0 else 1))) =
            (if p ∈ D₁ then (-1 : ℝ) else 1) * (if p ∈ D₂ then (-1 : ℝ) else 1) *
              (if p ∈ D₁ ∩ D₂ then (p : ℝ) else 1) := by
          intro p _
          by_cases hp1 : p ∈ D₁
          · by_cases hp2 : p ∈ D₂
            · simp [hp1, hp2, h1 hp1, h2 hp2]
            · simp [hp1, hp2, h1 hp1]
          · by_cases hp2 : p ∈ D₂
            · simp [hp1, hp2, h2 hp2]
            · have : p ∉ Q := fun hq => by
                rcases Finset.mem_union.1 (h3 hq) with h | h
                · exact hp1 h
                · exact hp2 h
              simp [hp1, hp2, this]
        rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          prod_ite_neg_one hD₁, prod_ite_neg_one hD₂, Finset.prod_ite_mem,
          Finset.inter_eq_right.2 (Finset.inter_subset_left.trans hD₁), pow_add]
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
        obtain ⟨x, hxQ, hx⟩ := Finset.not_subset.1 h3
        refine (Finset.prod_eq_zero (hQ hxQ) ?_).symm
        have hx1 : x ∉ D₁ := fun h => hx (Finset.mem_union_left _ h)
        have hx2 : x ∉ D₂ := fun h => hx (Finset.mem_union_right _ h)
        simp [hx1, hx2, hxQ]
    · rw [ite_eq_left h1, ite_eq_right h2]
      obtain ⟨x, hxD, hx⟩ := Finset.not_subset.1 h2
      refine (Finset.prod_eq_zero (hD₂ hxD) ?_).symm
      by_cases hx1 : x ∈ D₁ <;> simp [hx1, hxD, hx]
  · rw [ite_eq_right h1]
    obtain ⟨x, hxD, hx⟩ := Finset.not_subset.1 h1
    refine (Finset.prod_eq_zero (hD₁ hxD) ?_).symm
    by_cases hx2 : x ∈ D₂ <;> simp [hx2, hxD, hx]

/-- `S(A₁, A₂; Q) = ∏_{p ∈ U} ℓ_p`. -/
lemma coeff_sum_eq_prod {U Q A₁ A₂ : Finset ℕ} (hQ : Q ⊆ U) :
    ∑ D₁ ∈ U.powerset, ∑ D₂ ∈ U.powerset,
      (if D₁ ⊆ A₁ then (if D₂ ⊆ A₂ then
        (if Q ⊆ D₁ ∪ D₂ then (-1 : ℝ) ^ (D₁.card + D₂.card) * ∏ p ∈ D₁ ∩ D₂, (p : ℝ) else 0)
        else 0) else 0) = ∏ p ∈ U, ell Q A₁ A₂ p := by
  rw [Finset.sum_congr rfl fun D₁ hD₁ => Finset.sum_congr rfl fun D₂ hD₂ =>
    summand_eq_prod hQ (Finset.mem_powerset.1 hD₁) (Finset.mem_powerset.1 hD₂)]
  rw [sum_powerset_prod_ite₂]
  rfl

end Master

section MasterFormula

variable {z z0 : ℝ}

lemma prod_natCast_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : (0 : ℝ) < ∏ p ∈ s, (p : ℝ) :=
  Finset.prod_pos fun p hp => by exact_mod_cast (hs p hp).pos

lemma one_le_prod_natCast {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (1 : ℝ) ≤ ∏ p ∈ s, (p : ℝ) := by
  have h : (1 : ℝ) ≤ ((∏ p ∈ s, p : ℕ) : ℝ) := by exact_mod_cast prod_primes_pos hs
  simpa using h

lemma G_sq_w_eq_sum_A (hz : 1 ≤ z) {q : ℕ} (hq : q ∈ Qset z z0) :
    G z z0 ^ 2 * w z z0 q = ∑ A₁ ∈ (Uset z z0).powerset, ∑ A₂ ∈ (Uset z z0).powerset,
      cA z A₁ * cA z A₂ * ∏ p ∈ Uset z z0, ell q.primeFactors A₁ A₂ p := by
  have hG := (G_pos (z0 := z0) hz).ne'
  have hQ := primeFactors_subset_Uset hq
  rw [w_eq_sum_subsets hz hq]
  simp_rw [Finset.mul_sum]
  have e : ∀ D₁ ∈ (Uset z z0).powerset, ∀ D₂ ∈ (Uset z z0).powerset,
      G z z0 ^ 2 * (if q.primeFactors ⊆ D₁ ∪ D₂ then
        lam z z0 (∏ p ∈ D₁, p) * lam z z0 (∏ p ∈ D₂, p) / ∏ p ∈ D₁ ∪ D₂, (p : ℝ) else 0) =
      (if q.primeFactors ⊆ D₁ ∪ D₂ then
        (-1 : ℝ) ^ (D₁.card + D₂.card) * ∏ p ∈ D₁ ∩ D₂, (p : ℝ) else 0) *
        Gam z z0 D₁ * Gam z z0 D₂ := by
    intro D₁ hD₁ D₂ hD₂
    have hD₁' := Finset.mem_powerset.1 hD₁
    have hD₂' := Finset.mem_powerset.1 hD₂
    have h12 : ∀ p ∈ D₁ ∪ D₂, p.Prime := fun p hp => by
      rcases Finset.mem_union.1 hp with h | h
      · exact prime_of_mem_Uset (hD₁' h)
      · exact prime_of_mem_Uset (hD₂' h)
    split_ifs with h
    · rw [lam_prod_eq hz hD₁', lam_prod_eq hz hD₂']
      have hpos := prod_natCast_pos h12
      have hui := Finset.prod_union_inter (s₁ := D₁) (s₂ := D₂) (f := fun p : ℕ => (p : ℝ))
      field_simp
      rw [pow_add]
      linear_combination (-((-1 : ℝ) ^ D₁.card * (-1 : ℝ) ^ D₂.card * Gam z z0 D₁ *
        Gam z z0 D₂)) * hui
    · simp
  rw [Finset.sum_congr rfl fun D₁ hD₁ => Finset.sum_congr rfl fun D₂ hD₂ => e D₁ hD₁ D₂ hD₂]
  rw [sum_Gam_Gam]
  refine Finset.sum_congr rfl fun A₁ _ => Finset.sum_congr rfl fun A₂ _ => ?_
  rw [coeff_sum_eq_prod hQ]

lemma prod_ell_split {U Q L₁ L₂ B₁ B₂ : Finset ℕ} (hQ : Q ⊆ U) (hL₁ : L₁ ⊆ U \ Q)
    (hL₂ : L₂ ⊆ U \ Q) (hB₁ : B₁ ⊆ Q) (hB₂ : B₂ ⊆ Q) :
    ∏ p ∈ U, ell Q (L₁ ∪ B₁) (L₂ ∪ B₂) p =
      (∏ p ∈ U \ Q, ell ∅ L₁ L₂ p) * ∏ p ∈ Q, ell Q B₁ B₂ p := by
  rw [← Finset.prod_sdiff hQ]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpQ : p ∉ Q := (Finset.mem_sdiff.1 hp).2
    have h1 : p ∉ B₁ := fun h => hpQ (hB₁ h)
    have h2 : p ∉ B₂ := fun h => hpQ (hB₂ h)
    simp [ell, h1, h2, hpQ]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : p ∉ L₁ := fun h => (Finset.mem_sdiff.1 (hL₁ h)).2 hp
    have h2 : p ∉ L₂ := fun h => (Finset.mem_sdiff.1 (hL₂ h)).2 hp
    simp [ell, h1, h2]

lemma prod_ell_empty {V L₁ L₂ : Finset ℕ} (hL₁ : L₁ ⊆ V) (hL₂ : L₂ ⊆ V) :
    ∏ p ∈ V, ell ∅ L₁ L₂ p = if L₁ = L₂ then ∏ p ∈ L₁, ((p : ℝ) - 1) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ p ∈ V, ell ∅ L₁ L₁ p = if p ∈ L₁ then (p : ℝ) - 1 else 1 := by
      intro p _
      by_cases hp : p ∈ L₁ <;> simp [ell, hp] <;> ring
    rw [Finset.prod_congr rfl this, Finset.prod_ite_mem, Finset.inter_eq_right.2 hL₁]
  · by_cases h12 : L₁ ⊆ L₂
    · have h21 : ¬ L₂ ⊆ L₁ := fun h' => h (Finset.Subset.antisymm h12 h')
      obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.1 h21
      exact Finset.prod_eq_zero (hL₂ hx2) (by simp [ell, hx1, hx2])
    · obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.1 h12
      exact Finset.prod_eq_zero (hL₁ hx1) (by simp [ell, hx1, hx2])

lemma cA_union {L B : Finset ℕ} (h : Disjoint L B) :
    cA z (L ∪ B) = if (∏ p ∈ L, (p : ℝ)) * ∏ p ∈ B, (p : ℝ) ≤ z then yS L * yS B else 0 := by
  rw [cA, Finset.prod_union h, yS_union h]

lemma yS_sq_mul {L : Finset ℕ} (hL : ∀ p ∈ L, p.Prime) :
    yS L * yS L * ∏ p ∈ L, ((p : ℝ) - 1) = yS L := by
  rw [yS, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hL p hp).two_le
    linarith
  field_simp

/-- **Master formula** (Selberg diagonalisation of `w_q`).  For `q ∈ 𝒬` with prime set `Q`:
`G² w_q = ∑_{L ⊆ U∖Q} ∑_{B₁,B₂ ⊆ Q} 1_{∏L ∏B₁ ≤ z, ∏L ∏B₂ ≤ z} y(L) y(B₁) y(B₂) ∏_{p∈Q} ℓ_p`.
This is the subset form of Ramaré's closed form (`lem:const-Ra31`). -/
theorem master_formula (hz : 1 ≤ z) {q : ℕ} (hq : q ∈ Qset z z0) :
    G z z0 ^ 2 * w z z0 q =
      ∑ L ∈ (Uset z z0 \ q.primeFactors).powerset, ∑ B₁ ∈ q.primeFactors.powerset,
        ∑ B₂ ∈ q.primeFactors.powerset,
          (if (∏ p ∈ L, (p : ℝ)) * (∏ p ∈ B₁, (p : ℝ)) ≤ z ∧
              (∏ p ∈ L, (p : ℝ)) * (∏ p ∈ B₂, (p : ℝ)) ≤ z then
            yS L * (yS B₁ * yS B₂ * ∏ p ∈ q.primeFactors, ell q.primeFactors B₁ B₂ p) else 0) := by
  set Q := q.primeFactors with hQdef
  set U := Uset z z0 with hUdef
  have hQ : Q ⊆ U := primeFactors_subset_Uset hq
  rw [G_sq_w_eq_sum_A hz hq, sum_powerset_split U Q hQ]
  refine Finset.sum_congr rfl fun L₁ hL₁ => ?_
  refine Finset.sum_congr rfl fun B₁ hB₁ => ?_
  have hL₁' := Finset.mem_powerset.1 hL₁
  have hB₁' := Finset.mem_powerset.1 hB₁
  rw [sum_powerset_split U Q hQ]
  rw [Finset.sum_eq_single_of_mem L₁ hL₁]
  · refine Finset.sum_congr rfl fun B₂ hB₂ => ?_
    have hB₂' := Finset.mem_powerset.1 hB₂
    have hLB : ∀ {B}, B ⊆ Q → Disjoint L₁ B := fun hB =>
      Finset.disjoint_of_subset_right hB
        (Finset.disjoint_of_subset_left hL₁' Finset.sdiff_disjoint)
    rw [prod_ell_split hQ hL₁' hL₁' hB₁' hB₂', prod_ell_empty hL₁' hL₁', ite_eq_left rfl,
      cA_union (hLB hB₁'), cA_union (hLB hB₂')]
    have hLp : ∀ p ∈ L₁, p.Prime := fun p hp =>
      prime_of_mem_Uset (Finset.sdiff_subset (hL₁' hp))
    have hy := yS_sq_mul hLp
    by_cases h1 : (∏ p ∈ L₁, (p : ℝ)) * (∏ p ∈ B₁, (p : ℝ)) ≤ z
    · by_cases h2 : (∏ p ∈ L₁, (p : ℝ)) * (∏ p ∈ B₂, (p : ℝ)) ≤ z
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
        linear_combination (yS B₁ * yS B₂ * ∏ p ∈ Q, ell Q B₁ B₂ p) * hy
      · have h3 : ¬((∏ p ∈ L₁, (p : ℝ)) * (∏ p ∈ B₁, (p : ℝ)) ≤ z ∧
            (∏ p ∈ L₁, (p : ℝ)) * (∏ p ∈ B₂, (p : ℝ)) ≤ z) := fun h => h2 h.2
        rw [ite_eq_right h2, ite_eq_right h3]; ring
    · have h3 : ¬((∏ p ∈ L₁, (p : ℝ)) * (∏ p ∈ B₁, (p : ℝ)) ≤ z ∧
          (∏ p ∈ L₁, (p : ℝ)) * (∏ p ∈ B₂, (p : ℝ)) ≤ z) := fun h => h1 h.1
      rw [ite_eq_right h1, ite_eq_right h3]; ring
  · intro L₂ hL₂ hne
    refine Finset.sum_eq_zero fun B₂ hB₂ => ?_
    rw [prod_ell_split hQ hL₁' (Finset.mem_powerset.1 hL₂) hB₁' (Finset.mem_powerset.1 hB₂),
      prod_ell_empty hL₁' (Finset.mem_powerset.1 hL₂), ite_eq_right (Ne.symm hne)]
    simp

end MasterFormula

/-! ## Facts about the weights (`lem:const-weights` (i)–(iii)) -/

section Weights

variable {z z0 : ℝ}

lemma yS_empty : yS ∅ = 1 := by simp [yS]

lemma powerset_singleton' (p : ℕ) : ({p} : Finset ℕ).powerset = {∅, {p}} := by
  ext B
  simp [Finset.subset_singleton_iff]

lemma yS_singleton (p : ℕ) : yS {p} = ((p : ℝ) - 1)⁻¹ := by simp [yS]

lemma one_mem_Qset (hz : 1 ≤ z) : 1 ∈ Qset z z0 := by
  rw [mem_Qset]
  refine ⟨⟨le_rfl, Nat.le_floor ?_⟩, squarefree_one, Nat.coprime_one_left _⟩
  push_cast
  nlinarith

/-- `lem:const-weights` (i): `w₁ = 1/G`. -/
theorem w_one (hz : 1 ≤ z) : w z z0 1 = 1 / G z z0 := by
  have hG := (G_pos (z0 := z0) hz).ne'
  have h := master_formula hz (one_mem_Qset (z0 := z0) hz)
  rw [Nat.primeFactors_one] at h
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, mul_one,
    and_self, Finset.sdiff_empty, yS_empty] at h
  have hG2 : G z z0 ^ 2 * w z z0 1 = G z z0 := by
    rw [h, G_eq_sum hz]
  have h3 : G z z0 * (w z z0 1 * G z z0) = G z z0 * 1 := by linear_combination hG2
  rw [eq_div_iff hG]
  exact mul_left_cancel₀ hG h3

/-- `β(n) ≥ 0`. -/
theorem beta_nonneg (n : ℤ) : 0 ≤ beta z z0 n := sq_nonneg _

lemma lam_one (hz : 1 ≤ z) : lam z z0 1 = 1 := by
  have hG := (G_pos (z0 := z0) hz).ne'
  unfold lam
  rw [ite_eq_left (Nat.coprime_one_left _)]
  simp only [ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.cast_one, div_one,
    Int.cast_one, one_mul]
  exact div_self hG

/-- `lem:const-weights` (i): `β(p) = 1` for every prime `p > z`. -/
theorem beta_prime (hz : 1 ≤ z) (p : ℕ) (hp : p.Prime) (hpz : z < p) : beta z z0 p = 1 := by
  unfold beta
  have hfilt : (Finset.Icc 1 ⌊z⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ (p : ℤ)) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd⟩
      rcases (Nat.dvd_prime hp).1 hd with h | h
      · exact h
      · exfalso
        have : (d : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).1 h2
        rw [h] at this
        linarith
    · rintro rfl
      exact ⟨⟨le_rfl, Nat.le_floor (by simpa using hz)⟩, one_dvd _⟩
  rw [hfilt, Finset.sum_singleton, lam_one hz]
  norm_num

lemma ell_prime_vals (p : ℕ) :
    ell {p} ∅ ∅ p = 0 ∧ ell {p} {p} ∅ p = -1 ∧ ell {p} ∅ {p} p = -1 ∧
      ell {p} {p} {p} p = (p : ℝ) - 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ell] <;> ring

/-- `G² w_p = −p/(p−1)² · G_p(z/p; z₀)` for a prime `p ∈ 𝒬`. -/
theorem G_sq_w_prime (hz : 1 ≤ z) {p : ℕ} (hp : p.Prime) (hpQ : p ∈ Qset z z0) :
    G z z0 ^ 2 * w z z0 p = -((p : ℝ) / ((p : ℝ) - 1) ^ 2) *
      ∑ L ∈ (Uset z z0 \ {p}).powerset,
        if (∏ q ∈ L, (q : ℝ)) * p ≤ z then yS L else 0 := by
  rw [master_formula hz hpQ, hp.primeFactors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hne : (∅ : Finset ℕ) ≠ {p} := (Finset.singleton_ne_empty p).symm
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hLp : ∀ q ∈ L, q.Prime := fun q hq =>
    prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hq))
  have hL0 : 0 ≤ ∏ q ∈ L, (q : ℝ) := (prod_natCast_pos hLp).le
  obtain ⟨e1, e2, e3, e4⟩ := ell_prime_vals p
  rw [powerset_singleton', Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [Finset.prod_empty, Finset.prod_singleton, mul_one, yS_empty, yS_singleton,
    e1, e2, e3, e4]
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  by_cases h : (∏ q ∈ L, (q : ℝ)) * p ≤ z
  · have h' : (∏ q ∈ L, (q : ℝ)) ≤ z := le_trans (by nlinarith) h
    simp only [h, h', and_self, ite_true]
    field_simp
    ring
  · simp only [h, and_false, false_and, ite_false]
    split_ifs <;> ring

/-- `(p/(p−1)) G_p(z/p; z₀) ≤ G` (van Lint–Richert, second inequality of [Ra26, Lemma 4.1]). -/
theorem Gp_le_G (hz : 1 ≤ z) {p : ℕ} (hpU : p ∈ Uset z z0) :
    (p : ℝ) / ((p : ℝ) - 1) * ∑ L ∈ (Uset z z0 \ {p}).powerset,
      (if (∏ q ∈ L, (q : ℝ)) * p ≤ z then yS L else 0) ≤ G z z0 := by
  have hp := prime_of_mem_Uset hpU
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [G_eq_sum hz, sum_powerset_split _ {p} (Finset.singleton_subset_iff.2 hpU), Finset.mul_sum]
  refine Finset.sum_le_sum fun L hL => ?_
  have hLp : ∀ q ∈ L, q.Prime := fun q hq =>
    prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hq))
  have hL0 : 0 ≤ ∏ q ∈ L, (q : ℝ) := (prod_natCast_pos hLp).le
  have hy := yS_nonneg hLp
  have hpL : p ∉ L := fun h => (Finset.mem_sdiff.1 (Finset.mem_powerset.1 hL h)).2
    (Finset.mem_singleton_self p)
  have hne : (∅ : Finset ℕ) ≠ {p} := (Finset.singleton_ne_empty p).symm
  rw [powerset_singleton', Finset.sum_pair hne, Finset.union_empty,
    Finset.prod_union (Finset.disjoint_singleton_right.2 hpL),
    yS_union (Finset.disjoint_singleton_right.2 hpL), yS_singleton, Finset.prod_singleton]
  by_cases h : (∏ q ∈ L, (q : ℝ)) * p ≤ z
  · have h' : (∏ q ∈ L, (q : ℝ)) ≤ z := le_trans (by nlinarith) h
    simp only [h, h', ite_true]
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    apply le_of_eq
    field_simp
    ring
  · simp only [h, ite_false, mul_zero, add_zero]
    split_ifs
    · exact hy
    · exact le_rfl

/-- `lem:const-weights` (ii): `−1/(p−1) ≤ G w_p ≤ 0` for every prime `p ∈ 𝒬`. -/
theorem w_prime_bounds (hz : 1 ≤ z) (p : ℕ) (hp : p.Prime) (hpQ : p ∈ Qset z z0) :
    -1 / ((p : ℝ) - 1) ≤ G z z0 * w z z0 p ∧ G z z0 * w z z0 p ≤ 0 := by
  have hG := G_pos (z0 := z0) hz
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpU : p ∈ Uset z z0 := by
    have := primeFactors_subset_Uset hpQ
    rw [hp.primeFactors] at this
    exact Finset.singleton_subset_iff.1 this
  set Gp := ∑ L ∈ (Uset z z0 \ {p}).powerset,
      (if (∏ q ∈ L, (q : ℝ)) * p ≤ z then yS L else 0) with hGp
  have hGp0 : 0 ≤ Gp := by
    refine Finset.sum_nonneg fun L hL => ?_
    have hLp : ∀ q ∈ L, q.Prime := fun q hq =>
      prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hq))
    split_ifs
    · exact yS_nonneg hLp
    · exact le_rfl
  have h1 := G_sq_w_prime (z0 := z0) hz hp hpQ
  have h2 := Gp_le_G (z0 := z0) hz hpU
  rw [← hGp] at h1 h2
  have hGw : G z z0 * w z z0 p = -((p : ℝ) / ((p : ℝ) - 1) ^ 2) * Gp / G z z0 := by
    rw [← h1]; field_simp
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [hGw]
  constructor
  · rw [div_le_div_iff₀ hpm hG]
    have : (p : ℝ) / ((p : ℝ) - 1) ^ 2 * Gp * ((p : ℝ) - 1) =
        (p : ℝ) / ((p : ℝ) - 1) * Gp := by
      field_simp
    nlinarith
  · apply div_nonpos_of_nonpos_of_nonneg _ hG.le
    have : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
    nlinarith

lemma sum_abs_T {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ B₁ ∈ Q.powerset, ∑ B₂ ∈ Q.powerset, yS B₁ * yS B₂ * |∏ p ∈ Q, ell Q B₁ B₂ p| =
      ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 := by
  have e : ∀ B₁ ∈ Q.powerset, ∀ B₂ ∈ Q.powerset,
      yS B₁ * yS B₂ * |∏ p ∈ Q, ell Q B₁ B₂ p| =
      ∏ p ∈ Q, (if p ∈ B₁ then
        (if p ∈ B₂ then ((p : ℝ) - 1)⁻¹ * ((p : ℝ) - 1)⁻¹ * |(p : ℝ) - 2| else ((p : ℝ) - 1)⁻¹)
        else (if p ∈ B₂ then ((p : ℝ) - 1)⁻¹ else 0)) := by
    intro B₁ hB₁ B₂ hB₂
    have hy : ∀ {B}, B ⊆ Q → yS B = ∏ p ∈ Q, (if p ∈ B then ((p : ℝ) - 1)⁻¹ else 1) := by
      intro B hB
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hB, yS]
    rw [hy (Finset.mem_powerset.1 hB₁), hy (Finset.mem_powerset.1 hB₂), Finset.abs_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    by_cases h1 : p ∈ B₁ <;> by_cases h2 : p ∈ B₂ <;> simp [ell, h1, h2, hp]
    left
    ring_nf
  rw [Finset.sum_congr rfl fun B₁ hB₁ => Finset.sum_congr rfl fun B₂ hB₂ => e B₁ hB₁ B₂ hB₂,
    sum_powerset_prod_ite₂]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [abs_of_nonneg (by linarith)]
  field_simp
  ring

lemma sum_L_le_G (hz : 1 ≤ z) (Q : Finset ℕ) :
    ∑ L ∈ (Uset z z0 \ Q).powerset, (if ∏ p ∈ L, (p : ℝ) ≤ z then yS L else 0) ≤ G z z0 := by
  rw [G_eq_sum hz]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powerset_mono.2 Finset.sdiff_subset) fun A hA _ => ?_
  have hAp : ∀ p ∈ A, p.Prime := fun p hp => prime_of_mem_Uset (Finset.mem_powerset.1 hA hp)
  split_ifs
  · exact yS_nonneg hAp
  · exact le_rfl

/-- `lem:const-weights` (iii): `|G w_q| ≤ ∏_{p ∣ q} (3p − 4)/(p − 1)²`. -/
theorem abs_Gw_le_prod (hz : 1 ≤ z) (q : ℕ) (hq : q ∈ Qset z z0) :
    |G z z0 * w z z0 q| ≤ ∏ p ∈ q.primeFactors, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 := by
  have hG := G_pos (z0 := z0) hz
  set Q := q.primeFactors with hQdef
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hF0 : 0 ≤ ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 := by
    rw [← sum_abs_T hQp]
    refine Finset.sum_nonneg fun B₁ hB₁ => Finset.sum_nonneg fun B₂ hB₂ => ?_
    have h1 := yS_nonneg fun p hp => hQp p (Finset.mem_powerset.1 hB₁ hp)
    have h2 := yS_nonneg fun p hp => hQp p (Finset.mem_powerset.1 hB₂ hp)
    positivity
  have key : |G z z0 ^ 2 * w z z0 q| ≤
      G z z0 * ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 := by
    rw [master_formula hz hq]
    calc _ ≤ ∑ L ∈ (Uset z z0 \ Q).powerset, ∑ B₁ ∈ Q.powerset, ∑ B₂ ∈ Q.powerset,
          (if ∏ p ∈ L, (p : ℝ) ≤ z then yS L else 0) *
            (yS B₁ * yS B₂ * |∏ p ∈ Q, ell Q B₁ B₂ p|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L hL => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B₁ hB₁ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B₂ hB₂ => ?_)
          have hLp : ∀ p ∈ L, p.Prime := fun p hp =>
            prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hp))
          have hB₁p : ∀ p ∈ B₁, p.Prime := fun p hp => hQp p (Finset.mem_powerset.1 hB₁ hp)
          have hB₂p : ∀ p ∈ B₂, p.Prime := fun p hp => hQp p (Finset.mem_powerset.1 hB₂ hp)
          have hyL := yS_nonneg hLp
          have hy1 := yS_nonneg hB₁p
          have hy2 := yS_nonneg hB₂p
          have hL0 : 0 ≤ ∏ p ∈ L, (p : ℝ) := (prod_natCast_pos hLp).le
          have hB1 : 1 ≤ ∏ p ∈ B₁, (p : ℝ) := one_le_prod_natCast hB₁p
          split_ifs with hc hc'
          · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hyL, abs_of_nonneg hy1,
              abs_of_nonneg hy2]
          · exact absurd (le_trans (by nlinarith) hc.1) hc'
          · rw [abs_zero]; positivity
          · rw [abs_zero, zero_mul]
      _ = (∑ L ∈ (Uset z z0 \ Q).powerset, (if ∏ p ∈ L, (p : ℝ) ≤ z then yS L else 0)) *
            ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 := by
          rw [← sum_abs_T hQp, Finset.sum_mul]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B₁ _ => ?_
          rw [Finset.mul_sum]
      _ ≤ G z z0 * ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (sum_L_le_G hz Q) hF0
  have : |G z z0 ^ 2 * w z z0 q| = G z z0 * |G z z0 * w z z0 q| := by
    rw [pow_two, mul_assoc, abs_mul, abs_of_pos hG]
  rw [this] at key
  exact le_of_mul_le_mul_left key hG

end Weights

/-! ## The exponent `η(z₀)` (`def:const-eta`, `lem:const-eta`) -/

section Eta

/-- `g(x) = x(3x − 4)/(x − 1)²`. -/
def gfun (x : ℝ) : ℝ := x * (3 * x - 4) / (x - 1) ^ 2

lemma etaF_eq (x : ℝ) : etaF x = Real.log (gfun x) / Real.log x := rfl

lemma gfun_gt_three {x : ℝ} (hx : 2 < x) : 3 < gfun x := by
  unfold gfun
  rw [lt_div_iff₀ (by nlinarith)]
  nlinarith

lemma gfun_antitone {x y : ℝ} (hx : 2 < x) (hxy : x ≤ y) : gfun y ≤ gfun x := by
  unfold gfun
  have h1 : 0 < (x - 1) ^ 2 := by nlinarith
  have h2 : 0 < (y - 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h2 h1]
  have : 0 ≤ (y - x) * (2 * (x - 1) * (y - 1) - (x - 1) - (y - 1)) := by
    apply mul_nonneg (by linarith)
    nlinarith
  nlinarith

lemma etaF_pos {x : ℝ} (hx : 2 < x) : 0 < etaF x := by
  rw [etaF_eq]
  apply div_pos
  · exact Real.log_pos (by linarith [gfun_gt_three hx])
  · exact Real.log_pos (by linarith)

/-- `lem:const-eta` (a): `F` is non-increasing on `(2, ∞)`. -/
theorem etaF_antitone : AntitoneOn etaF (Set.Ioi 2) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  rw [etaF_eq, etaF_eq]
  have hg := gfun_antitone hx hxy
  have hgy : 3 < gfun y := gfun_gt_three hy
  have hly : 0 ≤ Real.log (gfun y) := Real.log_nonneg (by linarith)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlxy : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  calc Real.log (gfun y) / Real.log y ≤ Real.log (gfun y) / Real.log x :=
        div_le_div_of_nonneg_left hly hlx hlxy
    _ ≤ Real.log (gfun x) / Real.log x :=
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hg) hlx.le

lemma exists_prime_ge (z0 : ℝ) : ∃ p : ℕ, p.Prime ∧ z0 ≤ p := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ⌈z0⌉₊
  exact ⟨p, hp2, (Nat.le_ceil z0).trans (by exact_mod_cast hp1)⟩

lemma etaF_two : etaF 2 = 2 := by
  rw [etaF]
  have : (2 : ℝ) * (3 * 2 - 4) / (2 - 1) ^ 2 = 2 ^ 2 := by norm_num
  rw [this, Real.log_pow]
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  norm_num

lemma etaF_le_bound {p : ℕ} (hp : p.Prime) : etaF p ≤ |etaF 2| + |etaF 3| := by
  rcases hp.eq_two_or_odd' with h | h
  · subst h
    have := abs_nonneg (etaF 3)
    have := le_abs_self (etaF 2)
    push_cast
    linarith
  · have h3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := by
        rcases h with ⟨k, hk⟩
        have := hp.two_le
        omega
      exact_mod_cast this
    have := etaF_antitone (show (3 : ℝ) ∈ Set.Ioi 2 by norm_num)
      (Set.mem_Ioi.2 (by linarith)) h3
    have := abs_nonneg (etaF 2)
    have := le_abs_self (etaF 3)
    linarith

lemma eta_set_nonempty (z0 : ℝ) :
    ((fun p : ℕ => etaF p) '' {p : ℕ | p.Prime ∧ z0 ≤ p}).Nonempty := by
  obtain ⟨p, hp⟩ := exists_prime_ge z0
  exact ⟨_, ⟨p, hp, rfl⟩⟩

lemma eta_set_bddAbove (z0 : ℝ) :
    BddAbove ((fun p : ℕ => etaF p) '' {p : ℕ | p.Prime ∧ z0 ≤ p}) := by
  refine ⟨|etaF 2| + |etaF 3|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact etaF_le_bound hp.1

lemma etaF_le_eta {z0 : ℝ} {p : ℕ} (hp : p.Prime) (hpz : z0 ≤ p) : etaF p ≤ eta z0 :=
  le_csSup (eta_set_bddAbove z0) ⟨p, ⟨hp, hpz⟩, rfl⟩

/-- `lem:const-eta` (a): `η` is non-increasing. -/
theorem eta_antitone : Antitone eta := by
  intro a b hab
  apply csSup_le_csSup (eta_set_bddAbove a) (eta_set_nonempty b)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1, hab.trans hp.2⟩, rfl⟩

open Classical in
/-- The least prime `p* ≥ z₀`. -/
noncomputable def leastPrimeGe (z0 : ℝ) : ℕ := Nat.find (exists_prime_ge z0)

lemma leastPrimeGe_spec (z0 : ℝ) : (leastPrimeGe z0).Prime ∧ z0 ≤ leastPrimeGe z0 := by
  classical
  exact Nat.find_spec (exists_prime_ge z0)

lemma leastPrimeGe_le {z0 : ℝ} {p : ℕ} (hp : p.Prime) (hpz : z0 ≤ p) : leastPrimeGe z0 ≤ p := by
  classical
  exact Nat.find_min' (exists_prime_ge z0) ⟨hp, hpz⟩

/-- `lem:const-eta` (a): for `z₀ ≥ 3` the maximum defining `η(z₀)` is attained at the least
prime `p* ≥ z₀`. -/
theorem eta_eq_etaF_least_prime {z0 : ℝ} (hz0 : 3 ≤ z0) : eta z0 = etaF (leastPrimeGe z0) := by
  obtain ⟨hp, hpz⟩ := leastPrimeGe_spec z0
  apply le_antisymm
  · apply csSup_le (eta_set_nonempty z0)
    rintro _ ⟨q, hq, rfl⟩
    have hle : (leastPrimeGe z0 : ℝ) ≤ q := by exact_mod_cast leastPrimeGe_le hq.1 hq.2
    exact etaF_antitone (Set.mem_Ioi.2 (by linarith))
      (Set.mem_Ioi.2 (by linarith [hq.2])) hle
  · exact etaF_le_eta hp hpz

lemma prime_ge_eight {p : ℕ} (hp : p.Prime) (h : (8 : ℝ) ≤ p) : 11 ≤ p := by
  have h8 : 8 ≤ p := by exact_mod_cast h
  by_contra hlt
  push Not at hlt
  interval_cases p <;> norm_num at hp

lemma gfun_le_of_ge_eleven {x : ℝ} (hx : 11 ≤ x) : gfun x ≤ 3.19 := by
  unfold gfun
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

set_option exponentiation.threshold 1000 in
lemma log_319_le : Real.log 3.19 ≤ 164 / 339 * Real.log 11 := by
  have h : (3.19 : ℝ) ^ 339 ≤ 11 ^ 164 := by
    rw [show (3.19 : ℝ) = 319 / 100 by norm_num, div_pow, div_le_iff₀ (by positivity)]
    norm_num
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

lemma log_319_le' : Real.log 3.19 ≤ 1.161 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 0.161) (by norm_num)
  have : Real.exp 1.161 = Real.exp 1 * Real.exp 0.161 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith [Real.exp_pos 1, Real.exp_pos 0.161]

/-- `lem:const-eta` (b): for `z₀ ≥ 8`, `η(z₀) ≤ log 3.19 / log z₀` and `η(z₀) ≤ 0.4838`. -/
theorem eta_le {z0 : ℝ} (hz0 : 8 ≤ z0) :
    eta z0 ≤ Real.log 3.19 / Real.log z0 ∧ eta z0 ≤ 0.4838 := by
  have hl319 : 0 < Real.log 3.19 := Real.log_pos (by norm_num)
  have hlz0 : 0 < Real.log z0 := Real.log_pos (by linarith)
  have hl11 : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have key : ∀ p : ℕ, p.Prime → z0 ≤ p →
      etaF p ≤ Real.log 3.19 / Real.log z0 ∧ etaF p ≤ Real.log 3.19 / Real.log 11 := by
    intro p hp hpz
    have h11 : (11 : ℝ) ≤ p := by exact_mod_cast prime_ge_eight hp (by linarith)
    have hg := gfun_le_of_ge_eleven h11
    have hg3 := gfun_gt_three (show (2 : ℝ) < p by linarith)
    have hlg : Real.log (gfun p) ≤ Real.log 3.19 := Real.log_le_log (by linarith) hg
    have hlg0 : 0 ≤ Real.log (gfun p) := Real.log_nonneg (by linarith)
    have hlp : 0 < Real.log p := Real.log_pos (by linarith)
    rw [etaF_eq]
    constructor
    · calc Real.log (gfun p) / Real.log p ≤ Real.log 3.19 / Real.log p :=
            div_le_div_of_nonneg_right hlg hlp.le
        _ ≤ Real.log 3.19 / Real.log z0 :=
            div_le_div_of_nonneg_left hl319.le hlz0 (Real.log_le_log (by linarith) hpz)
    · calc Real.log (gfun p) / Real.log p ≤ Real.log 3.19 / Real.log p :=
            div_le_div_of_nonneg_right hlg hlp.le
        _ ≤ Real.log 3.19 / Real.log 11 :=
            div_le_div_of_nonneg_left hl319.le hl11 (Real.log_le_log (by norm_num) h11)
  have h1 : eta z0 ≤ Real.log 3.19 / Real.log z0 := by
    apply csSup_le (eta_set_nonempty z0)
    rintro _ ⟨p, hp, rfl⟩
    exact (key p hp.1 hp.2).1
  have h2 : eta z0 ≤ Real.log 3.19 / Real.log 11 := by
    apply csSup_le (eta_set_nonempty z0)
    rintro _ ⟨p, hp, rfl⟩
    exact (key p hp.1 hp.2).2
  refine ⟨h1, h2.trans ?_⟩
  rw [div_le_iff₀ hl11]
  have := log_319_le
  nlinarith

lemma eta_nonneg (z0 : ℝ) (hz0 : 3 ≤ z0) : 0 ≤ eta z0 := by
  obtain ⟨hp, hpz⟩ := leastPrimeGe_spec z0
  exact (etaF_pos (show (2 : ℝ) < leastPrimeGe z0 by linarith)).le.trans (etaF_le_eta hp hpz)

lemma eta_mul_log_le {z0 : ℝ} (hz0 : 8 ≤ z0) : eta z0 * Real.log z0 ≤ 1.161 := by
  have hlz0 : 0 < Real.log z0 := Real.log_pos (by linarith)
  have h := (eta_le hz0).1
  rw [le_div_iff₀ hlz0] at h
  linarith [log_319_le']

lemma eta_lt_one {z0 : ℝ} (hz0 : 8 ≤ z0) : eta z0 < 1 := by
  linarith [(eta_le hz0).2]

/-- `lem:const-eta` (b), last claim: `η(z₀) → 0` as `z₀ → ∞`. -/
theorem eta_tendsto_zero : Filter.Tendsto eta Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun z0 : ℝ => Real.log 3.19 / Real.log z0) Filter.atTop (nhds 0) :=
    Real.tendsto_log_atTop.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with z0 hz0
    exact eta_nonneg z0 hz0
  · filter_upwards [Filter.eventually_ge_atTop (8 : ℝ)] with z0 hz0
    exact (eta_le hz0).1

/-- `lem:const-eta` (c): `(3p − 4)/(p − 1)² ≤ p^{−1+η(z₀)}` for every prime `p ≥ z₀`. -/
theorem prime_bound_eta {z0 : ℝ} (hz0 : 3 ≤ z0) (p : ℕ) (hp : p.Prime) (hpz : z0 ≤ p) :
    (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 ≤ (p : ℝ) ^ (-1 + eta z0) := by
  have hp2 : (2 : ℝ) < p := by linarith
  have hppos : (0 : ℝ) < p := by linarith
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hF := etaF_le_eta hp hpz
  rw [etaF_eq, div_le_iff₀ hlp] at hF
  have hg3 := gfun_gt_three hp2
  have hg : gfun p ≤ (p : ℝ) ^ eta z0 := by
    rw [Real.rpow_def_of_pos hppos, ← Real.exp_log (by linarith : (0 : ℝ) < gfun p)]
    exact Real.exp_le_exp.2 (by linarith)
  have : (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 = gfun p / p := by
    unfold gfun
    field_simp
  rw [this, Real.rpow_add hppos, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left hg (inv_nonneg.2 hppos.le)

end Eta

/-! ## Pointwise bounds (`lem:const-weights` (iii), (iv)), support of `w`, and (v) -/

section Bounds

variable {z z0 : ℝ}

lemma le_of_coprime_primorialBelow {p : ℕ} (hp : p.Prime)
    (h : Nat.Coprime p (Shared.primorialBelow z0)) : z0 ≤ p := by
  by_contra hlt
  push Not at hlt
  have hmem : p ∈ (Finset.range ⌈z0⌉₊).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.2 hlt, hp⟩
  have hdvd : p ∣ Shared.primorialBelow z0 := Finset.dvd_prod_of_mem _ hmem
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h hdvd)

lemma ge_of_mem_primeFactors {q p : ℕ} (hq : q ∈ Qset z z0) (hp : p ∈ q.primeFactors) :
    z0 ≤ p := by
  have := (mem_Uset.1 (primeFactors_subset_Uset hq hp))
  exact le_of_coprime_primorialBelow this.2.1 this.2.2

lemma factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply div_nonneg (by linarith) (sq_nonneg _)

/-- `lem:const-weights` (iii), second part: `|G w_q| ≤ q^{−1+η(z₀)}` for `z₀ ≥ 3`. -/
theorem abs_Gw_le_rpow (hz : 1 ≤ z) (hz0 : 3 ≤ z0) (q : ℕ) (hq : q ∈ Qset z z0) :
    |G z z0 * w z z0 q| ≤ (q : ℝ) ^ (-1 + eta z0) := by
  refine (abs_Gw_le_prod hz q hq).trans ?_
  have hsq : Squarefree q := (mem_Qset.1 hq).2.1
  calc ∏ p ∈ q.primeFactors, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2
      ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ (-1 + eta z0) := by
        refine Finset.prod_le_prod₀ (fun p hp => factor_nonneg (Nat.prime_of_mem_primeFactors hp))
          fun p hp => ?_
        exact prime_bound_eta hz0 p (Nat.prime_of_mem_primeFactors hp)
          (ge_of_mem_primeFactors hq hp)
    _ = (q : ℝ) ^ (-1 + eta z0) := by
        rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
        congr 1
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]

lemma factor_le_three_div {p : ℕ} (hp : p.Prime) :
    (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 ≤ 3 / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) h1]
  nlinarith

/-- `lem:const-weights` (iv): `|G w_q| ≤ 1/(z₀ − 1)` for `q ∈ 𝒬`, `q > 1`, `z₀ ≥ 8`. -/
theorem abs_Gw_le_inv (hz : 1 ≤ z) (hz0 : 8 ≤ z0) (q : ℕ) (hq : q ∈ Qset z z0) (hq1 : 1 < q) :
    |G z z0 * w z z0 q| ≤ 1 / (z0 - 1) := by
  have hsq : Squarefree q := (mem_Qset.1 hq).2.1
  set s := q.primeFactors with hs
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsz : ∀ p ∈ s, z0 ≤ (p : ℝ) := fun p hp => ge_of_mem_primeFactors hq hp
  have hz01 : (0 : ℝ) < z0 - 1 := by linarith
  have hne : s.Nonempty := Nat.nonempty_primeFactors.2 hq1
  rcases Nat.lt_or_ge 1 s.card with hcard | hcard
  · -- at least two prime factors
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    refine (abs_Gw_le_prod hz q hq).trans ?_
    set f : ℕ → ℝ := fun p => (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 with hf
    have hf0 : ∀ p ∈ s, 0 ≤ f p := fun p hp => factor_nonneg (hsp p hp)
    have hf3 : ∀ p ∈ s, f p ≤ 3 / ((p : ℝ) - 1) := fun p hp => factor_le_three_div (hsp p hp)
    have hfb : ∀ p ∈ s, f p ≤ 3 / 10 := by
      intro p hp
      have h11 : (11 : ℝ) ≤ p := by exact_mod_cast prime_ge_eight (hsp p hp) (by linarith [hsz p hp])
      refine (hf3 p hp).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
    rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase (s.erase a) f hb']
    have hrest : ∏ p ∈ (s.erase a).erase b, f p ≤ 1 := by
      refine Finset.prod_le_one₀ (fun p hp => hf0 p ?_) fun p hp => ?_
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      · exact (hfb p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).trans (by norm_num)
    have hrest0 : 0 ≤ ∏ p ∈ (s.erase a).erase b, f p := Finset.prod_nonneg fun p hp =>
      hf0 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have ha3 : f a ≤ 3 / (z0 - 1) := (hf3 a ha).trans
      (div_le_div_of_nonneg_left (by norm_num) hz01 (by linarith [hsz a ha]))
    have hb3 := hfb b hb
    have hfa0 := hf0 a ha
    have hfb0 := hf0 b hb
    calc f a * (f b * ∏ p ∈ (s.erase a).erase b, f p) ≤ (3 / (z0 - 1)) * (3 / 10 * 1) := by
          apply mul_le_mul ha3 (mul_le_mul hb3 hrest hrest0 (by norm_num))
            (mul_nonneg hfb0 hrest0) (by positivity)
      _ ≤ 1 / (z0 - 1) := by
          rw [mul_one, div_mul_div_comm, div_le_div_iff₀ (by positivity) hz01]
          nlinarith
  · -- exactly one prime factor: `q` is prime
    have hcard1 : s.card = 1 := le_antisymm hcard (Finset.card_pos.2 hne)
    obtain ⟨p, hsp1⟩ := Finset.card_eq_one.1 hcard1
    have hqp : q = p := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, ← hs, hsp1, Finset.prod_singleton]
    have hp : p.Prime := hsp p (by rw [hsp1]; exact Finset.mem_singleton_self p)
    have hpz : z0 ≤ (p : ℝ) := hsz p (by rw [hsp1]; exact Finset.mem_singleton_self p)
    subst hqp
    obtain ⟨h1, h2⟩ := w_prime_bounds hz q hp hq
    rw [abs_of_nonpos h2]
    have : 1 / ((q : ℝ) - 1) ≤ 1 / (z0 - 1) :=
      one_div_le_one_div_of_le hz01 (by linarith)
    rw [neg_div] at h1
    linarith

/-- `w_q = 0` unless `q ∈ 𝒬(z₀, z)`. -/
theorem w_eq_zero_of_not_mem (q : ℕ) (hq : 1 ≤ q) (hnot : q ∉ Qset z z0) : w z z0 q = 0 := by
  unfold w
  refine Finset.sum_eq_zero fun d₁ _ => Finset.sum_eq_zero fun d₂ _ => ?_
  split_ifs with hdvd
  · by_cases h1 : lam z z0 d₁ = 0
    · simp [h1]
    by_cases h2 : lam z z0 d₂ = 0
    · simp [h2]
    exfalso
    apply hnot
    obtain ⟨h11, h1z, h1sq, h1c⟩ := lam_support h1
    obtain ⟨h21, h2z, h2sq, h2c⟩ := lam_support h2
    have hD1 : ∀ p ∈ d₁.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hD2 : ∀ p ∈ d₂.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hl : Nat.lcm d₁ d₂ = ∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h1sq,
        ← Nat.prod_primeFactors_of_squarefree h2sq]
      exact lcm_prod_primes hD1 hD2
    have hlsq : Squarefree (Nat.lcm d₁ d₂) := by
      rw [hl]
      apply squarefree_prod_primes
      intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact hD1 p h
      · exact hD2 p h
    have hlc : Nat.Coprime (Nat.lcm d₁ d₂) (Shared.primorialBelow z0) :=
      Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂) (Nat.Coprime.mul_left h1c h2c)
    have hle : q ≤ d₁ * d₂ :=
      (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) hdvd).trans
        (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul d₁ d₂))
    rw [mem_Qset]
    refine ⟨⟨hq, Nat.le_floor ?_⟩, hlsq.squarefree_of_dvd hdvd,
      Nat.Coprime.coprime_dvd_left hdvd hlc⟩
    have : ((d₁ * d₂ : ℕ) : ℝ) ≤ z ^ 2 := by
      push_cast
      have : (1 : ℝ) ≤ d₁ := by exact_mod_cast h11
      have : (1 : ℝ) ≤ d₂ := by exact_mod_cast h21
      nlinarith
    exact (Nat.cast_le.2 hle).trans this
  · rfl

/-- `lem:const-weights` (v), conditional on the van Lint–Richert interface (the unconditional
version is `G_ge`, proved below). -/
theorem G_ge_of_vLR (H_Classical_vLR : Interface.VanLintRichert) (hz0 : 2 ≤ z0) (hz : 1 ≤ z) :
    Shared.Vmert z0 * Shared.Hharm z ≤ G z z0 :=
  H_Classical_vLR z z0 hz0 hz

end Bounds

/-! ## Ramanujan sums and the expansion of `β` (`lem:prelim-ramanujan` (iv), `eq:const-beta`) -/

section Ramanujan

lemma eC_nat_mul (b : ℕ) (x : ℝ) : eC ((b : ℝ) * x) = eC x ^ b := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eC_int (k : ℤ) : eC k = 1 := by
  unfold eC
  rw [show (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eC_eq_one_iff (x : ℝ) : eC x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((x : ℂ) - k) * (2 * Real.pi * Complex.I) = 0 := by linear_combination hk
    rcases mul_eq_zero.1 this with h | h
    · have : (x : ℂ) = ((k : ℝ) : ℂ) := by push_cast; linear_combination h
      exact_mod_cast this
    · exact absurd h h2
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- `∑_{b mod d} e(bn/d) = d · 1_{d ∣ n}`. -/
lemma sum_range_eC (d : ℕ) (hd : 0 < d) (n : ℤ) :
    ∑ b ∈ Finset.range d, eC ((b : ℝ) * n / d) = if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ∀ b : ℕ, eC ((b : ℝ) * n / d) = eC ((n : ℝ) / d) ^ b := by
    intro b
    rw [mul_div_assoc, eC_nat_mul]
  simp_rw [e]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have : eC ((n : ℝ) / d) = 1 := by
      rw [hk]
      push_cast
      rw [mul_div_cancel_left₀ _ hd']
      exact eC_int k
    simp [this]
  · have hne : eC ((n : ℝ) / d) ≠ 1 := by
      rw [Ne, eC_eq_one_iff]
      rintro ⟨k, hk⟩
      apply h
      refine ⟨k, ?_⟩
      rw [div_eq_iff hd'] at hk
      have : ((n : ℤ) : ℝ) = ((d * k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : eC ((n : ℝ) / d) ^ d = 1 := by
      rw [← eC_nat_mul, mul_div_cancel₀ _ hd']
      exact eC_int n
    simp [this]

/-- Grouping the fractions `b/d` by their reduced denominator. -/
lemma sum_divisors_ramanujanC (d : ℕ) (hd : 0 < d) (n : ℤ) :
    ∑ q ∈ d.divisors, ramanujanC q n = ∑ b ∈ Finset.range d, eC ((b : ℝ) * n / d) := by
  unfold ramanujanC
  rw [Finset.sum_sigma']
  have hd0 : d ≠ 0 := hd.ne'
  refine Finset.sum_bij' (fun x _ => x.2 * (d / x.1))
    (fun b _ => (⟨d / Nat.gcd b d, b / Nat.gcd b d⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, a⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hx ⊢
    obtain ⟨⟨hqd, -⟩, haq, -⟩ := hx
    have hm : 0 < d / q := Nat.div_pos (Nat.le_of_dvd hd hqd) (Nat.pos_of_dvd_of_pos hqd hd)
    calc a * (d / q) < q * (d / q) := Nat.mul_lt_mul_of_pos_right haq hm
      _ = d := Nat.mul_div_cancel' hqd
  · intro b hb
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hb ⊢
    have hg : 0 < Nat.gcd b d := Nat.gcd_pos_of_pos_right b hd
    refine ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b d), hd0⟩,
      Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right b d) hb, ?_⟩
    exact Nat.coprime_div_gcd_div_gcd hg
  · rintro ⟨q, a⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hqd, -⟩, haq, hcop⟩ := hx
    have hm : 0 < d / q := Nat.div_pos (Nat.le_of_dvd hd hqd) (Nat.pos_of_dvd_of_pos hqd hd)
    have hgcd : Nat.gcd (a * (d / q)) d = d / q := by
      have hdq : d = q * (d / q) := (Nat.mul_div_cancel' hqd).symm
      calc Nat.gcd (a * (d / q)) d = Nat.gcd (a * (d / q)) (q * (d / q)) := by
            rw [← hdq]
        _ = Nat.gcd a q * (d / q) := Nat.gcd_mul_right a (d / q) q
        _ = d / q := by rw [Nat.Coprime.gcd_eq_one hcop, one_mul]
    simp only [hgcd, Nat.div_div_self hqd hd0, Nat.mul_div_cancel _ hm]
  · intro b hb
    simp only
    have hg := Nat.gcd_dvd_right b d
    rw [Nat.div_div_self hg hd0, Nat.div_mul_cancel (Nat.gcd_dvd_left b d)]
  · rintro ⟨q, a⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hqd, -⟩, -, -⟩ := hx
    have hq0 : (q : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_dvd_of_pos hqd hd).ne'
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    congr 1
    rw [Nat.cast_mul, Nat.cast_div hqd hq0]
    field_simp

/-- `lem:prelim-ramanujan` (iv): `d · 1_{d ∣ n} = ∑_{q ∣ d} c_q(n)`. -/
theorem indicator_eq_sum_ramanujanC (d : ℕ) (hd : 1 ≤ d) (n : ℤ) :
    (if (d : ℤ) ∣ n then (d : ℂ) else 0) = ∑ q ∈ d.divisors, ramanujanC q n := by
  rw [sum_divisors_ramanujanC d hd n, sum_range_eC d hd n]

variable {z z0 : ℝ}

lemma mem_Qset_of_dvd_lcm {d₁ d₂ q : ℕ} (h1 : lam z z0 d₁ ≠ 0) (h2 : lam z z0 d₂ ≠ 0)
    (hq : 1 ≤ q) (hdvd : q ∣ Nat.lcm d₁ d₂) : q ∈ Qset z z0 := by
  obtain ⟨h11, h1z, h1sq, h1c⟩ := lam_support h1
  obtain ⟨h21, h2z, h2sq, h2c⟩ := lam_support h2
  have hD1 : ∀ p ∈ d₁.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hD2 : ∀ p ∈ d₂.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hl : Nat.lcm d₁ d₂ = ∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h1sq,
      ← Nat.prod_primeFactors_of_squarefree h2sq]
    exact lcm_prod_primes hD1 hD2
  have hlsq : Squarefree (Nat.lcm d₁ d₂) := by
    rw [hl]
    apply squarefree_prod_primes
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hD1 p h
    · exact hD2 p h
  have hlc : Nat.Coprime (Nat.lcm d₁ d₂) (Shared.primorialBelow z0) :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂) (Nat.Coprime.mul_left h1c h2c)
  have hle : q ≤ d₁ * d₂ :=
    (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) hdvd).trans
      (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul d₁ d₂))
  rw [mem_Qset]
  refine ⟨⟨hq, Nat.le_floor ?_⟩, hlsq.squarefree_of_dvd hdvd,
    Nat.Coprime.coprime_dvd_left hdvd hlc⟩
  have : ((d₁ * d₂ : ℕ) : ℝ) ≤ z ^ 2 := by
    push_cast
    have : (1 : ℝ) ≤ d₁ := by exact_mod_cast h11
    have : (1 : ℝ) ≤ d₂ := by exact_mod_cast h21
    nlinarith
  exact (Nat.cast_le.2 hle).trans this

/-- `eq:const-beta`: `β(n) = ∑_{q ∈ 𝒬} w_q c_q(n)` for every `n ∈ ℤ`. -/
theorem beta_expansion (n : ℤ) :
    (beta z z0 n : ℂ) = ∑ q ∈ Qset z z0, (w z z0 q : ℂ) * ramanujanC q n := by
  -- termwise identity for a pair `(d₁, d₂)`
  have hL : ∀ d₁ d₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ →
      (lam z z0 d₁ : ℂ) * (lam z z0 d₂ : ℂ) *
          (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then 1 else 0) =
        ∑ q ∈ Qset z z0, (if q ∣ Nat.lcm d₁ d₂ then
          (lam z z0 d₁ : ℂ) * (lam z z0 d₂ : ℂ) / ((Nat.lcm d₁ d₂ : ℕ) : ℂ) else 0) *
            ramanujanC q n := by
    intro d₁ d₂ hd₁ hd₂
    by_cases h1 : lam z z0 d₁ = 0
    · simp [h1]
    by_cases h2 : lam z z0 d₂ = 0
    · simp [h2]
    set L := Nat.lcm d₁ d₂ with hLdef
    have hL1 : 1 ≤ L := Nat.lcm_pos (by omega) (by omega)
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have hind := indicator_eq_sum_ramanujanC L hL1 n
    have hfilt : (Qset z z0).filter (fun q => q ∣ L) = L.divisors := by
      ext q
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨mem_Qset_of_dvd_lcm h1 h2 (Nat.pos_of_dvd_of_pos h (by omega)) h, h⟩
    have e : ∀ q ∈ Qset z z0, (if q ∣ L then
        (lam z z0 d₁ : ℂ) * (lam z z0 d₂ : ℂ) / (L : ℂ) else 0) * ramanujanC q n =
        if q ∣ L then (lam z z0 d₁ : ℂ) * (lam z z0 d₂ : ℂ) / (L : ℂ) * ramanujanC q n
        else 0 := by
      intro q _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter, hfilt, ← Finset.mul_sum, ← hind]
    split_ifs
    · field_simp
    · simp
  -- expand both sides
  have hlhs : (beta z z0 n : ℂ) = ∑ d₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ d₂ ∈ Finset.Icc 1 ⌊z⌋₊,
      (lam z z0 d₁ : ℂ) * (lam z z0 d₂ : ℂ) *
        (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then 1 else 0) := by
    unfold beta
    push_cast
    rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    have : (((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n) ↔ ((d₁ : ℤ) ∣ n ∧ (d₂ : ℤ) ∣ n) := by
      simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
    by_cases ha : (d₁ : ℤ) ∣ n <;> by_cases hb : (d₂ : ℤ) ∣ n <;> simp [ha, hb, this]
  rw [hlhs]
  have hrhs : ∑ q ∈ Qset z z0, (w z z0 q : ℂ) * ramanujanC q n =
      ∑ d₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ d₂ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ q ∈ Qset z z0,
        (if q ∣ Nat.lcm d₁ d₂ then
          (lam z z0 d₁ : ℂ) * (lam z z0 d₂ : ℂ) / ((Nat.lcm d₁ d₂ : ℕ) : ℂ) else 0) *
            ramanujanC q n := by
    unfold w
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
  exact hL d₁ d₂ (Finset.mem_Icc.1 hd₁).1 (Finset.mem_Icc.1 hd₂).1

end Ramanujan

/-! ## Facts (F) and (C) of §4.4 -/

section Arcs

lemma distZ_le_abs_sub_int (x : ℝ) (m : ℤ) : distZ x ≤ |x - m| := round_le x m

/-- **(C) Counting in an arc.**  If the points `x i` (`i ∈ S`) are pairwise at distance
`≥ σ > 0` in `ℝ/ℤ` and all lie in the open arc of length `ℓ ≥ 0` centred at `c`, then
`#S < 1 + ℓ/σ`. -/
theorem card_in_arc {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c σ ℓ : ℝ) (hσ : 0 < σ)
    (hℓ : 0 ≤ ℓ) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → σ ≤ distZ (x i - x j))
    (harc : ∀ i ∈ S, distZ (x i - c) < ℓ / 2) : (S.card : ℝ) < 1 + ℓ / σ := by
  set u : ι → ℝ := fun i => x i - c - round (x i - c) with hu
  have hu_abs : ∀ i ∈ S, |u i| < ℓ / 2 := fun i hi => harc i hi
  set f : ι → ℕ := fun i => ⌊(u i + ℓ / 2) / σ⌋₊ with hf
  have hnn : ∀ i ∈ S, 0 ≤ (u i + ℓ / 2) / σ := by
    intro i hi
    have := (abs_lt.1 (hu_abs i hi)).1
    exact div_nonneg (by linarith) hσ.le
  have hmaps : ∀ i ∈ S, f i ∈ Finset.range ⌈ℓ / σ⌉₊ := by
    intro i hi
    rw [Finset.mem_range]
    have h1 : (u i + ℓ / 2) / σ < ℓ / σ := by
      have := (abs_lt.1 (hu_abs i hi)).2
      exact div_lt_div_of_pos_right (by linarith) hσ
    have h2 : ((f i : ℕ) : ℝ) ≤ (u i + ℓ / 2) / σ := Nat.floor_le (hnn i hi)
    have h3 : ℓ / σ ≤ (⌈ℓ / σ⌉₊ : ℝ) := Nat.le_ceil _
    exact_mod_cast (h2.trans_lt h1).trans_le h3
  have hinj : Set.InjOn f S := by
    intro i hi j hj hij
    by_contra hne
    have hs := hsep i hi j hj hne
    have hi' := (Nat.floor_eq_iff (hnn i hi)).1 (rfl : f i = f i)
    have hj' := (Nat.floor_eq_iff (hnn j hj)).1 (hij.symm : f j = f i)
    have hlt : |u i - u j| < σ := by
      have h1 : |(u i + ℓ / 2) / σ - (u j + ℓ / 2) / σ| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hi'.1, hi'.2, hj'.1, hj'.2]
      rw [← sub_div, abs_div, abs_of_pos hσ, div_lt_one hσ] at h1
      simpa using h1
    have hle : distZ (x i - x j) ≤ |u i - u j| := by
      have := distZ_le_abs_sub_int (x i - x j) (round (x i - c) - round (x j - c))
      convert this using 2
      simp only [hu]
      push_cast
      ring
    linarith
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hcard
  have := Nat.ceil_lt_add_one (div_nonneg hℓ hσ.le)
  have hc : (S.card : ℝ) ≤ ⌈ℓ / σ⌉₊ := by exact_mod_cast hcard
  linarith

/-- **(F) Farey spacing.**  Distinct reduced fractions `a/D`, `a'/D'` (`0 ≤ a < D`,
`0 ≤ a' < D'`) are at distance `≥ 1/(D D')` in `ℝ/ℤ`. -/
theorem farey_spacing {D D' a a' : ℕ} (hD : 0 < D) (hD' : 0 < D') (ha : a < D) (ha' : a' < D')
    (hc : Nat.Coprime a D) (hc' : Nat.Coprime a' D') (hne : (D, a) ≠ (D', a')) :
    1 / ((D : ℝ) * D') ≤ distZ ((a : ℝ) / D - (a' : ℝ) / D') := by
  set k := round ((a : ℝ) / D - (a' : ℝ) / D') with hk
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDr' : (0 : ℝ) < D' := by exact_mod_cast hD'
  set N : ℤ := (a : ℤ) * D' - (a' : ℤ) * D - k * D * D' with hN
  have hval : (a : ℝ) / D - (a' : ℝ) / D' - k = (N : ℝ) / ((D : ℝ) * D') := by
    rw [hN]; push_cast; field_simp
  have hN0 : N ≠ 0 := by
    intro h0
    apply hne
    have e1 : (a : ℤ) * D' = D * ((a' : ℤ) + k * D') := by linear_combination h0
    have e2 : (a' : ℤ) * D = D' * ((a : ℤ) - k * D) := by linear_combination -h0
    have d1 : (D : ℤ) ∣ (a : ℤ) * D' := ⟨_, e1⟩
    have d2 : (D' : ℤ) ∣ (a' : ℤ) * D := ⟨_, e2⟩
    have d1' : D ∣ a * D' := by exact_mod_cast d1
    have d2' : D' ∣ a' * D := by exact_mod_cast d2
    have hDD : D ∣ D' := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hc) d1'
    have hDD' : D' ∣ D := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hc') d2'
    have hEq : D = D' := Nat.dvd_antisymm hDD hDD'
    subst hEq
    have e3 : ((a : ℤ) - a') * D = k * D * D := by linear_combination h0
    have e4 : (a : ℤ) - a' = k * D := by
      have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
      have := mul_right_cancel₀ hD0 (by linear_combination e3 : ((a : ℤ) - a') * D = (k * D) * D)
      exact this
    have hlt1 : (a : ℤ) - a' < D := by omega
    have hlt2 : -(D : ℤ) < (a : ℤ) - a' := by omega
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · have : k * (D : ℤ) ≤ -D := by nlinarith
        omega
      · exact h
      · have : (D : ℤ) ≤ k * D := by nlinarith
        omega
    rw [hk0, zero_mul] at e4
    have : a = a' := by omega
    rw [this]
  unfold distZ
  rw [← hk, hval, abs_div, abs_of_pos (mul_pos hDr hDr')]
  apply div_le_div_of_nonneg_right _ (mul_pos hDr hDr').le
  have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN0
  exact_mod_cast this

/-- The reduced denominator `qr` determines `q` and `r` when `(q, M) = 1` and `r ∣ M`. -/
lemma mul_inj_of_coprime {M q q' r r' : ℕ} (hM : 0 < M) (hq : Nat.Coprime q M)
    (hq' : Nat.Coprime q' M) (hr : r ∣ M) (hr' : r' ∣ M) (h : q * r = q' * r') :
    q = q' ∧ r = r' := by
  have key : ∀ {q r : ℕ}, Nat.Coprime q M → r ∣ M → Nat.gcd (q * r) M = r := by
    intro q r hq hr
    obtain ⟨s, hs⟩ := hr
    have hsM : s ∣ M := ⟨r, by rw [hs, mul_comm]⟩
    rw [hs, mul_comm r s, Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one
      (Nat.Coprime.coprime_dvd_right hsM hq), one_mul]
  have hrr : r = r' := by rw [← key hq hr, ← key hq' hr', h]
  subst hrr
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr hM
  exact ⟨Nat.eq_of_mul_eq_mul_right hr0 h, rfl⟩

end Arcs

/-! ## The dyadic off-diagonal lemma (`lem:const-dyadic`) -/

section Dyadic

variable {z z0 : ℝ}

/-- The residues `a mod qr`, `(a, qr) = 1`, with `‖γ + a/(qr)‖ < δ'`. -/
def arcSet (γ δ' : ℝ) (q r : ℕ) : Finset ℕ :=
  (Finset.range (q * r)).filter (fun a => Nat.Coprime a (q * r) ∧ distZ (γ + a / (q * r)) < δ')

/-- Counting the fractions `a/(qr)` (`q ∈ S`, `r ∣ M`, `qr ≤ D`) in an arc of length `2δ'`. -/
lemma card_triples_lt {M : ℕ} (hM : 0 < M) (Sq : Finset ℕ)
    (hSq : ∀ q ∈ Sq, 1 ≤ q ∧ Nat.Coprime q M) (γ δ' D : ℝ) (hδ' : 0 < δ') (hD : 0 < D)
    (hqD : ∀ q ∈ Sq, ∀ r ∈ M.divisors, ((q : ℝ) * r) ≤ D) :
    (∑ q ∈ Sq, ∑ r ∈ M.divisors, ((arcSet γ δ' q r).card : ℝ)) < 1 + 2 * δ' * D ^ 2 := by
  set T := (Sq ×ˢ M.divisors).sigma (fun x => arcSet γ δ' x.1 x.2) with hT
  have hcardT : (T.card : ℝ) = ∑ q ∈ Sq, ∑ r ∈ M.divisors, ((arcSet γ δ' q r).card : ℝ) := by
    rw [hT, Finset.card_sigma, Finset.sum_product]
    push_cast
    rfl
  rw [← hcardT]
  have hσ : (0 : ℝ) < 1 / D ^ 2 := by positivity
  have key := card_in_arc T (fun y => (y.2 : ℝ) / ((y.1.1 : ℝ) * y.1.2)) (-γ) (1 / D ^ 2)
    (2 * δ') hσ (by linarith) ?_ ?_
  · have : 2 * δ' / (1 / D ^ 2) = 2 * δ' * D ^ 2 := by field_simp
    rw [this] at key
    exact key
  · rintro ⟨⟨q, r⟩, a⟩ hy ⟨⟨q', r'⟩, a'⟩ hy' hne
    simp only [hT, Finset.mem_sigma, Finset.mem_product, Nat.mem_divisors, arcSet,
      Finset.mem_filter, Finset.mem_range] at hy hy'
    obtain ⟨⟨hq, hr, -⟩, ha, hac, -⟩ := hy
    obtain ⟨⟨hq', hr', -⟩, ha', hac', -⟩ := hy'
    have hq1 := hSq q hq
    have hq1' := hSq q' hq'
    have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr hM
    have hr0' : 0 < r' := Nat.pos_of_dvd_of_pos hr' hM
    have hne' : (q * r, a) ≠ (q' * r', a') := by
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := mul_inj_of_coprime hM hq1.2 hq1'.2 hr hr' h.1
      apply hne
      subst h1; subst h2; rw [h.2]
    have hF := farey_spacing (Nat.mul_pos (by omega) hr0) (Nat.mul_pos (by omega) hr0') ha ha'
      hac hac' hne'
    push_cast at hF
    simp only
    refine le_trans ?_ hF
    have h1 := hqD q hq r (Nat.mem_divisors.2 ⟨hr, hM.ne'⟩)
    have h2 := hqD q' hq' r' (Nat.mem_divisors.2 ⟨hr', hM.ne'⟩)
    have hp1 : (0 : ℝ) < (q : ℝ) * r := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq1.1
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      nlinarith
    have hp2 : (0 : ℝ) < (q' : ℝ) * r' := by
      have : (1 : ℝ) ≤ q' := by exact_mod_cast hq1'.1
      have : (1 : ℝ) ≤ r' := by exact_mod_cast hr0'
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul h1 h2 hp2.le hD.le]
  · rintro ⟨⟨q, r⟩, a⟩ hy
    simp only [hT, Finset.mem_sigma, Finset.mem_product, Nat.mem_divisors, arcSet,
      Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨-, -, -, hd⟩ := hy
    simp only
    have : (a : ℝ) / ((q : ℝ) * r) - -γ = γ + a / (q * r) := by ring
    rw [this]
    linarith

lemma two_pow_mul_rpow (k : ℕ) {Q₁ : ℝ} (hQ : 0 < Q₁) (s : ℝ) :
    ((2 : ℝ) ^ k * Q₁) ^ s = ((2 : ℝ) ^ s) ^ k * Q₁ ^ s := by
  rw [Real.mul_rpow (by positivity) hQ.le, ← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num),
    mul_comm (k : ℝ) s, Real.rpow_mul (by norm_num), Real.rpow_natCast]

lemma geom_sum_le_two_mul {R : ℝ} (hR : 2 ≤ R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), R ^ k ≤ 2 * R ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ R ^ n := pow_nonneg (by linarith) n
    nlinarith

/-- The dyadic blocks: for `q > Q₁`, the least `k` with `q ≤ 2^{k+1} Q₁`. -/
lemma exists_block {Q₁ : ℝ} (hQ₁ : 1 ≤ Q₁) (x : ℝ) : ∃ k : ℕ, x ≤ 2 ^ (k + 1) * Q₁ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  have h0 : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  nlinarith

/-- **`lem:const-dyadic`.**  For `z₀ ≥ 8`, `z ≥ 1`, `M ∣ P(z₀)`, `0 < δ' ≤ 1/2`, `Q₁ ≥ 1`,
`2δ'(MQ₁)² ≤ 1` and every `γ`:
`∑_{q∈𝒬, q>1} ∑_{r∣M} |G w_q|/φ(r) · #{a mod qr : (a,qr)=1, ‖γ + a/(qr)‖ < δ'} ≤ 1/(z₀−1) + E`. -/
theorem dyadic (hz0 : 8 ≤ z0) (hz : 1 ≤ z) (M : ℕ) (hM : M ∣ Shared.primorialBelow z0)
    (δ' Q₁ : ℝ) (hδ' : 0 < δ') (hδ'2 : δ' ≤ 1 / 2) (hQ₁ : 1 ≤ Q₁)
    (h2 : 2 * δ' * (M * Q₁) ^ 2 ≤ 1) (γ : ℝ) :
    ∑ q ∈ (Qset z z0).filter (1 < ·), ∑ r ∈ M.divisors,
        |G z z0 * w z z0 q| / Nat.totient r *
          (((Finset.range (q * r)).filter (fun a => Nat.Coprime a (q * r) ∧
            distZ (γ + a / (q * r)) < δ')).card : ℝ)
      ≤ 1 / (z0 - 1) + (Q₁ ^ (-(1 - eta z0)) / (1 - (2 : ℝ) ^ (-(1 - eta z0))) +
          16 * δ' * M ^ 2 * z ^ (2 + 2 * eta z0)) := by
  classical
  set η := eta z0 with hηdef
  have hη0 : 0 ≤ η := eta_nonneg z0 (by linarith)
  have hη1 : η ≤ 0.4838 := (eta_le hz0).2
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM (primorialBelow_pos z0)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hQ0 : 0 < Q₁ := by linarith
  have hz01 : (0 : ℝ) < z0 - 1 := by linarith
  have hcopM : ∀ q ∈ Qset z z0, 1 ≤ q ∧ Nat.Coprime q M := fun q hq =>
    ⟨(mem_Qset.1 hq).1.1, Nat.Coprime.coprime_dvd_right hM (mem_Qset.1 hq).2.2⟩
  have hrM : ∀ r ∈ M.divisors, (r : ℝ) ≤ M := fun r hr => by
    exact_mod_cast Nat.le_of_dvd hM0 (Nat.dvd_of_mem_divisors hr)
  set C : ℕ → ℝ := fun q => ∑ r ∈ M.divisors, ((arcSet γ δ' q r).card : ℝ) with hC
  set W : ℕ → ℝ := fun q => |G z z0 * w z z0 q| with hW
  have hC0 : ∀ q, 0 ≤ C q := fun q => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- Step 0: drop `1/φ(r)`
  have step0 : ∑ q ∈ (Qset z z0).filter (1 < ·), ∑ r ∈ M.divisors,
        |G z z0 * w z z0 q| / Nat.totient r *
          (((Finset.range (q * r)).filter (fun a => Nat.Coprime a (q * r) ∧
            distZ (γ + a / (q * r)) < δ')).card : ℝ) ≤
      ∑ q ∈ (Qset z z0).filter (1 < ·), W q * C q := by
    refine Finset.sum_le_sum fun q _ => ?_
    rw [hC, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hφ : (1 : ℝ) ≤ Nat.totient r := by
      exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_mem_divisors hr)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact div_le_self (abs_nonneg _) hφ
  refine step0.trans ?_
  have hsplit := (Finset.sum_filter_add_sum_filter_not ((Qset z z0).filter (1 < ·))
    (fun q : ℕ => (q : ℝ) ≤ Q₁) (fun q => W q * C q)).symm
  rw [hsplit]
  -- Step 1: small moduli
  have small : ∑ q ∈ ((Qset z z0).filter (1 < ·)).filter (fun q : ℕ => (q : ℝ) ≤ Q₁), W q * C q ≤
      1 / (z0 - 1) := by
    set S1 := ((Qset z z0).filter (1 < ·)).filter (fun q : ℕ => (q : ℝ) ≤ Q₁) with hS1
    have hS1q : ∀ q ∈ S1, q ∈ Qset z z0 ∧ 1 < q ∧ (q : ℝ) ≤ Q₁ := by
      intro q hq
      simp only [hS1, Finset.mem_filter] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2⟩
    have hcount : ∑ q ∈ S1, C q ≤ 1 := by
      have hlt := card_triples_lt hM0 S1 (fun q hq => hcopM q (hS1q q hq).1) γ δ' (M * Q₁)
        hδ' (by positivity) (fun q hq r hr => by
          have := (hS1q q hq).2.2
          have := hrM r hr
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith)
      have hnat : ∑ q ∈ S1, C q =
          ((∑ q ∈ S1, ∑ r ∈ M.divisors, (arcSet γ δ' q r).card : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hnat] at hlt ⊢
      have : ((∑ q ∈ S1, ∑ r ∈ M.divisors, (arcSet γ δ' q r).card : ℕ) : ℝ) < 2 := by
        linarith
      have : (∑ q ∈ S1, ∑ r ∈ M.divisors, (arcSet γ δ' q r).card : ℕ) < 2 := by
        exact_mod_cast this
      have : (∑ q ∈ S1, ∑ r ∈ M.divisors, (arcSet γ δ' q r).card : ℕ) ≤ 1 := by omega
      exact_mod_cast this
    calc ∑ q ∈ S1, W q * C q ≤ ∑ q ∈ S1, 1 / (z0 - 1) * C q := by
          refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (hC0 q)
          exact abs_Gw_le_inv hz hz0 q (hS1q q hq).1 (hS1q q hq).2.1
      _ = 1 / (z0 - 1) * ∑ q ∈ S1, C q := by rw [Finset.mul_sum]
      _ ≤ 1 / (z0 - 1) * 1 := mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = 1 / (z0 - 1) := mul_one _
  -- Step 2: dyadic blocks
  set S2 := ((Qset z z0).filter (1 < ·)).filter (fun q : ℕ => ¬ (q : ℝ) ≤ Q₁) with hS2
  have hS2q : ∀ q ∈ S2, q ∈ Qset z z0 ∧ Q₁ < q := by
    intro q hq
    simp only [hS2, Finset.mem_filter, not_le] at hq
    exact ⟨hq.1.1, hq.2⟩
  set kf : ℕ → ℕ := fun q => Nat.find (exists_block hQ₁ (q : ℝ)) with hkf
  have hk_up : ∀ q : ℕ, (q : ℝ) ≤ 2 ^ (kf q + 1) * Q₁ := fun q =>
    Nat.find_spec (exists_block hQ₁ (q : ℝ))
  have hk_low : ∀ q : ℕ, Q₁ < q → 2 ^ (kf q) * Q₁ < q := by
    intro q hq
    rcases Nat.eq_zero_or_pos (kf q) with h0 | hpos
    · rw [h0]; simpa using hq
    · have := Nat.find_min (exists_block hQ₁ (q : ℝ)) (Nat.sub_lt hpos one_pos)
      change ¬ (q : ℝ) ≤ 2 ^ (kf q - 1 + 1) * Q₁ at this
      rw [Nat.sub_add_cancel hpos] at this
      push Not at this
      exact this
  set N := ⌈z ^ 2⌉₊ + 1 with hN
  set Kset := (Finset.range N).filter (fun k => (2 : ℝ) ^ k * Q₁ < z ^ 2) with hK
  have hmaps : ∀ q ∈ S2, kf q ∈ Kset := by
    intro q hq
    obtain ⟨hqQ, hqQ₁⟩ := hS2q q hq
    have hqz : (q : ℝ) ≤ z ^ 2 := by
      have := (mem_Qset.1 hqQ).1.2
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
    have hlow := hk_low q hqQ₁
    simp only [hK, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hlow.trans_le hqz⟩
    have h1 : (kf q : ℝ) < 2 ^ (kf q) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (kf q) ≤ 2 ^ (kf q) * Q₁ := le_mul_of_one_le_right (by positivity) hQ₁
    have h3 : z ^ 2 ≤ (⌈z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have : (kf q : ℝ) < ⌈z ^ 2⌉₊ := by linarith
    have : kf q < ⌈z ^ 2⌉₊ := by exact_mod_cast this
    omega
  set ρ : ℝ := (2 : ℝ) ^ (-(1 - η)) with hρ
  set R : ℝ := (2 : ℝ) ^ (1 + η) with hR
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hR2 : 2 ≤ R := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (1 : ℝ) ≤ 1 + η)
    simpa using this
  have block : ∀ k ∈ Kset, ∑ q ∈ S2.filter (fun q => kf q = k), W q * C q ≤
      ((2 : ℝ) ^ k * Q₁) ^ (-(1 - η)) + 8 * δ' * M ^ 2 * ((2 : ℝ) ^ k * Q₁) ^ (1 + η) := by
    intro k _
    set x : ℝ := (2 : ℝ) ^ k * Q₁ with hx
    have hx0 : 0 < x := by positivity
    set S := S2.filter (fun q => kf q = k) with hS
    have hSq : ∀ q ∈ S, q ∈ Qset z z0 ∧ x < q ∧ (q : ℝ) ≤ 2 * x := by
      intro q hq
      simp only [hS, Finset.mem_filter] at hq
      obtain ⟨hq2, hkq⟩ := hq
      obtain ⟨hqQ, hqQ₁⟩ := hS2q q hq2
      refine ⟨hqQ, ?_, ?_⟩
      · rw [hx, ← hkq]; exact hk_low q hqQ₁
      · have := hk_up q
        rw [hkq, pow_succ] at this
        rw [hx]; linarith
    have hcount : ∑ q ∈ S, C q < 1 + 2 * δ' * (2 * x * M) ^ 2 :=
      card_triples_lt hM0 S (fun q hq => hcopM q (hSq q hq).1) γ δ' (2 * x * M) hδ'
        (by positivity) (fun q hq r hr => by
          have := (hSq q hq).2.2
          have := hrM r hr
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
          nlinarith)
    have hWq : ∀ q ∈ S, W q ≤ x ^ (-(1 - η)) := by
      intro q hq
      obtain ⟨hqQ, hxq, -⟩ := hSq q hq
      refine (abs_Gw_le_rpow hz (by linarith) q hqQ).trans ?_
      rw [show -1 + eta z0 = -(1 - η) by rw [hηdef]; ring]
      exact Real.rpow_le_rpow_of_nonpos hx0 hxq.le (by linarith)
    calc ∑ q ∈ S, W q * C q ≤ ∑ q ∈ S, x ^ (-(1 - η)) * C q :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hWq q hq) (hC0 q)
      _ = x ^ (-(1 - η)) * ∑ q ∈ S, C q := by rw [Finset.mul_sum]
      _ ≤ x ^ (-(1 - η)) * (1 + 2 * δ' * (2 * x * M) ^ 2) :=
          mul_le_mul_of_nonneg_left hcount.le (by positivity)
      _ = x ^ (-(1 - η)) + 8 * δ' * M ^ 2 * (x ^ (-(1 - η)) * x ^ (2 : ℝ)) := by
          rw [Real.rpow_two]; ring
      _ = x ^ (-(1 - η)) + 8 * δ' * M ^ 2 * x ^ (1 + η) := by
          rw [← Real.rpow_add hx0]; congr 2; ring
  have big : ∑ q ∈ S2, W q * C q ≤
      Q₁ ^ (-(1 - η)) / (1 - ρ) + 16 * δ' * M ^ 2 * z ^ (2 + 2 * η) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum block).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have sum1 : ∑ k ∈ Kset, ((2 : ℝ) ^ k * Q₁) ^ (-(1 - η)) ≤ Q₁ ^ (-(1 - η)) / (1 - ρ) := by
      have e : ∑ k ∈ Kset, ((2 : ℝ) ^ k * Q₁) ^ (-(1 - η)) =
          (∑ k ∈ Kset, ρ ^ k) * Q₁ ^ (-(1 - η)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [two_pow_mul_rpow _ hQ0]
      rw [e, div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc ∑ k ∈ Kset, ρ ^ k ≤ ∑ k ∈ Finset.range N, ρ ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ => pow_nonneg hρ0.le k)
        _ ≤ (1 - ρ)⁻¹ := by
            rw [Finset.range_eq_Ico]
            have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hρ0.le hρ1
            rw [pow_zero, one_div] at this
            exact this
    have sum2 : ∑ k ∈ Kset, ((2 : ℝ) ^ k * Q₁) ^ (1 + η) ≤ 2 * z ^ (2 + 2 * η) := by
      rcases Kset.eq_empty_or_nonempty with hE | hNe
      · rw [hE, Finset.sum_empty]; positivity
      · set kstar := Kset.max' hNe with hks
        have hkmem := Finset.max'_mem Kset hNe
        have hklt : (2 : ℝ) ^ kstar * Q₁ < z ^ 2 := by
          rw [← hks] at hkmem
          exact (Finset.mem_filter.1 hkmem).2
        calc ∑ k ∈ Kset, ((2 : ℝ) ^ k * Q₁) ^ (1 + η)
            ≤ ∑ k ∈ Finset.range (kstar + 1), ((2 : ℝ) ^ k * Q₁) ^ (1 + η) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                rw [Finset.mem_range, Nat.lt_succ_iff]
                exact Finset.le_max' Kset k hk
              · intro k _ _; positivity
          _ = (∑ k ∈ Finset.range (kstar + 1), R ^ k) * Q₁ ^ (1 + η) := by
              simp_rw [two_pow_mul_rpow _ hQ0]; rw [Finset.sum_mul]
          _ ≤ 2 * R ^ kstar * Q₁ ^ (1 + η) :=
              mul_le_mul_of_nonneg_right (geom_sum_le_two_mul hR2 kstar) (by positivity)
          _ = 2 * ((2 : ℝ) ^ kstar * Q₁) ^ (1 + η) := by rw [two_pow_mul_rpow _ hQ0]; ring
          _ ≤ 2 * (z ^ 2) ^ (1 + η) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact Real.rpow_le_rpow (by positivity) hklt.le (by linarith)
          _ = 2 * z ^ (2 + 2 * η) := by
              rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]
              congr 2; ring
    have h8 : (0 : ℝ) ≤ 8 * δ' * M ^ 2 := by positivity
    calc ∑ k ∈ Kset, ((2 : ℝ) ^ k * Q₁) ^ (-(1 - η)) +
          8 * δ' * M ^ 2 * ∑ k ∈ Kset, ((2 : ℝ) ^ k * Q₁) ^ (1 + η)
        ≤ Q₁ ^ (-(1 - η)) / (1 - ρ) + 8 * δ' * M ^ 2 * (2 * z ^ (2 + 2 * η)) :=
          add_le_add sum1 (mul_le_mul_of_nonneg_left sum2 h8)
      _ = Q₁ ^ (-(1 - η)) / (1 - ρ) + 16 * δ' * M ^ 2 * z ^ (2 + 2 * η) := by ring
  have := add_le_add small big
  linarith

end Dyadic

/-! ## The interface package for `ConstantMain` -/

section Package

/-- `lem:const-dyadic` with `M = 1`, in the form used by the interface. -/
theorem dyadic_one {z z0 : ℝ} (hz0 : 8 ≤ z0) (hz : 1 ≤ z) (γ δ' Q₁ : ℝ) (hδ' : 0 < δ')
    (hδ'2 : δ' ≤ 1 / 2) (hQ₁ : 1 ≤ Q₁) (h2 : 2 * δ' * Q₁ ^ 2 ≤ 1) :
    G z z0 * ∑ q ∈ (Qset z z0).filter (fun q => 1 < q), |w z z0 q| *
        (((Finset.range q).filter
          (fun a => Nat.Coprime a q ∧ distZ (γ + (a : ℝ) / (q : ℝ)) < δ')).card : ℝ)
      ≤ 1 / (z0 - 1) +
        (Q₁ ^ (-(1 - eta z0)) / (1 - (2 : ℝ) ^ (-(1 - eta z0))) +
          16 * δ' * z ^ (2 + 2 * eta z0)) := by
  have hG := G_pos (z0 := z0) hz
  have hd := dyadic hz0 hz 1 (one_dvd _) δ' Q₁ hδ' hδ'2 hQ₁ (by simpa using h2) γ
  simp only [Nat.divisors_one, Finset.sum_singleton, Nat.totient_one, Nat.cast_one, div_one,
    mul_one, one_pow] at hd
  rw [Finset.mul_sum]
  convert hd using 2 with q _
  rw [abs_mul, abs_of_pos hG, mul_assoc]

/-- The interface `SieveMajorantPackage` from Ramaré's enveloping sieve with `τ = 1`
(`Q = 𝒬(z₀, z)`, `w = w_q(z; z₀)`, `G = G(z; z₀)`, `η = η(z₀)`, `β = β_{z₀,z}`), taking the
van Lint–Richert inequality as an argument.  The unconditional version is
`sieveMajorantPackage` (below), which plugs in `vanLint_richert`. -/
theorem sieveMajorantPackage_of_vLR (H_Classical_vLR : Interface.VanLintRichert) :
    ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z → Interface.SieveMajorantPackage z0 z := by
  intro z0 z hz0 hz
  refine ⟨Qset z z0, w z z0, G z z0, eta z0, beta z z0, one_mem_Qset hz,
    fun q hq => (mem_Qset.1 hq).1.1, G_pos hz, w_one hz, beta_nonneg,
    fun p hp hpz => beta_prime hz p hp hpz, fun n => beta_expansion n,
    H_Classical_vLR z z0 (by linarith) hz, eta_nonneg z0 (by linarith), (eta_le hz0).2,
    eta_mul_log_le hz0, ?_⟩
  intro γ δ' Q₁ hδ' hδ'2 hQ₁ h2
  exact dyadic_one hz0 hz γ δ' Q₁ hδ' hδ'2 hQ₁ h2

end Package

/-! ## Ramaré's closed form (`lem:const-Ra31`) -/

section ClosedForm

/-- `φ₂(m) = ∏_{p ∣ m} (p − 2)`. -/
def phi2 (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)

/-- `ξ_q(y) = ∑_{q₁q₂q₃ = q, q₁q₃ ≤ y, q₂q₃ ≤ y} μ(q₃) φ₂(q₃)/φ(q₃)`.  The ordered
factorisations `q = q₁q₂q₃` are enumerated as `q₃ ∣ q`, `q₁ ∣ q/q₃`, `q₂ = q/q₃/q₁`. -/
def xi (q : ℕ) (y : ℝ) : ℝ :=
  ∑ q₃ ∈ q.divisors, ∑ q₁ ∈ (q / q₃).divisors,
    if ((q₁ * q₃ : ℕ) : ℝ) ≤ y ∧ ((q / q₃ / q₁ * q₃ : ℕ) : ℝ) ≤ y then
      (ArithmeticFunction.moebius q₃ : ℝ) * phi2 q₃ / Nat.totient q₃ else 0

/-- `G_{[q]} = ∑_{ℓ ≤ z/√q, (ℓ, q P(z₀)) = 1} μ²(ℓ)/φ(ℓ) · ξ_q(z/ℓ)`. -/
def Gbracket (z z0 : ℝ) (q : ℕ) : ℝ :=
  ∑ ℓ ∈ (Finset.Icc 1 ⌊z / Real.sqrt q⌋₊).filter
      (fun ℓ => Squarefree ℓ ∧ Nat.Coprime ℓ (q * Shared.primorialBelow z0)),
    (1 : ℝ) / Nat.totient ℓ * xi q (z / ℓ)

lemma sum_divisors_prod_primes {M : Type*} [AddCommMonoid M] {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (f : ℕ → M) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, f d = ∑ D ∈ S.powerset, f (∏ p ∈ D, p) := by
  have hsq := squarefree_prod_primes hS
  have hne := prod_primes_ne_zero hS
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun D => ∏ p ∈ D, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_powerset]
    have := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hne
    rwa [Nat.primeFactors_prod hS] at this
  · intro D hD
    rw [Nat.mem_divisors]
    exact ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.1 hD), hne⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro D hD
    exact Nat.primeFactors_prod fun p hp => hS p (Finset.mem_powerset.1 hD hp)
  · intro d hd
    rw [Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]

lemma prod_ell_eq_zero {Q B₁ B₂ : Finset ℕ} (hB₁ : B₁ ⊆ Q) (hB₂ : B₂ ⊆ Q)
    (h : B₁ ∪ B₂ ≠ Q) : ∏ p ∈ Q, ell Q B₁ B₂ p = 0 := by
  have : ¬ Q ⊆ B₁ ∪ B₂ := fun h' => h (Finset.Subset.antisymm (Finset.union_subset hB₁ hB₂) h')
  obtain ⟨x, hxQ, hx⟩ := Finset.not_subset.1 this
  have h1 : x ∉ B₁ := fun h => hx (Finset.mem_union_left _ h)
  have h2 : x ∉ B₂ := fun h => hx (Finset.mem_union_right _ h)
  exact Finset.prod_eq_zero hxQ (by simp [ell, h1, h2, hxQ])

/-- `Ξ(Y) = ∑_{B₁,B₂ ⊆ Q, ∏B₁ ≤ Y, ∏B₂ ≤ Y} y(B₁) y(B₂) ∏_{p∈Q} ℓ_p`. -/
def Xi (Q : Finset ℕ) (Y : ℝ) : ℝ :=
  ∑ B₁ ∈ Q.powerset, ∑ B₂ ∈ Q.powerset,
    if ∏ p ∈ B₁, (p : ℝ) ≤ Y ∧ ∏ p ∈ B₂, (p : ℝ) ≤ Y then
      yS B₁ * yS B₂ * ∏ p ∈ Q, ell Q B₁ B₂ p else 0

lemma Xi_eq_zero {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {Y : ℝ} (hY : 0 ≤ Y)
    (hYQ : Y ^ 2 < ∏ p ∈ Q, (p : ℝ)) : Xi Q Y = 0 := by
  unfold Xi
  refine Finset.sum_eq_zero fun B₁ hB₁ => Finset.sum_eq_zero fun B₂ hB₂ => ?_
  have hB₁' := Finset.mem_powerset.1 hB₁
  have hB₂' := Finset.mem_powerset.1 hB₂
  split_ifs with h
  · by_cases hU : B₁ ∪ B₂ = Q
    · exfalso
      have hp : ∀ {B}, B ⊆ Q → ∀ p ∈ B, p.Prime := fun hB p hp => hQ p (hB hp)
      have hui := Finset.prod_union_inter (s₁ := B₁) (s₂ := B₂) (f := fun p : ℕ => (p : ℝ))
      rw [hU] at hui
      have h1 : (1 : ℝ) ≤ ∏ p ∈ B₁ ∩ B₂, (p : ℝ) :=
        one_le_prod_natCast (hp (Finset.inter_subset_left.trans hB₁'))
      have hQ0 : (0 : ℝ) < ∏ p ∈ Q, (p : ℝ) := prod_natCast_pos hQ
      have hB0 : (0 : ℝ) ≤ ∏ p ∈ B₁, (p : ℝ) := (prod_natCast_pos (hp hB₁')).le
      have : (∏ p ∈ B₁, (p : ℝ)) * ∏ p ∈ B₂, (p : ℝ) ≤ Y ^ 2 := by
        rw [sq]; exact mul_le_mul h.1 h.2 (prod_natCast_pos (hp hB₂')).le hY
      nlinarith
    · rw [prod_ell_eq_zero hB₁' hB₂' hU, mul_zero]
  · rfl

/-- The summand identity behind `lem:const-Ra31`. -/
lemma summand_closed {Q Q₃ Q₁ : Finset ℕ} (hQ₃ : Q₃ ⊆ Q) (hQ₁ : Q₁ ⊆ Q \ Q₃) :
    yS (Q₁ ∪ Q₃) * yS (Q \ Q₁) * ∏ p ∈ Q, ell Q (Q₁ ∪ Q₃) (Q \ Q₁) p =
      ((-1) ^ Q.card * yS Q) * ((-1) ^ Q₃.card * (∏ p ∈ Q₃, ((p : ℝ) - 2)) * yS Q₃) := by
  have hy : ∀ {B}, B ⊆ Q → yS B = ∏ p ∈ Q, (if p ∈ B then ((p : ℝ) - 1)⁻¹ else 1) := by
    intro B hB
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hB, yS]
  have hB1 : Q₁ ∪ Q₃ ⊆ Q := Finset.union_subset (hQ₁.trans Finset.sdiff_subset) hQ₃
  have h2 : ∏ p ∈ Q₃, ((p : ℝ) - 2) = ∏ p ∈ Q, (if p ∈ Q₃ then (p : ℝ) - 2 else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hQ₃]
  rw [hy hB1, hy Finset.sdiff_subset, hy hQ₃, yS, ← prod_ite_neg_one (le_refl Q),
    ← prod_ite_neg_one hQ₃, h2]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hdisj : p ∈ Q₁ → p ∉ Q₃ := fun h => (Finset.mem_sdiff.1 (hQ₁ h)).2
  by_cases h3 : p ∈ Q₃
  · have h1 : p ∉ Q₁ := fun h => hdisj h h3
    simp [ell, h3, h1, hp]
    ring
  · by_cases h1 : p ∈ Q₁
    · simp [ell, h3, h1, hp]
    · simp [ell, h3, h1, hp]

/-- `Ξ(Y) = μ(q)/φ(q) · ξ_q(Y)` for squarefree `q = ∏_{p∈Q} p`. -/
lemma Xi_eq_xi {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (Y : ℝ) :
    Xi Q Y = (ArithmeticFunction.moebius (∏ p ∈ Q, p) : ℝ) /
      (Nat.totient (∏ p ∈ Q, p) : ℝ) * xi (∏ p ∈ Q, p) Y := by
  have hp : ∀ {B}, B ⊆ Q → ∀ p ∈ B, p.Prime := fun hB p hp => hQ p (hB hp)
  -- rewrite `ξ` as a sum over pairs of subsets
  have hxi : xi (∏ p ∈ Q, p) Y = ∑ Q₃ ∈ Q.powerset, ∑ Q₁ ∈ (Q \ Q₃).powerset,
      if (∏ p ∈ Q₁ ∪ Q₃, (p : ℝ)) ≤ Y ∧ (∏ p ∈ Q \ Q₁, (p : ℝ)) ≤ Y then
        (-1) ^ Q₃.card * (∏ p ∈ Q₃, ((p : ℝ) - 2)) * yS Q₃ else 0 := by
    unfold xi
    rw [sum_divisors_prod_primes hQ]
    refine Finset.sum_congr rfl fun Q₃ hQ₃ => ?_
    have hQ₃' := Finset.mem_powerset.1 hQ₃
    have hdiv : (∏ p ∈ Q, p) / ∏ p ∈ Q₃, p = ∏ p ∈ Q \ Q₃, p := by
      rw [← Finset.prod_sdiff hQ₃']
      exact Nat.mul_div_cancel _ (prod_primes_pos (hp hQ₃'))
    rw [hdiv, sum_divisors_prod_primes (hp Finset.sdiff_subset)]
    refine Finset.sum_congr rfl fun Q₁ hQ₁ => ?_
    have hQ₁' := Finset.mem_powerset.1 hQ₁
    have hdiv2 : (∏ p ∈ Q \ Q₃, p) / ∏ p ∈ Q₁, p = ∏ p ∈ ((Q \ Q₃) \ Q₁), p := by
      rw [← Finset.prod_sdiff hQ₁']
      exact Nat.mul_div_cancel _ (prod_primes_pos (hp (hQ₁'.trans Finset.sdiff_subset)))
    have hdisj13 : Disjoint Q₁ Q₃ :=
      Finset.disjoint_of_subset_left hQ₁' Finset.sdiff_disjoint
    have hc1 : ((∏ p ∈ Q₁, p) * ∏ p ∈ Q₃, p : ℕ) = ∏ p ∈ Q₁ ∪ Q₃, p := by
      rw [Finset.prod_union hdisj13]
    have hc2 : ((∏ p ∈ ((Q \ Q₃) \ Q₁), p) * ∏ p ∈ Q₃, p : ℕ) = ∏ p ∈ Q \ Q₁, p := by
      have hd : Disjoint ((Q \ Q₃) \ Q₁) Q₃ :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
      rw [← Finset.prod_union hd]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | h)
        · exact ⟨h1, h3⟩
        · exact ⟨hQ₃' h, fun h' => (Finset.mem_sdiff.1 (hQ₁' h')).2 h⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ Q₃
        · exact Or.inr h3
        · exact Or.inl ⟨⟨h1, h3⟩, h2⟩
    rw [hdiv2, hc1, hc2, moebius_prod_primes (hp hQ₃'), totient_prod_primes (hp hQ₃'), phi2,
      Nat.primeFactors_prod (hp hQ₃')]
    push_cast
    rw [yS, Finset.prod_inv_distrib, div_eq_mul_inv]
  -- restrict `Ξ` to pairs with `B₁ ∪ B₂ = Q` and reindex
  have hXi : Xi Q Y = ∑ x ∈ (Q.powerset ×ˢ Q.powerset).filter (fun x => x.1 ∪ x.2 = Q),
      (if ∏ p ∈ x.1, (p : ℝ) ≤ Y ∧ ∏ p ∈ x.2, (p : ℝ) ≤ Y then
        yS x.1 * yS x.2 * ∏ p ∈ Q, ell Q x.1 x.2 p else 0) := by
    unfold Xi
    rw [Finset.sum_filter_of_ne, Finset.sum_product]
    rintro ⟨B₁, B₂⟩ hx hne
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    by_contra hU
    apply hne
    rw [prod_ell_eq_zero hx.1 hx.2 hU, mul_zero, ite_self]
  rw [hXi, hxi, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun x => (x.2 ∪ x.1, Q \ x.2)) (fun x => ⟨x.1 ∩ x.2, x.1 \ x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Q₃, Q₁⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨Finset.union_subset (hx.2.trans Finset.sdiff_subset) hx.1, Finset.sdiff_subset⟩, ?_⟩
    ext a
    have h1 := @hx.1 a
    have h2 := @hx.2 a
    simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
    tauto
  · rintro ⟨B₁, B₂⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
    simp only [Finset.mem_sigma, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_left.trans hx.1.1, ?_⟩
    intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_inter] at ha ⊢
    exact ⟨hx.1.1 ha.1, fun h => ha.2 h.2⟩
  · rintro ⟨Q₃, Q₁⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    have e1 : (Q₁ ∪ Q₃) ∩ (Q \ Q₁) = Q₃ := by
      ext a
      have h1 := @hx.1 a
      have h2 := @hx.2 a
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at h1 h2 ⊢
      tauto
    have e2 : (Q₁ ∪ Q₃) \ (Q \ Q₁) = Q₁ := by
      ext a
      have h1 := @hx.1 a
      have h2 := @hx.2 a
      simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
      tauto
    simp only [e1, e2]
  · rintro ⟨B₁, B₂⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
    obtain ⟨⟨hB₁, hB₂⟩, hU⟩ := hx
    have e1 : B₁ \ B₂ ∪ B₁ ∩ B₂ = B₁ := Finset.sdiff_union_inter B₁ B₂
    have e2 : Q \ (B₁ \ B₂) = B₂ := by
      ext a
      have h1 := @hB₁ a
      have h2 := @hB₂ a
      have h3 : a ∈ Q ↔ a ∈ B₁ ∪ B₂ := by rw [hU]
      simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2 h3 ⊢
      tauto
    simp only [e1, e2]
  · rintro ⟨Q₃, Q₁⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp only
    rw [moebius_prod_primes hQ, totient_prod_primes hQ, summand_closed hx.1 hx.2]
    have hyQ : (1 : ℝ) / ∏ p ∈ Q, ((p : ℝ) - 1) = yS Q := by
      rw [yS, one_div, Finset.prod_inv_distrib]
    push_cast
    split_ifs
    · rw [← hyQ]; ring
    · simp

/-- **`lem:const-Ra31`** (Ramaré's Lemma 3.1, case `τ = 1`): for every `q ∈ 𝒬`,
`w_q = μ(q)/(φ(q) G) · G_{[q]}/G`. -/
theorem w_closed_form {z z0 : ℝ} (hz : 1 ≤ z) (q : ℕ) (hq : q ∈ Qset z z0) :
    w z z0 q = (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q * G z z0) *
      (Gbracket z z0 q / G z z0) := by
  have hG := (G_pos (z0 := z0) hz).ne'
  set Q := q.primeFactors with hQdef
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsq : Squarefree q := (mem_Qset.1 hq).2.1
  have hqQ : q = ∏ p ∈ Q, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hQU : Q ⊆ Uset z z0 := primeFactors_subset_Uset hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Qset.1 hq).1.1
  set c : ℝ := (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) with hc
  -- `G² w_q = ∑_L y(L) Ξ(z/∏L)`
  have h1 : G z z0 ^ 2 * w z z0 q = ∑ L ∈ (Uset z z0 \ Q).powerset,
      yS L * Xi Q (z / ∏ p ∈ L, (p : ℝ)) := by
    rw [master_formula hz hq]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hLp : ∀ p ∈ L, p.Prime := fun p hp =>
      prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hp))
    have hL0 := prod_natCast_pos hLp
    rw [Xi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B₂ _ => ?_
    simp only [le_div_iff₀ hL0, mul_comm (∏ p ∈ L, (p : ℝ))]
    split_ifs <;> ring
  -- `G_{[q]}` as a sum over `L`
  have h2 : Gbracket z z0 q = ∑ L ∈ (Uset z z0 \ Q).powerset,
      if ∏ p ∈ L, (p : ℝ) ≤ z / Real.sqrt q then yS L * xi q (z / ∏ p ∈ L, (p : ℝ)) else 0 := by
    unfold Gbracket
    have hsqrt : (1 : ℝ) ≤ Real.sqrt q := by rw [Real.one_le_sqrt]; exact hq1
    have hzs : z / Real.sqrt q ≤ z := div_le_self (by linarith) hsqrt
    have hfl : ⌊z / Real.sqrt q⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor hzs
    rw [Finset.filter_congr (q := fun ℓ => Squarefree ℓ ∧ ℓ.primeFactors ⊆ Uset z z0 \ Q)]
    · rw [sum_sqfree_eq_sum_powerset _ (fun p hp => prime_of_mem_Uset (Finset.sdiff_subset hp))]
      refine Finset.sum_congr rfl fun L hL => ?_
      have hLp : ∀ p ∈ L, p.Prime := fun p hp =>
        prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hp))
      rw [inv_totient_prod_primes hLp]
      push_cast
      rfl
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      rw [hqQ, coprime_iff_primeFactors_subset hz hQU hℓ.1 (hℓ.2.trans hfl)]
  -- `Ξ = c ξ`, and the terms with `∏L > z/√q` vanish
  have h3 : ∑ L ∈ (Uset z z0 \ Q).powerset, yS L * Xi Q (z / ∏ p ∈ L, (p : ℝ)) =
      c * Gbracket z z0 q := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hLp : ∀ p ∈ L, p.Prime := fun p hp =>
      prime_of_mem_Uset (Finset.sdiff_subset (Finset.mem_powerset.1 hL hp))
    have hL0 := prod_natCast_pos hLp
    split_ifs with hle
    · rw [Xi_eq_xi hQp, ← hqQ]; ring
    · rw [Xi_eq_zero hQp (div_nonneg (by linarith) hL0.le), mul_zero, mul_zero]
      push Not at hle
      have hs0 : 0 < Real.sqrt q := by positivity
      have hY : z / ∏ p ∈ L, (p : ℝ) < Real.sqrt q := by
        rw [div_lt_iff₀ hL0]
        rw [div_lt_iff₀ hs0] at hle
        linarith
      have hY0 : 0 ≤ z / ∏ p ∈ L, (p : ℝ) := div_nonneg (by linarith) hL0.le
      have : (z / ∏ p ∈ L, (p : ℝ)) ^ 2 < (q : ℝ) := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)
        nlinarith
      rw [hqQ] at this
      push_cast at this
      exact this
  have hmain : G z z0 ^ 2 * w z z0 q = c * Gbracket z z0 q := by rw [h1, h3]
  have hphi : (Nat.totient q : ℝ) ≠ 0 := by
    have : 0 < Nat.totient q := Nat.totient_pos.2 (by exact_mod_cast hq1)
    positivity
  rw [hc] at hmain
  have e : (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q * G z z0) *
      (Gbracket z z0 q / G z z0) =
      ((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) * Gbracket z z0 q) /
        G z z0 ^ 2 := by
    field_simp
  rw [e, ← hmain, mul_div_cancel_left₀ _ (pow_ne_zero 2 hG)]

end ClosedForm

/-! ## The van Lint–Richert inequality (`lem:const-weights` (v)), proved here -/

section VanLintRichert

/-- `∑_{k ≤ N, p ∣ k ⇒ p ∈ S} 1/k ≤ ∏_{p∈S} p/(p−1)`. -/
lemma sum_smooth_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ S), (1 : ℝ) / k ≤
      ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    calc ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ ∅), (1 : ℝ) / k
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
              Nat.primeFactors_eq_empty] at hk
            rw [Finset.mem_singleton]
            omega
          · intro k _ _; positivity
      _ = 1 := by simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    set F := (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ insert p S) with hF
    set F' := (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ S) with hF'
    set φ : ℕ → ℕ × ℕ := fun k => (k.factorization p, k / p ^ k.factorization p) with hφ
    set g : ℕ × ℕ → ℝ := fun x => (1 / (p : ℝ)) ^ x.1 * (1 / (x.2 : ℝ)) with hg
    have hval : ∀ k ∈ F, (1 : ℝ) / k = g (φ k) := by
      intro k hk
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have e := Nat.ordProj_mul_ordCompl_eq_self k p
      have hk' : (k : ℝ) = (p : ℝ) ^ k.factorization p *
          ((k / p ^ k.factorization p : ℕ) : ℝ) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) e
        push_cast at this
        exact this.symm
      simp only [hg, hφ]
      rw [hk', one_div_pow, one_div_mul_one_div]
    have hinj : Set.InjOn φ F := by
      intro a ha b hb hab
      simp only [hφ, Prod.mk.injEq] at hab
      have ea := Nat.ordProj_mul_ordCompl_eq_self a p
      have eb := Nat.ordProj_mul_ordCompl_eq_self b p
      have h2 := hab.2
      rw [hab.1] at h2
      rw [hab.1, h2] at ea
      exact ea.symm.trans eb
    have hmaps : F.image φ ⊆ Finset.range (N + 1) ×ˢ F' := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      simp only [hφ, Finset.mem_product, Finset.mem_range, hF', Finset.mem_filter,
        Finset.mem_Icc]
      have hle : p ^ k.factorization p ≤ k := Nat.ordProj_le p hk0
      refine ⟨?_, ⟨Nat.ordCompl_pos p hk0, (Nat.ordCompl_le k p).trans hk.1.2⟩, ?_⟩
      · have : k.factorization p < p ^ k.factorization p :=
          Nat.lt_pow_self hp.one_lt
        omega
      · intro q hq
        have hqd : q ∣ k := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.ordCompl_dvd k p)
        have hqk : q ∈ k.primeFactors :=
          Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hq, hqd, hk0⟩
        rcases Finset.mem_insert.1 (hk.2 hqk) with h | h
        · exfalso
          subst h
          have hcop := Nat.coprime_ordCompl hp hk0
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop (Nat.dvd_of_mem_primeFactors hq))
        · exact h
    have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [hg]; positivity
    calc ∑ k ∈ F, (1 : ℝ) / k = ∑ k ∈ F, g (φ k) := Finset.sum_congr rfl hval
      _ = ∑ x ∈ F.image φ, g x := (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ F', g x :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun x _ _ => hg0 x
      _ = (∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ j) * ∑ k ∈ F', (1 : ℝ) / k := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ S, (q : ℝ) / ((q : ℝ) - 1) := by
          apply mul_le_mul _ (ih hS') (Finset.sum_nonneg fun k _ => by positivity)
            (by apply div_nonneg <;> linarith)
          have h0 : (0 : ℝ) ≤ 1 / p := by positivity
          have h1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp1
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1) h0 h1
          rw [← Finset.range_eq_Ico, pow_zero] at this
          refine this.trans (le_of_eq ?_)
          field_simp
      _ = ∏ q ∈ insert p S, (q : ℝ) / ((q : ℝ) - 1) := by rw [Finset.prod_insert hpS]

/-- `∑_{m ≤ z, rad(m) = ℓ} 1/m ≤ 1/φ(ℓ)` for squarefree `ℓ`. -/
lemma sum_rad_fiber_le {ℓ : ℕ} (hℓ : Squarefree ℓ) (hℓ0 : ℓ ≠ 0) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∏ p ∈ m.primeFactors, p = ℓ), (1 : ℝ) / m ≤
      1 / (Nat.totient ℓ : ℝ) := by
  set S := ℓ.primeFactors with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hℓS : ℓ = ∏ p ∈ S, p := (Nat.prod_primeFactors_of_squarefree hℓ).symm
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ0
  set E := (Finset.Icc 1 N).filter (fun m => ∏ p ∈ m.primeFactors, p = ℓ) with hE
  have hdvd : ∀ m ∈ E, ℓ ∣ m := by
    intro m hm
    simp only [hE, Finset.mem_filter] at hm
    rw [← hm.2]; exact Nat.prod_primeFactors_dvd m
  have hinj : Set.InjOn (fun m => m / ℓ) E := by
    intro a ha b hb hab
    simp only at hab
    rw [← Nat.div_mul_cancel (hdvd a ha), ← Nat.div_mul_cancel (hdvd b hb), hab]
  have hmaps : E.image (fun m => m / ℓ) ⊆ (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ S) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
    have hdm := hdvd m hm
    simp only [hE, Finset.mem_filter, Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hm0 : m ≠ 0 := by omega
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (Nat.pos_of_ne_zero hℓ0),
      (Nat.div_le_self m ℓ).trans hm.1.2⟩, ?_⟩
    intro q hq
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdm), hm0⟩
    have : m.primeFactors = S := by
      rw [hS, ← hm.2, Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    rw [← this]; exact hqm
  have hval : ∀ m ∈ E, (1 : ℝ) / m = (1 / (ℓ : ℝ)) * (1 / ((m / ℓ : ℕ) : ℝ)) := by
    intro m hm
    have hdm := hdvd m hm
    rw [Nat.cast_div hdm hℓpos.ne']
    have : (0 : ℝ) < m := by
      simp only [hE, Finset.mem_filter, Finset.mem_Icc] at hm
      exact_mod_cast (by omega : 0 < m)
    field_simp
  calc ∑ m ∈ E, (1 : ℝ) / m = ∑ m ∈ E, (1 / (ℓ : ℝ)) * (1 / ((m / ℓ : ℕ) : ℝ)) :=
        Finset.sum_congr rfl hval
    _ = (1 / (ℓ : ℝ)) * ∑ k ∈ E.image (fun m => m / ℓ), (1 : ℝ) / k := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (1 / (ℓ : ℝ)) * ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ S),
          (1 : ℝ) / k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hmaps
          fun k _ _ => by positivity) (by positivity)
    _ ≤ (1 / (ℓ : ℝ)) * ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (sum_smooth_le S hSp N) (by positivity)
    _ = 1 / (Nat.totient ℓ : ℝ) := by
        conv_lhs => rw [hℓS]
        conv_rhs => rw [hℓS, totient_prod_primes hSp]
        push_cast
        rw [Finset.prod_div_distrib]
        have : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) := prod_natCast_pos hSp
        have : (0 : ℝ) < ∏ p ∈ S, ((p : ℝ) - 1) := Finset.prod_pos fun p hp => by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (hSp p hp).two_le
          linarith
        field_simp

/-- `H(z) ≤ ∑_{ℓ ≤ z} μ²(ℓ)/φ(ℓ)`. -/
lemma Hharm_le_sum_sqfree (z : ℝ) :
    Shared.Hharm z ≤
      ∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter Squarefree, (1 : ℝ) / (Nat.totient ℓ : ℝ) := by
  unfold Shared.Hharm
  set rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p with hrad
  have hmaps : ∀ m ∈ Finset.Icc 1 ⌊z⌋₊, rad m ∈ (Finset.Icc 1 ⌊z⌋₊).filter Squarefree := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc, hrad]
    have hpos : 0 < ∏ p ∈ m.primeFactors, p :=
      prod_primes_pos fun p hp => Nat.prime_of_mem_primeFactors hp
    refine ⟨⟨hpos, (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)).trans hm.2⟩,
      Nat.squarefree_prod_primeFactors m⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ
  exact sum_rad_fiber_le hℓ.2 (by omega) ⌊z⌋₊

lemma coprime_primorialBelow_of_le {z0 : ℝ} {p : ℕ} (hp : p.Prime) (hpz : z0 ≤ p) :
    Nat.Coprime p (Shared.primorialBelow z0) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hq
  rw [Nat.coprime_primes hp hq.2]
  rintro rfl
  have : (p : ℝ) < z0 := Nat.lt_ceil.1 hq.1
  linarith

/-- **`lem:const-weights` (v)** (van Lint–Richert): `G(z; z₀) ≥ V(z₀) H(z)`, proved here
(no hypothesis). -/
theorem vanLint_richert : Interface.VanLintRichert := by
  intro z z0 hz0 hz
  set Psm := (Finset.range ⌈z0⌉₊).filter Nat.Prime with hPsm
  set Uall := (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime with hUall
  set D := Uall ∩ Psm with hD
  have hUallp : ∀ p ∈ Uall, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hDsub : D ⊆ Uall := Finset.inter_subset_left
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => hUallp p (hDsub hp)
  -- `Gall = ∑_{ℓ ≤ z, squarefree} 1/φ(ℓ)` as a subset sum
  have hGall : ∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter Squarefree, (1 : ℝ) / (Nat.totient ℓ : ℝ) =
      ∑ A ∈ Uall.powerset, if ∏ p ∈ A, (p : ℝ) ≤ z then yS A else 0 := by
    rw [Finset.filter_congr (q := fun ℓ => Squarefree ℓ ∧ ℓ.primeFactors ⊆ Uall)]
    · rw [sum_sqfree_eq_sum_powerset _ hUallp]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [inv_totient_prod_primes fun p hp => hUallp p (Finset.mem_powerset.1 hA hp)]
      push_cast
      rfl
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      simp only [iff_self_and]
      intro _ p hp
      rw [hUall, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans
        hℓ.2), Nat.prime_of_mem_primeFactors hp⟩
  -- `Uall \ D ⊆ Uset z z0`
  have hsub : Uall \ D ⊆ Uset z z0 := by
    intro p hp
    rw [Finset.mem_sdiff, hD, Finset.mem_inter] at hp
    have hpp := hUallp p hp.1
    have hpz : z0 ≤ p := by
      by_contra h
      push Not at h
      exact hp.2 ⟨hp.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 h), hpp⟩⟩
    rw [mem_Uset]
    have hple : p ≤ ⌊z⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hp.1).1)
    exact ⟨hple.trans (floor_le_floor_sq hz), hpp, coprime_primorialBelow_of_le hpp hpz⟩
  -- `Gall ≤ ∏_{p∈D} (1 + 1/(p−1)) · G`
  have hstep : ∑ A ∈ Uall.powerset, (if ∏ p ∈ A, (p : ℝ) ≤ z then yS A else 0) ≤
      G z z0 * ∏ p ∈ D, (((p : ℝ) - 1)⁻¹ + 1) := by
    rw [sum_powerset_split Uall D hDsub]
    have hsumB : ∑ B ∈ D.powerset, yS B = ∏ p ∈ D, (((p : ℝ) - 1)⁻¹ + 1) := by
      rw [← sum_powerset_prod_ite]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 (Finset.mem_powerset.1 hB), yS]
    rw [← hsumB, Finset.mul_sum]
    calc ∑ L ∈ (Uall \ D).powerset, ∑ B ∈ D.powerset,
          (if ∏ p ∈ L ∪ B, (p : ℝ) ≤ z then yS (L ∪ B) else 0)
        ≤ ∑ L ∈ (Uall \ D).powerset, ∑ B ∈ D.powerset,
            (if ∏ p ∈ L, (p : ℝ) ≤ z then yS L else 0) * yS B := by
          refine Finset.sum_le_sum fun L hL => Finset.sum_le_sum fun B hB => ?_
          have hL' := Finset.mem_powerset.1 hL
          have hB' := Finset.mem_powerset.1 hB
          have hLB : Disjoint L B := Finset.disjoint_of_subset_left hL'
            (Finset.disjoint_of_subset_right hB' Finset.sdiff_disjoint)
          have hLp : ∀ p ∈ L, p.Prime := fun p hp => hUallp p (Finset.sdiff_subset (hL' hp))
          have hBp : ∀ p ∈ B, p.Prime := fun p hp => hDp p (hB' hp)
          have hyL := yS_nonneg hLp
          have hyB := yS_nonneg hBp
          rw [Finset.prod_union hLB, yS_union hLB]
          have hB1 := one_le_prod_natCast hBp
          have hL0 := (prod_natCast_pos hLp).le
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (le_trans (by nlinarith) h1) h2
          · positivity
          · simp
      _ = (∑ L ∈ (Uall \ D).powerset, (if ∏ p ∈ L, (p : ℝ) ≤ z then yS L else 0)) *
            ∑ B ∈ D.powerset, yS B := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.mul_sum]
      _ ≤ G z z0 * ∑ B ∈ D.powerset, yS B := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun B hB =>
            yS_nonneg fun p hp => hDp p (Finset.mem_powerset.1 hB hp))
          rw [G_eq_sum hz]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 hsub)
            fun A hA _ => ?_
          split_ifs
          · exact yS_nonneg fun p hp => prime_of_mem_Uset (Finset.mem_powerset.1 hA hp)
          · exact le_rfl
      _ = ∑ B ∈ D.powerset, G z z0 * yS B := Finset.mul_sum _ _ _
  -- `V(z₀) ∏_{p∈D} (1 + 1/(p−1)) ≤ 1`
  have hV : Shared.Vmert z0 * ∏ p ∈ D, (((p : ℝ) - 1)⁻¹ + 1) ≤ 1 := by
    have hDPsm : D ⊆ Psm := Finset.inter_subset_right
    have hPsmp : ∀ p ∈ Psm, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
    unfold Shared.Vmert
    rw [← hPsm, ← Finset.prod_sdiff hDPsm, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ D, ((1 - 1 / (p : ℝ)) * (((p : ℝ) - 1)⁻¹ + 1)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hPsmp p (hDPsm hp)).two_le
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [h1, mul_one]
    refine Finset.prod_le_one₀ (fun p hp => ?_) fun p hp => ?_
    · have : (2 : ℝ) ≤ p := by exact_mod_cast (hPsmp p (Finset.sdiff_subset hp)).two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : (0 : ℝ) < p := by exact_mod_cast (hPsmp p (Finset.sdiff_subset hp)).pos
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
  have hV0 : 0 ≤ Shared.Vmert z0 := by
    unfold Shared.Vmert
    refine Finset.prod_nonneg fun p hp => ?_
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hH := Hharm_le_sum_sqfree z
  rw [hGall] at hH
  have hG0 := G_pos (z0 := z0) hz
  calc Shared.Vmert z0 * Shared.Hharm z
      ≤ Shared.Vmert z0 * (G z z0 * ∏ p ∈ D, (((p : ℝ) - 1)⁻¹ + 1)) :=
        mul_le_mul_of_nonneg_left (hH.trans hstep) hV0
    _ = G z z0 * (Shared.Vmert z0 * ∏ p ∈ D, (((p : ℝ) - 1)⁻¹ + 1)) := by ring
    _ ≤ G z z0 * 1 := mul_le_mul_of_nonneg_left hV hG0.le
    _ = Shared.Gsv 1 z z0 := by rw [mul_one]; rfl

/-- `lem:const-weights` (v), first inequality: `G(z; z₀) ≥ V(z₀) H(z)` (unconditional). -/
theorem G_ge {z z0 : ℝ} (hz0 : 2 ≤ z0) (hz : 1 ≤ z) :
    Shared.Vmert z0 * Shared.Hharm z ≤ G z z0 :=
  vanLint_richert z z0 hz0 hz

/-- `H(z) ≥ log z` for `z ≥ 1` (indeed `H(z) ≥ log(⌊z⌋ + 1)`). -/
theorem log_le_Hharm {z : ℝ} (hz : 1 ≤ z) : Real.log z ≤ Shared.Hharm z := by
  have h := log_add_one_le_harmonic ⌊z⌋₊
  have he : (harmonic ⌊z⌋₊ : ℝ) = Shared.Hharm z := by
    rw [harmonic_eq_sum_Icc, Shared.Hharm]
    push_cast
    simp [one_div]
  rw [he] at h
  refine le_trans (Real.log_le_log (by linarith) ?_) h
  have := Nat.lt_floor_add_one z
  push_cast
  linarith

/-- `lem:const-weights` (v), both inequalities: `G(z; z₀) ≥ V(z₀) H(z) ≥ V(z₀) log z`. -/
theorem G_ge_log {z z0 : ℝ} (hz0 : 2 ≤ z0) (hz : 1 ≤ z) :
    Shared.Vmert z0 * Shared.Hharm z ≤ G z z0 ∧
      Shared.Vmert z0 * Real.log z ≤ Shared.Vmert z0 * Shared.Hharm z := by
  refine ⟨G_ge hz0 hz, mul_le_mul_of_nonneg_left (log_le_Hharm hz) ?_⟩
  unfold Shared.Vmert
  refine Finset.prod_nonneg fun p hp => ?_
  have : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]; exact this

/-- **The interface `SieveMajorantPackage`** (main deliverable of this module), **unconditional**:
Ramaré's enveloping sieve with an unsifted part (`τ = 1`) with `Q = 𝒬(z₀, z)`,
`w = w_q(z; z₀)`, `G = G(z; z₀)`, `η = η(z₀)`, `β = β_{z₀,z}`.  The van Lint–Richert input
is `vanLint_richert`, proved in this file, so no `H_Classical_vLR` argument is needed. -/
theorem sieveMajorantPackage :
    ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z → Interface.SieveMajorantPackage z0 z :=
  sieveMajorantPackage_of_vLR vanLint_richert

end VanLintRichert

/-! ## Stretch: Ramaré's bounds `(3.6)` on `ξ_q`, and Ramaré's Lemma 4.1 (`τ = 1`) -/

section Stretch

lemma sum_T {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ B₁ ∈ Q.powerset, ∑ B₂ ∈ Q.powerset, yS B₁ * yS B₂ * ∏ p ∈ Q, ell Q B₁ B₂ p =
      ∏ p ∈ Q, (-(p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  have e : ∀ B₁ ∈ Q.powerset, ∀ B₂ ∈ Q.powerset,
      yS B₁ * yS B₂ * ∏ p ∈ Q, ell Q B₁ B₂ p =
      ∏ p ∈ Q, (if p ∈ B₁ then
        (if p ∈ B₂ then ((p : ℝ) - 1)⁻¹ * ((p : ℝ) - 1)⁻¹ * ((p : ℝ) - 2)
          else -((p : ℝ) - 1)⁻¹)
        else (if p ∈ B₂ then -((p : ℝ) - 1)⁻¹ else 0)) := by
    intro B₁ hB₁ B₂ hB₂
    have hy : ∀ {B}, B ⊆ Q → yS B = ∏ p ∈ Q, (if p ∈ B then ((p : ℝ) - 1)⁻¹ else 1) := by
      intro B hB
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hB, yS]
    rw [hy (Finset.mem_powerset.1 hB₁), hy (Finset.mem_powerset.1 hB₂),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    by_cases h1 : p ∈ B₁ <;> by_cases h2 : p ∈ B₂ <;>
      simp only [ell, h1, h2, hp, and_self, and_true, true_and, and_false, false_and,
        ↓reduceIte] <;> ring
  rw [Finset.sum_congr rfl fun B₁ hB₁ => Finset.sum_congr rfl fun B₂ hB₂ => e B₁ hB₁ B₂ hB₂,
    sum_powerset_prod_ite₂]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma prod_le_prod_of_subset_primes {B Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hB : B ⊆ Q) :
    ∏ p ∈ B, (p : ℝ) ≤ ∏ p ∈ Q, (p : ℝ) := by
  rw [← Finset.prod_sdiff hB]
  have h1 : (1 : ℝ) ≤ ∏ p ∈ Q \ B, (p : ℝ) :=
    one_le_prod_natCast fun p hp => hQ p (Finset.sdiff_subset hp)
  have h0 : (0 : ℝ) ≤ ∏ p ∈ B, (p : ℝ) := (prod_natCast_pos fun p hp => hQ p (hB hp)).le
  nlinarith

/-- Ramaré's `(3.6)`, first part: `ξ_q(y) = q/φ(q)` for squarefree `q` and `y ≥ q`. -/
theorem xi_eq_of_le {q : ℕ} (hq : Squarefree q) {y : ℝ} (hy : (q : ℝ) ≤ y) :
    xi q y = (q : ℝ) / Nat.totient q := by
  set Q := q.primeFactors with hQdef
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hqQ : q = ∏ p ∈ Q, p := (Nat.prod_primeFactors_of_squarefree hq).symm
  have hXi := Xi_eq_xi hQp y
  rw [← hqQ] at hXi
  have hXival : Xi Q y = ∏ p ∈ Q, (-(p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [← sum_T hQp, Xi]
    refine Finset.sum_congr rfl fun B₁ hB₁ => Finset.sum_congr rfl fun B₂ hB₂ => ?_
    have hqr : (q : ℝ) = ∏ p ∈ Q, (p : ℝ) := by rw [hqQ]; push_cast; rfl
    rw [ite_eq_left]
    exact ⟨(prod_le_prod_of_subset_primes hQp (Finset.mem_powerset.1 hB₁)).trans (hqr ▸ hy),
      (prod_le_prod_of_subset_primes hQp (Finset.mem_powerset.1 hB₂)).trans (hqr ▸ hy)⟩
  rw [hXival, hqQ, moebius_prod_primes hQp, totient_prod_primes hQp] at hXi
  rw [hqQ, totient_prod_primes hQp]
  push_cast at hXi ⊢
  have hφ : (0 : ℝ) < ∏ p ∈ Q, ((p : ℝ) - 1) := Finset.prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).two_le
    linarith
  set sg : ℝ := (-1) ^ Q.card with hsg
  set P : ℝ := ∏ p ∈ Q, (p : ℝ) with hP
  set φ : ℝ := ∏ p ∈ Q, ((p : ℝ) - 1) with hφdef
  set X := xi (∏ p ∈ Q, p) y with hX
  have hs : sg * sg = 1 := by rw [hsg, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have key : ∏ p ∈ Q, (-(p : ℝ) / ((p : ℝ) - 1) ^ 2) = sg * P / φ ^ 2 := by
    rw [hsg, hP, hφdef, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    ring
  rw [key] at hXi
  have hφ0 : φ ≠ 0 := hφ.ne'
  calc X = (sg * sg) * X := by rw [hs, one_mul]
    _ = sg * φ * (sg / φ * X) := by field_simp
    _ = sg * φ * (sg * P / φ ^ 2) := by rw [hXi]
    _ = (sg * sg) * P / φ := by field_simp
    _ = P / φ := by rw [hs, one_mul]

/-- Ramaré's `(3.6)`, second part: `|ξ_q(y)| ≤ ∏_{p ∣ q} (3p − 4)/(p − 1)` for squarefree `q`
and every `y`. -/
theorem abs_xi_le {q : ℕ} (hq : Squarefree q) (y : ℝ) :
    |xi q y| ≤ ∏ p ∈ q.primeFactors, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) := by
  set Q := q.primeFactors with hQdef
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hqQ : q = ∏ p ∈ Q, p := (Nat.prod_primeFactors_of_squarefree hq).symm
  have hXi := Xi_eq_xi hQp y
  rw [← hqQ] at hXi
  have hφ : (0 : ℝ) < ∏ p ∈ Q, ((p : ℝ) - 1) := Finset.prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).two_le
    linarith
  have hXabs : |Xi Q y| ≤ ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 := by
    rw [← sum_abs_T hQp, Xi]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B₁ hB₁ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B₂ hB₂ => ?_)
    have hy1 := yS_nonneg fun p hp => hQp p (Finset.mem_powerset.1 hB₁ hp)
    have hy2 := yS_nonneg fun p hp => hQp p (Finset.mem_powerset.1 hB₂ hp)
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg hy1, abs_of_nonneg hy2]
    · rw [abs_zero]; positivity
  rw [hqQ, moebius_prod_primes hQp, totient_prod_primes hQp] at hXi
  push_cast at hXi
  have hxi : xi q y = (-1) ^ Q.card * (∏ p ∈ Q, ((p : ℝ) - 1)) * Xi Q y := by
    conv_lhs => rw [hqQ]
    rw [hXi]
    field_simp
    rw [← pow_mul, mul_comm Q.card 2, pow_mul]
    simp
  rw [hxi, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hφ]
  calc (∏ p ∈ Q, ((p : ℝ) - 1)) * |Xi Q y|
      ≤ (∏ p ∈ Q, ((p : ℝ) - 1)) * ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hXabs hφ.le
    _ = ∏ p ∈ Q, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have : (2 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).two_le
        have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp

/-- [Ra26, Lemma 4.1] with `τ = 1` (both inequalities, for every squarefree `q ≥ 1` coprime to
`P(z₀)`): `G(z/q; z₀) ≤ (q/φ(q)) G_q(z/q; z₀) ≤ G(z; z₀)`. -/
theorem ramare_lemma41 {z z0 : ℝ} (hz : 1 ≤ z) {q : ℕ} (hq1 : 1 ≤ q) (hsq : Squarefree q)
    (hcop : Nat.Coprime q (Shared.primorialBelow z0)) :
    Shared.Gsv 1 (z / q) z0 ≤ (q : ℝ) / Nat.totient q * Shared.Gsv q (z / q) z0 ∧
      (q : ℝ) / Nat.totient q * Shared.Gsv q (z / q) z0 ≤ G z z0 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hφpos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  by_cases hqz : (q : ℝ) ≤ z
  · -- `q ∈ 𝒬(z₀, z)`
    have hqQ : q ∈ Qset z z0 := by
      rw [mem_Qset]
      refine ⟨⟨hq1, Nat.le_floor ?_⟩, hsq, hcop⟩
      nlinarith
    set Q := q.primeFactors with hQdef
    have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hqQ' : q = ∏ p ∈ Q, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    have hQU : Q ⊆ Uset z z0 := primeFactors_subset_Uset hqQ
    have hqprod : (q : ℝ) = ∏ p ∈ Q, (p : ℝ) := by rw [hqQ']; push_cast; rfl
    have hzq : z / q ≤ z := div_le_self (by linarith) hqr
    have hGq := Gsv_eq_sum hz hQU hzq
    rw [← hqQ'] at hGq
    have hG1 := Gsv_eq_sum (z0 := z0) hz (D := ∅) (Finset.empty_subset _) hzq
    simp only [Finset.prod_empty, Finset.sdiff_empty] at hG1
    -- `q/φ(q) = ∑_{B ⊆ Q} y(B)`
    have hratio : (q : ℝ) / Nat.totient q = ∑ B ∈ Q.powerset, yS B := by
      have : ∑ B ∈ Q.powerset, yS B = ∏ p ∈ Q, (((p : ℝ) - 1)⁻¹ + 1) := by
        rw [← sum_powerset_prod_ite]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 (Finset.mem_powerset.1 hB), yS]
      rw [this, hqQ', totient_prod_primes hQp]
      push_cast
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).two_le
      have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hyB : ∀ B ∈ Q.powerset, 0 ≤ yS B := fun B hB =>
      yS_nonneg fun p hp => hQp p (Finset.mem_powerset.1 hB hp)
    have hqpos : (0 : ℝ) < q := by linarith
    constructor
    · -- first inequality
      rw [hG1, hGq, hratio, sum_powerset_split _ Q hQU, mul_comm, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun L hL => Finset.sum_le_sum fun B hB => ?_
      have hL' := Finset.mem_powerset.1 hL
      have hB' := Finset.mem_powerset.1 hB
      have hLB : Disjoint L B := Finset.disjoint_of_subset_right hB'
        (Finset.disjoint_of_subset_left hL' Finset.sdiff_disjoint)
      have hLp : ∀ p ∈ L, p.Prime := fun p hp =>
        prime_of_mem_Uset (Finset.sdiff_subset (hL' hp))
      have hBp : ∀ p ∈ B, p.Prime := fun p hp => hQp p (hB' hp)
      rw [Finset.prod_union hLB, yS_union hLB]
      have hB1 := one_le_prod_natCast hBp
      have hL0 := (prod_natCast_pos hLp).le
      have hyL := yS_nonneg hLp
      have hy := yS_nonneg hBp
      by_cases h1 : (∏ p ∈ L, (p : ℝ)) * ∏ p ∈ B, (p : ℝ) ≤ z / q
      · have h2 : ∏ p ∈ L, (p : ℝ) ≤ z / q := by
          have : (∏ p ∈ L, (p : ℝ)) ≤ (∏ p ∈ L, (p : ℝ)) * ∏ p ∈ B, (p : ℝ) := by nlinarith
          linarith
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1]
        split_ifs <;> positivity
    · -- second inequality
      rw [hGq, hratio, G_eq_sum hz, sum_powerset_split _ Q hQU, mul_comm, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun L hL => Finset.sum_le_sum fun B hB => ?_
      have hL' := Finset.mem_powerset.1 hL
      have hB' := Finset.mem_powerset.1 hB
      have hLB : Disjoint L B := Finset.disjoint_of_subset_right hB'
        (Finset.disjoint_of_subset_left hL' Finset.sdiff_disjoint)
      have hLp : ∀ p ∈ L, p.Prime := fun p hp =>
        prime_of_mem_Uset (Finset.sdiff_subset (hL' hp))
      have hBp : ∀ p ∈ B, p.Prime := fun p hp => hQp p (hB' hp)
      rw [Finset.prod_union hLB, yS_union hLB]
      have hBq : ∏ p ∈ B, (p : ℝ) ≤ q := hqprod ▸ prod_le_prod_of_subset_primes hQp hB'
      have hL0 := (prod_natCast_pos hLp).le
      have hyL := yS_nonneg hLp
      have hy := yS_nonneg hBp
      by_cases h1 : ∏ p ∈ L, (p : ℝ) ≤ z / q
      · have h2 : (∏ p ∈ L, (p : ℝ)) * ∏ p ∈ B, (p : ℝ) ≤ z := by
          rw [le_div_iff₀ hqpos] at h1
          nlinarith
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1, zero_mul]
        split_ifs <;> positivity
  · -- `q > z`: both `G`-sums at `z/q < 1` vanish
    push Not at hqz
    have hfl : ⌊z / (q : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.2 ((div_lt_one (by linarith)).2 hqz)
    have h0 : ∀ d : ℕ, Shared.Gsv d (z / q) z0 = 0 := by
      intro d
      unfold Shared.Gsv
      rw [hfl]
      simp
    rw [h0, h0, mul_zero]
    exact ⟨le_rfl, (G_pos hz).le⟩

end Stretch

end

end ConstantSieve

end PaperA

#print axioms PaperA.ConstantSieve.lam_support
#print axioms PaperA.ConstantSieve.w_eq_zero_of_not_mem
#print axioms PaperA.ConstantSieve.indicator_eq_sum_ramanujanC
#print axioms PaperA.ConstantSieve.beta_expansion
#print axioms PaperA.ConstantSieve.master_formula
#print axioms PaperA.ConstantSieve.w_closed_form
#print axioms PaperA.ConstantSieve.etaF_pos
#print axioms PaperA.ConstantSieve.etaF_antitone
#print axioms PaperA.ConstantSieve.eta_eq_etaF_least_prime
#print axioms PaperA.ConstantSieve.eta_antitone
#print axioms PaperA.ConstantSieve.eta_le
#print axioms PaperA.ConstantSieve.eta_mul_log_le
#print axioms PaperA.ConstantSieve.eta_tendsto_zero
#print axioms PaperA.ConstantSieve.prime_bound_eta
#print axioms PaperA.ConstantSieve.w_one
#print axioms PaperA.ConstantSieve.beta_nonneg
#print axioms PaperA.ConstantSieve.beta_prime
#print axioms PaperA.ConstantSieve.G_sq_w_prime
#print axioms PaperA.ConstantSieve.Gp_le_G
#print axioms PaperA.ConstantSieve.w_prime_bounds
#print axioms PaperA.ConstantSieve.abs_Gw_le_prod
#print axioms PaperA.ConstantSieve.abs_Gw_le_rpow
#print axioms PaperA.ConstantSieve.abs_Gw_le_inv
#print axioms PaperA.ConstantSieve.vanLint_richert
#print axioms PaperA.ConstantSieve.G_ge
#print axioms PaperA.ConstantSieve.G_ge_of_vLR
#print axioms PaperA.ConstantSieve.log_le_Hharm
#print axioms PaperA.ConstantSieve.G_ge_log
#print axioms PaperA.ConstantSieve.farey_spacing
#print axioms PaperA.ConstantSieve.card_in_arc
#print axioms PaperA.ConstantSieve.dyadic
#print axioms PaperA.ConstantSieve.dyadic_one
#print axioms PaperA.ConstantSieve.sieveMajorantPackage
#print axioms PaperA.ConstantSieve.sieveMajorantPackage_of_vLR
#print axioms PaperA.ConstantSieve.xi_eq_of_le
#print axioms PaperA.ConstantSieve.abs_xi_le
#print axioms PaperA.ConstantSieve.ramare_lemma41

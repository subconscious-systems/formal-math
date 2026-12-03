import PaperA.Hypotheses

/-!
# Paper A — elementary explicit prime estimates (`Classical.lean`)

Paper: `s2-prelim.tex` (§2.4 `subsec:prelim-mertens`, §2.5 `subsec:prelim-erdos`) and
`s4-constant.tex` (`lem:const-weights`(v)).  Everything here is proved **unconditionally**, except
the three statements marked `Hyp.MertensThird`, which use only the *ratio* form of Mertens' third
theorem (the identification of the constant `e^γ`).

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `mertens1_upper` | `∑_{p≤x} log p/p ≤ log x + 1.3863` (`x ≥ 1`) | Mertens 1 (§2.4) | — |
| `mertens1_lower` | `log x − 3.7 ≤ ∑_{p≤x} log p/p` (`x ≥ 1`) | Mertens 1 | — |
| `mertens1_bigO` | `Interface.Mertens1BigO` (`C = 3.7`) | Mertens 1 | — |
| `mertens2_upper` | `∑_{p≤x} 1/p ≤ log log x + 3.45` (`x ≥ 2`) | Mertens 2 | — |
| `mertens2_lower` | `log log x − 6 ≤ ∑_{p≤x} 1/p` (`x ≥ 2`) | Mertens 2 | — |
| `mertens2_bigO` | `Interface.Mertens2BigO` (`C = 6`) | Mertens 2 | — |
| `mertens2_sharp` | `|∑_{p≤x} 1/p − log log x − M| ≤ 15/log x` (`x ≥ 2`) | Mertens 2 with constant (stretch) | — |
| `log_prod_sharp` | `|log ∏_{p≤x} p/(p−1) − log log x − L| ≤ C/log x` | (stretch, auxiliary) | — |
| `mertens3_bigO` | `Interface.Mertens3BigO`: `∏_{p≤x} p/(p−1) = e^γ log x + O(1)` | `eq:prelim-mertens` (stretch) | `Hyp.MertensThird` |
| `log_le_prod` | `log Y ≤ ∏_{p≤Y} p/(p−1)` (`Y ≥ 1`) | §2.4 | — |
| `prod_le_log_explicit` | `∏_{p≤Y} p/(p−1) ≤ 100 log Y` (`Y ≥ 2`) | §2.4 (`≪ log Y`) | — |
| `prod_le_log` | `Interface.ProdLeLog` (`c = 100`) | §2.4 | — |
| `theta_lower_explicit` | `θ(x) ≥ x/5` (`x ≥ 2`) | Chebyshev (proof of `lem:prelim-landau`) | — |
| `theta_lower_linear` | `Interface.ThetaLowerLinear` (`c = 1/5`) | Chebyshev | — |
| `erdos_count_explicit` | `#{n ≥ 1 : φ(n) ≤ X} ≤ (2 + 85/12) X` | `lem:prelim-erdos` | — |
| `erdos_count` | `Interface.ErdosCount` (`≤ 11 X`) | `lem:prelim-erdos` | — |
| `erdos_sum` | `Interface.ErdosSum` (`∑ φ(n) ≤ 11 X²`) | `lem:prelim-erdos` | — |
| `erdos_F` | `F(X) ≤ 11 X²` | `lem:prelim-erdos` | — |
| `vanLint_richert` | `Interface.VanLintRichert`: `V(z₀) H(z) ≤ G(z; z₀)` | `lem:const-weights`(v) | — |
| `log_le_Hharm` | `log z ≤ H(z)` (`z ≥ 1`) | `lem:const-weights`(v) | — |
| `const_weights_v` | `G(z; z₀) ≥ V(z₀) H(z) ≥ V(z₀) log z` | `lem:const-weights`(v) | — |
| `landau_ratio` | `Interface.LandauRatio`: `n/φ(n) ≤ (e^γ + o(1)) log log n` | `lem:prelim-landau` | `Hyp.MertensThird` |
| `landau_bound` | `Interface.LandauBound`: `φ(n) ≤ x ⇒ n ≤ (e^γ + o(1)) x log log x` | `lem:prelim-landau` | `Hyp.MertensThird` |
| `mertens2_isEquivalent` | `∑_{p≤x} 1/p ~ log log x` (`IsEquivalent`) | §2.4 | — |
| `mertens3_inv` | `∏_{p≤x}(1 − 1/p) · log x → e^{−γ}` | §2.4 (Mertens 3) | `Hyp.MertensThird` |

## Methods and deviations from the paper

* **Mertens 1** (`mertens1_*`): Legendre's formula `log n! = ∑_p v_p(n!) log p` with
  `⌊n/p⌋ ≤ v_p(n!) ≤ n/(p−1)` (Mathlib: `multiplicity_factorial`,
  `Nat.Prime.sub_one_mul_multiplicity_factorial`), `n log n − n ≤ log n! ≤ n log n`,
  `θ(n) ≤ n log 4` (`Chebyshev.theta_le_log4_mul_x`) and the telescoping bound
  `∑_{m ≥ 2} log m/(m(m−1)) ≤ 2`.
* **Mertens 2** (`mertens2_*`): discrete Abel summation.  With `S(n) = ∑_{p≤n} log p/p`,
  `Q(n) = ∑_{p≤n} 1/p − S(n)/log n` satisfies `Q(n+1) − Q(n) = S(n)(1/log n − 1/log(n+1))`.
  The sequences `U(n) = Q(n) − log log n + log 4/log n` (non-increasing) and
  `W(n) = Q(n) − log log n − 3/log n − 2/(n−1)` (non-decreasing) sandwich the limit
  `L₀ = inf U`, giving explicit bounds and Mertens' constant `M = L₀ + 1` with error
  `O(1/log x)`.
* **`eq:prelim-mertens`** (`mertens3_bigO`): the paper quotes the `O(1)` form as known.  Here it is
  *derived*: `log ∏_{p≤x} p/(p−1) = ∑_{p≤x} 1/p + ∑_{p≤x} h(p)` with `0 ≤ h(p) ≤ 1/(p(p−1))`, so
  `log ∏ − log log x = L + O(1/log x)` unconditionally (`log_prod_sharp`).  `Hyp.MertensThird`
  (ratio form) forces `L = γ` (uniqueness of limits), and then
  `∏ = e^γ log x · e^{O(1/log x)} = e^γ log x + O(1)`.
* **Explicit product bounds**: `log Y ≤ ∏_{p≤Y} p/(p−1)` via `log(⌊Y⌋+1) ≤ H_{⌊Y⌋}` and a finite
  Euler product (`sum_inv_le_prod_factored`, from Mathlib's
  `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric`).  The constant
  `100` in `prod_le_log_explicit` comes from `exp(4.45) < 100`; it is not optimal (the optimal
  constant is `2/log 2 ≈ 2.885`, attained at `Y = 2`).  The paper only needs `≪ log Y`.
* **Chebyshev** (`theta_lower_explicit`): `x ≥ 1024` from Mathlib's `Chebyshev.theta_ge'`; for
  `2 ≤ x < 1024` the six kernel-checked certificates `3^b ≤ (∏_{p≤a} p)^5` for
  `(a, b) = (2,3), (3,8), (8,24), (24,87), (87,339), (339,1024)` (`decide +kernel`, primes
  enumerated by trial division as in `Counterexample.lean`).  The constant `1/5` is not optimal.
* **`lem:prelim-erdos`**: same statement (constant `11`), **different proof**.  The paper uses a
  dyadic decomposition and needs `C' = ∏_p (1 + (2p−1)/(p(p−1)²)) < 4.4311` (`2 + 2C' < 11`).  We
  prove `∑_{n≤m} (n/φ(n))² ≤ C' m` with the weaker, easily certified `C' ≤ 85/12`
  (exact factors at `p = 2, 3` and a telescoping tail with `e^{2/3} < 2`), and then use partial
  summation (`tail_bound`): `#{n > 2X : φ(n) ≤ X} ≤ X² ∑_{n > 2X} (n/φ(n))²/n² ≤ C' X`, so
  `#{n : φ(n) ≤ X} ≤ (2 + C')X ≤ 9.09 X ≤ 11 X`.  The interface quantifies over every finite set
  `S` of such `n`; this is equivalent to the paper's statement since the set of all such `n` is
  finite.
* **`lem:const-weights`(v)**: same statement; the paper's two steps (rough numbers, then
  smooth numbers) are merged into one fibre decomposition `m = ℓ k` (see `vanLint_richert`).
* **`lem:prelim-landau`**: same statements, **different proof**, and *only* the ratio form
  `Hyp.MertensThird` is used (no Chebyshev, no `O(1)` form): for any `y > 1`,
  `n/φ(n) ≤ ∏_{p≤y} p/(p−1) · exp(log n/((y−1) log y))` (`ratio_le_core`; at most
  `log n/log y` primes `p ∣ n` exceed `y`).  Take `y = log n`, resp. `y = log x` together with the
  crude bound `log n ≤ 2 log x + O(1)` (the core estimate with `y = 3`).

Not done here (by design): the Rosser–Schoenfeld explicit bounds (`Hyp.RS62Theorem*`) remain
hypotheses for `FiniteProduct.lean`; the constants above are explicit but much weaker.
-/

open Real Finset Filter Topology

namespace PaperA.Classical

local notation "eγ" => Real.exp Real.eulerMascheroniConstant

/-! ## Mertens 1: `∑_{p ≤ x} log p / p = log x + O(1)`

Legendre: `log n! = ∑_{p ≤ n} v_p(n!) log p` with `⌊n/p⌋ ≤ v_p(n!) ≤ n/(p−1)`; then
`n log n − n ≤ log n! ≤ n log n` and `θ(n) ≤ n log 4`. -/

lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  rw [Finsupp.sum_of_support_subset _ (s := Nat.primesLE n)]
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _; simp

lemma div_le_factorization_factorial (n p : ℕ) (hp : p.Prime) :
    n / p ≤ (n.factorial).factorization p := by
  rcases lt_or_ge n p with h | h
  · rw [Nat.div_eq_of_lt h]; exact Nat.zero_le _
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, multiplicity_factorial (b := Nat.log p n + 1) (Nat.lt_succ_self _)]
  have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
    simp only [Finset.mem_Ico, le_refl, true_and]
    have : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using h)
    omega
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

lemma factorization_factorial_le (n p : ℕ) (hp : p.Prime) :
    ((n.factorial).factorization p : ℝ) * ((p : ℝ) - 1) ≤ n := by
  have h := hp.sub_one_mul_multiplicity_factorial (n := n)
  rw [← Nat.factorization_def _ hp] at h
  have h2 : (p - 1) * (n.factorial).factorization p ≤ n := by
    rw [h]; exact Nat.sub_le _ _
  have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  have := (Nat.cast_le (α := ℝ)).2 h2
  push_cast at this
  rw [h3] at this
  linarith

lemma log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
  exact_mod_cast Nat.factorial_le_pow n

lemma log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log ((n : ℝ) ^ n / n.factorial) ≤ n := by
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_exp] at this
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

lemma sum_log_div_mul_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Icc 2 N, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 - (2 + Real.log N) / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : (0:ℝ) < N := by linarith
    have hlogdiff : Real.log ((N:ℝ) + 1) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) hpos.ne']
      have := Real.log_le_sub_one_of_pos (x := ((N:ℝ)+1)/N) (by positivity)
      have e : ((N:ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
      linarith
    push_cast
    have key : ((N:ℝ) + 1) * (Real.log ((N:ℝ)+1) - Real.log N) ≤ 2 := by
      have h1 : ((N:ℝ)+1) * (1/N) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hpos]; linarith
      have h0 : 0 ≤ (N:ℝ) + 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hlogdiff h0]
    have e : (2 + Real.log N) / N - (2 + Real.log ((N:ℝ)+1)) / ((N:ℝ)+1)
        - Real.log ((N:ℝ)+1) / (((N:ℝ)+1) * ((N:ℝ)+1-1))
        = (2 - ((N:ℝ)+1) * (Real.log ((N:ℝ)+1) - Real.log N)) / (N * ((N:ℝ)+1)) := by
      rw [add_sub_cancel_right]
      field_simp
      ring
    have : 0 ≤ (2 - ((N:ℝ)+1) * (Real.log ((N:ℝ)+1) - Real.log N)) / (N * ((N:ℝ)+1)) :=
      div_nonneg (by linarith) (by positivity)
    linarith

lemma sum_primes_log_div_mul_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc _ ≤ ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · rw [Nat.primesLE_eq_filter_Icc_two]; exact filter_subset _ _
        · intro m hm _
          have : (2:ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
          apply div_nonneg (Real.log_nonneg (by linarith))
          nlinarith
    _ ≤ 2 - (2 + Real.log n) / n := sum_log_div_mul_le n hn
    _ ≤ 2 := by
        have : 0 ≤ (2 + Real.log n) / n := by
          apply div_nonneg _ (Nat.cast_nonneg n)
          have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
          linarith
        linarith

/-- `S₁(n) = ∑_{p ≤ n} log p / p`. -/
noncomputable def S1 (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, Real.log p / p

lemma S1_le (n : ℕ) (hn : 1 ≤ n) : S1 n ≤ Real.log n + Real.log 4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (n:ℝ) * S1 n ≤ ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) + 1) * Real.log p := by
    rw [S1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hfl : (n:ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact (Nat.lt_floor_add_one _).le
    calc (n:ℝ) * (Real.log p / p) = (n / p) * Real.log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfl hlog
  have h2 : ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) + 1) * Real.log p
      = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p
        + ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have h3 : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log (n.factorial) := by
    rw [log_factorial_eq]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
    exact_mod_cast div_le_factorization_factorial n p hpp
  have h4 : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have h5 := log_factorial_le n
  have : (n:ℝ) * S1 n ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn'

lemma S1_ge (n : ℕ) (hn : 1 ≤ n) : Real.log n - 3 ≤ S1 n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := log_factorial_ge n
  rw [log_factorial_eq] at h1
  have h2 : ∑ p ∈ Nat.primesLE n, ((n.factorial).factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ Nat.primesLE n,
          (n:ℝ) * (Real.log p / p + Real.log p / ((p:ℝ) * ((p:ℝ) - 1))) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hv := factorization_factorial_le n p hpp
    have e : (n:ℝ) * (Real.log p / p + Real.log p / ((p:ℝ) * ((p:ℝ) - 1)))
        = n / ((p:ℝ) - 1) * Real.log p := by
      have : (p:ℝ) - 1 ≠ 0 := by linarith
      have : (p:ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hlog
    rw [le_div_iff₀ (by linarith)]
    exact hv
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
  have h3 := sum_primes_log_div_mul_le n
  have h4 : (n:ℝ) * Real.log n - n ≤ n * (S1 n + 2) := by
    have : (n:ℝ) * (S1 n + ∑ p ∈ Nat.primesLE n, Real.log p / ((p:ℝ) * ((p:ℝ) - 1)))
        ≤ n * (S1 n + 2) := by
      apply mul_le_mul_of_nonneg_left _ hn'.le; linarith
    rw [S1] at this ⊢
    linarith
  have : (n:ℝ) * (Real.log n - 3) ≤ n * S1 n := by nlinarith
  exact le_of_mul_le_mul_left this hn'

/-! ## Mertens 2 -/

/-- `P₂(n) = ∑_{p ≤ n} 1/p`. -/
noncomputable def P2 (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (1:ℝ) / p

/-- Abel remainder `Q(n) = P₂(n) − S₁(n)/log n`. -/
noncomputable def Qab (n : ℕ) : ℝ := P2 n - S1 n / Real.log n

lemma Qab_succ (n : ℕ) (hn : 2 ≤ n) :
    Qab (n+1) - Qab n = S1 n * (1 / Real.log n - 1 / Real.log ((n:ℝ)+1)) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : Real.log ((n:ℝ)+1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlog0 : Real.log (n:ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  simp only [Qab, P2, S1]
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [sum_insert (Nat.notMem_primesLE n), sum_insert (Nat.notMem_primesLE n)]
    push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- One step of `log log`: with `a = log n`, `b = log (n+1)`,
`1 − a/b ≤ log b − log a ≤ 1 − a/b + 2(1/(n−1) − 1/n)`. -/
lemma loglog_step (n : ℕ) (hn : 2 ≤ n) :
    1 - Real.log n / Real.log ((n:ℝ)+1) ≤
        Real.log (Real.log ((n:ℝ)+1)) - Real.log (Real.log n) ∧
      Real.log (Real.log ((n:ℝ)+1)) - Real.log (Real.log n) ≤
        1 - Real.log n / Real.log ((n:ℝ)+1) + 2 * (1 / ((n:ℝ) - 1) - 1 / n) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  set a := Real.log (n:ℝ) with ha_def
  set b := Real.log ((n:ℝ)+1) with hb_def
  have ha : Real.log 2 ≤ a := Real.log_le_log (by norm_num) hn2
  have hb3 : Real.log 3 ≤ b := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl3 := log_three_gt_one
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : a ≤ b := Real.log_le_log (by linarith) (by linarith)
  have hd : b - a ≤ 1 / n := by
    rw [ha_def, hb_def, ← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := ((n:ℝ)+1)/n) (by positivity)
    have e : ((n:ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have hlogba : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb0.ne' ha0.ne').symm
  constructor
  · rw [hlogba]
    have := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
    rw [inv_div] at this
    exact this
  · rw [hlogba]
    have h1 := Real.log_le_sub_one_of_pos (x := b / a) (by positivity)
    have e : b / a - 1 = 1 - a / b + (b - a) ^ 2 / (a * b) := by field_simp; ring
    have h2 : (b - a) ^ 2 / (a * b) ≤ 2 * (b - a) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / 2 ≤ a * b := by nlinarith
      nlinarith [sq_nonneg (b - a)]
    have h3 : (b - a) ^ 2 ≤ (1 / (n:ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) hd
    have h4 : (1 / (n:ℝ)) ^ 2 ≤ 1 / ((n:ℝ) - 1) - 1 / n := by
      have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
      have hn0 : (n:ℝ) ≠ 0 := by linarith
      have e2 : 1 / ((n:ℝ) - 1) - 1 / n = 1 / (n * ((n:ℝ) - 1)) := by
        field_simp; ring
      rw [e2, div_pow, one_pow]
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    linarith

noncomputable def Eab (n : ℕ) : ℝ := Qab n - Real.log (Real.log n)
noncomputable def Uab (n : ℕ) : ℝ := Eab n + Real.log 4 / Real.log n
noncomputable def Wab (n : ℕ) : ℝ := Eab n - 3 / Real.log n - 2 / ((n:ℝ) - 1)

lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

lemma Uab_succ_le (n : ℕ) (hn : 2 ≤ n) : Uab (n+1) ≤ Uab n := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq := Qab_succ n hn
  obtain ⟨hst1, -⟩ := loglog_step n hn
  have hS := S1_le n (by omega)
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hab : Real.log (n:ℝ) ≤ Real.log ((n:ℝ)+1) := Real.log_le_log (by linarith) (by linarith)
  have hfab : 0 ≤ 1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1) := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  have key : (S1 n - Real.log 4) * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) ≤
      Real.log n * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hfab
  have e2 : Real.log n * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) =
      1 - Real.log n / Real.log ((n:ℝ)+1) := by field_simp
  simp only [Uab, Eab]
  push_cast
  have e3 : Real.log 4 / Real.log ((n:ℝ)+1) - Real.log 4 / Real.log n =
      - Real.log 4 * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) := by ring
  nlinarith

lemma Wab_le_succ (n : ℕ) (hn : 2 ≤ n) : Wab n ≤ Wab (n+1) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq := Qab_succ n hn
  obtain ⟨-, hst2⟩ := loglog_step n hn
  have hS := S1_ge n (by omega)
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hab : Real.log (n:ℝ) ≤ Real.log ((n:ℝ)+1) := Real.log_le_log (by linarith) (by linarith)
  have hfab : 0 ≤ 1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1) := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  have key : Real.log n * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) ≤
      (S1 n + 3) * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hfab
  have e2 : Real.log n * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) =
      1 - Real.log n / Real.log ((n:ℝ)+1) := by field_simp
  simp only [Wab, Eab]
  push_cast
  have e3 : (3:ℝ) / Real.log ((n:ℝ)+1) - 3 / Real.log n =
      - 3 * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) := by ring
  have e4 : (2:ℝ) / ((n:ℝ) + 1 - 1) = 2 / n := by rw [add_sub_cancel_right]
  rw [e4]
  have e5 : (2:ℝ) / ((n:ℝ) - 1) - 2 / n = 2 * (1 / ((n:ℝ) - 1) - 1 / n) := by ring
  nlinarith

lemma Uab_anti {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) : Uab m ≤ Uab n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (Uab_succ_le m (by omega)).trans ih

lemma Wab_mono {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) : Wab n ≤ Wab m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (Wab_le_succ m (by omega))

lemma primesLE_two : Nat.primesLE 2 = {2} := by
  rw [show (2:ℕ) = 1 + 1 from rfl, Nat.primesLE_succ]
  simp [Nat.prime_two]

lemma Eab_two : Eab 2 = - Real.log (Real.log 2) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Eab, Qab, P2, S1, primesLE_two, sum_singleton]
  push_cast
  field_simp
  ring

lemma Uab_two : Uab 2 = 2 - Real.log (Real.log 2) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Uab, Eab_two, log_four_eq]
  push_cast
  field_simp
  ring

lemma Wab_two : Wab 2 = - Real.log (Real.log 2) - 3 / Real.log 2 - 2 := by
  simp only [Wab, Eab_two]
  push_cast
  norm_num

lemma Wab_le_Uab (n : ℕ) (hn : 2 ≤ n) : Wab n ≤ Uab n := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  simp only [Wab, Uab]
  have : 0 ≤ 3 / Real.log (n:ℝ) := by positivity
  have : 0 ≤ Real.log 4 / Real.log (n:ℝ) := by positivity
  have : 0 ≤ 2 / ((n:ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  linarith

/-- `D(n) = P₂(n) − log log n = E(n) + S₁(n)/log n`. -/
lemma P2_sub_eq (n : ℕ) : P2 n - Real.log (Real.log n) = Eab n + S1 n / Real.log n := by
  simp only [Eab, Qab]; ring

lemma P2_int_upper (n : ℕ) (hn : 2 ≤ n) :
    P2 n ≤ Real.log (Real.log n) + 3 - Real.log (Real.log 2) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have h1 := P2_sub_eq n
  have h2 : S1 n / Real.log n ≤ 1 + Real.log 4 / Real.log n := by
    rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
    linarith [S1_le n (by omega)]
  have h3 := Uab_anti (le_refl 2) hn
  rw [Uab_two] at h3
  simp only [Uab] at h3
  linarith

lemma P2_int_lower (n : ℕ) (hn : 2 ≤ n) :
    Real.log (Real.log n) - 1 - Real.log (Real.log 2) - 3 / Real.log 2 ≤ P2 n := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have h1 := P2_sub_eq n
  have h2 : 1 - 3 / Real.log n ≤ S1 n / Real.log n := by
    rw [le_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    linarith [S1_ge n (by omega)]
  have h3 := Wab_mono (le_refl 2) hn
  rw [Wab_two] at h3
  simp only [Wab] at h3
  have : 0 ≤ 2 / ((n:ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  linarith

/-- The limit `L₀ = inf_n U(n)`. -/
noncomputable def L0 : ℝ := ⨅ k : ℕ, Uab (k + 2)

lemma Uab_bddBelow : BddBelow (Set.range fun k : ℕ => Uab (k + 2)) := by
  refine ⟨Wab 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (Wab_mono (le_refl 2) (by omega : 2 ≤ k + 2)).trans (Wab_le_Uab (k+2) (by omega))

lemma L0_le (n : ℕ) (hn : 2 ≤ n) : L0 ≤ Uab n := by
  have := ciInf_le Uab_bddBelow (n - 2)
  rwa [Nat.sub_add_cancel hn] at this

lemma Wab_le_L0 (n : ℕ) (hn : 2 ≤ n) : Wab n ≤ L0 := by
  apply le_ciInf
  intro k
  rcases le_total (k + 2) n with h | h
  · exact (Wab_le_Uab n hn).trans (Uab_anti (by omega) h)
  · exact (Wab_mono hn h).trans (Wab_le_Uab (k+2) (by omega))

lemma P2_int_sharp (n : ℕ) (hn : 2 ≤ n) :
    |P2 n - Real.log (Real.log n) - (L0 + 1)| ≤
      (3 + Real.log 4) / Real.log n + 2 / ((n:ℝ) - 1) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have h1 := P2_sub_eq n
  have hU := L0_le n hn
  have hW := Wab_le_L0 n hn
  simp only [Uab] at hU
  simp only [Wab] at hW
  have h2 : S1 n / Real.log n ≤ 1 + Real.log 4 / Real.log n := by
    rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
    linarith [S1_le n (by omega)]
  have h3 : 1 - 3 / Real.log n ≤ S1 n / Real.log n := by
    rw [le_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    linarith [S1_ge n (by omega)]
  have e : (3 + Real.log 4) / Real.log n = 3 / Real.log n + Real.log 4 / Real.log n := by ring
  have : 0 ≤ 2 / ((n:ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have : 0 ≤ 3 / Real.log (n:ℝ) := by positivity
  rw [abs_le, e]
  constructor <;> linarith

/-! ### From integers to real `x` -/

lemma floor_ge_two {x : ℝ} (hx : 2 ≤ x) : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)

lemma log_floor_pos {x : ℝ} (hx : 2 ≤ x) : 0 < Real.log (⌊x⌋₊ : ℝ) := by
  have : (2:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast floor_ge_two hx
  exact Real.log_pos (by linarith)

/-- `0 ≤ log log x − log log ⌊x⌋ ≤ 1/(⌊x⌋ log ⌊x⌋)`. -/
lemma loglog_floor (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊) ∧
      Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊) ≤
        1 / ((⌊x⌋₊ : ℝ) * Real.log ⌊x⌋₊) := by
  set n := ⌊x⌋₊ with hn_def
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast floor_ge_two hx
  have hnx : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hac : Real.log (n:ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx
  have hc : 0 < Real.log x := by linarith
  constructor
  · rw [sub_nonneg]; exact Real.log_le_log ha hac
  · rw [← Real.log_div hc.ne' ha.ne']
    have h1 := Real.log_le_sub_one_of_pos (x := Real.log x / Real.log n) (by positivity)
    have h2 : Real.log x - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (x := x / n) (by positivity)
      have e : x / n - 1 = (x - n) / n := by field_simp
      have : (x - n) / n ≤ 1 / n := by
        apply div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    have e : Real.log x / Real.log n - 1 = (Real.log x - Real.log n) / Real.log n := by
      field_simp
    have h3 : (Real.log x - Real.log n) / Real.log n ≤ (1 / n) / Real.log n :=
      div_le_div_of_nonneg_right h2 ha.le
    have e2 : (1 / (n:ℝ)) / Real.log n = 1 / (n * Real.log n) := by
      rw [div_div]
    linarith

lemma log_le_two_log_floor (x : ℝ) (hx : 2 ≤ x) : Real.log x ≤ 2 * Real.log ⌊x⌋₊ := by
  set n := ⌊x⌋₊ with hn_def
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast floor_ge_two hx
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have e : Real.log ((n:ℝ) ^ 2) = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  rw [← e]
  apply Real.log_le_log (by linarith)
  nlinarith

/-! ### Main statements: Mertens 1 and 2 -/

/-- Mertens' first theorem, upper bound, with `c₁ = 1.3863 > log 4`. -/
theorem mertens1_upper : ∀ x : ℝ, 1 ≤ x →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p ≤ Real.log x + 1.3863 := by
  intro x hx
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h1 := S1_le ⌊x⌋₊ hn
  have h2 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hn) (Nat.floor_le (by linarith))
  have h3 := Real.log_two_lt_d9
  rw [log_four_eq] at h1
  simp only [S1] at h1
  linarith

/-- Mertens' first theorem, lower bound, with `c₂ = 3.7`. -/
theorem mertens1_lower : ∀ x : ℝ, 1 ≤ x →
    Real.log x - 3.7 ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p := by
  intro x hx
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hn1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have h1 := S1_ge ⌊x⌋₊ hn
  have h2 : Real.log x ≤ Real.log 2 + Real.log (⌊x⌋₊ : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log (by linarith)
    have := Nat.lt_floor_add_one x
    linarith
  have h3 := Real.log_two_lt_d9
  simp only [S1] at h1
  linarith

/-- Interface: `|∑_{p ≤ x} log p / p − log x| ≤ 3.7` for `x ≥ 1`. -/
theorem mertens1_bigO : Interface.Mertens1BigO := by
  refine ⟨3.7, fun x hx => ?_⟩
  have h1 := mertens1_upper x hx
  have h2 := mertens1_lower x hx
  rw [abs_le]; constructor <;> linarith

/-- Mertens' second theorem, upper bound, with `c₃ = 3.45`. -/
theorem mertens2_upper : ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + 3.45 := by
  intro x hx
  have h1 := P2_int_upper ⌊x⌋₊ (floor_ge_two hx)
  obtain ⟨h2, -⟩ := loglog_floor x hx
  have hl2 := Real.log_two_gt_d9
  have h3 : 1 - (Real.log 2)⁻¹ ≤ Real.log (Real.log 2) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have h4 : (Real.log 2)⁻¹ ≤ 1.45 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  simp only [P2] at h1
  linarith

/-- Mertens' second theorem, lower bound, with constant `6`. -/
theorem mertens2_lower : ∀ x : ℝ, 2 ≤ x →
    Real.log (Real.log x) - 6 ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p := by
  intro x hx
  have h1 := P2_int_lower ⌊x⌋₊ (floor_ge_two hx)
  obtain ⟨-, h2⟩ := loglog_floor x hx
  have hn2 : (2:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast floor_ge_two hx
  have hl2 := Real.log_two_gt_d9
  have ha : Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_le_log (by norm_num) hn2
  have h3 : Real.log (Real.log 2) ≤ Real.log 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h4 : 1 / ((⌊x⌋₊ : ℝ) * Real.log ⌊x⌋₊) ≤ 1 / (2 * Real.log 2) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul hn2 ha (by linarith) (by linarith))
  have h5 : 1 / (2 * Real.log 2) ≤ 0.73 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h6 : 3 / Real.log 2 ≤ 4.33 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h7 := Real.log_two_lt_d9
  simp only [P2] at h1
  linarith

/-- Interface: `|∑_{p ≤ x} 1/p − log log x| ≤ 6` for `x ≥ 2`. -/
theorem mertens2_bigO : Interface.Mertens2BigO := by
  refine ⟨6, fun x hx => ?_⟩
  have h1 := mertens2_upper x hx
  have h2 := mertens2_lower x hx
  rw [abs_le]; constructor <;> linarith

/-- Mertens' second theorem with Mertens' constant and an `O(1/log x)` error
(the constant `M` is `L0 + 1`). -/
theorem mertens2_sharp : ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x) - M| ≤ C / Real.log x := by
  refine ⟨L0 + 1, 15, fun x hx => ?_⟩
  set n := ⌊x⌋₊ with hn_def
  have hn : 2 ≤ n := floor_ge_two hx
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have h1 := P2_int_sharp n hn
  obtain ⟨h2, h3⟩ := loglog_floor x hx
  have h4 := log_le_two_log_floor x hx
  have hc : 0 < Real.log x := Real.log_pos (by linarith)
  -- 2/(n-1) ≤ 2/log n
  have h5 : 2 / ((n:ℝ) - 1) ≤ 2 / Real.log n := by
    apply div_le_div_of_nonneg_left (by norm_num) ha
    have := Real.log_le_sub_one_of_pos (x := (n:ℝ)) (by linarith)
    linarith
  have h6 : 1 / ((n:ℝ) * Real.log n) ≤ 1 / Real.log n := by
    apply one_div_le_one_div_of_le ha
    nlinarith
  have h7 : Real.log 4 ≤ 1.4 := by rw [log_four_eq]; linarith [Real.log_two_lt_d9]
  have h8 : (3 + Real.log 4) / Real.log n + 2 / Real.log n + 1 / Real.log n ≤
      7.4 / Real.log n := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  have h9 : 7.4 / Real.log n ≤ 15 / Real.log x := by
    rw [div_le_div_iff₀ ha hc]
    nlinarith
  have e : ∑ p ∈ Nat.primesLE n, (1:ℝ) / p - Real.log (Real.log x) - (L0 + 1) =
      (P2 n - Real.log (Real.log n) - (L0 + 1)) -
        (Real.log (Real.log x) - Real.log (Real.log n)) := by
    simp only [P2]; ring
  rw [e]
  calc _ ≤ |P2 n - Real.log (Real.log n) - (L0 + 1)| +
        |Real.log (Real.log x) - Real.log (Real.log n)| := abs_sub _ _
    _ ≤ ((3 + Real.log 4) / Real.log n + 2 / ((n:ℝ) - 1)) + 1 / ((n:ℝ) * Real.log n) := by
        rw [abs_of_nonneg h2]; linarith
    _ ≤ 15 / Real.log x := by linarith

/-! ## Euler products over finite sets of primes -/

/-- The completely multiplicative function `n ↦ 1/n`. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_inv]

lemma invHom_apply (n : ℕ) : invHom n = (n : ℝ)⁻¹ := rfl

/-- **Finite Euler product bound.**  If every element of `K` has all its prime factors in `s`,
then `∑_{k ∈ K} 1/k ≤ ∏_{p ∈ s prime} (1 − 1/p)⁻¹`. -/
lemma sum_inv_le_prod_factored (s K : Finset ℕ) (hK : ∀ k ∈ K, k ∈ Nat.factoredNumbers s) :
    ∑ k ∈ K, (k : ℝ)⁻¹ ≤ ∏ p ∈ s with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := invHom) (fun {p} hp => ?_) s).2
  · simp only [invHom_apply] at h
    have h2 := sum_le_hasSum (K.subtype (· ∈ Nat.factoredNumbers s))
      (fun i _ => by positivity) h
    rw [Finset.sum_subtype_eq_sum_filter (f := fun k : ℕ => (k : ℝ)⁻¹),
      Finset.filter_true_of_mem hK] at h2
    exact h2
  · rw [invHom_apply, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma one_sub_inv_inv (p : ℕ) (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have : (p:ℝ) - 1 ≠ 0 := by linarith
  have : (p:ℝ) ≠ 0 := by linarith
  field_simp

/-- `H(z) = ∑_{m ≤ z} 1/m` equals Mathlib's harmonic number `harmonic ⌊z⌋`. -/
lemma Hharm_eq_harmonic (z : ℝ) : Shared.Hharm z = (harmonic ⌊z⌋₊ : ℝ) := by
  rw [Shared.Hharm, harmonic_eq_sum_Icc]
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by rw [one_div])

/-- `log z ≤ H(z)` (last step of `lem:const-weights`(v)). -/
theorem log_le_Hharm : ∀ z : ℝ, 1 ≤ z → Real.log z ≤ Shared.Hharm z := by
  intro z hz
  rw [Hharm_eq_harmonic]
  exact log_le_harmonic_floor z (by linarith)

/-- `log Y ≤ ∏_{p ≤ Y} p/(p−1)` for `Y ≥ 1`. -/
theorem log_le_prod : ∀ Y : ℝ, 1 ≤ Y →
    Real.log Y ≤ ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) := by
  intro Y hY
  have h1 := log_le_harmonic_floor Y (by linarith)
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  refine h1.trans ?_
  have h2 := sum_inv_le_prod_factored (Nat.primesLE ⌊Y⌋₊) (Finset.Icc 1 ⌊Y⌋₊) (by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.mem_factoredNumbers_iff_forall_le]
    refine ⟨by omega, fun p hpk hp _ => ?_⟩
    rw [Nat.mem_primesLE]; exact ⟨hpk.trans hk.2, hp⟩)
  refine h2.trans (le_of_eq ?_)
  rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primesLE hp)]
  exact Finset.prod_congr rfl (fun p hp => one_sub_inv_inv p (Nat.two_le_of_mem_primesLE hp))

/-! ## `log ∏ p/(p−1) = ∑ 1/p + ∑ h(p)` -/

/-- `h(p) = log(p/(p−1)) − 1/p`. -/
noncomputable def hfun (p : ℕ) : ℝ := Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / p

lemma hfun_bounds (p : ℕ) (hp : 2 ≤ p) :
    0 ≤ hfun p ∧ hfun p ≤ 1 / ((p:ℝ) - 1) - 1 / p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (x := (p : ℝ) / ((p : ℝ) - 1)) (by positivity)
    rw [inv_div] at this
    have e : 1 - ((p:ℝ) - 1) / p = 1 / p := by field_simp; ring
    simp only [hfun]; linarith
  · have := Real.log_le_sub_one_of_pos (x := (p : ℝ) / ((p : ℝ) - 1)) (by positivity)
    have e : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p:ℝ) - 1) := by field_simp; ring
    simp only [hfun]; linarith

noncomputable def Hs (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, hfun p

lemma Hs_succ (n : ℕ) : Hs (n + 1) = Hs n + if (n + 1).Prime then hfun (n + 1) else 0 := by
  simp only [Hs]
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [sum_insert (Nat.notMem_primesLE n), add_comm]
  · simp

lemma Hs_step (n : ℕ) (hn : 1 ≤ n) :
    Hs n ≤ Hs (n + 1) ∧ Hs (n + 1) ≤ Hs n + (1 / (n:ℝ) - 1 / ((n:ℝ) + 1)) := by
  rw [Hs_succ]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  split_ifs with h
  · obtain ⟨h1, h2⟩ := hfun_bounds (n + 1) h.two_le
    push_cast at h2
    rw [add_sub_cancel_right] at h2
    constructor <;> linarith
  · constructor <;> linarith

lemma Hs_le_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Hs n ≤ Hs m ∧ Hs m ≤ Hs n + (1 / (n:ℝ) - 1 / m) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨h1, h2⟩ := Hs_step m (by omega)
    push_cast
    constructor <;> linarith [ih.1, ih.2]

lemma Hs_nonneg (n : ℕ) : 0 ≤ Hs n :=
  Finset.sum_nonneg (fun p hp => (hfun_bounds p (Nat.two_le_of_mem_primesLE hp)).1)

lemma Hs_le_one (n : ℕ) : Hs n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Hs]
  have := (Hs_le_of_le (le_refl 1) hn).2
  have h0 : Hs 1 = 0 := by simp [Hs]
  rw [h0] at this
  have : 0 ≤ 1 / (n:ℝ) := by positivity
  push_cast at *
  linarith

/-- `log ∏_{p ≤ n} p/(p−1) = P₂(n) + Hs(n)`. -/
lemma log_prod_eq (n : ℕ) :
    Real.log (∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1))) = P2 n + Hs n := by
  rw [Real.log_prod]
  · simp only [P2, Hs, hfun, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  · intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have : (0:ℝ) < (p:ℝ) / ((p:ℝ) - 1) := div_pos (by linarith) (by linarith)
    exact this.ne'

lemma prod_pos' (n : ℕ) : 0 < ∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1)) := by
  apply Finset.prod_pos
  intro p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  exact div_pos (by linarith) (by linarith)

lemma exp_445_lt : Real.exp 4.45 < 100 := by
  have h1 : Real.exp 4.45 = Real.exp 1 ^ 4 * Real.exp 0.45 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_bound_div_one_sub_of_interval' (x := 0.45) (by norm_num) (by norm_num)
  have h4 : Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by
    apply pow_lt_pow_left₀ h2 (Real.exp_pos 1).le (by norm_num)
  rw [h1]
  have h5 : 0 < Real.exp 0.45 := Real.exp_pos _
  have h6 : 0 < Real.exp 1 ^ 4 := by positivity
  calc Real.exp 1 ^ 4 * Real.exp 0.45 < 2.7182818286 ^ 4 * (1 / (1 - 0.45)) := by
        apply mul_lt_mul'' h4 h3 h6.le h5.le
    _ < 100 := by norm_num

/-- Explicit product bound `∏_{p ≤ Y} p/(p−1) ≤ 100 log Y` for `Y ≥ 2`. -/
theorem prod_le_log_explicit : ∀ Y : ℝ, 2 ≤ Y →
    ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 100 * Real.log Y := by
  intro Y hY
  have hl := mertens2_upper Y hY
  have h1 := log_prod_eq ⌊Y⌋₊
  have h2 := Hs_le_one ⌊Y⌋₊
  have hpos := prod_pos' ⌊Y⌋₊
  have hY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have h3 : Real.log (∏ p ∈ Nat.primesLE ⌊Y⌋₊, ((p : ℝ) / ((p : ℝ) - 1))) ≤
      Real.log (Real.log Y) + 4.45 := by
    rw [h1]; simp only [P2] at *; linarith
  have h4 : ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (Real.log (Real.log Y) + 4.45) := by
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.2 h3
  rw [Real.exp_add, Real.exp_log hY0] at h4
  have := exp_445_lt
  nlinarith

/-- Interface: `∏_{p ≤ Y} p/(p−1) ≤ c log Y` (`c = 100`). -/
theorem prod_le_log : Interface.ProdLeLog := ⟨100, prod_le_log_explicit⟩

/-! ## `n/φ(n)` as a product -/

lemma ratio_eq_prod (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) / Nat.totient n = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hcast : ((Nat.totient n : ℕ) : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)
  have hP : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply Finset.prod_pos; intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hP.ne']
  linarith

/-! ## van Lint–Richert: `V(z₀) H(z) ≤ G(z; z₀)` -/

/-- The product of the primes `p ∣ m` with `p ≥ c`. -/
noncomputable def roughRad (c m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => c ≤ p), p

lemma roughRad_primeFactors (c m : ℕ) :
    (roughRad c m).primeFactors = m.primeFactors.filter (fun p => c ≤ p) :=
  Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)

lemma roughRad_dvd (c m : ℕ) : roughRad c m ∣ m :=
  (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd m)

lemma roughRad_pos (c m : ℕ) : 0 < roughRad c m :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos)

lemma roughRad_squarefree (c m : ℕ) : Squarefree (roughRad c m) :=
  Squarefree.squarefree_of_dvd
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    (Nat.squarefree_prod_primeFactors m)

lemma primorialBelow_eq (z0 : ℝ) :
    Shared.primorialBelow z0 = ∏ p ∈ Nat.primesBelow ⌈z0⌉₊, p := rfl

lemma coprime_primorialBelow_iff (z0 : ℝ) (l : ℕ) (hl : l ≠ 0) :
    Nat.Coprime l (Shared.primorialBelow z0) ↔ ∀ p ∈ l.primeFactors, ⌈z0⌉₊ ≤ p := by
  rw [primorialBelow_eq, Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    by_contra hlt
    rw [not_le] at hlt
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hmem : p ∈ Nat.primesBelow ⌈z0⌉₊ := Nat.mem_primesBelow.2 ⟨hlt, hpp⟩
    have hc := h p hmem
    have : p ∣ Nat.gcd l p := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) dvd_rfl
    rw [hc] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
  · intro h p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hlt := Nat.lt_of_mem_primesBelow hp
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro hdvd
    have := h p (Nat.mem_primeFactors.2 ⟨hpp, hdvd, hl⟩)
    omega

/-- `lem:const-weights`(v), first inequality (van Lint–Richert): `V(z₀) H(z) ≤ G(z; z₀)`.
Proof: write each `m ≤ z` as `m = ℓ k` with `ℓ` the product of the primes `p ∣ m`, `p ≥ z₀`
(so `ℓ` is squarefree, coprime to `P(z₀)`, `ℓ ≤ z`) and `k` composed of primes dividing `ℓ P(z₀)`;
then `∑_{k} 1/k ≤ ∏_{p ∣ ℓ P(z₀)} (1 − 1/p)⁻¹ = (ℓ/φ(ℓ)) V(z₀)⁻¹` (finite Euler product). -/
theorem vanLint_richert : Interface.VanLintRichert := by
  intro z z0 _ _
  classical
  set c := ⌈z0⌉₊ with hc
  set Z := ⌊z⌋₊ with hZ
  set L := (Finset.Icc 1 Z).filter
      (fun ℓ => Squarefree ℓ ∧ Nat.Coprime ℓ (1 * Shared.primorialBelow z0)) with hL
  have hG : Shared.Gsv 1 z z0 = ∑ ℓ ∈ L, (1:ℝ) / Nat.totient ℓ := rfl
  -- V > 0 and V⁻¹ as a product
  have hVdef : Shared.Vmert z0 = ∏ p ∈ Nat.primesBelow c, (1 - 1 / (p : ℝ)) := rfl
  have hVpos : 0 < Shared.Vmert z0 := by
    rw [hVdef]; apply Finset.prod_pos; intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have : 1 / (p:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hVinv : (Shared.Vmert z0)⁻¹ = ∏ p ∈ Nat.primesBelow c, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [hVdef, ← Finset.prod_inv_distrib]
    simp only [one_div]
  -- maps_to
  have hmaps : ∀ m ∈ Finset.Icc 1 Z, roughRad c m ∈ L := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [hL, Finset.mem_filter, Finset.mem_Icc, one_mul,
      coprime_primorialBelow_iff z0 _ (roughRad_pos c m).ne', roughRad_primeFactors]
    refine ⟨⟨roughRad_pos c m, (Nat.le_of_dvd (by omega) (roughRad_dvd c m)).trans hm.2⟩,
      roughRad_squarefree c m, fun p hp => (Finset.mem_filter.1 hp).2⟩
  -- fiber bound
  have hfiber : ∀ ℓ ∈ L, ∑ m ∈ (Finset.Icc 1 Z).filter (fun m => roughRad c m = ℓ), (1:ℝ) / m ≤
      (Shared.Vmert z0)⁻¹ * ((1:ℝ) / Nat.totient ℓ) := by
    intro ℓ hℓ
    rw [hL, Finset.mem_filter, Finset.mem_Icc, one_mul] at hℓ
    obtain ⟨⟨hℓ1, -⟩, -, hℓc⟩ := hℓ
    rw [coprime_primorialBelow_iff z0 _ (by omega)] at hℓc
    set F := (Finset.Icc 1 Z).filter (fun m => roughRad c m = ℓ) with hF
    have hdvdF : ∀ m ∈ F, ℓ ∣ m := by
      intro m hm; rw [Finset.mem_filter] at hm; rw [← hm.2]; exact roughRad_dvd c m
    have hinj : Set.InjOn (fun m => m / ℓ) F := by
      intro m hm m' hm' h
      simp only at h
      rw [← Nat.mul_div_cancel' (hdvdF m hm), ← Nat.mul_div_cancel' (hdvdF m' hm'), h]
    have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast hℓ1
    have e1 : ∑ m ∈ F, (1:ℝ) / m = (ℓ:ℝ)⁻¹ * ∑ k ∈ F.image (fun m => m / ℓ), (k:ℝ)⁻¹ := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm' := Nat.mul_div_cancel' (hdvdF m hm)
      conv_lhs => rw [← hm']
      push_cast
      rw [one_div, mul_inv]
    set s := ℓ.primeFactors ∪ Nat.primesBelow c with hs
    have hfact : ∀ k ∈ F.image (fun m => m / ℓ), k ∈ Nat.factoredNumbers s := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      have hm2 := hm
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hm2
      have hmℓ := Nat.mul_div_cancel' (hdvdF m hm)
      rw [Nat.mem_factoredNumbers']
      intro q hq hqk
      have hqm : q ∣ m := hqk.trans ⟨ℓ, by rw [mul_comm]; exact hmℓ.symm⟩
      rw [hs, Finset.mem_union]
      rcases lt_or_ge q c with hqc | hqc
      · right; exact Nat.mem_primesBelow.2 ⟨hqc, hq⟩
      · left
        rw [← hm2.2, roughRad_primeFactors]
        exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hq, hqm, by omega⟩, hqc⟩
    have hbound := sum_inv_le_prod_factored s _ hfact
    have hsprime : ∀ p ∈ s, p.Prime := by
      intro p hp
      rw [hs, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact Nat.prime_of_mem_primeFactors hp
      · exact Nat.prime_of_mem_primesBelow hp
    rw [Finset.filter_true_of_mem hsprime] at hbound
    have hdisj : Disjoint ℓ.primeFactors (Nat.primesBelow c) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have := hℓc p hp
      have := Nat.lt_of_mem_primesBelow hp'
      omega
    rw [hs, Finset.prod_union hdisj, ← hVinv] at hbound
    have hratio : ∏ p ∈ ℓ.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = (ℓ : ℝ) / Nat.totient ℓ := by
      rw [ratio_eq_prod ℓ (by omega)]
      exact Finset.prod_congr rfl
        (fun p hp => one_sub_inv_inv p (Nat.prime_of_mem_primeFactors hp).two_le)
    rw [hratio] at hbound
    rw [e1]
    calc (ℓ:ℝ)⁻¹ * ∑ k ∈ F.image (fun m => m / ℓ), (k:ℝ)⁻¹
        ≤ (ℓ:ℝ)⁻¹ * ((ℓ : ℝ) / Nat.totient ℓ * (Shared.Vmert z0)⁻¹) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (Shared.Vmert z0)⁻¹ * ((1:ℝ) / Nat.totient ℓ) := by
          field_simp
  -- assemble
  have hH : Shared.Hharm z ≤ (Shared.Vmert z0)⁻¹ * Shared.Gsv 1 z z0 := by
    rw [Shared.Hharm, ← Finset.sum_fiberwise_of_maps_to hmaps, hG, Finset.mul_sum]
    exact Finset.sum_le_sum hfiber
  have := mul_le_mul_of_nonneg_left hH hVpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul] at this

lemma Vmert_pos (z0 : ℝ) : 0 < Shared.Vmert z0 := by
  apply Finset.prod_pos; intro p hp
  have : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have : 1 / (p:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
  linarith

/-- `lem:const-weights`(v) in full: `G(z; z₀) ≥ V(z₀) H(z) ≥ V(z₀) log z` for `z₀ ≥ 2`, `z ≥ 1`. -/
theorem const_weights_v : ∀ z z0 : ℝ, 2 ≤ z0 → 1 ≤ z →
    Shared.Vmert z0 * Shared.Hharm z ≤ Shared.Gsv 1 z z0 ∧
      Shared.Vmert z0 * Real.log z ≤ Shared.Vmert z0 * Shared.Hharm z :=
  fun z z0 hz0 hz => ⟨vanLint_richert z z0 hz0 hz,
    mul_le_mul_of_nonneg_left (log_le_Hharm z hz) (Vmert_pos z0).le⟩

/-! ## Chebyshev's lower bound `θ(x) ≥ x/5` -/

/-- Trial division by `d < 50`; correct for `n < 2500` (`trialPrime_iff`).  (Same certificate
as `PaperA.Kdep.trialPrime` in `Counterexample.lean`, repeated to keep the imports minimal.) -/
def trialPrime (n : ℕ) : Bool :=
  2 ≤ n && (List.range 50).all (fun d => d < 2 || n < d * d || n % d != 0)

lemma trialPrime_iff {n : ℕ} (hn : n < 2500) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine Nat.prime_def_le_sqrt.2 ⟨h2, fun m hm2 hmsq hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.1 hmsq
    have hm50 : m < 50 := by nlinarith
    rcases h m hm50 with (h' | h') | h'
    · omega
    · exact absurd h' (not_lt.2 hmm)
    · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    by_cases hdd : n < d * d
    · exact Or.inl (Or.inr hdd)
    right
    intro hmod
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
    · omega
    · subst h1; nlinarith

lemma primesLE_eq_trial {n : ℕ} (hn : n < 2499) :
    Nat.primesLE n = (Finset.range (n + 1)).filter (fun k => trialPrime k = true) := by
  rw [Nat.primesLE_eq_filter_range]
  refine Finset.filter_congr (fun k hk => ?_)
  rw [trialPrime_iff (by simp at hk; omega)]

lemma theta_nat_eq (a : ℕ) : Chebyshev.theta a = Real.log (primorial a) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

/-- A certificate `3^b ≤ (∏_{p ≤ a} p)^5` gives `θ(a) ≥ b/5`. -/
lemma theta_checkpoint (a b : ℕ) (h : 3 ^ b ≤ (primorial a) ^ 5) :
    (b:ℝ) / 5 ≤ Chebyshev.theta a := by
  rw [theta_nat_eq]
  have h1 : ((3:ℝ))^b ≤ (primorial a : ℝ)^5 := by exact_mod_cast h
  have h2 : Real.log ((3:ℝ)^b) ≤ Real.log ((primorial a : ℝ)^5) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have h3 := log_three_gt_one
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have : (b:ℝ) ≤ b * Real.log 3 := by nlinarith
  push_cast at h2
  linarith

lemma theta_lower_small (x : ℝ) (hx : 2 ≤ x) (hx' : x < 1024) : x / 5 ≤ Chebyshev.theta x := by
  have key : ∀ a b : ℕ, 3 ^ b ≤ (primorial a) ^ 5 → (a:ℝ) ≤ x → x < b →
      x / 5 ≤ Chebyshev.theta x := by
    intro a b h hax hxb
    have h1 := theta_checkpoint a b h
    have h2 := Chebyshev.theta_mono hax
    linarith
  rcases lt_or_ge x 3 with h3 | h3
  · exact key 2 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  rcases lt_or_ge x 8 with h8 | h8
  · refine key 3 8 ?_ (by norm_num; linarith) (by norm_num; linarith)
    rw [primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]; decide +kernel
  rcases lt_or_ge x 24 with h24 | h24
  · refine key 8 24 ?_ (by norm_num; linarith) (by norm_num; linarith)
    rw [primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]; decide +kernel
  rcases lt_or_ge x 87 with h87 | h87
  · refine key 24 87 ?_ (by norm_num; linarith) (by norm_num; linarith)
    rw [primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]; decide +kernel
  rcases lt_or_ge x 339 with h339 | h339
  · refine key 87 339 ?_ (by norm_num; linarith) (by norm_num; linarith)
    rw [primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]; decide +kernel
  · refine key 339 1024 ?_ (by norm_num; linarith) (by norm_num; linarith)
    rw [primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]; decide +kernel

lemma theta_lower_large (x : ℝ) (hx : 1024 ≤ x) : x / 5 ≤ Chebyshev.theta x := by
  have h := Chebyshev.theta_ge' (x := x) (by linarith)
  set t := Real.sqrt x with ht
  have hx0 : 0 ≤ x := by linarith
  have htt : t ^ 2 = x := Real.sq_sqrt hx0
  have ht32 : 32 ≤ t := by
    rw [ht, show (32:ℝ) = Real.sqrt (32 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hlogx : Real.log x = 2 * Real.log t := by
    rw [← htt, Real.log_pow]; norm_num
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hlogt : Real.log t ≤ 5 * Real.log 2 - 1 + t / 32 := by
    have := Real.log_le_sub_one_of_pos (x := t / 32) (by linarith)
    rw [Real.log_div (by linarith) (by norm_num), hlog32] at this
    linarith
  have hlogx2 : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  rw [hlogx] at h hlogx2
  rw [← htt] at h hlogx2 ⊢
  -- θ ≥ (t² - 2) log 2 - (2 + 4t) log t
  have h1 : (t ^ 2 - 2) * Real.log 2 - (2 + 4 * t) * Real.log t ≤ Chebyshev.theta (t ^ 2) := by
    nlinarith
  have h2 : (2 + 4 * t) * Real.log t ≤ (2 + 4 * t) * (5 * Real.log 2 - 1 + t / 32) :=
    mul_le_mul_of_nonneg_left hlogt (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 ht32) (sub_nonneg.2 ht32)]

/-- Chebyshev's lower bound with the explicit constant `1/5`. -/
theorem theta_lower_explicit : ∀ x : ℝ, 2 ≤ x → (1 / 5 : ℝ) * x ≤ Chebyshev.theta x := by
  intro x hx
  rw [one_div_mul_eq_div]
  rcases lt_or_ge x 1024 with h | h
  · exact theta_lower_small x hx h
  · exact theta_lower_large x h

/-- Interface: `θ(x) ≥ c x` for `x ≥ 2` (`c = 1/5`). -/
theorem theta_lower_linear : Interface.ThetaLowerLinear :=
  ⟨1 / 5, by norm_num, theta_lower_explicit⟩

/-! ## `lem:prelim-erdos`: `#{n : φ(n) ≤ X} ≤ 11 X` -/

/-- `r(n) = (n/φ(n))²`. -/
noncomputable def rsq (n : ℕ) : ℝ := ((n : ℝ) / Nat.totient n) ^ 2

/-- `g(p) = (p/(p−1))² − 1 = (2p−1)/(p−1)²`. -/
noncomputable def gq (p : ℕ) : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1

lemma gq_nonneg (p : ℕ) (hp : 2 ≤ p) : 0 ≤ gq p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  simp only [gq]; nlinarith

lemma rsq_nonneg (n : ℕ) : 0 ≤ rsq n := sq_nonneg _

lemma rsq_eq_sum (n : ℕ) (hn : n ≠ 0) :
    rsq n = ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, gq p := by
  rw [rsq, ratio_eq_prod n hn, ← Finset.prod_pow, ← Finset.prod_one_add]
  exact Finset.prod_congr rfl (fun p _ => by simp only [gq]; ring)

/-- `∑_{n ≤ m} (n/φ(n))² ≤ m ∏_{p ≤ m} (1 + g(p)/p)`. -/
lemma sum_rsq_le (m : ℕ) :
    ∑ n ∈ Finset.Ioc 0 m, rsq n ≤ m * ∏ p ∈ Nat.primesLE m, (1 + gq p / p) := by
  classical
  set G : Finset ℕ → ℝ := fun T => ∏ p ∈ T, gq p with hG
  have hGnn : ∀ T ∈ (Nat.primesLE m).powerset, 0 ≤ G T := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    exact Finset.prod_nonneg (fun p hp => gq_nonneg p (Nat.two_le_of_mem_primesLE (hT hp)))
  have step1 : ∀ n ∈ Finset.Ioc 0 m, rsq n ≤
      ∑ T ∈ (Nat.primesLE m).powerset, if (∏ p ∈ T, p) ∣ n then G T else 0 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [rsq_eq_sum n (by omega)]
    have hsub : n.primeFactors.powerset ⊆ (Nat.primesLE m).powerset := by
      apply Finset.powerset_mono.2
      intro p hp
      rw [Nat.mem_primesLE]
      exact ⟨(Nat.le_of_mem_primeFactors hp).trans hn.2, Nat.prime_of_mem_primeFactors hp⟩
    calc ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, gq p
        = ∑ T ∈ n.primeFactors.powerset, if (∏ p ∈ T, p) ∣ n then G T else 0 := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          rw [Finset.mem_powerset] at hT
          have : (∏ p ∈ T, p) ∣ n :=
            (Finset.prod_dvd_prod_of_subset _ _ _ hT).trans (Nat.prod_primeFactors_dvd n)
          simp only [this, ↓reduceIte, hG]
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro T hT _
          split_ifs
          · exact hGnn T hT
          · exact le_refl 0
  calc ∑ n ∈ Finset.Ioc 0 m, rsq n
      ≤ ∑ n ∈ Finset.Ioc 0 m, ∑ T ∈ (Nat.primesLE m).powerset,
          (if (∏ p ∈ T, p) ∣ n then G T else 0) := Finset.sum_le_sum step1
    _ = ∑ T ∈ (Nat.primesLE m).powerset, ∑ n ∈ Finset.Ioc 0 m,
          (if (∏ p ∈ T, p) ∣ n then G T else 0) := Finset.sum_comm
    _ = ∑ T ∈ (Nat.primesLE m).powerset, G T * ((m / ∏ p ∈ T, p : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
            mul_comm]
    _ ≤ ∑ T ∈ (Nat.primesLE m).powerset, G T * ((m : ℝ) / ∏ p ∈ T, (p : ℝ)) := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          apply mul_le_mul_of_nonneg_left _ (hGnn T hT)
          rw [← Nat.cast_prod]
          exact Nat.cast_div_le
    _ = m * ∑ T ∈ (Nat.primesLE m).powerset, ∏ p ∈ T, (gq p / p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [Finset.prod_div_distrib, hG]
          ring
    _ = m * ∏ p ∈ Nat.primesLE m, (1 + gq p / p) := by
          rw [Finset.prod_one_add]

/-- `B(m) = ∏_{p ≤ m} (1 + g(p)/p)`. -/
noncomputable def Bprod (m : ℕ) : ℝ := ∏ p ∈ Nat.primesLE m, (1 + gq p / p)

lemma Bprod_succ (m : ℕ) :
    Bprod (m + 1) = Bprod m * if (m + 1).Prime then 1 + gq (m + 1) / (m + 1 : ℕ) else 1 := by
  simp only [Bprod]
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.prod_insert (Nat.notMem_primesLE m), mul_comm]
  · simp

lemma gq_div_le (p : ℕ) (hp : 3 ≤ p) :
    gq p / p ≤ 2 * (1 / ((p:ℝ) - 2) - 1 / ((p:ℝ) - 1)) := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have hp2 : (p:ℝ) - 2 ≠ 0 := by linarith
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have e1 : gq p / p = (2 * p - 1) / (p * ((p:ℝ) - 1) ^ 2) := by
    simp only [gq]; field_simp; ring
  have e2 : 2 * (1 / ((p:ℝ) - 2) - 1 / ((p:ℝ) - 1)) = 2 / (((p:ℝ) - 1) * ((p:ℝ) - 2)) := by
    field_simp; ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith

lemma one_le_Bfactor (m : ℕ) :
    1 ≤ (if (m + 1).Prime then 1 + gq (m + 1) / (m + 1 : ℕ) else (1:ℝ)) := by
  split_ifs with h
  · have := gq_nonneg (m + 1) h.two_le
    have : 0 ≤ gq (m + 1) / (m + 1 : ℕ) := by positivity
    linarith
  · exact le_refl 1

lemma Bprod_nonneg (m : ℕ) : 0 ≤ Bprod m :=
  Finset.prod_nonneg (fun p hp => by
    have := gq_nonneg p (Nat.two_le_of_mem_primesLE hp)
    have : 0 ≤ gq p / p := by positivity
    linarith)

lemma Bprod_mono {m n : ℕ} (h : m ≤ n) : Bprod m ≤ Bprod n := by
  induction n, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih =>
    rw [Bprod_succ]
    exact ih.trans (le_mul_of_one_le_right (Bprod_nonneg n) (one_le_Bfactor n))

lemma Bprod_four : Bprod 4 = 85 / 24 := by
  have h : Nat.primesLE 4 = {2, 3} := by
    rw [primesLE_eq_trial (by norm_num)]; decide
  simp only [Bprod, h]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [gq]
  norm_num

lemma Bprod_le_exp (m : ℕ) (hm : 4 ≤ m) :
    Bprod m ≤ 85 / 24 * Real.exp (2 / 3 - 2 / ((m:ℝ) - 1)) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Bprod_four]; norm_num
  | succ m hm ih =>
    have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
    rw [Bprod_succ]
    push_cast
    rw [add_sub_cancel_right]
    have hmono : Real.exp (2 / 3 - 2 / ((m:ℝ) - 1)) ≤ Real.exp (2 / 3 - 2 / (m:ℝ)) := by
      apply Real.exp_le_exp.2
      have : 2 / (m:ℝ) ≤ 2 / ((m:ℝ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      linarith
    split_ifs with h
    · have hg := gq_div_le (m + 1) (by omega)
      push_cast at hg
      have e1 : (m:ℝ) + 1 - 2 = m - 1 := by ring
      have e2 : (m:ℝ) + 1 - 1 = m := by ring
      rw [e1, e2] at hg
      have hexp : 1 + gq (m + 1) / ((m:ℝ) + 1) ≤ Real.exp (2 / ((m:ℝ) - 1) - 2 / m) := by
        have := Real.add_one_le_exp (gq (m + 1) / ((m:ℝ) + 1))
        have h2 : gq (m + 1) / ((m:ℝ) + 1) ≤ 2 / ((m:ℝ) - 1) - 2 / m := by
          have e3 : 2 * (1 / ((m:ℝ) - 1) - 1 / m) = 2 / ((m:ℝ) - 1) - 2 / m := by ring
          linarith
        linarith [Real.exp_le_exp.2 h2]
      have hB0 := Bprod_nonneg m
      have hf0 : 0 ≤ 1 + gq (m + 1) / ((m:ℝ) + 1) := by
        have := gq_nonneg (m + 1) h.two_le
        have : 0 ≤ gq (m + 1) / ((m:ℝ) + 1) := by positivity
        linarith
      calc Bprod m * (1 + gq (m + 1) / ((m:ℝ) + 1))
          ≤ (85 / 24 * Real.exp (2 / 3 - 2 / ((m:ℝ) - 1))) *
              Real.exp (2 / ((m:ℝ) - 1) - 2 / m) := mul_le_mul ih hexp hf0 (by positivity)
        _ = 85 / 24 * Real.exp (2 / 3 - 2 / (m:ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
    · rw [mul_one]; linarith

lemma exp_two_thirds_lt : Real.exp (2 / 3) < 2 := by
  have h1 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : 0 < Real.exp (2 / 3) := Real.exp_pos _
  have h4 : 0 < Real.exp 1 := Real.exp_pos _
  by_contra h
  rw [not_lt] at h
  have : (2:ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  nlinarith

lemma Bprod_le (m : ℕ) : Bprod m ≤ 85 / 12 := by
  rcases le_or_gt 4 m with hm | hm
  · have h1 := Bprod_le_exp m hm
    have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
    have h2 : Real.exp (2 / 3 - 2 / ((m:ℝ) - 1)) ≤ Real.exp (2 / 3) := by
      apply Real.exp_le_exp.2
      have : 0 ≤ 2 / ((m:ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
      linarith
    have h3 := exp_two_thirds_lt
    linarith
  · have := Bprod_mono hm.le
    rw [Bprod_four] at this
    linarith

lemma sum_rsq_le' (m : ℕ) : ∑ n ∈ Finset.Ioc 0 m, rsq n ≤ 85 / 12 * m := by
  have h1 := sum_rsq_le m
  have h2 := Bprod_le m
  have h3 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  simp only [Bprod] at h2
  nlinarith

/-- Partial summation: if `∑_{n ≤ k} r(n) ≤ C k` for all `k` and `r ≥ 0`, then
`∑_{a < n ≤ M} r(n)/n² ≤ 2C/(a+1)`. -/
lemma tail_bound (r : ℕ → ℝ) (C : ℝ) (hr : ∀ n, 0 ≤ r n)
    (hA : ∀ k : ℕ, ∑ n ∈ Finset.Ioc 0 k, r n ≤ C * k) (a M : ℕ) :
    ∑ n ∈ Finset.Ioc a M, r n / (n:ℝ) ^ 2 ≤ 2 * C / ((a:ℝ) + 1) := by
  have hC : 0 ≤ C := by
    have := hA 1
    simp at this
    linarith [hr 1]
  set A : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ioc 0 k, r n with hAdef
  have hA0 : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg (fun n _ => hr n)
  have hpos : (0:ℝ) < (a:ℝ) + 1 := by positivity
  rcases le_or_gt M a with hMa | hMa
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have claim : ∀ M : ℕ, a + 1 ≤ M →
      ∑ n ∈ Finset.Ioc a M, r n / (n:ℝ) ^ 2 ≤
        A M / (M:ℝ) ^ 2 + 2 * C * (1 / ((a:ℝ) + 1) - 1 / M) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [Nat.Ioc_succ_singleton, Finset.sum_singleton]
      push_cast
      simp only [sub_self, mul_zero, add_zero]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [hAdef]
      exact Finset.single_le_sum (fun n _ => hr n) (by simp)
    | succ M hM ih =>
      have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have hAs : A (M + 1) = A M + r (M + 1) := by
        simp only [hAdef]; rw [Finset.sum_Ioc_succ_top (by omega)]
      rw [hAs]
      push_cast
      have hAM := hA M
      have hAMnn := hA0 M
      -- key: A M (1/M² − 1/(M+1)²) ≤ 2C (1/M − 1/(M+1))
      have key : A M / (M:ℝ) ^ 2 - A M / ((M:ℝ) + 1) ^ 2 ≤
          2 * C * (1 / (M:ℝ) - 1 / ((M:ℝ) + 1)) := by
        have e1 : A M / (M:ℝ) ^ 2 - A M / ((M:ℝ) + 1) ^ 2 =
            A M * (2 * M + 1) / ((M:ℝ) ^ 2 * ((M:ℝ) + 1) ^ 2) := by
          field_simp; ring
        have e2 : 2 * C * (1 / (M:ℝ) - 1 / ((M:ℝ) + 1)) =
            2 * C * M * (M + 1) / ((M:ℝ) ^ 2 * ((M:ℝ) + 1) ^ 2) := by
          field_simp; ring
        rw [e1, e2]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : A M * (2 * M + 1) ≤ C * M * (2 * M + 1) :=
          mul_le_mul_of_nonneg_right hAM (by linarith)
        nlinarith
      have e3 : (A M + r (M + 1)) / ((M:ℝ) + 1) ^ 2 =
          A M / ((M:ℝ) + 1) ^ 2 + r (M + 1) / ((M:ℝ) + 1) ^ 2 := by ring
      rw [e3]
      linarith
  have h1 := claim M (by omega)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have h2 : A M / (M:ℝ) ^ 2 ≤ C / M := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hA M
    nlinarith
  have h3 : C / (M:ℝ) - 2 * C * (1 / M) ≤ 0 := by
    have : 0 ≤ C / (M:ℝ) := by positivity
    have e : 2 * C * (1 / (M:ℝ)) = 2 * (C / M) := by ring
    linarith
  have e4 : 2 * C * (1 / ((a:ℝ) + 1) - 1 / M) = 2 * C / ((a:ℝ) + 1) - 2 * C * (1 / M) := by ring
  linarith

/-- `lem:prelim-erdos`, first claim, with the constant `2 + 85/12 < 9.1` (any finite set `S` of
integers `n ≥ 1` with `φ(n) ≤ X`; the set of all such `n` is finite). -/
theorem erdos_count_explicit : ∀ X : ℝ, 0 < X → ∀ S : Finset ℕ,
    (∀ n ∈ S, 1 ≤ n ∧ (Nat.totient n : ℝ) ≤ X) → (S.card : ℝ) ≤ (2 + 85 / 12) * X := by
  intro X hX S hS
  classical
  set a := ⌊2 * X⌋₊ with ha
  set M := S.sup id with hM
  have hcard := Finset.card_filter_add_card_filter_not (s := S) (fun n => n ≤ a)
  set S1 := S.filter (fun n => n ≤ a)
  set S2 := S.filter (fun n => ¬ n ≤ a)
  -- small part
  have h1 : (S1.card : ℝ) ≤ 2 * X := by
    have hsub : S1 ⊆ Finset.Ioc 0 a := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_Ioc]
      exact ⟨(hS n hn.1).1, hn.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at this
    have h2 : (a : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    have h3 : (S1.card : ℝ) ≤ a := by exact_mod_cast this
    linarith
  -- large part
  have hterm : ∀ n ∈ S2, (1:ℝ) ≤ X ^ 2 * (rsq n / (n:ℝ) ^ 2) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hn1, hφ⟩ := hS n hn.1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hφ0 : (0:ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn1
    have e : X ^ 2 * (rsq n / (n:ℝ) ^ 2) = (X / Nat.totient n) ^ 2 := by
      simp only [rsq]; field_simp
    rw [e]
    have : 1 ≤ X / Nat.totient n := by rw [le_div_iff₀ hφ0]; linarith
    nlinarith
  have h2 : (S2.card : ℝ) ≤ X ^ 2 * ∑ n ∈ Finset.Ioc a M, rsq n / (n:ℝ) ^ 2 := by
    calc (S2.card : ℝ) = ∑ n ∈ S2, (1:ℝ) := by simp
      _ ≤ ∑ n ∈ S2, X ^ 2 * (rsq n / (n:ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Ioc a M, X ^ 2 * (rsq n / (n:ℝ) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            have hn' := hn
            rw [Finset.mem_filter] at hn'
            rw [Finset.mem_Ioc]
            refine ⟨by omega, ?_⟩
            have := Finset.le_sup (f := id) hn'.1
            simpa [hM] using this
          · intro n _ _
            have := rsq_nonneg n
            positivity
      _ = X ^ 2 * ∑ n ∈ Finset.Ioc a M, rsq n / (n:ℝ) ^ 2 := by rw [Finset.mul_sum]
  have htail := tail_bound rsq (85 / 12) rsq_nonneg sum_rsq_le' a M
  have ha1 : 2 * X < (a:ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : X ^ 2 * (2 * (85 / 12) / ((a:ℝ) + 1)) ≤ 85 / 12 * X := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : X ^ 2 * ∑ n ∈ Finset.Ioc a M, rsq n / (n:ℝ) ^ 2 ≤
      X ^ 2 * (2 * (85 / 12) / ((a:ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left htail (by positivity)
  have hcard' : (S.card : ℝ) = S1.card + S2.card := by
    rw [← hcard]; push_cast; ring
  rw [hcard']
  linarith

/-- `lem:prelim-erdos`, first claim: `#{n ≥ 1 : φ(n) ≤ X} ≤ 11 X`. -/
theorem erdos_count : Interface.ErdosCount := by
  intro X hX S hS
  have := erdos_count_explicit X hX S hS
  linarith

/-- `lem:prelim-erdos`, second claim: `∑_{φ(n) ≤ X} φ(n) ≤ 11 X²`. -/
theorem erdos_sum : Interface.ErdosSum := by
  intro X hX S hS
  have h1 := erdos_count X hX S hS
  calc ∑ n ∈ S, (Nat.totient n : ℝ) ≤ ∑ n ∈ S, X := Finset.sum_le_sum (fun n hn => (hS n hn).2)
    _ = S.card * X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 11 * X * X := mul_le_mul_of_nonneg_right h1 hX.le
    _ = 11 * X ^ 2 := by ring

/-- `lem:prelim-erdos`, last claim: `F(X) = ∑_{q squarefree, φ(q) ≤ X} φ(q) ≤ 11 X²`.  The sum is
written over `q ≤ B`; the bound is uniform in `B`, and every `q` with `φ(q) ≤ X` is `≤ B` for `B`
large. -/
theorem erdos_F (X : ℝ) (hX : 0 < X) (B : ℕ) :
    ∑ q ∈ (Finset.Icc 1 B).filter (fun q => Squarefree q ∧ (Nat.totient q : ℝ) ≤ X),
      (Nat.totient q : ℝ) ≤ 11 * X ^ 2 := by
  apply erdos_sum X hX
  intro n hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨hn.1.1, hn.2.2⟩

/-! ## `lem:prelim-landau` (from Mertens' third theorem) -/

/-- `Π(y) = ∏_{p ≤ y} p/(p−1)`. -/
noncomputable def PiP (y : ℝ) : ℝ := ∏ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ) / ((p : ℝ) - 1))

lemma PiP_pos (y : ℝ) : 0 < PiP y := prod_pos' _

lemma one_le_ratio (p : ℕ) (hp : 2 ≤ p) : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

/-- **Core estimate.**  For `n ≥ 1` and `y > 1`,
`n/φ(n) ≤ Π(y) · exp(log n / ((y − 1) log y))`: the primes `p ∣ n` with `p ≤ y` contribute at most
`Π(y)`, and there are at most `log n / log y` primes `p ∣ n` with `p > y`, each contributing
`p/(p−1) ≤ exp(1/(y−1))`. -/
lemma ratio_le_core (n : ℕ) (hn : n ≠ 0) (y : ℝ) (hy : 1 < y) :
    (n : ℝ) / Nat.totient n ≤ PiP y * Real.exp (Real.log n / ((y - 1) * Real.log y)) := by
  classical
  rw [ratio_eq_prod n hn,
    ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) ≤ y)]
  set A := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y) with hA
  set B := n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y) with hB
  have hf1 : ∀ p ∈ n.primeFactors, 1 ≤ (p : ℝ) / ((p : ℝ) - 1) :=
    fun p hp => one_le_ratio p (Nat.prime_of_mem_primeFactors hp).two_le
  have hy0 : 0 < y - 1 := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  -- primes ≤ y
  have hApart : ∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1)) ≤ PiP y := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      rw [hA, Finset.mem_filter] at hp
      rw [Nat.mem_primesLE]
      exact ⟨Nat.le_floor hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    · intro p hp
      exact (zero_le_one.trans (hf1 p (Finset.mem_filter.1 hp).1))
    · intro p hp _
      exact one_le_ratio p (Nat.two_le_of_mem_primesLE hp)
  -- primes > y
  have hcardB : (B.card : ℝ) * Real.log y ≤ Real.log n := by
    have h1 : y ^ B.card ≤ ∏ p ∈ B, (p : ℝ) := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by linarith)
      intro p hp
      exact (not_le.1 (Finset.mem_filter.1 hp).2).le
    have h2 : ∏ p ∈ B, (p : ℝ) ≤ n := by
      rw [← Nat.cast_prod]
      apply Nat.cast_le.2
      apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)
    have h3 := Real.log_le_log (by positivity) (h1.trans h2)
    rwa [Real.log_pow] at h3
  have hBpart : ∏ p ∈ B, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (Real.log n / ((y - 1) * Real.log y)) := by
    have h1 : ∏ p ∈ B, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ B, Real.exp (1 / (y - 1)) := by
      apply Finset.prod_le_prod₀
      · intro p hp; exact zero_le_one.trans (hf1 p (Finset.mem_filter.1 hp).1)
      · intro p hp
        have hpy : y < p := not_le.1 (Finset.mem_filter.1 hp).2
        have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
        have e : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p:ℝ) - 1) + 1 := by field_simp; ring
        rw [e]
        refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
        exact one_div_le_one_div_of_le hy0 (by linarith)
    rw [Finset.prod_const, ← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    rw [mul_one_div, div_le_div_iff₀ hy0 (by positivity)]
    have : (B.card : ℝ) * Real.log y * (y - 1) ≤ Real.log n * (y - 1) :=
      mul_le_mul_of_nonneg_right hcardB hy0.le
    nlinarith
  have hA0 : 0 ≤ ∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg (fun p hp => zero_le_one.trans (hf1 p (Finset.mem_filter.1 hp).1))
  exact mul_le_mul hApart hBpart (Finset.prod_nonneg (fun p hp =>
    zero_le_one.trans (hf1 p (Finset.mem_filter.1 hp).1))) (PiP_pos y).le

/-- Choice of the multiplicative slack: if `t ≤ log(1 + ε/(2K))` then `K e^t ≤ K + ε/2`. -/
lemma slack (K ε t : ℝ) (hK : 0 < K) (hε : 0 < ε)
    (ht : t ≤ Real.log (1 + ε / (2 * K))) : K * Real.exp t ≤ K + ε / 2 := by
  have h1 : Real.exp t ≤ 1 + ε / (2 * K) := by
    calc Real.exp t ≤ Real.exp (Real.log (1 + ε / (2 * K))) := Real.exp_le_exp.2 ht
      _ = 1 + ε / (2 * K) := Real.exp_log (by positivity)
  calc K * Real.exp t ≤ K * (1 + ε / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK.le
    _ = K + ε / 2 := by field_simp

/-- `lem:prelim-landau`, first claim: `n/φ(n) ≤ (e^γ + o(1)) log log n`. -/
theorem landau_ratio (H_Mertens : Hyp.MertensThird) : Interface.LandauRatio := by
  intro ε hε
  set K := eγ + ε / 2 with hK
  have hK0 : 0 < K := by positivity
  set t0 := Real.log (1 + ε / (2 * K)) with ht0
  have ht0pos : 0 < t0 := Real.log_pos (by linarith [show 0 < ε / (2 * K) by positivity])
  -- limits along `n → ∞`
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hM : Tendsto (fun n : ℕ => PiP (Real.log n) / Real.log (Real.log n)) atTop (𝓝 eγ) :=
    H_Mertens.comp hlog
  have ev1 : ∀ᶠ n : ℕ in atTop, PiP (Real.log n) / Real.log (Real.log n) < K :=
    hM.eventually (gt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ n : ℕ in atTop, max 1 (2 / t0) ≤ Real.log (Real.log n) :=
    hloglog.eventually_ge_atTop _
  have ev3 : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n := hlog.eventually_ge_atTop 2
  have ev4 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hn0 n hn
  set L := Real.log (n : ℝ) with hL
  set LL := Real.log L with hLL
  have hLL1 : 1 ≤ LL := le_trans (le_max_left _ _) h2
  have hLLt : 2 / t0 ≤ LL := le_trans (le_max_right _ _) h2
  have hLL0 : 0 < LL := by linarith
  have hcore := ratio_le_core n (by omega) L (by linarith)
  -- exponent ≤ t0
  have hexp : L / ((L - 1) * LL) ≤ t0 := by
    rw [div_le_iff₀ (by nlinarith)]
    have : 2 ≤ t0 * LL := by rw [div_le_iff₀ ht0pos] at hLLt; linarith
    nlinarith
  have hPi : PiP L ≤ K * LL := by
    rw [div_lt_iff₀ hLL0] at h1; linarith
  calc (n : ℝ) / Nat.totient n ≤ PiP L * Real.exp (L / ((L - 1) * LL)) := hcore
    _ ≤ K * LL * Real.exp t0 :=
        mul_le_mul hPi (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
    _ = LL * (K * Real.exp t0) := by ring
    _ ≤ LL * (K + ε / 2) := by
        apply mul_le_mul_of_nonneg_left _ hLL0.le
        exact slack K ε t0 hK0 hε le_rfl
    _ = (eγ + ε) * LL := by rw [hK]; ring

/-- `lem:prelim-landau`, second claim: `φ(n) ≤ x ⇒ n ≤ (e^γ + o(1)) x log log x`, uniformly in `n`. -/
theorem landau_bound (H_Mertens : Hyp.MertensThird) : Interface.LandauBound := by
  intro ε hε
  set K := eγ + ε / 2 with hK
  have hK0 : 0 < K := by positivity
  set t0 := Real.log (1 + ε / (2 * K)) with ht0
  have ht0pos : 0 < t0 := Real.log_pos (by linarith [show 0 < ε / (2 * K) by positivity])
  -- a crude bound `log n ≤ 2 log x + 2 c₀` from the core estimate with `y = 3`
  set c0 := Real.log (PiP 3) with hc0
  have hcrude : ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ, 0 < n → (Nat.totient n : ℝ) ≤ x →
      Real.log n ≤ 2 * Real.log x + 2 * c0 := by
    intro x hx n hn hφ
    have hφ0 : (0:ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hcore := ratio_le_core n (by omega) 3 (by norm_num)
    have hl3 := log_three_gt_one
    have h1 : Real.log ((n : ℝ) / Nat.totient n) ≤
        c0 + Real.log n / ((3 - 1) * Real.log 3) := by
      have := Real.log_le_log (by positivity) hcore
      rwa [Real.log_mul (PiP_pos 3).ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have h2 : Real.log n / ((3 - 1) * Real.log 3) ≤ Real.log n / 2 := by
      apply div_le_div_of_nonneg_left (Real.log_natCast_nonneg n) (by norm_num) (by nlinarith)
    rw [Real.log_div hn0.ne' hφ0.ne'] at h1
    have h3 : Real.log (Nat.totient n) ≤ Real.log x := Real.log_le_log hφ0 hφ
    linarith
  have hlogx : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogx
  have hM : Tendsto (fun x : ℝ => PiP (Real.log x) / Real.log (Real.log x)) atTop (𝓝 eγ) :=
    H_Mertens.comp hlogx
  have ev1 : ∀ᶠ x : ℝ in atTop, PiP (Real.log x) / Real.log (Real.log x) < K :=
    hM.eventually (gt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ x : ℝ in atTop, max 1 (3 / t0) ≤ Real.log (Real.log x) :=
    hloglog.eventually_ge_atTop _
  have ev3 : ∀ᶠ x : ℝ in atTop, max 2 (2 * c0 + 3) ≤ Real.log x :=
    hlogx.eventually_ge_atTop _
  have ev4 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨x0, fun x hx n hn hφ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx0 x hx
  set L := Real.log x with hL
  set LL := Real.log L with hLL
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) h3
  have hLc : 2 * c0 + 3 ≤ L := le_trans (le_max_right _ _) h3
  have hLL1 : 1 ≤ LL := le_trans (le_max_left _ _) h2
  have hLLt : 3 / t0 ≤ LL := le_trans (le_max_right _ _) h2
  have hLL0 : 0 < LL := by linarith
  have hφ0 : (0:ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn
  have hcore := ratio_le_core n (by omega) L (by linarith)
  have hlogn := hcrude x h4 n hn hφ
  -- exponent ≤ t0
  have hexp : Real.log n / ((L - 1) * LL) ≤ t0 := by
    rw [div_le_iff₀ (by nlinarith)]
    have h5 : 3 ≤ t0 * LL := by rw [div_le_iff₀ ht0pos] at hLLt; linarith
    have h6 : Real.log n ≤ 3 * (L - 1) := by linarith
    nlinarith
  have hPi : PiP L ≤ K * LL := by
    rw [div_lt_iff₀ hLL0] at h1; linarith
  have hratio : (n : ℝ) / Nat.totient n ≤ (eγ + ε) * LL := by
    calc (n : ℝ) / Nat.totient n ≤ PiP L * Real.exp (Real.log n / ((L - 1) * LL)) := hcore
      _ ≤ K * LL * Real.exp t0 :=
          mul_le_mul hPi (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
      _ = LL * (K * Real.exp t0) := by ring
      _ ≤ LL * (K + ε / 2) := by
          apply mul_le_mul_of_nonneg_left _ hLL0.le
          exact slack K ε t0 hK0 hε le_rfl
      _ = (eγ + ε) * LL := by rw [hK]; ring
  have e : (n : ℝ) = Nat.totient n * ((n : ℝ) / Nat.totient n) := by field_simp
  rw [e]
  calc (Nat.totient n : ℝ) * ((n : ℝ) / Nat.totient n) ≤ x * ((eγ + ε) * LL) :=
        mul_le_mul hφ hratio (by positivity) (by linarith)
    _ = (eγ + ε) * x * LL := by ring

/-! ## `eq:prelim-mertens`: the `O(1)` form of Mertens' third theorem -/

/-- `H∞ = ∑_p h(p) = sup_n Hs(n)`. -/
noncomputable def Hinf : ℝ := ⨆ k : ℕ, Hs k

lemma Hs_bddAbove : BddAbove (Set.range Hs) := ⟨1, by rintro _ ⟨k, rfl⟩; exact Hs_le_one k⟩

lemma Hs_le_Hinf (n : ℕ) : Hs n ≤ Hinf := le_ciSup Hs_bddAbove n

lemma Hinf_le (n : ℕ) (hn : 1 ≤ n) : Hinf ≤ Hs n + 1 / n := by
  apply ciSup_le
  intro k
  have h0 : 0 ≤ 1 / (n:ℝ) := by positivity
  rcases le_total k n with h | h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : Hs 0 = 0 := by simp [Hs]
      linarith [Hs_nonneg n]
    · linarith [(Hs_le_of_le hk h).1]
  · have := (Hs_le_of_le hn h).2
    have : 0 ≤ 1 / (k:ℝ) := by positivity
    linarith

/-- `log ∏_{p ≤ x} p/(p−1) = log log x + L + O(1/log x)` (unconditional; `L = M + H∞`). -/
lemma log_prod_sharp : ∃ L C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Real.log (PiP x) - Real.log (Real.log x) - L| ≤ C / Real.log x := by
  obtain ⟨M, C, hMC⟩ := mertens2_sharp
  refine ⟨M + Hinf, C + 2, fun x hx => ?_⟩
  set n := ⌊x⌋₊ with hn_def
  have hn : 2 ≤ n := floor_ge_two hx
  have h1 := hMC x hx
  rw [PiP, log_prod_eq]
  have h2 := Hs_le_Hinf n
  have h3 := Hinf_le n (by omega)
  have hc : 0 < Real.log x := Real.log_pos (by linarith)
  have h4 : 1 / (n:ℝ) ≤ 2 / Real.log x := by
    have := log_le_two_log_floor x hx
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h5 := Real.log_le_sub_one_of_pos (x := (n:ℝ)) (by linarith)
    rw [div_le_div_iff₀ (by linarith) hc]
    linarith
  have e : P2 n + Hs n - Real.log (Real.log x) - (M + Hinf) =
      (∑ p ∈ Nat.primesLE n, (1:ℝ) / p - Real.log (Real.log x) - M) + (Hs n - Hinf) := by
    simp only [P2]; ring
  rw [e]
  have e2 : (C + 2) / Real.log x = C / Real.log x + 2 / Real.log x := by ring
  rw [e2]
  calc _ ≤ |∑ p ∈ Nat.primesLE n, (1:ℝ) / p - Real.log (Real.log x) - M| + |Hs n - Hinf| :=
        abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonpos (by linarith : Hs n - Hinf ≤ 0)]
      linarith

lemma abs_exp_sub_one_le' (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · have h0 : 0 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hu, abs_of_nonneg h0]
    have h := Real.add_one_le_exp (-u)
    have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos u
    nlinarith
  · have h0 : Real.exp u - 1 ≤ 0 := by
      have := Real.exp_le_one_iff.2 hu.le
      linarith
    rw [abs_of_neg hu, abs_of_nonpos h0]
    have h := Real.add_one_le_exp u
    have h1 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    nlinarith

/-- `eq:prelim-mertens`: `∏_{p ≤ x} p/(p−1) = e^γ log x + O(1)` for `x ≥ 2`, derived from the
ratio form `Hyp.MertensThird` and the unconditional `log_prod_sharp`. -/
theorem mertens3_bigO (H_Mertens : Hyp.MertensThird) : Interface.Mertens3BigO := by
  obtain ⟨L, C, hLC⟩ := log_prod_sharp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by
    have h := hLC 2 le_rfl
    have : 0 ≤ C / Real.log 2 := (abs_nonneg _).trans h
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hl2))
  -- the constant `L` equals `γ`
  have hγ : L = Real.eulerMascheroniConstant := by
    have hlim1 : Tendsto (fun x => Real.log (PiP x) - Real.log (Real.log x)) atTop (𝓝 L) := by
      have hT : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have hT1 : Tendsto (fun x : ℝ => L - C / Real.log x) atTop (𝓝 L) := by
        simpa using (tendsto_const_nhds (x := L)).sub hT
      have hT2 : Tendsto (fun x : ℝ => L + C / Real.log x) atTop (𝓝 L) := by
        simpa using (tendsto_const_nhds (x := L)).add hT
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hT1 hT2
      · filter_upwards [eventually_ge_atTop 2] with x hx
        have := (abs_le.1 (hLC x hx)).1
        linarith
      · filter_upwards [eventually_ge_atTop 2] with x hx
        have := (abs_le.1 (hLC x hx)).2
        linarith
    have hlim2 : Tendsto (fun x => Real.log (PiP x) - Real.log (Real.log x)) atTop
        (𝓝 Real.eulerMascheroniConstant) := by
      have := H_Mertens.log (Real.exp_pos _).ne'
      rw [Real.log_exp] at this
      apply this.congr'
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact Real.log_div (PiP_pos x).ne' (Real.log_pos hx).ne'
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨Real.exp Real.eulerMascheroniConstant * C * Real.exp (C / Real.log 2),
    fun x hx => ?_⟩
  have hc : 0 < Real.log x := Real.log_pos (by linarith)
  have hbound := hLC x hx
  rw [hγ] at hbound
  set u := Real.log (PiP x) - Real.log (Real.log x) - Real.eulerMascheroniConstant with hu
  have hPi : PiP x = Real.exp Real.eulerMascheroniConstant * Real.log x * Real.exp u := by
    rw [hu, Real.exp_sub, Real.exp_sub, Real.exp_log (PiP_pos x), Real.exp_log hc]
    field_simp
  have hu2 : |u| ≤ C / Real.log 2 := by
    refine hbound.trans ?_
    apply div_le_div_of_nonneg_left hC hl2
    exact Real.log_le_log (by norm_num) hx
  have hexp := abs_exp_sub_one_le' u
  show |PiP x - Real.exp Real.eulerMascheroniConstant * Real.log x| ≤ _
  rw [hPi]
  have e : Real.exp Real.eulerMascheroniConstant * Real.log x * Real.exp u -
      Real.exp Real.eulerMascheroniConstant * Real.log x =
      Real.exp Real.eulerMascheroniConstant * Real.log x * (Real.exp u - 1) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have h1 : |Real.exp u - 1| ≤ C / Real.log x * Real.exp (C / Real.log 2) := by
    refine hexp.trans ?_
    apply mul_le_mul hbound (Real.exp_le_exp.2 hu2) (Real.exp_pos _).le (by positivity)
  calc Real.exp Real.eulerMascheroniConstant * Real.log x * |Real.exp u - 1|
      ≤ Real.exp Real.eulerMascheroniConstant * Real.log x *
          (C / Real.log x * Real.exp (C / Real.log 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp Real.eulerMascheroniConstant * C * Real.exp (C / Real.log 2) := by
        field_simp

/-! ## Asymptotic forms -/

/-- Mertens' second theorem in asymptotic form, unconditionally: `∑_{p ≤ x} 1/p ~ log log x`. -/
theorem mertens2_isEquivalent :
    Asymptotics.IsEquivalent atTop (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p)
      (fun x => Real.log (Real.log x)) := by
  have hO : (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x))
      =O[atTop] (fun _ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 6 ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    have h1 := mertens2_upper x hx
    have h2 := mertens2_lower x hx
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
    constructor <;> linarith
  have ho : (fun _ => (1 : ℝ)) =o[atTop] (fun x : ℝ => Real.log (Real.log x)) :=
    (Asymptotics.isLittleO_one_left_iff ℝ).2
      (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  exact hO.trans_isLittleO ho

/-- Mertens' third theorem in the form `∏_{p ≤ x} (1 − 1/p) ~ e^{−γ}/log x`, from the ratio form
`Hyp.MertensThird`. -/
theorem mertens3_inv (H_Mertens : Hyp.MertensThird) :
    Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := H_Mertens.inv₀ (Real.exp_pos _).ne'
  rw [← Real.exp_neg] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have e : ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have : (p:ℝ) - 1 ≠ 0 := by linarith
    have : (p:ℝ) ≠ 0 := by linarith
    field_simp
  rw [e, inv_div]
  ring

end PaperA.Classical

#print axioms PaperA.Classical.mertens1_upper
#print axioms PaperA.Classical.mertens1_lower
#print axioms PaperA.Classical.mertens1_bigO
#print axioms PaperA.Classical.mertens2_upper
#print axioms PaperA.Classical.mertens2_lower
#print axioms PaperA.Classical.mertens2_bigO
#print axioms PaperA.Classical.mertens2_sharp
#print axioms PaperA.Classical.log_prod_sharp
#print axioms PaperA.Classical.mertens3_bigO
#print axioms PaperA.Classical.log_le_prod
#print axioms PaperA.Classical.prod_le_log_explicit
#print axioms PaperA.Classical.prod_le_log
#print axioms PaperA.Classical.theta_lower_explicit
#print axioms PaperA.Classical.theta_lower_linear
#print axioms PaperA.Classical.erdos_count_explicit
#print axioms PaperA.Classical.erdos_count
#print axioms PaperA.Classical.erdos_sum
#print axioms PaperA.Classical.erdos_F
#print axioms PaperA.Classical.vanLint_richert
#print axioms PaperA.Classical.log_le_Hharm
#print axioms PaperA.Classical.const_weights_v
#print axioms PaperA.Classical.landau_ratio
#print axioms PaperA.Classical.landau_bound
#print axioms PaperA.Classical.mertens2_isEquivalent
#print axioms PaperA.Classical.mertens3_inv

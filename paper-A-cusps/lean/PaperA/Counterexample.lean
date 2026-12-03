import PaperA.Basic

/-!
# Paper A — the counterexample family of Theorem 1.1 (`thm:Kdep`)

This file formalizes the *finite core* of Theorem 1.1 (`\label{thm:Kdep}`) of Paper A
("On the number of cusps of dense subsets of the primes"): for
`𝒫^* = {p ∈ [√N, N] prime : p ≡ 1 (mod M)}` with `M = ∏_{p ≤ y} p`, the `M` points `j/M`
are `1`-cusps and are `1/N`-well spaced.  Hence `ℛ(𝒫^*, 1) ≥ M`, while
`K = N/(|𝒫^*| log N) ≈ φ(M)` (PNT in APs, a hypothesis here).  Since `M/φ(M) → ∞`, no bound
`F(A)·K` holds uniformly in `K`.

All declarations live in the namespace `PaperA.Kdep`; names below are relative to it.

## Map from Lean names to the paper

Proof of `thm:Kdep`, step (i) (every `j/M` is a `1`-cusp):
* `T_at_rational_of_mod_eq`, `norm_T_at_rational_of_mod_eq`: if every `p ∈ P` has
  `p % M = a`, then `T P (j/M) = |P| e(ja/M)` and `‖T P (j/M)‖ = |P|` for every `j ∈ ℤ`.
  (So any common residue class works, including the paper's "most populous class" variant;
  the pigeonhole count itself is not formalized.)
* `norm_T_at_rational`, `isCusp_one_at_rational`: the case `a = 1`, i.e. task item (1).

Step (ii) (spacing), task item (2):
* `ratPoints M = {j/M : 0 ≤ j < M}`; `card_ratPoints` (`M` elements), `wellSpaced_ratPoints`
  (`1/M`-well spaced), `wellSpaced_ratPoints_of_le` (`1/N`-well spaced when `M ≤ N`),
  `isCusp_ratPoints` (all are `1`-cusps).

Numerics quoted in `thm:Kdep`(b), task item (3).  All are proved inside Lean with
`decide +kernel` (kernel reduction; no native code, no extra axioms) and `norm_num`:
* `primorial_13 : primorial 13 = 30030`, `totient_30030 : φ 30030 = 5760`,
  `ratio_30030 : 5.2 < 30030 / φ 30030` (exact value `5.2135…`).
* `gamma_lt : γ < 0.57917` (Mathlib's `γ < H_n - log n` at `n = 256`, with `H_256` computed
  exactly), `exp_gamma_lt : exp γ < 1.7846`,
  `four_exp_gamma_log_two_lt : 4 exp(γ) log 2 < 4.95` (exact value `4.938…`),
  `four_exp_gamma_log_two_lt_ratio_30030 : 4 exp(γ) log 2 < 30030 / φ 30030`
  (so the asymptotic form `(4e^γ+o(1))A²K log(2A)` fails for `y = 13`).
* `ratio_primorial_1583 : 19 log 2 < M/φ(M)` for `M = primorial 1583 = ∏_{p ≤ 1583} p`
  (`13.1760… > 13.1698…`; the explicit constant `19` fails for `y = 1583`).
* `ratio_primorial_2351 : 20 log 2 < M/φ(M)` for `M = primorial 2351` (the abstract's `20`).
* `totient_prod_primes`, `totient_primorial : φ(primorial n) = ∏_{p ≤ n} (p - 1)`.
  The `decide +kernel` steps enumerate the primes `≤ n` with `trialPrime` (trial division,
  proved equivalent to `Nat.Prime` below `2500` in `trialPrime_iff`) and compare two
  products of about 250 factors.

Conditional consequences, task item (4).  Analytic input enters only through hypotheses
named `H_...`:
* `kdep_counterexample_of_count` (the deterministic core of `thm:Kdep`): if `0 < M ≤ N`,
  `2 ≤ N`, all `p ∈ P` are `≡ 1 (mod M)`, `H_count : c·N/φ(M) ≤ |P| log N` (that is,
  `K ≤ φ(M)/c`), and `C log 2 · φ(M) < c M`, then `ratPoints M` is a `1/N`-well-spaced set of
  `M` one-cusps and `M > C·1²·K·log(2·1)`.
* `kdep_explicit19_1583` (`M = primorial 1583`, `c = 9996/10000`) and `kdep_explicit19_1699`
  (`M = primorial 1699`, `c = 99/100`): instances with `C = 19`, for `N ≥ 10^4` and `P` in
  Ramaré's setting; both also conclude `¬ RamareExplicitBound 19`.
  **Fallback.** With `c = 99/100` the modulus `primorial 1583` is *not* enough
  (`0.99 · 13.176 < 19 log 2 = 13.1698`), so that combination cannot be proved.  We therefore
  give `y = 1583` with `c = 0.9996` and `y = 1699` with `c = 0.99`.  By a computation outside
  Lean, `y = 1583` needs `c ≥ 0.99953`, and `y = 1699` is the least `y` that works with
  `c = 0.99`.  Under PNT in APs, `c` can be taken arbitrarily close to `1`; see below.
* `eventually_counterexample`: under `H_PNT_AP` (PNT in the progression `1 mod M`, fixed `M`,
  primes in `[√N, N]`), the following holds for all large `N`.  `Pstar M N` is in Ramaré's
  setting (`N ≥ 10^4`, at least two primes in `[√N, N]`).  It has a `1/N`-well-spaced set of
  `M` one-cusps, and `M > C·K·log 2` for every `C ≥ 0` with `C log 2 · φ(M) < M`.
* `not_ramareExplicit19_of_PNT_AP` (`thm:Kdep`(b), constant `19`, `y = 1583`),
  `not_ramareExplicit20_of_PNT_AP` (the abstract's constant `20`, `y = 2351`), and
  `not_ramareAsymptoticAtOne_of_PNT_AP` (the asymptotic form at `A = 1` with `o(1) → 0` as
  `N → ∞`, `y = 13`, witnessed with `ε = 1/100`).
* `no_uniform_bound_of_PNT_AP` (`thm:Kdep`(a)): under `H_PNT_AP` for every primorial modulus with `y ≥ 2`,
  no bound `ℛ(𝒫^*, A) ≤ F(A)·K` holds uniformly in `K`.  The fact `M/φ(M) → ∞` along
  primorials (`exists_primorial_ratio_gt`) is proved from Mathlib's divergence of `∑ 1/p`.

## Hypotheses (true theorems that Mathlib lacks; never axioms)
* `H_count`: `c·N/φ(M) ≤ |P| log N`.  For `P = Pstar M N` and `c < 1` it holds for large `N`
  by PNT in APs for the fixed modulus `M`.
* `H_PNT_AP`: `|Pstar M N| · log N · φ(M) / N → 1` as `N → ∞`.

## Superseded (later modules)
This is the first version of `thm:Kdep`.  Everything listed below as not formalized *in this
file* is now proved elsewhere, unconditionally unless stated:
* `H_PNT_AP` is discharged from Mathlib by `Kdep2.pnt_ap_Pstar`, so `eventually_counterexample`
  and the refutations hold unconditionally (`Final.thm_Kdep_eventually`, `Final.thm_Kdep_b`,
  `Final.thm_Kdep_a_no_uniform_bound`); the pigeonhole variant is `Kdep2.rem_Kdep_pigeonhole`.
* `M/φ(M) = (e^γ + o(1)) log y` is `Kdep2.primorial_ratio_mertens` (with Mertens' third theorem,
  proved in `Mertens3.lean`); the second reading of the asymptotic form is
  `Kdep2.not_ramareAsymptoticSecondReading`; `thm:Kdep`(c) is `Kdep2.not_ramareThm17Upper`,
  `not_ramareThm17Integral`, `not_RaICTS_ThmD`, `not_RaICTS_Thm92`, `not_Ra24AttributedBound`.
* `kdep_explicit19_1583/1699` keep their instance premise `H_count`; they are not used in `Final`.

## NOT formalized (in this file)
* PNT in arithmetic progressions (only the hypotheses `H_PNT_AP` / `H_count`), and the
  pigeonhole count of the "most populous class" variant.
* Mertens' asymptotic `M/φ(M) = (e^γ + o(1)) log y`, so also the identity
  `ℛ/K ≥ (e^γ + o(1)) log y`.  We use only `M/φ(M) → ∞` and the explicit values at
  `y = 13, 1583, 1699, 2351`.
* Readings of Ramaré's asymptotic form where the `o(1)` may also need `A → ∞` or `|X| → ∞`.
  We treat only `A = 1` with `o(1) → 0` as `N → ∞`, uniformly in `𝒫^*`.
* `thm:Kdep`(c): the upper bound of Ramaré's Theorem 1.7 and its integral bound, Theorems D
  and 9.2 of his ICTS notes, and the remark on [Israel J. Math. 2024].
* Ramaré's theorems themselves.  `RamareExplicitBound C`, `RamareAsymptoticBoundAtOne` and
  `UniformCuspBound F` are only *statements*, which we refute conditionally on `H_PNT_AP`.
  As in the paper, only uniformity in `K` fails; nothing is claimed for bounded `K`.
-/

namespace PaperA

namespace Kdep

open Complex Finset Filter Topology

/-! ## Step (i): every `j/M` is a `1`-cusp -/

lemma eC_add_int (x : ℝ) (n : ℤ) : eC (x + n) = eC x := by
  unfold eC
  have : (2 * (Real.pi : ℂ) * Complex.I * ((x + n : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (x : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eC_mul_of_mod_eq {M : ℕ} (hM : 0 < M) (j : ℤ) {a p : ℕ} (hp : p % M = a) :
    eC ((j : ℝ) / M * p) = eC ((j : ℝ) / M * a) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p = M * q + a := ⟨p / M, by rw [← hp, Nat.div_add_mod]⟩
  have hdecomp : (p : ℝ) = M * q + a := by rw [hq]; push_cast; ring
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have : (j : ℝ) / M * p = (j : ℝ) / M * a + ((j * q : ℤ) : ℝ) := by
    rw [hdecomp]; push_cast; field_simp; ring
  rw [this, eC_add_int]

/-- If every `p ∈ P` is `≡ a (mod M)`, then `T P (j/M) = |P| · e(ja/M)` for every `j ∈ ℤ`. -/
theorem T_at_rational_of_mod_eq (P : Finset ℕ) {M a : ℕ} (hM : 0 < M)
    (hP : ∀ p ∈ P, p % M = a) (j : ℤ) :
    T P ((j : ℝ) / M) = (P.card : ℂ) * eC ((j : ℝ) / M * a) := by
  unfold T
  rw [Finset.sum_congr rfl (fun p hp => eC_mul_of_mod_eq hM j (hP p hp))]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- If every `p ∈ P` is `≡ a (mod M)`, then `‖T P (j/M)‖ = |P|` for every `j ∈ ℤ`. -/
theorem norm_T_at_rational_of_mod_eq (P : Finset ℕ) {M a : ℕ} (hM : 0 < M)
    (hP : ∀ p ∈ P, p % M = a) (j : ℤ) :
    ‖T P ((j : ℝ) / M)‖ = P.card := by
  rw [T_at_rational_of_mod_eq P hM hP j, norm_mul, norm_eC]; simp

/-- `thm:Kdep`, step (i): if `0 < M` and every `p ∈ P` satisfies `p % M = 1`, then
`‖T P (j/M)‖ = |P|` for every integer `j`. -/
theorem norm_T_at_rational (P : Finset ℕ) {M : ℕ} (hM : 0 < M)
    (hP : ∀ p ∈ P, p % M = 1) (j : ℤ) :
    ‖T P ((j : ℝ) / M)‖ = P.card :=
  norm_T_at_rational_of_mod_eq P hM hP j

/-- `thm:Kdep`, step (i): every `j/M` is a `1`-cusp. -/
theorem isCusp_one_at_rational (P : Finset ℕ) {M : ℕ} (hM : 0 < M)
    (hP : ∀ p ∈ P, p % M = 1) (j : ℤ) :
    IsCusp P 1 ((j : ℝ) / M) := by
  unfold IsCusp
  rw [norm_T_at_rational P hM hP j, div_one]

/-! ## Step (ii): the points `j/M` are well spaced -/

/-- The `M` points `j / M`, `0 ≤ j < M`. -/
noncomputable def ratPoints (M : ℕ) : Finset ℝ :=
  (Finset.range M).image (fun j : ℕ => (j : ℝ) / M)

theorem card_ratPoints {M : ℕ} (hM : 0 < M) : (ratPoints M).card = M := by
  unfold ratPoints
  have hM' : (M : ℝ) ≠ 0 := by positivity
  rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro a b h
  simp only [div_left_inj₀ hM'] at h
  exact_mod_cast h

lemma distZ_int_div_ge {M : ℕ} (hM : 0 < M) (k : ℤ) (hk : ¬ (M : ℤ) ∣ k) :
    1 / (M : ℝ) ≤ distZ ((k : ℝ) / M) := by
  unfold distZ
  set r := round ((k : ℝ) / M)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hne : k - r * M ≠ 0 := by
    intro h; apply hk; exact ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((k - r * M : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have : (k : ℝ) / M - r = ((k - r * M : ℤ) : ℝ) / M := by
    push_cast; field_simp
  rw [this, abs_div, abs_of_pos hM']
  gcongr

/-- `thm:Kdep`, step (ii): `{j/M : 0 ≤ j < M}` is `1/M`-well spaced. -/
theorem wellSpaced_ratPoints {M : ℕ} (hM : 0 < M) : WellSpaced (1 / M) (ratPoints M) := by
  intro x hx x' hx' hne
  simp only [ratPoints, Finset.mem_image, Finset.mem_range] at hx hx'
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hx'
  have : (a : ℝ) / M - b / M = (((a : ℤ) - b : ℤ) : ℝ) / M := by push_cast; ring
  rw [this]
  apply distZ_int_div_ge hM
  rintro ⟨q, hq⟩
  apply hne
  have h1 : (M : ℤ) * q < M * 1 := by omega
  have h2 : (M : ℤ) * (-1) < M * q := by omega
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hq1 : q < 1 := lt_of_mul_lt_mul_left h1 hMz.le
  have hq2 : -1 < q := lt_of_mul_lt_mul_left h2 hMz.le
  have hq0 : q = 0 := by omega
  rw [hq0, mul_zero] at hq
  have : a = b := by omega
  rw [this]

lemma wellSpaced_mono {δ δ' : ℝ} {X : Finset ℝ} (h : WellSpaced δ X) (hδ : δ' ≤ δ) :
    WellSpaced δ' X :=
  fun x hx x' hx' hne => hδ.trans (h x hx x' hx' hne)

/-- `thm:Kdep`, step (ii): `{j/M}` is `1/N`-well spaced when `M ≤ N`. -/
theorem wellSpaced_ratPoints_of_le {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    WellSpaced (1 / N) (ratPoints M) := by
  refine wellSpaced_mono (wellSpaced_ratPoints hM) ?_
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  exact one_div_le_one_div_of_le hM' hMN'

/-- Every point of `ratPoints M` is a `1`-cusp. -/
theorem isCusp_ratPoints (P : Finset ℕ) {M : ℕ} (hM : 0 < M)
    (hP : ∀ p ∈ P, p % M = 1) : ∀ x ∈ ratPoints M, IsCusp P 1 x := by
  intro x hx
  simp only [ratPoints, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := isCusp_one_at_rational P hM hP (j : ℤ)
  simpa using this

/-! ## Numerics -/

/-- Trial division up to `49`; correct for `n < 2500` (`trialPrime_iff`).  Used only to let the
kernel enumerate the primes `≤ 2351`. -/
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
    Nat.primesLE n = (range (n + 1)).filter (fun k => trialPrime k = true) := by
  rw [Nat.primesLE_eq_filter_range]
  refine Finset.filter_congr (fun k hk => ?_)
  rw [trialPrime_iff (by simp at hk; omega)]

/-- `φ(∏_{p ∈ s} p) = ∏_{p ∈ s} (p - 1)` for a finite set `s` of primes. -/
theorem totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hpa := hs a (mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    rw [Nat.totient_mul, Nat.totient_prime hpa, ih hs']
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes hpa (hs' p hp)).2 (fun h => ha (h ▸ hp))

/-- `φ(primorial n) = ∏_{p ≤ n} (p - 1)`. -/
theorem totient_primorial (n : ℕ) :
    Nat.totient (primorial n) = ∏ p ∈ Nat.primesLE n, (p - 1) := by
  rw [primorial_eq_prod_primesLE, totient_prod_primes]
  exact fun p hp => Nat.prime_of_mem_primesLE hp

theorem primorial_13 : primorial 13 = 30030 := by
  rw [primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]
  decide +kernel

theorem totient_30030 : Nat.totient 30030 = 5760 := by
  rw [← primorial_13, totient_primorial, primesLE_eq_trial (by norm_num)]
  decide +kernel

/-- `M / φ(M) > 5.2` for `M = 30030 = 2·3·5·7·11·13` (exact value `5.2135…`). -/
theorem ratio_30030 : (5.2 : ℝ) < (30030 : ℝ) / Nat.totient 30030 := by
  rw [totient_30030]; norm_num

/-- `γ < 0.57917`, from Mathlib's `γ < H_256 - log 256`. -/
theorem gamma_lt : Real.eulerMascheroniConstant < 0.57917 := by
  have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  simp only [Real.eulerMascheroniSeq', show (256 : ℕ) ≠ 0 by norm_num, ite_false] at h1
  have hH : harmonic 256 < 6124345 / 1000000 := by decide +kernel
  have hH' : ((harmonic 256 : ℚ) : ℝ) < 6124345 / 1000000 := by
    have := (Rat.cast_lt (K := ℝ)).2 hH
    generalize harmonic 256 = H at this ⊢
    have e : ((6124345 / 1000000 : ℚ) : ℝ) = 6124345 / 1000000 := by push_cast; ring
    rwa [e] at this
  have hlog : Real.log ((256 : ℕ) : ℝ) = 8 * Real.log 2 := by
    rw [show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  rw [hlog] at h1
  have := Real.log_two_gt_d9
  linarith

theorem exp_gamma_lt : Real.exp Real.eulerMascheroniConstant < 1.7846 := by
  have h := Real.exp_bound' (x := 0.57917) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  have h2 : Real.exp Real.eulerMascheroniConstant < Real.exp 0.57917 :=
    Real.exp_lt_exp.2 gamma_lt
  refine lt_of_lt_of_le h2 (h.trans ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `4 e^γ log 2 < 4.95` (exact value `4.938…`). -/
theorem four_exp_gamma_log_two_lt :
    4 * Real.exp Real.eulerMascheroniConstant * Real.log 2 < 4.95 := by
  have h1 := exp_gamma_lt
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h4 := Real.exp_pos Real.eulerMascheroniConstant
  nlinarith

/-- For `M = 30030`: `4 e^γ log 2 < M/φ(M)`, so the asymptotic form
`(4e^γ + o(1)) A²K log(2A)` fails at `A = 1` for `y = 13`. -/
theorem four_exp_gamma_log_two_lt_ratio_30030 :
    4 * Real.exp Real.eulerMascheroniConstant * Real.log 2 < (30030 : ℝ) / Nat.totient 30030 := by
  have := four_exp_gamma_log_two_lt
  have := ratio_30030
  linarith

/-- Certificate: from the natural-number inequality `t·(C·6931471808)·b < a·M·10^10`
and `log 2 < 0.6931471808` we get `C log 2 · t < (a/b)·M`. -/
lemma log2_certificate {M t C a b : ℕ} (hb : 0 < b)
    (h : t * (C * 6931471808) * b < a * M * 10 ^ 10) :
    (C : ℝ) * Real.log 2 * t < (a / b : ℝ) * M := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (t : ℝ) * (C * 6931471808) * b < a * M * 10 ^ 10 := by exact_mod_cast h
  have hlog := Real.log_two_lt_d9
  have hCt : (0 : ℝ) ≤ C * t := by positivity
  have e : (a / b : ℝ) * M = a * M / b := by ring
  rw [e, lt_div_iff₀ hb']
  have k1 : (C : ℝ) * Real.log 2 * t ≤ C * t * 0.6931471808 := by
    have := mul_le_mul_of_nonneg_left hlog.le hCt
    linarith
  calc (C : ℝ) * Real.log 2 * t * b ≤ C * t * 0.6931471808 * b :=
        mul_le_mul_of_nonneg_right k1 hb'.le
    _ < a * M := by linarith

/-- `thm:Kdep`(b) numerics: `19 log 2 < M/φ(M)` for `M = ∏_{p ≤ 1583} p` (`13.1760… > 13.1698…`). -/
theorem ratio_primorial_1583 :
    19 * Real.log 2 < (primorial 1583 : ℝ) / Nat.totient (primorial 1583) := by
  have hφ : (0 : ℝ) < Nat.totient (primorial 1583) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos _)
  have h := log2_certificate (M := primorial 1583) (t := Nat.totient (primorial 1583))
    (C := 19) (a := 1) (b := 1) one_pos (by
      rw [totient_primorial, primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]
      decide +kernel)
  rw [lt_div_iff₀ hφ]
  generalize (primorial 1583 : ℝ) = M at h ⊢
  generalize (Nat.totient (primorial 1583) : ℝ) = t at h ⊢
  norm_num at h ⊢
  linarith

/-- `20 log 2 < M/φ(M)` for `M = ∏_{p ≤ 2351} p` (the constant `20` of Ramaré's abstract). -/
theorem ratio_primorial_2351 :
    20 * Real.log 2 < (primorial 2351 : ℝ) / Nat.totient (primorial 2351) := by
  have hφ : (0 : ℝ) < Nat.totient (primorial 2351) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos _)
  have h := log2_certificate (M := primorial 2351) (t := Nat.totient (primorial 2351))
    (C := 20) (a := 1) (b := 1) one_pos (by
      rw [totient_primorial, primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]
      decide +kernel)
  rw [lt_div_iff₀ hφ]
  generalize (primorial 2351 : ℝ) = M at h ⊢
  generalize (Nat.totient (primorial 2351) : ℝ) = t at h ⊢
  norm_num at h ⊢
  linarith

/-! ## The conditional theorem -/

/-- `K = N / (|P| log N)`. -/
noncomputable def Kpar (P : Finset ℕ) (N : ℕ) : ℝ := N / (P.card * Real.log N)

/-- `thm:Kdep`, deterministic core.  Let `0 < M ≤ N`, `N ≥ 2`, all `p ∈ P` with `p ≡ 1 (mod M)`,
and assume `H_count : c N/φ(M) ≤ |P| log N` (i.e. `K ≤ φ(M)/c`).  If `C log 2 · φ(M) < c M`,
then `{j/M}` is a `1/N`-well-spaced set of `M` one-cusps and `M > C·1²·K·log(2·1)`. -/
theorem kdep_counterexample_of_count (C c : ℝ) {M N : ℕ} (P : Finset ℕ) (hM : 0 < M)
    (hMN : M ≤ N) (hN : 2 ≤ N) (hP1 : ∀ p ∈ P, p % M = 1) (hC : 0 ≤ C) (hc : 0 < c)
    (hnum : C * Real.log 2 * Nat.totient M < c * M)
    (H_count : c * N / Nat.totient M ≤ (P.card : ℝ) * Real.log N) :
    ∃ X : Finset ℝ, X.card = M ∧ WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp P 1 x) ∧
      C * 1 ^ 2 * Kpar P N * Real.log (2 * 1) < X.card := by
  refine ⟨ratPoints M, card_ratPoints hM, wellSpaced_ratPoints_of_le hM hMN,
    isCusp_ratPoints P hM hP1, ?_⟩
  rw [card_ratPoints hM]
  have hφ : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.2 hM
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hL : 0 < c * N / Nat.totient M := by positivity
  have hLpos : 0 < (P.card : ℝ) * Real.log N := lt_of_lt_of_le hL H_count
  have hK : Kpar P N ≤ Nat.totient M / c := by
    unfold Kpar
    rw [div_le_div_iff₀ hLpos hc]
    have := H_count
    rw [div_le_iff₀ hφ] at this
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : C * 1 ^ 2 * Kpar P N * Real.log (2 * 1) = C * Real.log 2 * Kpar P N := by
    norm_num; ring
  rw [e1]
  calc C * Real.log 2 * Kpar P N ≤ C * Real.log 2 * (Nat.totient M / c) := by
        apply mul_le_mul_of_nonneg_left hK; positivity
    _ = (C * Real.log 2 * Nat.totient M) / c := by ring
    _ < M := by rw [div_lt_iff₀ hc]; linarith

/-- Ramaré's setting: `𝒫^*` is a set of at least two primes in `[√N, N]`
(`N ≤ p²` encodes `√N ≤ p`). -/
def RamareSetting (N : ℕ) (P : Finset ℕ) : Prop :=
  2 ≤ P.card ∧ ∀ p ∈ P, p.Prime ∧ N ≤ p * p ∧ p ≤ N

/-- The *statement* of the explicit form of Ramaré's Theorem 1.2 with constant `C`
(`C = 19` in the theorem, `C = 20` in the abstract), read uniformly in `K`:
for `N ≥ 10^4`, every `1/N`-well-spaced set of `A`-cusps has at most `C A² K log(2A)` points. -/
def RamareExplicitBound (C : ℝ) : Prop :=
  ∀ N : ℕ, 10 ^ 4 ≤ N → ∀ P : Finset ℕ, RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ C * A ^ 2 * Kpar P N * Real.log (2 * A)

/-- `thm:Kdep`(b), instance of the conditional theorem with `M = ∏_{p ≤ 1583} p` and
`c = 9996/10000`: the explicit bound `19 A²K log(2A)` of Ramaré's Theorem 1.2 fails at `A = 1`. -/
theorem kdep_explicit19_1583 (N : ℕ) (P : Finset ℕ) (hN : 10 ^ 4 ≤ N)
    (hset : RamareSetting N P) (hP1 : ∀ p ∈ P, p % primorial 1583 = 1)
    (hMN : primorial 1583 ≤ N)
    (H_count : (9996 / 10000 : ℝ) * N / Nat.totient (primorial 1583) ≤
      (P.card : ℝ) * Real.log N) :
    (∃ X : Finset ℝ, X.card = primorial 1583 ∧ WellSpaced (1 / N) X ∧
      (∀ x ∈ X, IsCusp P 1 x) ∧ 19 * 1 ^ 2 * Kpar P N * Real.log (2 * 1) < X.card) ∧
    ¬ RamareExplicitBound 19 := by
  have hnum : (19 : ℝ) * Real.log 2 * Nat.totient (primorial 1583) <
      (9996 / 10000 : ℝ) * primorial 1583 := by
    have h := log2_certificate (M := primorial 1583) (t := Nat.totient (primorial 1583))
      (C := 19) (a := 9996) (b := 10000) (by norm_num) (by
        rw [totient_primorial, primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]
        decide +kernel)
    generalize (primorial 1583 : ℝ) = M at h ⊢
    generalize (Nat.totient (primorial 1583) : ℝ) = t at h ⊢
    norm_num at h ⊢
    linarith
  have hex := kdep_counterexample_of_count 19 (9996 / 10000) P (primorial_pos _) hMN
    (by omega) hP1 (by norm_num) (by norm_num) hnum H_count
  refine ⟨hex, fun hR => ?_⟩
  obtain ⟨X, -, hws, hcusp, hlt⟩ := hex
  have := hR N hN P hset 1 le_rfl X hws hcusp
  linarith

/-- `thm:Kdep`(b), instance of the conditional theorem with `c = 99/100` (as in the task).
With `c = 99/100` the modulus `∏_{p ≤ 1583} p` does not suffice; `M = ∏_{p ≤ 1699} p` does
(`0.99 · 13.3051… > 13.1698…`). -/
theorem kdep_explicit19_1699 (N : ℕ) (P : Finset ℕ) (hN : 10 ^ 4 ≤ N)
    (hset : RamareSetting N P) (hP1 : ∀ p ∈ P, p % primorial 1699 = 1)
    (hMN : primorial 1699 ≤ N)
    (H_count : (99 / 100 : ℝ) * N / Nat.totient (primorial 1699) ≤
      (P.card : ℝ) * Real.log N) :
    (∃ X : Finset ℝ, X.card = primorial 1699 ∧ WellSpaced (1 / N) X ∧
      (∀ x ∈ X, IsCusp P 1 x) ∧ 19 * 1 ^ 2 * Kpar P N * Real.log (2 * 1) < X.card) ∧
    ¬ RamareExplicitBound 19 := by
  have hnum : (19 : ℝ) * Real.log 2 * Nat.totient (primorial 1699) <
      (99 / 100 : ℝ) * primorial 1699 := by
    have h := log2_certificate (M := primorial 1699) (t := Nat.totient (primorial 1699))
      (C := 19) (a := 99) (b := 100) (by norm_num) (by
        rw [totient_primorial, primorial_eq_prod_primesLE, primesLE_eq_trial (by norm_num)]
        decide +kernel)
    generalize (primorial 1699 : ℝ) = M at h ⊢
    generalize (Nat.totient (primorial 1699) : ℝ) = t at h ⊢
    norm_num at h ⊢
    linarith
  have hex := kdep_counterexample_of_count 19 (99 / 100) P (primorial_pos _) hMN
    (by omega) hP1 (by norm_num) (by norm_num) hnum H_count
  refine ⟨hex, fun hR => ?_⟩
  obtain ⟨X, -, hws, hcusp, hlt⟩ := hex
  have := hR N hN P hset 1 le_rfl X hws hcusp
  linarith

/-! ## Under PNT in arithmetic progressions -/

/-- `𝒫^* = {p ∈ [√N, N] prime : p ≡ 1 (mod M)}` (`N ≤ p²` encodes `√N ≤ p`). -/
def Pstar (M N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ p % M = 1)

lemma log_lt_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- Under `H_PNT_AP`, for every `c < 1`, eventually `Pstar M N` lies in Ramaré's setting and
satisfies `H_count` with constant `c`. -/
lemma eventually_count {M : ℕ} (hM : 0 < M) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (H_PNT_AP : Tendsto (fun N : ℕ => ((Pstar M N).card : ℝ) * Real.log N * Nat.totient M / N)
      atTop (𝓝 1)) :
    ∀ᶠ N : ℕ in atTop, 10 ^ 4 ≤ N ∧ M ≤ N ∧ RamareSetting N (Pstar M N) ∧
      c * N / Nat.totient M ≤ ((Pstar M N).card : ℝ) * Real.log N := by
  have hφ : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.2 hM
  have h1 := H_PNT_AP.eventually (lt_mem_nhds hc1)
  have h2 := eventually_ge_atTop (max (max (10 ^ 4) M) ⌈4 * (Nat.totient M : ℝ) ^ 2 / c ^ 2⌉₊)
  filter_upwards [h1, h2] with N hN1 hN2
  simp only [max_le_iff] at hN2
  obtain ⟨⟨hN4, hMN⟩, hNc⟩ := hN2
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    linarith
  have hcount : c * N / Nat.totient M ≤ ((Pstar M N).card : ℝ) * Real.log N := by
    rw [div_le_iff₀ hφ]
    rw [lt_div_iff₀ hNpos] at hN1
    linarith
  refine ⟨hN4, hMN, ⟨?_, ?_⟩, hcount⟩
  · by_contra hlt
    have hlt := not_le.1 hlt
    have hcard : ((Pstar M N).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (Pstar M N).card ≤ 1 by omega)
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog := log_lt_two_sqrt hNpos
    have hNc' : 4 * (Nat.totient M : ℝ) ^ 2 / c ^ 2 ≤ N := Nat.ceil_le.1 hNc
    set s := Real.sqrt (N : ℝ) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hNpos
    have hss : s * s = N := Real.mul_self_sqrt hNpos.le
    have h3 : c * N / Nat.totient M < 2 * s := by
      calc c * N / Nat.totient M ≤ ((Pstar M N).card : ℝ) * Real.log N := hcount
        _ ≤ 1 * Real.log N := by gcongr
        _ < 2 * s := by linarith
    rw [div_lt_iff₀ hφ, ← hss] at h3
    have h4 : c * s < 2 * Nat.totient M := by nlinarith
    rw [div_le_iff₀ (by positivity), ← hss] at hNc'
    nlinarith
  · intro p hp
    simp only [Pstar, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2.1, hp.2.2.1, hp.1.2⟩

/-- `thm:Kdep` under `H_PNT_AP` (PNT in APs for the fixed modulus `M`): for every `C ≥ 0` with
`C log 2 · φ(M) < M`, for all large `N` the set `Pstar M N` is in Ramaré's setting and has a
`1/N`-well-spaced set of `M` one-cusps, with `M > C·1²·K·log(2·1)`. -/
theorem eventually_counterexample (C : ℝ) {M : ℕ} (hM : 0 < M) (hC : 0 ≤ C)
    (hnum : C * Real.log 2 * Nat.totient M < M)
    (H_PNT_AP : Tendsto (fun N : ℕ => ((Pstar M N).card : ℝ) * Real.log N * Nat.totient M / N)
      atTop (𝓝 1)) :
    ∀ᶠ N : ℕ in atTop, 10 ^ 4 ≤ N ∧ RamareSetting N (Pstar M N) ∧
      ∃ X : Finset ℝ, X.card = M ∧ WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp (Pstar M N) 1 x) ∧
        C * 1 ^ 2 * Kpar (Pstar M N) N * Real.log (2 * 1) < X.card := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set r := C * Real.log 2 * Nat.totient M / M with hr
  have hr0 : 0 ≤ r := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hMpos]; exact hnum
  have hc0 : 0 < (r + 1) / 2 := by linarith
  have hc1 : (r + 1) / 2 < 1 := by linarith
  have hnum' : C * Real.log 2 * Nat.totient M < (r + 1) / 2 * M := by
    have : C * Real.log 2 * Nat.totient M = r * M := by rw [hr]; field_simp
    rw [this]; nlinarith
  filter_upwards [eventually_count hM hc0 hc1 H_PNT_AP] with N ⟨hN4, hMN, hset, hcount⟩
  refine ⟨hN4, hset, ?_⟩
  exact kdep_counterexample_of_count C ((r + 1) / 2) (Pstar M N) hM hMN (by omega)
    (fun p hp => by simp only [Pstar, Finset.mem_filter] at hp; exact hp.2.2.2)
    hC hc0 hnum' hcount

/-- `thm:Kdep`(b): under `H_PNT_AP` for `M = ∏_{p ≤ 1583} p`, the explicit form
(constant `19`) of Ramaré's Theorem 1.2 is false. -/
theorem not_ramareExplicit19_of_PNT_AP
    (H_PNT_AP : Tendsto (fun N : ℕ => ((Pstar (primorial 1583) N).card : ℝ) * Real.log N *
      Nat.totient (primorial 1583) / N) atTop (𝓝 1)) :
    ¬ RamareExplicitBound 19 := by
  intro hR
  have hφ : (0 : ℝ) < Nat.totient (primorial 1583) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos _)
  have hnum : (19 : ℝ) * Real.log 2 * Nat.totient (primorial 1583) < primorial 1583 := by
    have := ratio_primorial_1583
    rw [lt_div_iff₀ hφ] at this
    exact this
  obtain ⟨N, hN, hset, X, -, hws, hcusp, hlt⟩ :=
    (eventually_counterexample 19 (primorial_pos 1583) (by norm_num) hnum H_PNT_AP).exists
  have := hR N hN _ hset 1 le_rfl X hws hcusp
  linarith

/-- Under `H_PNT_AP` for `M = ∏_{p ≤ 2351} p`, the constant `20` of Ramaré's abstract fails. -/
theorem not_ramareExplicit20_of_PNT_AP
    (H_PNT_AP : Tendsto (fun N : ℕ => ((Pstar (primorial 2351) N).card : ℝ) * Real.log N *
      Nat.totient (primorial 2351) / N) atTop (𝓝 1)) :
    ¬ RamareExplicitBound 20 := by
  intro hR
  have hφ : (0 : ℝ) < Nat.totient (primorial 2351) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos _)
  have hnum : (20 : ℝ) * Real.log 2 * Nat.totient (primorial 2351) < primorial 2351 := by
    have := ratio_primorial_2351
    rw [lt_div_iff₀ hφ] at this
    exact this
  obtain ⟨N, hN, hset, X, -, hws, hcusp, hlt⟩ :=
    (eventually_counterexample 20 (primorial_pos 2351) (by norm_num) hnum H_PNT_AP).exists
  have := hR N hN _ hset 1 le_rfl X hws hcusp
  linarith

/-- The *statement* of the asymptotic form `|X| ≤ (4e^γ + o(1)) A²K log(2A)` of Ramaré's
Theorem 1.2 at `A = 1`, with `o(1) → 0` as `N → ∞` uniformly in `𝒫^*`. -/
def RamareAsymptoticBoundAtOne : Prop :=
  ∀ ε > 0, ∃ N0 : ℕ, ∀ N ≥ N0, ∀ P : Finset ℕ, RamareSetting N P →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P 1 x) →
      (X.card : ℝ) ≤
        (4 * Real.exp Real.eulerMascheroniConstant + ε) * 1 ^ 2 * Kpar P N * Real.log (2 * 1)

/-- `thm:Kdep`(b): under `H_PNT_AP` for `M = 30030 = ∏_{p ≤ 13} p`, the asymptotic form fails
at `A = 1`: for all large `N`, `Pstar 30030 N` has `30030` one-cusps, `1/N`-spaced, with
`30030 > (4e^γ + 1/100) K log 2`.  Hence `RamareAsymptoticBoundAtOne` is false. -/
theorem not_ramareAsymptoticAtOne_of_PNT_AP
    (H_PNT_AP : Tendsto (fun N : ℕ => ((Pstar 30030 N).card : ℝ) * Real.log N *
      Nat.totient 30030 / N) atTop (𝓝 1)) :
    (∀ᶠ N : ℕ in atTop, RamareSetting N (Pstar 30030 N) ∧
      ∃ X : Finset ℝ, X.card = 30030 ∧ WellSpaced (1 / N) X ∧
        (∀ x ∈ X, IsCusp (Pstar 30030 N) 1 x) ∧
        (4 * Real.exp Real.eulerMascheroniConstant + 1 / 100) * 1 ^ 2 * Kpar (Pstar 30030 N) N *
          Real.log (2 * 1) < X.card) ∧
    ¬ RamareAsymptoticBoundAtOne := by
  have hnum : (4 * Real.exp Real.eulerMascheroniConstant + 1 / 100) * Real.log 2 *
      Nat.totient 30030 < (30030 : ℕ) := by
    rw [totient_30030]
    have h1 := four_exp_gamma_log_two_lt
    have h2 := Real.log_two_lt_d9
    push_cast
    nlinarith
  have hev := eventually_counterexample (4 * Real.exp Real.eulerMascheroniConstant + 1 / 100)
    (M := 30030) (by norm_num) (by positivity) hnum H_PNT_AP
  refine ⟨hev.mono fun N hN => hN.2, fun hR => ?_⟩
  obtain ⟨N0, hN0⟩ := hR (1 / 100) (by norm_num)
  obtain ⟨N, ⟨-, hset, X, -, hws, hcusp, hlt⟩, hNN0⟩ := (hev.and (eventually_ge_atTop N0)).exists
  have := hN0 N hNN0 _ hset X hws hcusp
  linarith

/-! ## `thm:Kdep`(a): no bound uniform in `K` -/

lemma one_add_sum_le_prod_one_add (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hs : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    have ih' := ih hs
    have haj := ha j (mem_insert_self j s)
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs
    nlinarith

/-- `∑_{p ≤ y} 1/p ≤ M/φ(M)` for `M = primorial y`. -/
lemma sum_inv_le_primorial_ratio (y : ℕ) :
    ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p ≤ (primorial y : ℝ) / Nat.totient (primorial y) := by
  rw [totient_primorial, primorial_eq_prod_primesLE, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  have hpr : ∀ p ∈ Nat.primesLE y, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  calc ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p
      ≤ 1 + ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p := by linarith
    _ ≤ ∏ p ∈ Nat.primesLE y, (1 + (1 : ℝ) / p) :=
        one_add_sum_le_prod_one_add _ _ (fun i _ => by positivity)
    _ ≤ ∏ p ∈ Nat.primesLE y, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro i _; positivity
        · intro p hp
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hpr p hp).two_le
          have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub (by have := (hpr p hp).two_le; omega)]; simp
          rw [hcast, le_div_iff₀ (by linarith)]
          have hp0 : (0 : ℝ) < p := by linarith
          have e : (1 + 1 / (p : ℝ)) * (p - 1) = p - 1 / p := by field_simp; ring
          rw [e]
          have : 0 < 1 / (p : ℝ) := by positivity
          linarith

/-- `M/φ(M)` is unbounded along primorials (from Mathlib's divergence of `∑ 1/p`). -/
theorem exists_primorial_ratio_gt (B : ℝ) :
    ∃ y : ℕ, B < (primorial y : ℝ) / Nat.totient (primorial y) := by
  by_contra hcon
  have hall : ∀ y : ℕ, (primorial y : ℝ) / Nat.totient (primorial y) ≤ B := by
    intro y; by_contra h; exact hcon ⟨y, not_le.1 h⟩
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := B) (fun n => ?_) (fun n => ?_)
  · exact Set.indicator_nonneg (fun p _ => by positivity) n
  · calc ∑ i ∈ range n, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
        ≤ ∑ i ∈ range (n + 1), Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i := by
          rw [Finset.sum_range_succ]
          have : 0 ≤ Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n :=
            Set.indicator_nonneg (fun p _ => by positivity) n
          linarith
      _ = ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
          rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [Set.indicator_apply]
      _ ≤ (primorial n : ℝ) / Nat.totient (primorial n) := sum_inv_le_primorial_ratio n
      _ ≤ B := hall n

/-- The *statement* "`ℛ(𝒫^*, A) ≤ F(A)·K` for all `N ≥ 10^4`, all `𝒫^*` in Ramaré's setting
and all `A ≥ 1`". -/
def UniformCuspBound (F : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, 10 ^ 4 ≤ N → ∀ P : Finset ℕ, RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ F A * Kpar P N

/-- `thm:Kdep`(a): under `H_PNT_AP` for every primorial modulus `∏_{p ≤ y} p` with `y ≥ 2`, no bound of the form
`ℛ(𝒫^*, A) ≤ F(A)·K` holds uniformly in `K`. -/
theorem no_uniform_bound_of_PNT_AP
    (H_PNT_AP : ∀ y : ℕ, 2 ≤ y → Tendsto (fun N : ℕ => ((Pstar (primorial y) N).card : ℝ) *
      Real.log N * Nat.totient (primorial y) / N) atTop (𝓝 1))
    (F : ℝ → ℝ) : ¬ UniformCuspBound F := by
  intro hU
  set B := max (F 1) 1 with hB
  obtain ⟨y, hy⟩ := exists_primorial_ratio_gt B
  have hB1 : 1 ≤ B := le_max_right _ _
  have hy2 : 2 ≤ y := by
    by_contra h
    rw [not_le] at h
    have hp : primorial y = 1 := by
      interval_cases y <;> decide
    rw [hp] at hy
    simp at hy
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hφ : (0 : ℝ) < Nat.totient (primorial y) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos _)
  have hB0 : 0 ≤ B := by linarith
  have hnum : B / Real.log 2 * Real.log 2 * Nat.totient (primorial y) < primorial y := by
    rw [div_mul_cancel₀ _ hlog2.ne', ← lt_div_iff₀ hφ]
    exact hy
  obtain ⟨N, hN, hset, X, -, hws, hcusp, hlt⟩ :=
    (eventually_counterexample (B / Real.log 2) (primorial_pos y) (by positivity) hnum
      (H_PNT_AP y hy2)).exists
  have hle := hU N hN _ hset 1 le_rfl X hws hcusp
  have hK : 0 ≤ Kpar (Pstar (primorial y) N) N := by unfold Kpar; positivity
  have e : B / Real.log 2 * 1 ^ 2 * Kpar (Pstar (primorial y) N) N * Real.log (2 * 1) =
      B * Kpar (Pstar (primorial y) N) N := by
    field_simp
  rw [e] at hlt
  have : F 1 * Kpar (Pstar (primorial y) N) N ≤ B * Kpar (Pstar (primorial y) N) N :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hK
  linarith

end Kdep

end PaperA

#print axioms PaperA.Kdep.norm_T_at_rational
#print axioms PaperA.Kdep.isCusp_one_at_rational
#print axioms PaperA.Kdep.card_ratPoints
#print axioms PaperA.Kdep.wellSpaced_ratPoints
#print axioms PaperA.Kdep.wellSpaced_ratPoints_of_le
#print axioms PaperA.Kdep.ratio_30030
#print axioms PaperA.Kdep.four_exp_gamma_log_two_lt
#print axioms PaperA.Kdep.four_exp_gamma_log_two_lt_ratio_30030
#print axioms PaperA.Kdep.ratio_primorial_1583
#print axioms PaperA.Kdep.ratio_primorial_2351
#print axioms PaperA.Kdep.kdep_counterexample_of_count
#print axioms PaperA.Kdep.kdep_explicit19_1583
#print axioms PaperA.Kdep.kdep_explicit19_1699
#print axioms PaperA.Kdep.eventually_counterexample
#print axioms PaperA.Kdep.not_ramareExplicit19_of_PNT_AP
#print axioms PaperA.Kdep.not_ramareExplicit20_of_PNT_AP
#print axioms PaperA.Kdep.not_ramareAsymptoticAtOne_of_PNT_AP
#print axioms PaperA.Kdep.no_uniform_bound_of_PNT_AP

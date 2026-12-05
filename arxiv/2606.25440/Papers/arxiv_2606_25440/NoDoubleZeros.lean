module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Oren Yakir, "Dragon curves
   in Littlewood roots", arXiv:2606.25440, https://arxiv.org/abs/2606.25440. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25440.Defs
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Almost Sure Absence of Double Zeros for Random Littlewood Power Series

This module formalizes Section 2 and Theorem 2 of Marcus Michelen and Oren Yakir,
*"Dragon curves in Littlewood roots"* (`arXiv:2606.25440`), proving that a random Littlewood
power series $F(z) = \sum_{k=0}^\infty \varepsilon_k z^k$ under
`ProbabilityTheory.rademacherMeasure` almost surely has no multiple zeros in the open unit disk
$\mathbb{D}$, and hence is almost surely $\kappa$-good on every compact $K \subset \mathbb{D}$ for
sufficiently small $\kappa > 0$.

## Main declarations

* `Papers.arxiv_2606_25440.jensen_card_roots_deriv_le`: non-degeneracy (`analyticOrderAt ≠ ⊤`)
  and uniform Jensen bound on the multiplicity sum of zeros in $\overline{\mathbb{D}}(0, r)$
  ($0 < r < 1$) for $P^{(j)}$ and $P_m^{(j)}$ ($j \le m$).
* `Papers.arxiv_2606_25440.badMultiplicityEvent`: the event $\mathcal{E}_{r, j}(\gamma)$ of
  having a root of multiplicity at least $j + 1$ in $\overline{\mathbb{D}}(0, r)$ with
  $\|F^{(j+1)}(z)\| > \gamma$.
* `Papers.arxiv_2606_25440.exists_bad_critical_point_of_mem_badMultiplicityEvent`: deterministic
  Rouché + Taylor perturbation producing a nearby root $w$ of $P_m^{(j)}$ where $F^{(j-1)}(w)$ is
  super-exponentially small.
* `Papers.arxiv_2606_25440.tailDerivSeries` and
  `Papers.arxiv_2606_25440.rademacherMeasure_tailDerivSeries_ball_le`: complex Littlewood–Offord
  small-ball anti-concentration bound for the differentiated tail $T_m^{(j)}(z)$.
* `Papers.arxiv_2606_25440.prob_badMultiplicityEvent_eq_zero`:
  $\mathbb{P}(\mathcal{E}_{r, j}(\gamma)) = 0$ for all $r < 1$, $j \ge 1$, and $\gamma > 0$.
* `Papers.arxiv_2606_25440.ae_no_double_roots` and
  `Papers.arxiv_2606_25440.ae_forall_compact_exists_isKappaGood`: Theorem 2, establishing almost
  sure simplicity of all zeros in $\mathbb{D}$ and almost sure $\kappa$-goodness on all compact
  $K \subset \mathbb{D}$.

## Source correspondence

- `main.tex` (`arXiv:2606.25440`):
  - Claim `\label{claim:Jensen_bound_on_number_of_roots}` (L509–L523):
    `jensen_card_roots_deriv_le`.
  - Eq. `\eqref{def:event_E_r,j,gamma}` (L468–L471): `badMultiplicityEvent`.
  - Lemma `\label{lemma:existence_of_bad_critical_point}` (L530–L561):
    `exists_bad_critical_point_of_mem_badMultiplicityEvent`.
  - Eq. `\eqref{eq:anti_concentration_for_T_m_j}` (L525–L528, L570–L583):
    `tailDerivSeries`, `rademacherMeasure_tailDerivSeries_ball_le`.
  - Lemma `\label{lemma:E_r,j,gamma_has_prob_zero}` (L472–L475, L562–L603):
    `prob_badMultiplicityEvent_eq_zero`.
  - Theorem `\label{thm:no_double_roots_almost_surely}` (L296–L299, L480–L502):
    `ae_no_double_roots`, `ae_forall_compact_exists_isKappaGood`.

## Formalization Notes

None affecting statements in this module; see `README.md#formalization-notes` for minor proof
exponent sign typos (`e^{1-r}` vs. `e^{r-1}`) in Section 2 of `main.tex`.
-/

public section

namespace Papers.arxiv_2606_25440

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 1. Analyticity, Derivative Bounds, and Jensen's Root-Multiplicity Estimate -/

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j f) U := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma iteratedDeriv_littlewoodSeriesEval_zero (j : ℕ) (c : ℕ → Bool) :
    iteratedDeriv j (littlewoodSeriesEval c) 0 = littlewoodSign (c j) * (j.factorial : ℂ) := by
  rw [iteratedDeriv_littlewoodSeriesEval j c 0 (by simp)]
  rw [tsum_eq_single 0]
  · simp [Nat.descFactorial_self]
  · intro k hk
    simp [hk]

private lemma iteratedDeriv_littlewoodPolyEval_eq_zero_of_lt {m j : ℕ} (hm : m < j)
    (c : ℕ → Bool) : iteratedDeriv j (littlewoodPolyEval m c) = 0 := by
  funext z
  rw [iteratedDeriv_littlewoodPolyEval]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkj : k < j := (Finset.mem_range.mp hk).trans_le hm
  simp [Nat.descFactorial_of_lt hkj]

private lemma iteratedDeriv_littlewoodPolyEval_zero_of_le {m j : ℕ} (hj : j ≤ m)
    (c : ℕ → Bool) :
    iteratedDeriv j (littlewoodPolyEval m c) 0 = littlewoodSign (c j) * (j.factorial : ℂ) := by
  rw [iteratedDeriv_littlewoodPolyEval]
  rw [Finset.sum_eq_single j]
  · simp [Nat.descFactorial_self]
  · intro k _ hkj
    by_cases hlt : k < j
    · simp [Nat.descFactorial_of_lt hlt]
    · have hgt : 0 < k - j := by omega
      simp [zero_pow hgt.ne']
  · intro hjmem
    exfalso
    exact hjmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma one_le_tsum_descFactorial_mul_pow (j : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    1 ≤ ∑' k : ℕ, (Nat.descFactorial (k + j) j : ℝ) * R ^ k := by
  have hsum := summable_descFactorial_mul_pow j hR0 hR1
  have h0 : (Nat.descFactorial (0 + j) j : ℝ) * R ^ 0 ≤
      ∑' k : ℕ, (Nat.descFactorial (k + j) j : ℝ) * R ^ k :=
    hsum.le_tsum 0 fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0 k)
  simp only [zero_add, Nat.descFactorial_self, pow_zero, mul_one] at h0
  have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact hfac.trans h0

private lemma norm_iteratedDeriv_littlewoodSeriesEval_le (j : ℕ) (c : ℕ → Bool) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖iteratedDeriv j (littlewoodSeriesEval c) z‖ ≤
      ∑' k : ℕ, (Nat.descFactorial (k + j) j : ℝ) * R ^ k := by
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact hzR.trans_lt hR1
  rw [iteratedDeriv_littlewoodSeriesEval j c z hz1]
  have hsumR := summable_descFactorial_mul_pow j hR0 hR1
  have hbound : ∀ k : ℕ,
      ‖littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * z ^ k‖ ≤
        (Nat.descFactorial (k + j) j : ℝ) * R ^ k := by
    intro k
    rw [norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR k) (Nat.cast_nonneg _)
  have hsumC : Summable fun k : ℕ ↦
      littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * z ^ k :=
    Summable.of_norm_bounded hsumR hbound
  exact (norm_tsum_le_tsum_norm hsumC.norm).trans (hsumC.norm.tsum_le_tsum hbound hsumR)

private lemma norm_iteratedDeriv_littlewoodPolyEval_le (j m : ℕ) (c : ℕ → Bool) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖iteratedDeriv j (littlewoodPolyEval m c) z‖ ≤
      ∑' k : ℕ, (Nat.descFactorial (k + j) j : ℝ) * R ^ k := by
  have hsumR := summable_descFactorial_mul_pow j hR0 hR1
  by_cases hmj : m < j
  · rw [iteratedDeriv_littlewoodPolyEval_eq_zero_of_lt hmj c]
    simp only [Pi.zero_apply, norm_zero]
    exact tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0 k)
  · have hjm : j ≤ m := not_lt.mp hmj
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
    rw [iteratedDeriv_littlewoodPolyEval]
    have hsplit : m + 1 = j + (m + 1 - j) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ k ∈ Finset.range j,
        littlewoodSign (c k) * (Nat.descFactorial k j : ℂ) * z ^ (k - j) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
    rw [hzero, zero_add]
    calc
      ‖∑ k ∈ Finset.range (m + 1 - j),
          littlewoodSign (c (j + k)) * (Nat.descFactorial (j + k) j : ℂ) * z ^ (j + k - j)‖
        ≤ ∑ k ∈ Finset.range (m + 1 - j),
            ‖littlewoodSign (c (j + k)) * (Nat.descFactorial (j + k) j : ℂ) * z ^ (j + k - j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1 - j), (Nat.descFactorial (k + j) j : ℝ) * R ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Nat.add_comm j k, Nat.add_sub_cancel, norm_mul, norm_mul, norm_littlewoodSign,
            one_mul, norm_natCast, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR k)
            (Nat.cast_nonneg _)
      _ ≤ ∑' k : ℕ, (Nat.descFactorial (k + j) j : ℝ) * R ^ k :=
          hsumR.sum_le_tsum _ fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0 k)

private lemma finsum_closedBall_analyticOrderNatAt_le_of_jensen {r R M : ℝ} {f : ℂ → ℂ}
    (hr0 : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) (hf0 : 1 ≤ ‖f 0‖)
    (hfb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) r, analyticOrderAt f z ≠ ⊤) ∧
      ((∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt f z : ℕ) : ℝ) ≤
        Real.log M / Real.log (R / r) := by
  classical
  have hR0 : 0 < R := hr0.trans hrR
  have habs_r : |r| = r := abs_of_pos hr0
  have habs_R : |R| = R := abs_of_pos hR0
  have hf_ne : f 0 ≠ 0 := by
    intro h0
    simp only [h0, norm_zero] at hf0
    linarith
  have htop : ∀ z ∈ Metric.closedBall (0 : ℂ) r, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 R).isPreconnected
      (Metric.mem_closedBall_self hR0.le) (Metric.closedBall_subset_closedBall hrR.le hz)
      (by simp [(hf 0 (Metric.mem_closedBall_self hR0.le)).analyticOrderAt_eq_zero.mpr hf_ne])
  refine ⟨htop, ?_⟩
  have hfr : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) r) :=
    hf.mono (Metric.closedBall_subset_closedBall hrR.le)
  have hjensen :
      ((∑ᶠ u : ℂ, MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |r|) u : ℤ) : ℝ) ≤
        Real.log (M / ‖f 0‖) / Real.log (R / r) := by
    refine AnalyticOnNhd.sum_divisor_le ?_ ?_ hM ?_ hf_ne ?_
    · simpa [habs_r] using hr0
    · simpa [habs_r, habs_R] using hrR
    · simpa [habs_R] using hf
    · simpa [habs_R] using hfb
  rw [habs_r] at hjensen
  let D : ℂ → ℤ := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) r)
  have hdiv_fin : (Function.support D).Finite :=
    (MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) r)).finiteSupport
      (isCompact_closedBall (0 : ℂ) r)
  have hdiv_in : ∀ u ∈ Metric.closedBall (0 : ℂ) r, D u = (analyticOrderNatAt f u : ℤ) :=
    fun u hu ↦ hfr.meromorphicOn.divisor_eq_analyticOrderNatAt (hfr u hu) hu
  have hdiv_out : ∀ u ∉ Metric.closedBall (0 : ℂ) r, D u = 0 :=
    fun u hu ↦ Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  let S : Finset ℂ := hdiv_fin.toFinset
  have hmemS : ∀ u : ℂ, u ∈ S ↔ u ∈ Metric.closedBall (0 : ℂ) r ∧ analyticOrderNatAt f u ≠ 0 := by
    intro u
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) r
    · simp [hu, hdiv_in u hu]
    · simp [hu, hdiv_out u hu]
  have hsum_nat :
      (∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt f z) =
        ∑ z ∈ S, analyticOrderNatAt f z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) fun z hz ↦ ?_
    · exact (hmemS z).mpr ⟨hz.1, Function.mem_support.mp hz.2⟩
    · exact ((hmemS z).mp (Finset.mem_coe.mp hz)).1
  have hsum_div : (∑ᶠ u : ℂ, D u) = ∑ u ∈ S, D u :=
    finsum_eq_sum D hdiv_fin
  have hsum_eq :
      ((∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt f z : ℕ) : ℤ) = ∑ᶠ u : ℂ, D u := by
    rw [hsum_nat, hsum_div, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact (hdiv_in u ((hmemS u).mp hu).1).symm
  have hcastR :
      ((∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt f z : ℕ) : ℝ) =
        ((∑ᶠ u : ℂ, MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) r) u : ℤ) : ℝ) := by
    exact_mod_cast hsum_eq
  rw [hcastR]
  refine hjensen.trans ?_
  have hlogR : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr0).mpr hrR)
  refine div_le_div_of_nonneg_right ?_ hlogR.le
  refine Real.log_le_log (div_pos (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hf0)) ?_
  exact div_le_self (zero_le_one.trans hM) hf0

/-- Non-degeneracy and uniform Jensen bound on the number of zeros (counted with multiplicity) in
$\overline{\mathbb{D}}(0, r)$ ($0 < r < 1$) for the $j$-th derivative of every Littlewood power
series and every Littlewood polynomial of degree $m \ge j$. -/
theorem jensen_card_roots_deriv_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (j : ℕ) :
    ∃ C : ℕ,
      (∀ c : ℕ → Bool,
        (∀ z ∈ Metric.closedBall (0 : ℂ) r,
          analyticOrderAt (iteratedDeriv j (littlewoodSeriesEval c)) z ≠ ⊤) ∧
        (∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r,
          analyticOrderNatAt (iteratedDeriv j (littlewoodSeriesEval c)) z) ≤ C) ∧
      (∀ ⦃m : ℕ⦄, j ≤ m → ∀ c : ℕ → Bool,
        (∀ z ∈ Metric.closedBall (0 : ℂ) r,
          analyticOrderAt (iteratedDeriv j (littlewoodPolyEval m c)) z ≠ ⊤) ∧
        (∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r,
          analyticOrderNatAt (iteratedDeriv j (littlewoodPolyEval m c)) z) ≤ C) := by
  let R : ℝ := r + (1 - r) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := (hr0.trans hrR).le
  let M : ℝ := ∑' k : ℕ, (Nat.descFactorial (k + j) j : ℝ) * R ^ k
  have hM : 1 ≤ M := one_le_tsum_descFactorial_mul_pow j hR0 hR1
  refine ⟨Nat.ceil (Real.log M / Real.log (R / r)), fun c ↦ ?_, fun ⦃m⦄ hjm c ↦ ?_⟩
  · have hf : AnalyticOnNhd ℂ (iteratedDeriv j (littlewoodSeriesEval c))
        (Metric.closedBall (0 : ℂ) R) :=
      (analyticOnNhd_iteratedDeriv (analyticOnNhd_littlewoodSeriesEval c) j).mono
        (closedBall_subset_ball hR1)
    have hf0 : 1 ≤ ‖iteratedDeriv j (littlewoodSeriesEval c) 0‖ := by
      rw [iteratedDeriv_littlewoodSeriesEval_zero, norm_mul, norm_littlewoodSign, one_mul,
        norm_natCast]
      exact_mod_cast Nat.factorial_pos j
    have hfb : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖iteratedDeriv j (littlewoodSeriesEval c) z‖ ≤ M := fun z hz ↦
      norm_iteratedDeriv_littlewoodSeriesEval_le j c hR0 hR1 (Metric.sphere_subset_closedBall hz)
    obtain ⟨htop, hle⟩ := finsum_closedBall_analyticOrderNatAt_le_of_jensen hr0 hrR hM hf hf0 hfb
    exact ⟨htop, Nat.cast_le.mp (hle.trans (Nat.le_ceil _))⟩
  · have hf : AnalyticOnNhd ℂ (iteratedDeriv j (littlewoodPolyEval m c))
        (Metric.closedBall (0 : ℂ) R) :=
      (analyticOnNhd_iteratedDeriv (analyticOnNhd_littlewoodPolyEval m c) j).mono
        (Set.subset_univ _)
    have hf0 : 1 ≤ ‖iteratedDeriv j (littlewoodPolyEval m c) 0‖ := by
      rw [iteratedDeriv_littlewoodPolyEval_zero_of_le hjm c, norm_mul, norm_littlewoodSign,
        one_mul, norm_natCast]
      exact_mod_cast Nat.factorial_pos j
    have hfb : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖iteratedDeriv j (littlewoodPolyEval m c) z‖ ≤ M := fun z hz ↦
      norm_iteratedDeriv_littlewoodPolyEval_le j m c hR0 hR1 (Metric.sphere_subset_closedBall hz)
    obtain ⟨htop, hle⟩ := finsum_closedBall_analyticOrderNatAt_le_of_jensen hr0 hrR hM hf hf0 hfb
    exact ⟨htop, Nat.cast_le.mp (hle.trans (Nat.le_ceil _))⟩

/-! ### 2. Bad Critical Points via Rouché and Taylor Perturbation -/

/-- The event $\mathcal{E}_{r, j}(\gamma)$ that $F$ has a root of multiplicity at least $j + 1$
in $\overline{\mathbb{D}}(0, r)$ at which $|F^{(j+1)}(z)| > \gamma$
(`\eqref{def:event_E_r,j,gamma}`). -/
@[expose] def badMultiplicityEvent (r : ℝ) (j : ℕ) (γ : ℝ) : Set (ℕ → Bool) :=
  {c : ℕ → Bool | ∃ z ∈ Metric.closedBall (0 : ℂ) r,
    (∀ l ≤ j, iteratedDeriv l (littlewoodSeriesEval c) z = 0) ∧
    γ < ‖iteratedDeriv (j + 1) (littlewoodSeriesEval c) z‖}

/-- The differentiated tail series
$T_m^{(j)}(z) = \sum_{k=m+1}^\infty \varepsilon_k (k)_j z^{k-j}$. -/
@[expose] noncomputable def tailDerivSeries (m j : ℕ) (c : ℕ → Bool) (z : ℂ) : ℂ :=
  ∑' k : ℕ, littlewoodSign (c (k + (m + 1))) *
    (Nat.descFactorial (k + (m + 1)) j : ℂ) * z ^ (k + (m + 1) - j)

private lemma descFactorial_le_pow (n j : ℕ) : Nat.descFactorial n j ≤ n ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n j) ih

private lemma add_one_pow_le_descFactorial (a j : ℕ) :
    (a + 1) ^ j ≤ Nat.descFactorial (a + j) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : Nat.descFactorial (a + (j + 1)) (j + 1) =
        (a + j + 1) * Nat.descFactorial (a + j) j := by
      rw [show a + (j + 1) = (a + j) + 1 by omega]
      exact Nat.succ_descFactorial_succ (a + j) j
    rw [pow_succ', hstep]
    exact Nat.mul_le_mul (by omega) ih

private lemma tendsto_pow_mul_pow_atTop_zero (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ k * r ^ m) atTop (𝓝 0) := by
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_descFactorial_mul_pow k hr0 hr1).tendsto_atTop_zero
  have hm : (m : ℝ) ^ k ≤ (Nat.descFactorial (m + k) k : ℝ) := by
    have h1 : m ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ m) k
    exact_mod_cast h1.trans (add_one_pow_le_descFactorial m k)
  exact mul_le_mul_of_nonneg_right hm (pow_nonneg hr0 m)

private lemma exp_one_sub_mul_lt_one {r : ℝ} (hr1 : r < 1) :
    Real.exp (1 - r) * r < 1 := by
  have hr_lt : r < Real.exp (r - 1) := by
    have h := Real.add_one_lt_exp (by linarith : r - 1 ≠ 0)
    linarith
  calc
    Real.exp (1 - r) * r < Real.exp (1 - r) * Real.exp (r - 1) :=
      mul_lt_mul_of_pos_left hr_lt (Real.exp_pos _)
    _ = Real.exp ((1 - r) + (r - 1)) := (Real.exp_add _ _).symm
    _ = 1 := by simp

private lemma iteratedDeriv_littlewoodSeriesEval_eq_poly_add_tail {m l : ℕ} (hl : l ≤ m + 1)
    (c : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv l (littlewoodSeriesEval c) z =
      iteratedDeriv l (littlewoodPolyEval m c) z + tailDerivSeries m l c z := by
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  rw [iteratedDeriv_littlewoodSeriesEval l c z hz1]
  have hsum : Summable fun k : ℕ ↦
      littlewoodSign (c (k + l)) * (Nat.descFactorial (k + l) l : ℂ) * z ^ k := by
    refine Summable.of_norm_bounded
      (summable_descFactorial_mul_pow l (norm_nonneg z) hz) fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow]
  rw [← hsum.sum_add_tsum_nat_add (m + 1 - l)]
  congr 1
  · rw [iteratedDeriv_littlewoodPolyEval]
    have hrange : Finset.range (m + 1) = Finset.range (l + (m + 1 - l)) := by
      congr 1; omega
    rw [hrange, Finset.sum_range_add]
    have hzero : ∑ n ∈ Finset.range l,
        littlewoodSign (c n) * (Nat.descFactorial n l : ℂ) * z ^ (n - l) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hn)]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_comm l k, Nat.add_sub_cancel]
  · rw [tailDerivSeries]
    refine tsum_congr fun k ↦ ?_
    have h1 : k + (m + 1 - l) + l = k + (m + 1) := by omega
    have h2 : k + (m + 1) - l = k + (m + 1 - l) := by omega
    rw [h1, h2]

private lemma norm_tailDerivSeries_le {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {R ρ : ℝ}
    (hR1 : R < 1) (hρ_half : 1 / 2 ≤ ρ) (hρR : ρ ≤ R) (c : ℕ → Bool) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖tailDerivSeries m j c z‖ ≤
      ((2 : ℝ) ^ (j - 1) * ∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k) *
        (m : ℝ) ^ j * ρ ^ m := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hRpos : 0 < R := by linarith
  have hsum_base : Summable fun k : ℕ ↦ (Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k := by
    have h1 := ((summable_nat_add_iff 1).mpr
      (summable_descFactorial_mul_pow j hRpos.le hR1)).mul_left R⁻¹
    refine h1.congr fun k ↦ ?_
    have hidx : k + 1 + j = (k + 1) + j := rfl
    rw [hidx, pow_succ']
    field_simp [hRpos.ne']
  have hterm_le : ∀ k : ℕ,
      ‖littlewoodSign (c (k + (m + 1))) *
        (Nat.descFactorial (k + (m + 1)) j : ℂ) * z ^ (k + (m + 1) - j)‖ ≤
        (m : ℝ) ^ j * ρ ^ (m + 1 - j) *
          ((Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k) := by
    intro k
    have hexp : k + (m + 1) - j = k + (m + 1 - j) := by omega
    rw [hexp, norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow, pow_add]
    have hdesc_nat : Nat.descFactorial (k + (m + 1)) j ≤
        m ^ j * Nat.descFactorial (k + 1 + j) j := by
      calc
        Nat.descFactorial (k + (m + 1)) j ≤ (k + (m + 1)) ^ j := descFactorial_le_pow _ _
        _ ≤ (m * (k + 2)) ^ j := Nat.pow_le_pow_left (by nlinarith) j
        _ = m ^ j * (k + 1 + 1) ^ j := by rw [Nat.mul_pow]
        _ ≤ m ^ j * Nat.descFactorial (k + 1 + j) j :=
            Nat.mul_le_mul_left _ (add_one_pow_le_descFactorial (k + 1) j)
    have hdescR : (Nat.descFactorial (k + (m + 1)) j : ℝ) ≤
        (m : ℝ) ^ j * (Nat.descFactorial (k + 1 + j) j : ℝ) := by
      exact_mod_cast hdesc_nat
    have hpow1 : ‖z‖ ^ k ≤ R ^ k :=
      pow_le_pow_left₀ (norm_nonneg z) (hz.trans hρR) k
    have hpow2 : ‖z‖ ^ (m + 1 - j) ≤ ρ ^ (m + 1 - j) :=
      pow_le_pow_left₀ (norm_nonneg z) hz _
    calc
      (Nat.descFactorial (k + (m + 1)) j : ℝ) * (‖z‖ ^ k * ‖z‖ ^ (m + 1 - j))
        ≤ ((m : ℝ) ^ j * (Nat.descFactorial (k + 1 + j) j : ℝ)) *
            (R ^ k * ρ ^ (m + 1 - j)) :=
          mul_le_mul hdescR (mul_le_mul hpow1 hpow2 (pow_nonneg (norm_nonneg z) _)
            (pow_nonneg hRpos.le k)) (by positivity) (by positivity)
      _ = (m : ℝ) ^ j * ρ ^ (m + 1 - j) *
            ((Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k) := by ring
  have hsum_maj : Summable fun k : ℕ ↦
      (m : ℝ) ^ j * ρ ^ (m + 1 - j) * ((Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k) :=
    hsum_base.mul_left _
  have hsum_tail : Summable fun k : ℕ ↦
      littlewoodSign (c (k + (m + 1))) *
        (Nat.descFactorial (k + (m + 1)) j : ℂ) * z ^ (k + (m + 1) - j) :=
    Summable.of_norm_bounded hsum_maj hterm_le
  have hρ_pow : ρ ^ (m + 1 - j) ≤ (2 : ℝ) ^ (j - 1) * ρ ^ m := by
    have hhalf_pow : (1 / 2 : ℝ) ^ (j - 1) ≤ ρ ^ (j - 1) :=
      pow_le_pow_left₀ (by norm_num) hρ_half (j - 1)
    have hmul : (1 / 2 : ℝ) ^ (j - 1) * ρ ^ (m + 1 - j) ≤ ρ ^ m := by
      calc
        (1 / 2 : ℝ) ^ (j - 1) * ρ ^ (m + 1 - j)
          ≤ ρ ^ (j - 1) * ρ ^ (m + 1 - j) :=
            mul_le_mul_of_nonneg_right hhalf_pow (pow_nonneg hρ0 _)
        _ = ρ ^ ((j - 1) + (m + 1 - j)) := (pow_add _ _ _).symm
        _ = ρ ^ m := by congr 1; omega
    calc
      ρ ^ (m + 1 - j)
        = (2 : ℝ) ^ (j - 1) * ((1 / 2 : ℝ) ^ (j - 1) * ρ ^ (m + 1 - j)) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ (j - 1) * ρ ^ m :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  rw [tailDerivSeries]
  calc
    ‖∑' k : ℕ, littlewoodSign (c (k + (m + 1))) *
        (Nat.descFactorial (k + (m + 1)) j : ℂ) * z ^ (k + (m + 1) - j)‖
      ≤ ∑' k : ℕ, (m : ℝ) ^ j * ρ ^ (m + 1 - j) *
          ((Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k) :=
        (norm_tsum_le_tsum_norm hsum_tail.norm).trans
          (hsum_tail.norm.tsum_le_tsum hterm_le hsum_maj)
    _ = (m : ℝ) ^ j * ρ ^ (m + 1 - j) *
          ∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k := tsum_mul_left
    _ ≤ (m : ℝ) ^ j * ((2 : ℝ) ^ (j - 1) * ρ ^ m) *
          ∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ_pow (by positivity)) ?_
        exact tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hRpos.le k)
    _ = ((2 : ℝ) ^ (j - 1) * ∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R ^ k) *
          (m : ℝ) ^ j * ρ ^ m := by ring

private lemma norm_sub_linear_le_of_norm_deriv_deriv_le {g : ℂ → ℂ} {R M : ℝ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) R)) (hM0 : 0 ≤ M)
    (hbound : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (deriv g) u‖ ≤ M)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) R)
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖g z - g z₀ - (z - z₀) * deriv g z₀‖ ≤ M * ‖z - z₀‖ ^ 2 := by
  let B : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hconvB : Convex ℝ B := convex_closedBall 0 R
  have hd1 : ∀ u ∈ B, DifferentiableAt ℂ g u := fun u hu ↦ (hg u hu).differentiableAt
  have hd2 : ∀ u ∈ B, DifferentiableAt ℂ (deriv g) u :=
    fun u hu ↦ (hg.deriv u hu).differentiableAt
  let S : Set ℂ := B ∩ Metric.closedBall z₀ ‖z - z₀‖
  have hconvS : Convex ℝ S := hconvB.inter (convex_closedBall z₀ ‖z - z₀‖)
  have hz₀S : z₀ ∈ S := ⟨hz₀, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hzS : z ∈ S := ⟨hz, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  let φ : ℂ → ℂ := fun u ↦ g u - g z₀ - (u - z₀) * deriv g z₀
  have hφ_deriv : ∀ u ∈ S, HasDerivAt φ (deriv g u - deriv g z₀) u := by
    intro u hu
    have hlin : HasDerivAt (fun w : ℂ ↦ (w - z₀) * deriv g z₀) (deriv g z₀) u := by
      simpa using ((hasDerivAt_id u).sub_const z₀).mul_const (deriv g z₀)
    exact ((hd1 u hu.1).hasDerivAt.sub_const (g z₀)).sub hlin
  have hφ_diff : ∀ u ∈ S, DifferentiableAt ℂ φ u := fun u hu ↦ (hφ_deriv u hu).differentiableAt
  have hφ_bound : ∀ u ∈ S, ‖deriv φ u‖ ≤ M * ‖z - z₀‖ := by
    intro u hu
    rw [(hφ_deriv u hu).deriv]
    have h1 : ‖deriv g u - deriv g z₀‖ ≤ M * ‖u - z₀‖ :=
      hconvB.norm_image_sub_le_of_norm_deriv_le hd2 hbound hz₀ hu.1
    have h2 : ‖u - z₀‖ ≤ ‖z - z₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)
  have hmv := hconvS.norm_image_sub_le_of_norm_deriv_le hφ_diff hφ_bound hz₀S hzS
  have hφ0 : φ z₀ = 0 := by simp [φ]
  rw [hφ0, sub_zero] at hmv
  simpa [φ, sq, mul_assoc] using hmv

private lemma exists_bad_critical_point_strong {r : ℝ} (hrhalf : 1 / 2 < r) (hr1 : r < 1)
    {j : ℕ} (hj : 1 ≤ j) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ c ∈ badMultiplicityEvent r j γ,
      ∃ w ∈ Metric.closedBall (0 : ℂ) (Real.exp (1 - r) * r),
        (1 / 4 : ℝ) ≤ ‖w‖ ∧
        iteratedDeriv j (littlewoodPolyEval m c) w = 0 ∧
        ‖iteratedDeriv (j - 1) (littlewoodSeriesEval c) w‖ ≤
          C * (m : ℝ) ^ (2 * j) * ‖w‖ ^ (2 * m) := by
  have hr0 : 0 < r := by linarith
  let R₁ : ℝ := Real.exp (1 - r) * r
  have hrR₁ : r < R₁ := by
    dsimp [R₁]
    exact lt_mul_of_one_lt_left hr0 (Real.one_lt_exp_iff.mpr (by linarith))
  have hR₁_lt1 : R₁ < 1 := exp_one_sub_mul_lt_one hr1
  have hR₁_0 : 0 ≤ R₁ := (hr0.trans hrR₁).le
  let M₁ : ℝ := ∑' k : ℕ, (Nat.descFactorial (k + (j + 1)) (j + 1) : ℝ) * R₁ ^ k
  let M₂ : ℝ := ∑' k : ℕ, (Nat.descFactorial (k + (j + 2)) (j + 2) : ℝ) * R₁ ^ k
  have hM₁ : 1 ≤ M₁ := one_le_tsum_descFactorial_mul_pow (j + 1) hR₁_0 hR₁_lt1
  have hM₂ : 1 ≤ M₂ := one_le_tsum_descFactorial_mul_pow (j + 2) hR₁_0 hR₁_lt1
  let K_tail : ℝ :=
    (2 : ℝ) ^ (j - 1) * (∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R₁ ^ k) + 1
  have hK_pos : 0 < K_tail := by
    have hsum_nn : 0 ≤ ∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R₁ ^ k :=
      tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR₁_0 k)
    have : 0 ≤ (2 : ℝ) ^ (j - 1) * ∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R₁ ^ k :=
      mul_nonneg (by positivity) hsum_nn
    dsimp [K_tail]
    linarith
  let A : ℝ := 6 * K_tail / γ
  have hA_pos : 0 < A := div_pos (by positivity) hγ
  let C : ℝ := 2 * M₁ * A ^ 2
  have hC_pos : 0 < C := by
    have : 0 < M₁ := zero_lt_one.trans_le hM₁
    positivity
  have ht1 : Tendsto (fun m : ℕ ↦ A * ((m : ℝ) ^ j * r ^ m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_pow_atTop_zero j hr0.le hr1).const_mul A
  have ht2 : Tendsto (fun m : ℕ ↦ 8 * A * ((m : ℝ) ^ (j + 1) * r ^ m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_pow_atTop_zero (j + 1) hr0.le hr1).const_mul (8 * A)
  let ε₁ : ℝ := min (R₁ - r) (min (1 / 4) (γ / (2 * M₂)))
  have hε₁_pos : 0 < ε₁ := by
    have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂
    refine lt_min (by linarith) (lt_min (by norm_num) (div_pos hγ (by positivity)))
  have hev1 : ∀ᶠ m : ℕ in atTop, A * ((m : ℝ) ^ j * r ^ m) < ε₁ :=
    (tendsto_order.mp ht1).2 ε₁ hε₁_pos
  have hev2 : ∀ᶠ m : ℕ in atTop, 8 * A * ((m : ℝ) ^ (j + 1) * r ^ m) < Real.log 2 :=
    (tendsto_order.mp ht2).2 (Real.log 2) (Real.log_pos one_lt_two)
  have hev3 : ∀ᶠ m : ℕ in atTop, j + 1 ≤ m := Filter.eventually_ge_atTop (j + 1)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨C, hC_pos, m₀, fun m hm c hc ↦ ?_⟩
  obtain ⟨hm_ε₁, hm_log2, hjm1⟩ := hm₀ m hm
  have hjm : j ≤ m := by omega
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨z₀, hz₀_ball, hzero, hderiv⟩ := hc
  have hz₀_r : ‖z₀‖ ≤ r := by simpa [Metric.mem_closedBall] using hz₀_ball
  have hz₀_root : z₀ ∈ littlewoodSeriesRoots := by
    refine ⟨?_, c, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      exact hz₀_r.trans_lt hr1
    · simpa [iteratedDeriv_zero] using hzero 0 (Nat.zero_le j)
  have hz₀_half : (1 / 2 : ℝ) ≤ ‖z₀‖ := (littlewoodSeriesRoots_subset_annulus hz₀_root).1
  have hz₀_pos : 0 < ‖z₀‖ := by linarith
  let t : ℝ := A * ((m : ℝ) ^ j * ‖z₀‖ ^ m)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le_max : t ≤ A * ((m : ℝ) ^ j * r ^ m) := by
    dsimp [t]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀_pos.le hz₀_r m) (by positivity)) hA_pos.le
  have ht_lt_ε₁ : t < ε₁ := ht_le_max.trans_lt hm_ε₁
  have ht_R₁ : t < R₁ - r := ht_lt_ε₁.trans_le (min_le_left _ _)
  have ht_quarter : t < 1 / 4 := (ht_lt_ε₁.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have ht_M₂ : M₂ * t ≤ γ / 2 := by
    have hlt : t < γ / (2 * M₂) :=
      (ht_lt_ε₁.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂
    have := (lt_div_iff₀ (by positivity : 0 < 2 * M₂)).mp hlt
    linarith
  have hmt_log2 : 8 * (m : ℝ) * t ≤ Real.log 2 := by
    have h1 : 8 * (m : ℝ) * t = 8 * A * ((m : ℝ) ^ (j + 1) * ‖z₀‖ ^ m) := by
      dsimp [t]; rw [pow_succ']; ring
    have h2 : 8 * A * ((m : ℝ) ^ (j + 1) * ‖z₀‖ ^ m) ≤
        8 * A * ((m : ℝ) ^ (j + 1) * r ^ m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀_pos.le hz₀_r m) (by positivity))
        (by positivity)
    exact (h1 ▸ h2).trans hm_log2.le
  have hρ_pow2 : (‖z₀‖ + t) ^ m ≤ 2 * ‖z₀‖ ^ m := by
    have hstep1 : ‖z₀‖ + t ≤ ‖z₀‖ * Real.exp (2 * t) := by
      have hlin : ‖z₀‖ + t ≤ ‖z₀‖ * (1 + 2 * t) := by nlinarith
      have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      exact hlin.trans (mul_le_mul_of_nonneg_left hexp hz₀_pos.le)
    calc
      (‖z₀‖ + t) ^ m ≤ (‖z₀‖ * Real.exp (2 * t)) ^ m :=
        pow_le_pow_left₀ (by positivity) hstep1 m
      _ = ‖z₀‖ ^ m * (Real.exp (2 * t)) ^ m := mul_pow _ _ _
      _ = ‖z₀‖ ^ m * Real.exp ((m : ℝ) * (2 * t)) := by rw [← Real.exp_nat_mul]
      _ ≤ ‖z₀‖ ^ m * Real.exp (Real.log 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith [mul_pos hm_pos ht_pos]
      _ = 2 * ‖z₀‖ ^ m := by rw [Real.exp_log zero_lt_two]; ring
  have hsub_R₁ : Metric.closedBall z₀ t ⊆ Metric.closedBall (0 : ℂ) R₁ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ r + t := add_le_add hz₀_r hz
      _ ≤ R₁ := by linarith
  have hAnalytic_R₁ : ∀ l : ℕ,
      AnalyticOnNhd ℂ (iteratedDeriv l (littlewoodSeriesEval c))
        (Metric.closedBall (0 : ℂ) R₁) := by
    intro l
    refine (analyticOnNhd_iteratedDeriv (analyticOnNhd_littlewoodSeriesEval c) l).mono ?_
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hR₁_lt1
  have hrouche_bound : ∀ z ∈ Metric.sphere z₀ t,
      ‖iteratedDeriv j (littlewoodSeriesEval c) z -
        iteratedDeriv j (littlewoodPolyEval m c) z‖ <
        ‖iteratedDeriv j (littlewoodSeriesEval c) z‖ := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall z₀ t := Metric.sphere_subset_closedBall hz
    have hz_R₁ : z ∈ Metric.closedBall (0 : ℂ) R₁ := hsub_R₁ hz_cb
    have hz_norm_ρ : ‖z‖ ≤ ‖z₀‖ + t := by
      have hdist : ‖z - z₀‖ = t := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      calc
        ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ = ‖z₀‖ + t := by rw [hdist]
    have hz_lt1 : ‖z‖ < 1 := (by simpa [Metric.mem_closedBall] using hz_R₁ : ‖z‖ ≤ R₁).trans_lt
      hR₁_lt1
    have hdiff_eq :
        iteratedDeriv j (littlewoodSeriesEval c) z -
          iteratedDeriv j (littlewoodPolyEval m c) z = tailDerivSeries m j c z := by
      rw [iteratedDeriv_littlewoodSeriesEval_eq_poly_add_tail (m := m) (by omega) c hz_lt1]
      ring
    have htail_le : ‖tailDerivSeries m j c z‖ ≤ (γ / 3) * t := by
      have h1 := norm_tailDerivSeries_le hj hjm hR₁_lt1 (by linarith) (by linarith) c hz_norm_ρ
      have hK_le :
          (2 : ℝ) ^ (j - 1) * (∑' k : ℕ, (Nat.descFactorial (k + 1 + j) j : ℝ) * R₁ ^ k) ≤
            K_tail := by
        dsimp [K_tail]; linarith
      calc
        ‖tailDerivSeries m j c z‖
          ≤ K_tail * (m : ℝ) ^ j * (‖z₀‖ + t) ^ m := by
            refine h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_le (by positivity)) (by positivity))
        _ ≤ K_tail * (m : ℝ) ^ j * (2 * ‖z₀‖ ^ m) :=
            mul_le_mul_of_nonneg_left hρ_pow2 (by positivity)
        _ = (2 * K_tail / A) * t := by
            dsimp [t]; field_simp [hA_pos.ne']
        _ = (γ / 3) * t := by
            dsimp [A]; field_simp [hγ.ne', hK_pos.ne']; ring
    have htaylor_j :
        ‖iteratedDeriv j (littlewoodSeriesEval c) z -
          (z - z₀) * iteratedDeriv (j + 1) (littlewoodSeriesEval c) z₀‖ ≤ M₂ * t ^ 2 := by
      have hdd : ∀ u ∈ Metric.closedBall (0 : ℂ) R₁,
          ‖deriv (deriv (iteratedDeriv j (littlewoodSeriesEval c))) u‖ ≤ M₂ := by
        intro u hu
        have heq_dd : deriv (deriv (iteratedDeriv j (littlewoodSeriesEval c))) =
            iteratedDeriv (j + 2) (littlewoodSeriesEval c) := by
          rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
        rw [heq_dd]
        exact norm_iteratedDeriv_littlewoodSeriesEval_le (j + 2) c hR₁_0 hR₁_lt1 hu
      have hz₀_R₁ : z₀ ∈ Metric.closedBall (0 : ℂ) R₁ :=
        Metric.closedBall_subset_closedBall hrR₁.le hz₀_ball
      have hmv := norm_sub_linear_le_of_norm_deriv_deriv_le (hAnalytic_R₁ j)
        (zero_le_one.trans hM₂) hdd hz₀_R₁ hz_R₁
      have hgj0 : iteratedDeriv j (littlewoodSeriesEval c) z₀ = 0 := hzero j le_rfl
      have hdgj : deriv (iteratedDeriv j (littlewoodSeriesEval c)) z₀ =
          iteratedDeriv (j + 1) (littlewoodSeriesEval c) z₀ := by
        rw [← iteratedDeriv_succ]
      have hdist : ‖z - z₀‖ = t := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      simpa [hgj0, hdgj, hdist] using hmv
    have hlin_gt : t * γ < ‖(z - z₀) * iteratedDeriv (j + 1) (littlewoodSeriesEval c) z₀‖ := by
      have hdist : ‖z - z₀‖ = t := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [norm_mul, hdist]
      exact mul_lt_mul_of_pos_left hderiv ht_pos
    have htri :
        ‖(z - z₀) * iteratedDeriv (j + 1) (littlewoodSeriesEval c) z₀‖ ≤
          ‖iteratedDeriv j (littlewoodSeriesEval c) z‖ +
            ‖iteratedDeriv j (littlewoodSeriesEval c) z -
              (z - z₀) * iteratedDeriv (j + 1) (littlewoodSeriesEval c) z₀‖ := by
      simpa [norm_sub_rev] using
        norm_le_insert (iteratedDeriv j (littlewoodSeriesEval c) z)
          ((z - z₀) * iteratedDeriv (j + 1) (littlewoodSeriesEval c) z₀)
    have hquad_le : M₂ * t ^ 2 ≤ (γ / 2) * t := by
      calc
        M₂ * t ^ 2 = (M₂ * t) * t := by ring
        _ ≤ (γ / 2) * t := mul_le_mul_of_nonneg_right ht_M₂ ht_pos.le
    rw [hdiff_eq]
    linarith [mul_pos hγ ht_pos]
  have hf_nhd : AnalyticOnNhd ℂ (iteratedDeriv j (littlewoodSeriesEval c))
      (Metric.closedBall z₀ t) := (hAnalytic_R₁ j).mono hsub_R₁
  have hg_nhd : AnalyticOnNhd ℂ (iteratedDeriv j (littlewoodPolyEval m c))
      (Metric.closedBall z₀ t) :=
    (analyticOnNhd_iteratedDeriv (analyticOnNhd_littlewoodPolyEval m c) j).mono (Set.subset_univ _)
  obtain ⟨w, hw_ball, hw_zero⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff hf_nhd hg_nhd hrouche_bound).mp
      ⟨z₀, Metric.mem_ball_self ht_pos, hzero j le_rfl⟩
  have hw_R₁ : w ∈ Metric.closedBall (0 : ℂ) R₁ :=
    hsub_R₁ (Metric.ball_subset_closedBall hw_ball)
  have hw_dist : ‖w - z₀‖ < t := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
  have hw_quarter : (1 / 4 : ℝ) ≤ ‖w‖ := by
    have htri : ‖z₀‖ ≤ ‖w‖ + ‖w - z₀‖ := by
      calc
        ‖z₀‖ = ‖w - (w - z₀)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖w - z₀‖ := norm_sub_le _ _
    linarith
  have htaylor_jm1 :
      ‖iteratedDeriv (j - 1) (littlewoodSeriesEval c) w‖ ≤ M₁ * t ^ 2 := by
    have hdd : ∀ u ∈ Metric.closedBall (0 : ℂ) R₁,
        ‖deriv (deriv (iteratedDeriv (j - 1) (littlewoodSeriesEval c))) u‖ ≤ M₁ := by
      intro u hu
      have heq_dd : deriv (deriv (iteratedDeriv (j - 1) (littlewoodSeriesEval c))) =
          iteratedDeriv (j + 1) (littlewoodSeriesEval c) := by
        rw [← iteratedDeriv_succ, ← iteratedDeriv_succ,
          show j - 1 + 1 + 1 = j + 1 by omega]
      rw [heq_dd]
      exact norm_iteratedDeriv_littlewoodSeriesEval_le (j + 1) c hR₁_0 hR₁_lt1 hu
    have hz₀_R₁ : z₀ ∈ Metric.closedBall (0 : ℂ) R₁ :=
      Metric.closedBall_subset_closedBall hrR₁.le hz₀_ball
    have hmv := norm_sub_linear_le_of_norm_deriv_deriv_le (hAnalytic_R₁ (j - 1))
      (zero_le_one.trans hM₁) hdd hz₀_R₁ hw_R₁
    have hg0 : iteratedDeriv (j - 1) (littlewoodSeriesEval c) z₀ = 0 := hzero (j - 1) (by omega)
    have hdg0 : deriv (iteratedDeriv (j - 1) (littlewoodSeriesEval c)) z₀ = 0 := by
      rw [← iteratedDeriv_succ, show j - 1 + 1 = j by omega]
      exact hzero j le_rfl
    rw [hg0, hdg0, sub_zero, mul_zero, sub_zero] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw_dist.le 2) (zero_le_one.trans hM₁))
  have hz₀_pow_w : ‖z₀‖ ^ (2 * m) ≤ 2 * ‖w‖ ^ (2 * m) := by
    have hstep1 : ‖z₀‖ ≤ ‖w‖ * Real.exp (4 * t) := by
      have htri : ‖z₀‖ ≤ ‖w‖ + t := by
        have h1 : ‖z₀‖ ≤ ‖w‖ + ‖w - z₀‖ := by
          calc
            ‖z₀‖ = ‖w - (w - z₀)‖ := by ring_nf
            _ ≤ ‖w‖ + ‖w - z₀‖ := norm_sub_le _ _
        linarith
      have hlin : ‖w‖ + t ≤ ‖w‖ * (1 + 4 * t) := by nlinarith
      have hexp : 1 + 4 * t ≤ Real.exp (4 * t) := by linarith [Real.add_one_le_exp (4 * t)]
      exact (htri.trans hlin).trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg w))
    calc
      ‖z₀‖ ^ (2 * m) ≤ (‖w‖ * Real.exp (4 * t)) ^ (2 * m) :=
        pow_le_pow_left₀ hz₀_pos.le hstep1 (2 * m)
      _ = ‖w‖ ^ (2 * m) * (Real.exp (4 * t)) ^ (2 * m) := mul_pow _ _ _
      _ = ‖w‖ ^ (2 * m) * Real.exp (((2 * m : ℕ) : ℝ) * (4 * t)) := by rw [← Real.exp_nat_mul]
      _ ≤ ‖w‖ ^ (2 * m) * Real.exp (Real.log 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          push_cast
          linarith
      _ = 2 * ‖w‖ ^ (2 * m) := by rw [Real.exp_log zero_lt_two]; ring
  refine ⟨w, hw_R₁, hw_quarter, hw_zero, ?_⟩
  calc
    ‖iteratedDeriv (j - 1) (littlewoodSeriesEval c) w‖
      ≤ M₁ * t ^ 2 := htaylor_jm1
    _ = M₁ * A ^ 2 * (m : ℝ) ^ (2 * j) * ‖z₀‖ ^ (2 * m) := by
        dsimp [t]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j 2, Nat.mul_comm m 2]
        ring
    _ ≤ M₁ * A ^ 2 * (m : ℝ) ^ (2 * j) * (2 * ‖w‖ ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left hz₀_pow_w (by positivity)
    _ = C * (m : ℝ) ^ (2 * j) * ‖w‖ ^ (2 * m) := by dsimp [C]; ring

/-- On the bad-multiplicity event $\mathcal{E}_{r, j}(\gamma)$ ($1/2 < r < 1$, $j \ge 1$,
$\gamma > 0$), for every sufficiently large $m$ there exists a root $w$ of $P_m^{(j)}$ in
$\overline{\mathbb{D}}(0, e^{1-r} r)$ at which $|F^{(j-1)}(w)| \le C m^{2j} (e^{2(1-r)}
|w|)^{2m}$. -/
theorem exists_bad_critical_point_of_mem_badMultiplicityEvent {r : ℝ} (hrhalf : 1 / 2 < r)
    (hr1 : r < 1) {j : ℕ} (hj : 1 ≤ j) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ c ∈ badMultiplicityEvent r j γ,
      ∃ w ∈ Metric.closedBall (0 : ℂ) (Real.exp (1 - r) * r),
        iteratedDeriv j (littlewoodPolyEval m c) w = 0 ∧
        ‖iteratedDeriv (j - 1) (littlewoodSeriesEval c) w‖ ≤
          C * (m : ℝ) ^ (2 * j) * (Real.exp (2 * (1 - r)) * ‖w‖) ^ (2 * m) := by
  obtain ⟨C, hC, m₀, hm₀⟩ := exists_bad_critical_point_strong hrhalf hr1 hj hγ
  refine ⟨C, hC, m₀, fun m hm c hc ↦ ?_⟩
  obtain ⟨w, hw_ball, _, hw_zero, hw_bound⟩ := hm₀ m hm c hc
  refine ⟨w, hw_ball, hw_zero, hw_bound.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (norm_nonneg w) ?_ (2 * m)
  have hexp : 1 ≤ Real.exp (2 * (1 - r)) := Real.one_le_exp (by linarith)
  exact le_mul_of_one_le_left (norm_nonneg w) hexp

/-! ### 3. Complex Littlewood–Offord Anti-Concentration for Differentiated Tails -/

/-- Complex Littlewood–Offord small-ball estimate for the differentiated tail $T_m^{(j)}(z)$
conditioned on any measurable shift $Z$ depending only on the first $m + 1$ signs
(`\eqref{eq:anti_concentration_for_T_m_j}`). -/
theorem rademacherMeasure_tailDerivSeries_ball_le (m j : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) {Z : (ℕ → Bool) → ℂ} (hZm : Measurable Z)
    (hZ : ∀ c₁ c₂ : ℕ → Bool, (∀ k ≤ m, c₁ k = c₂ k) → Z c₁ = Z c₂) :
    ProbabilityTheory.rademacherMeasure.real
      {c : ℕ → Bool | ‖tailDerivSeries m j c z - Z c‖ ≤ δ * ‖z‖ ^ m} ≤
      4 * Real.sqrt (Real.log (1 / ‖z‖) / Real.log (1 / δ)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hlog_z : 0 < Real.log (1 / ‖z‖) := Real.log_pos ((one_lt_div hz_pos).mpr hz1)
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let x : ℝ := Real.log (1 / δ) / Real.log (1 / ‖z‖)
  have hx_pos : 0 < x := div_pos hlog_δ hlog_z
  let N : ℕ := Nat.floor (x / 2)
  let M₀ : ℕ := max (m + 1) j
  let S : Finset ℕ := Finset.Ico M₀ (M₀ + N)
  have hcard : S.card = N := by simp [S]
  let a : ℕ → ℂ := fun n ↦
    if m + 1 ≤ n then (Nat.descFactorial n j : ℂ) * z ^ (n - j) else 0
  have ha : Summable a := by
    rw [← summable_nat_add_iff j]
    refine Summable.of_norm_bounded
      (summable_descFactorial_mul_pow j hz_pos.le hz1) fun k ↦ ?_
    dsimp only [a]
    by_cases hk : m + 1 ≤ k + j
    · simp only [hk, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_natCast, norm_pow, le_refl]
    · simp only [hk, ↓reduceIte, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz_pos.le k)
  have htsum_eq : ∀ c : ℕ → Bool,
      (∑' n : ℕ, ProbabilityTheory.rademacherCoeff n c * a n) = tailDerivSeries m j c z := by
    intro c
    have hfc : Summable fun n : ℕ ↦ ProbabilityTheory.rademacherCoeff n c * a n :=
      ha.norm.of_norm_bounded fun n ↦ by simp
    rw [← hfc.sum_add_tsum_nat_add (m + 1)]
    have h0 : ∑ n ∈ Finset.range (m + 1), ProbabilityTheory.rademacherCoeff n c * a n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hlt : ¬ m + 1 ≤ n := not_le.mpr (Finset.mem_range.mp hn)
      dsimp only [a]
      simp only [hlt, ↓reduceIte, mul_zero]
    rw [h0, zero_add, tailDerivSeries]
    refine tsum_congr fun k ↦ ?_
    have hk : m + 1 ≤ k + (m + 1) := Nat.le_add_left _ _
    rw [← littlewoodSign_eq_rademacherCoeff]
    dsimp only [a]
    simp only [hk, ↓reduceIte, mul_assoc]
  have hR_pos : 0 < δ * ‖z‖ ^ m := mul_pos hδ0 (pow_pos hz_pos m)
  have hδ_le_powN : δ ≤ ‖z‖ ^ N := by
    have hN_le : (N : ℝ) ≤ x := by
      have h1 : (N : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
      linarith
    have hmul_log : (N : ℝ) * Real.log (1 / ‖z‖) ≤ Real.log (1 / δ) :=
      (le_div_iff₀ hlog_z).mp hN_le
    rw [← Real.log_pow, one_div_pow] at hmul_log
    have hinv_le : 1 / ‖z‖ ^ N ≤ 1 / δ :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hmul_log
    exact (one_div_le_one_div (pow_pos hz_pos N) hδ0).mp hinv_le
  have hc_bound : ∀ n ∈ S, δ * ‖z‖ ^ m ≤ ‖a n‖ := by
    intro n hn
    obtain ⟨hM₀_le, hn_lt⟩ := Finset.mem_Ico.mp hn
    have hm1_le : m + 1 ≤ n := (le_max_left _ _).trans hM₀_le
    have hj_le : j ≤ n := (le_max_right _ _).trans hM₀_le
    have hexp_le : n - j ≤ m + N := by omega
    have hdesc1 : (1 : ℝ) ≤ (Nat.descFactorial n j : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hj_le
    dsimp only [a]
    simp only [hm1_le, ↓reduceIte, norm_mul, norm_natCast, norm_pow]
    calc
      δ * ‖z‖ ^ m ≤ ‖z‖ ^ N * ‖z‖ ^ m :=
        mul_le_mul_of_nonneg_right hδ_le_powN (pow_nonneg hz_pos.le m)
      _ = ‖z‖ ^ (m + N) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 1 * ‖z‖ ^ (n - j) := by
        rw [one_mul]
        exact pow_le_pow_of_le_one hz_pos.le hz1.le hexp_le
      _ ≤ (Nat.descFactorial n j : ℝ) * ‖z‖ ^ (n - j) :=
        mul_le_mul_of_nonneg_right hdesc1 (by positivity)
  have hZ_outside : ∀ c₁ c₂ : ℕ → Bool, (∀ k ∉ S, c₁ k = c₂ k) → Z c₁ = Z c₂ := by
    intro c₁ c₂ hc
    refine hZ c₁ c₂ fun k hk ↦ hc k fun hkS ↦ ?_
    have hle := (Finset.mem_Ico.mp hkS).1
    have : m + 1 ≤ k := (le_max_left _ _).trans hle
    omega
  have hevent_eq :
      {c : ℕ → Bool | ‖tailDerivSeries m j c z - Z c‖ ≤ δ * ‖z‖ ^ m} =
        {c : ℕ → Bool |
          ‖(∑' n : ℕ, ProbabilityTheory.rademacherCoeff n c * a n) - Z c‖ ≤ δ * ‖z‖ ^ m} := by
    ext c
    simp [htsum_eq c]
  rw [hevent_eq]
  have hlo := ProbabilityTheory.rademacherMeasure_tsum_complex_ball_le ha S hR_pos hc_bound hZm
    hZ_outside
  rw [hcard] at hlo
  refine hlo.trans ?_
  have hx_lt : x / 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
  have hsqrt_le : Real.sqrt (x / 2) ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt hx_lt.le
  have hsqrt_pos : 0 < Real.sqrt (x / 2) := Real.sqrt_pos.mpr (by positivity)
  refine (div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le).trans ?_
  rw [div_le_iff₀ hsqrt_pos]
  have hinv_x : Real.log (1 / ‖z‖) / Real.log (1 / δ) = 1 / x := by
    dsimp [x]
    rw [one_div_div]
  rw [hinv_x, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hprod : (1 / x) * (x / 2) = 1 / 2 := by field_simp [hx_pos.ne']
  rw [hprod]
  have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (4 * Real.sqrt (1 / 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-! ### 4. Vanishing Probability of Bad-Multiplicity Events -/

private lemma summable_tailDerivSeries_terms (m l : ℕ) (c : ℕ → Bool) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ ↦
      littlewoodSign (c (k + (m + 1))) *
        (Nat.descFactorial (k + (m + 1)) l : ℂ) * w ^ (k + (m + 1) - l) := by
  rw [← summable_nat_add_iff l]
  have hbase := (summable_descFactorial_mul_pow l (norm_nonneg w) hw).comp_injective
    (add_left_injective (m + 1))
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦
      (Nat.descFactorial (k + (m + 1) + l) l : ℝ) * ‖w‖ ^ (k + (m + 1))) ?_ fun k ↦ ?_
  · refine hbase.congr fun k ↦ ?_
    dsimp [Function.comp]
  · have hsub : k + l + (m + 1) - l = k + (m + 1) := by omega
    have hadd : k + l + (m + 1) = k + (m + 1) + l := by omega
    rw [hsub, hadd, norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow]

private lemma measurable_tailDerivSeries (m l : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Measurable fun c : ℕ → Bool ↦ tailDerivSeries m l c w := by
  refine measurable_of_tendsto_metrizable
    (f := fun (N : ℕ) (c : ℕ → Bool) ↦
      ∑ k ∈ Finset.range N,
        littlewoodSign (c (k + (m + 1))) *
          (Nat.descFactorial (k + (m + 1)) l : ℂ) * w ^ (k + (m + 1) - l))
    (fun N ↦ ?_) ?_
  · refine Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_
    exact (((measurable_of_countable littlewoodSign).comp
      (measurable_pi_apply (k + (m + 1)))).mul_const _).mul_const _
  · rw [tendsto_pi_nhds]
    intro c
    exact (summable_tailDerivSeries_terms m l c hw).hasSum.tendsto_sum_nat

private lemma measureReal_prefix_inter_tail_eq (m : ℕ)
    (p : (Finset.range (m + 1) : Finset ℕ) → Bool) {B : Set (ℕ → Bool)} (hBm : MeasurableSet B)
    (hB_tail : ∀ c₁ c₂ : ℕ → Bool,
      (∀ k ∉ Finset.range (m + 1), c₁ k = c₂ k) → (c₁ ∈ B ↔ c₂ ∈ B)) :
    ProbabilityTheory.rademacherMeasure.real
        ({c : ℕ → Bool | (Finset.range (m + 1)).restrict c = p} ∩ B) =
      (ProbabilityTheory.uniformBoolCubeMeasure (Finset.range (m + 1))).real {p} *
        ProbabilityTheory.rademacherMeasure.real B := by
  let S_m : Finset ℕ := Finset.range (m + 1)
  let ν₁ := ProbabilityTheory.uniformBoolCubeMeasure S_m
  let ν₂ := MeasureTheory.Measure.infinitePi fun _ : {k : ℕ // k ∉ S_m} ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let e := ProbabilityTheory.rademacherSplitEquiv S_m
  have hmp := ProbabilityTheory.measurePreserving_rademacherSplitEquiv S_m
  let B₂ : Set ({k : ℕ // k ∉ S_m} → Bool) := (fun y ↦ e.symm (p, y)) ⁻¹' B
  have hB₂m : MeasurableSet B₂ :=
    hBm.preimage (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hpre_B : B = e ⁻¹' (Set.univ ×ˢ B₂) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, B₂]
    refine hB_tail c (e.symm (p, fun k ↦ c k.1)) fun k hk ↦ ?_
    have hk' : k ∉ S_m := hk
    simp [e, hk']
  have hpre_inter :
      {c : ℕ → Bool | S_m.restrict c = p} ∩ B = e ⁻¹' (({p} : Set (S_m → Bool)) ×ˢ B₂) := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Set.mem_singleton_iff, B₂]
    refine and_congr Iff.rfl ?_
    refine hB_tail c (e.symm (p, fun k ↦ c k.1)) fun k hk ↦ ?_
    have hk' : k ∉ S_m := hk
    simp [e, hk']
  have hmeas_B : ProbabilityTheory.rademacherMeasure B = ν₂ B₂ := by
    calc
      ProbabilityTheory.rademacherMeasure B
        = (ν₁.prod ν₂) (Set.univ ×ˢ B₂) := by
          rw [hpre_B, hmp.measure_preimage (MeasurableSet.univ.prod hB₂m).nullMeasurableSet]
      _ = ν₁ Set.univ * ν₂ B₂ := MeasureTheory.Measure.prod_prod _ _
      _ = ν₂ B₂ := by simp
  have hmeas_inter :
      ProbabilityTheory.rademacherMeasure ({c : ℕ → Bool | S_m.restrict c = p} ∩ B) =
        ν₁ {p} * ProbabilityTheory.rademacherMeasure B := by
    calc
      ProbabilityTheory.rademacherMeasure ({c : ℕ → Bool | S_m.restrict c = p} ∩ B)
        = (ν₁.prod ν₂) (({p} : Set (S_m → Bool)) ×ˢ B₂) := by
          rw [hpre_inter,
            hmp.measure_preimage ((measurableSet_singleton p).prod hB₂m).nullMeasurableSet]
      _ = ν₁ {p} * ν₂ B₂ := MeasureTheory.Measure.prod_prod _ _
      _ = ν₁ {p} * ProbabilityTheory.rademacherMeasure B := by rw [hmeas_B]
  change ProbabilityTheory.rademacherMeasure.real ({c : ℕ → Bool | S_m.restrict c = p} ∩ B) =
    ν₁.real {p} * ProbabilityTheory.rademacherMeasure.real B
  rw [measureReal_def, measureReal_def, measureReal_def, hmeas_inter, ENNReal.toReal_mul]

private lemma exists_finset_polyDeriv_roots {R₁ : ℝ} {j m : ℕ} (hjm : j ≤ m) (c : ℕ → Bool) :
    ∃ Z : Finset ℂ,
      (∀ w : ℂ, w ∈ Z ↔ w ∈ Metric.closedBall (0 : ℂ) R₁ ∧ (1 / 4 : ℝ) ≤ ‖w‖ ∧
        iteratedDeriv j (littlewoodPolyEval m c) w = 0) ∧
      Z.card ≤ ∑ᶠ z ∈ Metric.closedBall (0 : ℂ) R₁,
        analyticOrderNatAt (iteratedDeriv j (littlewoodPolyEval m c)) z := by
  classical
  let g : ℂ → ℂ := iteratedDeriv j (littlewoodPolyEval m c)
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    analyticOnNhd_iteratedDeriv (analyticOnNhd_littlewoodPolyEval m c) j
  have hg0 : g 0 ≠ 0 := by
    have hnorm : 1 ≤ ‖g 0‖ := by
      dsimp [g]
      rw [iteratedDeriv_littlewoodPolyEval_zero_of_le hjm c, norm_mul, norm_littlewoodSign,
        one_mul, norm_natCast]
      exact_mod_cast Nat.factorial_pos j
    intro h0
    simp only [h0, norm_zero] at hnorm
    linarith
  have hfin_all : {w ∈ Metric.closedBall (0 : ℂ) R₁ | g w = 0}.Finite :=
    hg.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (Set.mem_univ 0) hg0
      (isCompact_closedBall (0 : ℂ) R₁) (Set.subset_univ _)
  have hfin : {w ∈ Metric.closedBall (0 : ℂ) R₁ | (1 / 4 : ℝ) ≤ ‖w‖ ∧ g w = 0}.Finite :=
    hfin_all.subset fun w hw ↦ ⟨hw.1, hw.2.2⟩
  let Z : Finset ℂ := hfin.toFinset
  have hmemZ : ∀ w : ℂ, w ∈ Z ↔
      w ∈ Metric.closedBall (0 : ℂ) R₁ ∧ (1 / 4 : ℝ) ≤ ‖w‖ ∧ g w = 0 := by
    intro w
    simp [Z]
  refine ⟨Z, hmemZ, ?_⟩
  let S_all : Finset ℂ := hfin_all.toFinset
  have hZ_sub : Z ⊆ S_all := by
    intro w hw
    obtain ⟨hw1, _, hw2⟩ := (hmemZ w).mp hw
    exact hfin_all.mem_toFinset.mpr ⟨hw1, hw2⟩
  have hone_le : ∀ w ∈ Z, 1 ≤ analyticOrderNatAt g w := by
    intro w hw
    have hgw : g w = 0 := ((hmemZ w).mp hw).2.2
    have htop : analyticOrderAt g w ≠ ⊤ :=
      hg.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
        (Set.mem_univ w) (by simp [(hg 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr hg0])
    have hne0 : analyticOrderAt g w ≠ 0 :=
      fun h0 ↦ ((hg w (Set.mem_univ w)).analyticOrderAt_eq_zero.mp h0) hgw
    have hnat_ne0 : analyticOrderNatAt g w ≠ 0 := by
      intro h0
      apply hne0
      rw [← Nat.cast_analyticOrderNatAt htop, h0, Nat.cast_zero]
    omega
  have hsum_eq :
      (∑ᶠ z ∈ Metric.closedBall (0 : ℂ) R₁, analyticOrderNatAt g z) =
        ∑ z ∈ S_all, analyticOrderNatAt g z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) fun z hz ↦ ?_
    · exact hfin_all.mem_toFinset.mpr ⟨hz.1,
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz.2)⟩
    · exact (hfin_all.mem_toFinset.mp (Finset.mem_coe.mp hz)).1
  rw [hsum_eq]
  calc
    Z.card = ∑ _w ∈ Z, 1 := by simp
    _ ≤ ∑ w ∈ Z, analyticOrderNatAt g w := Finset.sum_le_sum hone_le
    _ ≤ ∑ w ∈ S_all, analyticOrderNatAt g w :=
        Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun _ _ _ ↦ Nat.zero_le _

private lemma measureReal_biUnion_finset_le {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (s : Finset β) (f : β → Set α) :
    μ.real (⋃ b ∈ s, f b) ≤ ∑ b ∈ s, μ.real (f b) := by
  classical
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun b _ ↦ measure_ne_top μ (f b)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun b _ ↦ measure_ne_top μ (f b))
    (measure_biUnion_finset_le s f)

private lemma prob_badMultiplicityEvent_eq_zero_of_gt_half {r : ℝ} (hrhalf : 1 / 2 < r)
    (hr1 : r < 1) {j : ℕ} (hj : 1 ≤ j) {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityTheory.rademacherMeasure (badMultiplicityEvent r j γ) = 0 := by
  have hr0 : 0 < r := by linarith
  let R₁ : ℝ := Real.exp (1 - r) * r
  have hrR₁ : r < R₁ := by
    dsimp [R₁]
    exact lt_mul_of_one_lt_left hr0 (Real.one_lt_exp_iff.mpr (by linarith))
  have hR₁_pos : 0 < R₁ := hr0.trans hrR₁
  have hR₁_lt1 : R₁ < 1 := exp_one_sub_mul_lt_one hr1
  obtain ⟨K, _, hK_poly⟩ := jensen_card_roots_deriv_le hR₁_pos hR₁_lt1 j
  obtain ⟨C, hC_pos, m₀, hm₀⟩ := exists_bad_critical_point_strong hrhalf hr1 hj hγ
  let δ : ℕ → ℝ := fun m ↦ C * ((m : ℝ) ^ (2 * j) * R₁ ^ m)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_pow_mul_pow_atTop_zero (2 * j) hR₁_pos.le hR₁_lt1).const_mul C
  have hδ_lt1_ev : ∀ᶠ m : ℕ in atTop, δ m < 1 := (tendsto_order.mp hδ_tendsto).2 1 zero_lt_one
  have hm_ge_ev : ∀ᶠ m : ℕ in atTop, max m₀ j + 1 ≤ m :=
    Filter.eventually_ge_atTop (max m₀ j + 1)
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hδ_lt1_ev.and hm_ge_ev)
  have hbound_m : ∀ m ≥ m₁,
      ProbabilityTheory.rademacherMeasure.real (badMultiplicityEvent r j γ) ≤
        (K : ℝ) * (4 * Real.sqrt (Real.log 4 / Real.log (1 / δ m))) := by
    intro m hm
    obtain ⟨hδ_lt1, hm_ge⟩ := hm₁ m hm
    have hm_m₀ : m₀ ≤ m := by omega
    have hjm : j ≤ m := by omega
    have hm_pos : 0 < m := by omega
    have hδ_pos : 0 < δ m := by
      dsimp [δ]
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hm_pos
      positivity
    let S_m : Finset ℕ := Finset.range (m + 1)
    let extP : (S_m → Bool) → (ℕ → Bool) := fun p k ↦
      if hk : k ∈ S_m then p ⟨k, hk⟩ else false
    have hpoly_eq : ∀ (p : S_m → Bool) (c : ℕ → Bool),
        S_m.restrict c = p → littlewoodPolyEval m c = littlewoodPolyEval m (extP p) := by
      intro p c hcp
      funext z
      rw [littlewoodPolyEval_apply, littlewoodPolyEval_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ∈ S_m := hk
      have hck : c k = p ⟨k, hk'⟩ := by
        simpa using congrFun hcp ⟨k, hk'⟩
      simp [extP, hk', hck]
    choose Zf hZf_mem hZf_card using
      fun p : S_m → Bool ↦ exists_finset_polyDeriv_roots (R₁ := R₁) hjm (extP p)
    let tailBall : (S_m → Bool) → ℂ → Set (ℕ → Bool) := fun p w ↦
      {c : ℕ → Bool |
        ‖tailDerivSeries m (j - 1) c w -
          (-iteratedDeriv (j - 1) (littlewoodPolyEval m (extP p)) w)‖ ≤ δ m * ‖w‖ ^ m}
    have hsub : badMultiplicityEvent r j γ ⊆
        ⋃ p ∈ (Finset.univ : Finset (S_m → Bool)),
          ⋃ w ∈ Zf p, ({c : ℕ → Bool | S_m.restrict c = p} ∩ tailBall p w) := by
      intro c hc
      let p : S_m → Bool := S_m.restrict c
      obtain ⟨w, hw_R₁, hw_q, hw_zero, hw_est⟩ := hm₀ m hm_m₀ c hc
      have hp_eq : littlewoodPolyEval m c = littlewoodPolyEval m (extP p) := hpoly_eq p c rfl
      have hw_Zf : w ∈ Zf p := by
        rw [hZf_mem p]
        exact ⟨hw_R₁, hw_q, by rwa [← hp_eq]⟩
      have hw_lt1 : ‖w‖ < 1 :=
        (by simpa [Metric.mem_closedBall] using hw_R₁ : ‖w‖ ≤ R₁).trans_lt hR₁_lt1
      have hsplit :=
        iteratedDeriv_littlewoodSeriesEval_eq_poly_add_tail (m := m) (l := j - 1) (by omega) c
          hw_lt1
      have heq_norm :
          tailDerivSeries m (j - 1) c w -
            (-iteratedDeriv (j - 1) (littlewoodPolyEval m (extP p)) w) =
            iteratedDeriv (j - 1) (littlewoodSeriesEval c) w := by
        rw [← hp_eq, hsplit]
        ring
      have hδw : C * (m : ℝ) ^ (2 * j) * ‖w‖ ^ (2 * m) ≤ δ m * ‖w‖ ^ m := by
        have hwR : ‖w‖ ≤ R₁ := by simpa [Metric.mem_closedBall] using hw_R₁
        have hpow : ‖w‖ ^ (2 * m) = ‖w‖ ^ m * ‖w‖ ^ m := by
          rw [← pow_add, Nat.two_mul]
        rw [hpow]
        dsimp [δ]
        calc
          C * (m : ℝ) ^ (2 * j) * (‖w‖ ^ m * ‖w‖ ^ m)
            = C * ((m : ℝ) ^ (2 * j) * ‖w‖ ^ m) * ‖w‖ ^ m := by ring
          _ ≤ C * ((m : ℝ) ^ (2 * j) * R₁ ^ m) * ‖w‖ ^ m := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR m)
                    (by positivity)) hC_pos.le) (by positivity)
      refine Set.mem_biUnion (Finset.mem_univ p) (Set.mem_biUnion hw_Zf ⟨rfl, ?_⟩)
      simp only [tailBall, Set.mem_ofPred_eq, heq_norm]
      exact hw_est.trans hδw
    let M_m : ℝ := 4 * Real.sqrt (Real.log 4 / Real.log (1 / δ m))
    have hM_m_nn : 0 ≤ M_m := by dsimp [M_m]; positivity
    have hcell_le : ∀ (p : S_m → Bool) (w : ℂ), w ∈ Zf p →
        ProbabilityTheory.rademacherMeasure.real
          ({c : ℕ → Bool | S_m.restrict c = p} ∩ tailBall p w) ≤
          (ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p} * M_m := by
      intro p w hw
      obtain ⟨hw_R₁, hw_q, _⟩ := (hZf_mem p w).mp hw
      have hw_lt1 : ‖w‖ < 1 :=
        (by simpa [Metric.mem_closedBall] using hw_R₁ : ‖w‖ ≤ R₁).trans_lt hR₁_lt1
      have hw_ne0 : w ≠ 0 := by
        intro h0
        simp only [h0, norm_zero] at hw_q
        linarith
      have hBm : MeasurableSet (tailBall p w) :=
        measurableSet_le
          (((measurable_tailDerivSeries m (j - 1) hw_lt1).sub measurable_const).norm)
          measurable_const
      have hB_tail : ∀ c₁ c₂ : ℕ → Bool, (∀ k ∉ S_m, c₁ k = c₂ k) →
          (c₁ ∈ tailBall p w ↔ c₂ ∈ tailBall p w) := by
        intro c₁ c₂ hc
        have htail_eq : tailDerivSeries m (j - 1) c₁ w = tailDerivSeries m (j - 1) c₂ w := by
          rw [tailDerivSeries, tailDerivSeries]
          refine tsum_congr fun k ↦ ?_
          have hk_out : k + (m + 1) ∉ S_m := by
            simp only [S_m, Finset.mem_range]
            omega
          rw [hc (k + (m + 1)) hk_out]
        simp [tailBall, htail_eq]
      rw [measureReal_prefix_inter_tail_eq m p hBm hB_tail]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have hlo := rademacherMeasure_tailDerivSeries_ball_le m (j - 1) hδ_pos hδ_lt1 hw_ne0 hw_lt1
        (Z := fun _ ↦ -iteratedDeriv (j - 1) (littlewoodPolyEval m (extP p)) w)
        measurable_const (fun _ _ _ ↦ rfl)
      refine hlo.trans ?_
      dsimp only [M_m]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      have hlog_δ : 0 < Real.log (1 / δ m) :=
        Real.log_pos ((one_lt_div hδ_pos).mpr hδ_lt1)
      refine div_le_div_of_nonneg_right ?_ hlog_δ.le
      refine Real.log_le_log (div_pos zero_lt_one (by linarith)) ?_
      have hw_pos : 0 < ‖w‖ := by linarith
      rw [div_le_iff₀ hw_pos]
      linarith
    calc
      ProbabilityTheory.rademacherMeasure.real (badMultiplicityEvent r j γ)
        ≤ ProbabilityTheory.rademacherMeasure.real
            (⋃ p ∈ (Finset.univ : Finset (S_m → Bool)),
              ⋃ w ∈ Zf p, ({c : ℕ → Bool | S_m.restrict c = p} ∩ tailBall p w)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ p ∈ (Finset.univ : Finset (S_m → Bool)),
            ProbabilityTheory.rademacherMeasure.real
              (⋃ w ∈ Zf p, ({c : ℕ → Bool | S_m.restrict c = p} ∩ tailBall p w)) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ (Finset.univ : Finset (S_m → Bool)),
            ∑ w ∈ Zf p,
              ProbabilityTheory.rademacherMeasure.real
                ({c : ℕ → Bool | S_m.restrict c = p} ∩ tailBall p w) :=
          Finset.sum_le_sum fun p _ ↦ measureReal_biUnion_finset_le (Zf p) _
      _ ≤ ∑ p ∈ (Finset.univ : Finset (S_m → Bool)),
            ∑ _w ∈ Zf p, (ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p} * M_m :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun w hw ↦ hcell_le p w hw
      _ ≤ ∑ p ∈ (Finset.univ : Finset (S_m → Bool)),
            (ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p} * ((K : ℝ) * M_m) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcardK : ((Zf p).card : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast (hZf_card p).trans (hK_poly hjm (extP p)).2
          calc
            ((Zf p).card : ℝ) *
                ((ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p} * M_m)
              = (ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p} *
                  (((Zf p).card : ℝ) * M_m) := by ring
            _ ≤ (ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p} * ((K : ℝ) * M_m) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardK hM_m_nn)
                  measureReal_nonneg
      _ = (∑ p ∈ (Finset.univ : Finset (S_m → Bool)),
            (ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p}) * ((K : ℝ) * M_m) :=
          (Finset.sum_mul _ _ _).symm
      _ = (K : ℝ) * M_m := by
          have hprob_sum :
              (∑ p ∈ (Finset.univ : Finset (S_m → Bool)),
                (ProbabilityTheory.uniformBoolCubeMeasure S_m).real {p}) = 1 := by
            have huniv :
                (ProbabilityTheory.uniformBoolCubeMeasure S_m).real Set.univ = 1 := by
              simp [measureReal_def]
            rw [← huniv]
            have hpart : (Set.univ : Set (S_m → Bool)) =
                ⋃ p ∈ (Finset.univ : Finset (S_m → Bool)), ({p} : Set (S_m → Bool)) := by
              ext p; simp
            conv_rhs => rw [hpart]
            exact (measureReal_biUnion_finset
              (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
              (fun p _ ↦ measurableSet_singleton p)
              (fun _ _ ↦ measure_ne_top _ _)).symm
          rw [hprob_sum, one_mul]
  have hRHS_tendsto :
      Tendsto (fun m : ℕ ↦ (K : ℝ) * (4 * Real.sqrt (Real.log 4 / Real.log (1 / δ m))))
        atTop (𝓝 0) := by
    have hδ_pos_ev : ∀ᶠ m : ℕ in atTop, (0 : ℝ) < δ m := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      dsimp [δ]
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
      positivity
    have hδ_nhdsGT : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hδ_tendsto, hδ_pos_ev⟩
    have hinv_atTop : Tendsto (fun m : ℕ ↦ 1 / δ m) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp hδ_nhdsGT).congr fun m ↦ (one_div (δ m)).symm
    have hlog_atTop : Tendsto (fun m : ℕ ↦ Real.log (1 / δ m)) atTop atTop :=
      (Real.tendsto_log_atTop.comp hinv_atTop).congr fun _ ↦ rfl
    have hdiv_zero : Tendsto (fun m : ℕ ↦ Real.log 4 / Real.log (1 / δ m)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have hsqrt_zero :
        Tendsto (fun m : ℕ ↦ Real.sqrt (Real.log 4 / Real.log (1 / δ m))) atTop (𝓝 0) :=
      ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hdiv_zero).congr fun _ ↦ rfl
    simpa using (hsqrt_zero.const_mul 4).const_mul (K : ℝ)
  have hreal_le_zero :
      ProbabilityTheory.rademacherMeasure.real (badMultiplicityEvent r j γ) ≤ 0 :=
    ge_of_tendsto hRHS_tendsto (Filter.eventually_atTop.mpr ⟨m₁, hbound_m⟩)
  have hreal_eq_zero :
      ProbabilityTheory.rademacherMeasure.real (badMultiplicityEvent r j γ) = 0 :=
    le_antisymm hreal_le_zero measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_eq_zero
  exact hreal_eq_zero.resolve_right (measure_ne_top _ _)

/-- For all $r < 1$, $j \ge 1$, and $\gamma > 0$, the bad-multiplicity event
$\mathcal{E}_{r, j}(\gamma)$ has Rademacher probability zero. -/
theorem prob_badMultiplicityEvent_eq_zero {r : ℝ} (hr1 : r < 1) {j : ℕ} (hj : 1 ≤ j)
    {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityTheory.rademacherMeasure (badMultiplicityEvent r j γ) = 0 := by
  let r' : ℝ := max r (3 / 4)
  have hrhalf : 1 / 2 < r' := lt_of_lt_of_le (by norm_num) (le_max_right r (3 / 4))
  have hr'1 : r' < 1 := max_lt hr1 (by norm_num)
  have hsub : badMultiplicityEvent r j γ ⊆ badMultiplicityEvent r' j γ := by
    rintro c ⟨z, hz, hzero, hderiv⟩
    exact ⟨z, Metric.closedBall_subset_closedBall (le_max_left r (3 / 4)) hz, hzero, hderiv⟩
  exact measure_mono_null hsub (prob_badMultiplicityEvent_eq_zero_of_gt_half hrhalf hr'1 hj hγ)

/-! ### 5. Proof of Theorem 2: Almost Sure Absence of Double Zeros and $\kappa$-Goodness -/

private lemma not_forall_iteratedDeriv_eq_zero_of_jensen {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {C : ℕ} (c : ℕ → Bool)
    (hC : (∑ᶠ w ∈ Metric.closedBall (0 : ℂ) r,
      analyticOrderNatAt (littlewoodSeriesEval c) w) ≤ C)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ¬ ∀ l ≤ C, iteratedDeriv l (littlewoodSeriesEval c) z = 0 := by
  classical
  intro hall
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  have hf_R : AnalyticOnNhd ℂ (littlewoodSeriesEval c) (Metric.closedBall (0 : ℂ) R) := by
    refine (analyticOnNhd_littlewoodSeriesEval c).mono ?_
    intro u hu
    simp only [Metric.mem_closedBall, dist_zero_right] at hu
    simp only [Metric.mem_ball, dist_zero_right]
    exact hu.trans_lt hR1
  have hf0_ne : littlewoodSeriesEval c 0 ≠ 0 := by
    rw [littlewoodSeriesEval_zero]
    intro h0
    have := norm_littlewoodSign (c 0)
    simp [h0] at this
  have htop : analyticOrderAt (littlewoodSeriesEval c) z ≠ ⊤ :=
    hf_R.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 R).isPreconnected
      (Metric.mem_closedBall_self hR0.le)
      (Metric.closedBall_subset_closedBall hrR.le hz)
      (by simp [(hf_R 0 (Metric.mem_closedBall_self hR0.le)).analyticOrderAt_eq_zero.mpr hf0_ne])
  have hfa : AnalyticAt ℂ (littlewoodSeriesEval c) z :=
    hf_R z (Metric.closedBall_subset_closedBall hrR.le hz)
  have hord_ge : ((C + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (littlewoodSeriesEval c) z := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfa]
    intro l hl
    exact hall l (Nat.lt_succ_iff.mp hl)
  rw [← Nat.cast_analyticOrderNatAt htop, Nat.cast_le] at hord_ge
  have hfin_zeros : {w ∈ Metric.closedBall (0 : ℂ) r | littlewoodSeriesEval c w = 0}.Finite :=
    hf_R.finite_setOf_mem_and_eq_zero_of_isCompact (convex_closedBall 0 R).isPreconnected
      (Metric.mem_closedBall_self hR0.le) hf0_ne (isCompact_closedBall 0 r)
      (Metric.closedBall_subset_closedBall hrR.le)
  have hsum_eq :
      (∑ᶠ w ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt (littlewoodSeriesEval c) w) =
        ∑ w ∈ hfin_zeros.toFinset, analyticOrderNatAt (littlewoodSeriesEval c) w := by
    refine finsum_mem_eq_sum_of_subset _ (fun w hw ↦ ?_) fun w hw ↦ ?_
    · exact hfin_zeros.mem_toFinset.mpr ⟨hw.1,
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hw.2)⟩
    · exact (hfin_zeros.mem_toFinset.mp (Finset.mem_coe.mp hw)).1
  have hz0 : littlewoodSeriesEval c z = 0 := by
    simpa [iteratedDeriv_zero] using hall 0 (Nat.zero_le C)
  have hsingle_le :
      analyticOrderNatAt (littlewoodSeriesEval c) z ≤
        ∑ᶠ w ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt (littlewoodSeriesEval c) w := by
    rw [hsum_eq]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hfin_zeros.mem_toFinset.mpr ⟨hz, hz0⟩)
  have := hord_ge.trans (hsingle_le.trans hC)
  omega

private lemma prob_doubleRoot_closedBall_eq_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ProbabilityTheory.rademacherMeasure
      {c : ℕ → Bool | ∃ z ∈ Metric.closedBall (0 : ℂ) r,
        littlewoodSeriesEval c z = 0 ∧ deriv (littlewoodSeriesEval c) z = 0} = 0 := by
  obtain ⟨C, hC_series, _⟩ := jensen_card_roots_deriv_le hr0 hr1 0
  let E₀ : ℕ → Set (ℕ → Bool) := fun j ↦
    {c : ℕ → Bool | ∃ z ∈ Metric.closedBall (0 : ℂ) r,
      (∀ l ≤ j, iteratedDeriv l (littlewoodSeriesEval c) z = 0) ∧
      iteratedDeriv (j + 1) (littlewoodSeriesEval c) z ≠ 0}
  have hE₀_null : ∀ j : ℕ, 1 ≤ j → ProbabilityTheory.rademacherMeasure (E₀ j) = 0 := by
    intro j hj
    have hsub : E₀ j ⊆ ⋃ n : ℕ, badMultiplicityEvent r j (1 / ((n : ℝ) + 1)) := by
      rintro c ⟨z, hz, hzero, hne⟩
      have hpos : 0 < ‖iteratedDeriv (j + 1) (littlewoodSeriesEval c) z‖ :=
        norm_pos_iff.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.mpr ⟨n, z, hz, hzero, hn⟩
    refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun n ↦ ?_)
    exact prob_badMultiplicityEvent_eq_zero hr1 hj (by positivity)
  have hsub_all :
      {c : ℕ → Bool | ∃ z ∈ Metric.closedBall (0 : ℂ) r,
        littlewoodSeriesEval c z = 0 ∧ deriv (littlewoodSeriesEval c) z = 0} ⊆
        ⋃ j ∈ Finset.Icc 1 C, E₀ j := by
    classical
    rintro c ⟨z, hz, hf0, hdf0⟩
    have hC_c : (∑ᶠ w ∈ Metric.closedBall (0 : ℂ) r,
        analyticOrderNatAt (littlewoodSeriesEval c) w) ≤ C := by
      simpa [iteratedDeriv_zero] using (hC_series c).2
    have hnot_all := not_forall_iteratedDeriv_eq_zero_of_jensen hr0 hr1 c hC_c hz
    push Not at hnot_all
    obtain ⟨m_wit, hm_leC, hm_ne⟩ := hnot_all
    have hex : ∃ m : ℕ, iteratedDeriv m (littlewoodSeriesEval c) z ≠ 0 := ⟨m_wit, hm_ne⟩
    let m_min : ℕ := Nat.find hex
    have hm_min_spec : iteratedDeriv m_min (littlewoodSeriesEval c) z ≠ 0 := Nat.find_spec hex
    have hm_min_le : m_min ≤ m_wit := Nat.find_min' hex hm_ne
    have hm_min_ge2 : 2 ≤ m_min := by
      by_contra hlt2
      have h01 : m_min = 0 ∨ m_min = 1 := by omega
      rcases h01 with h0 | h1
      · exact hm_min_spec (by simpa [h0, iteratedDeriv_zero] using hf0)
      · exact hm_min_spec (by simpa [h1, iteratedDeriv_one] using hdf0)
    let j : ℕ := m_min - 1
    have hj_mem : j ∈ Finset.Icc 1 C := by
      rw [Finset.mem_Icc]
      omega
    refine Set.mem_biUnion hj_mem ⟨z, hz, fun l hl ↦ ?_, ?_⟩
    · by_contra hne
      exact Nat.find_min hex (by omega : l < m_min) hne
    · simpa [show j + 1 = m_min by omega] using hm_min_spec
  refine measure_mono_null hsub_all ?_
  exact (measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr fun j hj ↦
    hE₀_null j (Finset.mem_Icc.mp hj).1

/-- Almost surely under `ProbabilityTheory.rademacherMeasure`, the random Littlewood series $F$ has
no multiple zeros in the open unit disk $\mathbb{D}$. -/
theorem ae_no_double_roots :
    ∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ¬ (littlewoodSeriesEval c z = 0 ∧ deriv (littlewoodSeriesEval c) z = 0) := by
  rw [ae_iff]
  let r_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hsub :
      {c : ℕ → Bool | ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ¬ (littlewoodSeriesEval c z = 0 ∧ deriv (littlewoodSeriesEval c) z = 0)} ⊆
        ⋃ n : ℕ, {c : ℕ → Bool | ∃ z ∈ Metric.closedBall (0 : ℂ) (r_seq n),
          littlewoodSeriesEval c z = 0 ∧ deriv (littlewoodSeriesEval c) z = 0} := by
    intro c hc
    push Not at hc
    obtain ⟨z, hz, hf0, hdf0⟩ := hc
    simp only [Metric.mem_ball, dist_zero_right] at hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < 1 - ‖z‖)
    refine Set.mem_iUnion.mpr ⟨n, z, ?_, hf0, hdf0⟩
    simp only [Metric.mem_closedBall, dist_zero_right, r_seq]
    have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun n ↦ ?_)
  have hr0 : 0 < r_seq n := by
    dsimp [r_seq]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr1 : r_seq n < 1 := by
    dsimp [r_seq]
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  exact prob_doubleRoot_closedBall_eq_zero hr0 hr1

/-- Almost surely under `ProbabilityTheory.rademacherMeasure`, for every compact subset
$K \subset \mathbb{D}$ there exists $\kappa > 0$ such that the random Littlewood series is
$\kappa$-good with respect to $K$. -/
theorem ae_forall_compact_exists_isKappaGood :
    ∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 → ∃ κ > 0, IsKappaGood K κ c := by
  refine ae_no_double_roots.mono fun c hc K hK hKD ↦ ?_
  classical
  have hf0_ne : littlewoodSeriesEval c 0 ≠ 0 := by
    rw [littlewoodSeriesEval_zero]
    intro h0
    have := norm_littlewoodSign (c 0)
    simp [h0] at this
  have hfin : {α ∈ K | littlewoodSeriesEval c α = 0}.Finite :=
    (analyticOnNhd_littlewoodSeriesEval c).finite_setOf_mem_and_eq_zero_of_isCompact
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hf0_ne hK hKD
  let S : Finset ℂ := hfin.toFinset
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS fun α ↦ ‖deriv (littlewoodSeriesEval c) α‖, ?_, ?_⟩
    · change 0 < _
      rw [Finset.lt_inf'_iff]
      intro α hα
      obtain ⟨hαK, hα0⟩ := hfin.mem_toFinset.mp hα
      have hne : deriv (littlewoodSeriesEval c) α ≠ 0 := fun hd0 ↦ hc α (hKD hαK) ⟨hα0, hd0⟩
      exact norm_pos_iff.mpr hne
    · intro α hαK hα0
      exact Finset.inf'_le _ (hfin.mem_toFinset.mpr ⟨hαK, hα0⟩)
  · refine ⟨1, zero_lt_one, fun α hαK hα0 ↦ ?_⟩
    exfalso
    exact hS ⟨α, hfin.mem_toFinset.mpr ⟨hαK, hα0⟩⟩

end Papers.arxiv_2606_25440

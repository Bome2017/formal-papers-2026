module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2605_14008.ProductLemma
public import Papers.arxiv_2605_14008.Process

/-!
# Tightness of the KDE Predictive Measure Sequence

This module formalizes Section 3.2 of Torey Hilbert,
*Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`), together with the
shared tree conditional-expectation and Markov tightness helpers used for both the KDE and
recursive predictive measure sequences.

## Main declarations

- `Papers.arxiv_2605_14008.condExp_mul_indicator_parentIdx`,
  `Papers.arxiv_2605_14008.condExp_norm_mul_indicator_parentIdx`: one-step conditional
  expectation identities for parent-selector indicator terms given $\mathcal{F}_n$.
- `Papers.arxiv_2605_14008.integrable_kdeBoundProcess`,
  `Papers.arxiv_2605_14008.integrable_recursiveBoundProcess`: integrability of the majorizing
  tree processes $U_n$ and $\tilde{U}_n$.
- `Papers.arxiv_2605_14008.kdeAvgBoundProcess`: the sample-average majorant
  $J_n = \frac{1}{n} \sum_{i=1}^n U_i$ from Section 3.2.
- `Papers.arxiv_2605_14008.kdeTightnessIncrement`: the step increment
  $c_n = \frac{1}{n+1} h_n \mathbb{E}[\|Y_1\|]$ from Section 3.2.
- `Papers.arxiv_2605_14008.kdeTightnessMartingale`: the non-negative martingale
  $S_n = J_n + \sum_{k=n}^\infty c_k$ from Section 3.2.
- `Papers.arxiv_2605_14008.condExp_kdeBoundProcess_succ`,
  `Papers.arxiv_2605_14008.condExp_kdeAvgBoundProcess_succ`,
  `Papers.arxiv_2605_14008.martingale_kdeTightnessMartingale`,
  `Papers.arxiv_2605_14008.ae_tendsto_kdeAvgBoundProcess`: martingale convergence of $S_n$ and
  almost-sure convergence of $J_n$ to an integrable non-negative limit $S$.
- `Papers.arxiv_2605_14008.measureReal_kdePredMeasure_norm_gt_le`,
  `Papers.arxiv_2605_14008.measureReal_kdePredMeasure_gt_threshold_le_two_mul_eps`,
  `Papers.arxiv_2605_14008.isTightMeasureSet_range_of_measureReal_norm_gt_le`: Markov tail
  bounds and general tightness criterion on proper normed spaces.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 3.2 (lines 180–194): `kdeAvgBoundProcess`, `kdeTightnessIncrement`,
    `kdeTightnessMartingale`, `condExp_kdeBoundProcess_succ`, `condExp_kdeAvgBoundProcess_succ`,
    `martingale_kdeTightnessMartingale`, `ae_tendsto_kdeAvgBoundProcess`,
    `measureReal_kdePredMeasure_norm_gt_le`,
    `measureReal_kdePredMeasure_gt_threshold_le_two_mul_eps`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2605_14008

/-! ### Section 1: Conditional Expectation Helpers for Tree Processes -/

section TreeCondExp

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [IsProbabilityMeasure P] [BorelSpace E] in
/-- If $Y_n$ has law $K$ under $P$ and $\int \|x\|\,dK < \infty$, then $\|Y_n\|$ is integrable
under $P$ with expectation $\int \|x\|\,dK$. -/
theorem integrable_norm_of_hasLaw {Z : Ω → E} {K : Measure E}
    (hZ_law : HasLaw Z K P) (hK_int : Integrable (fun x : E ↦ ‖x‖) K) :
    Integrable (fun ω ↦ ‖Z ω‖) P := by
  rw [← hZ_law.map_eq] at hK_int
  exact hK_int.comp_aemeasurable hZ_law.aemeasurable

omit [IsProbabilityMeasure P] in
theorem integral_norm_of_hasLaw {Z : Ω → E} {K : Measure E}
    (hZ_law : HasLaw Z K P) :
    ∫ ω, ‖Z ω‖ ∂P = ∫ x, ‖x‖ ∂K := by
  rw [← hZ_law.map_eq,
    integral_map hZ_law.aemeasurable (continuous_norm.aestronglyMeasurable)]

omit mΩ in
/-- Pointwise rewrite of an indicator of a sum as a product with the indicator of `1`. -/
private theorem indicator_add_eq_mul_indicator_one {s : Set Ω} (u v : Ω → ℝ) :
    s.indicator (fun ω ↦ u ω + v ω) =
      u * s.indicator (fun _ ↦ (1 : ℝ)) + v * s.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases hω : ω ∈ s <;> simp [hω]

omit [NormedAddCommGroup E] [BorelSpace E] in
/-- Conditional expectation of $U_j \cdot 1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}}$ given
$\mathcal{F}_n$: since $U_j$ is $\mathcal{F}_n$-measurable and $M_n$ is independent of
$\mathcal{F}_n$ with uniform law on $\{1, \ldots, n\}$,
$\mathbb{E}[U_j \cdot 1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}} \mid \mathcal{F}_n] =
\frac{1}{n} U_j$ almost surely. -/
theorem condExp_mul_indicator_parentIdx
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {U : Ω → ℝ} {n j : ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hj : j ∈ Icc 1 n) (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P)
    (hU_meas : StronglyMeasurable[processSigma Y M n] U) (hU_int : Integrable U P) :
    P[U * {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ)) |
        processSigma Y M n] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * U ω := by
  set I_j : Ω → ℝ := {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ))
  have hset_comap : MeasurableSet[MeasurableSpace.comap (M n) inferInstance]
      {ω' : Ω | parentIdx n (M n ω') = j} :=
    ⟨parentIdx n ⁻¹' {j}, measurable_of_countable (parentIdx n) (measurableSet_singleton j), rfl⟩
  have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
    (hM_meas n).comap_le _ hset_comap
  have hI_meas_comap : StronglyMeasurable[MeasurableSpace.comap (M n) inferInstance] I_j :=
    stronglyMeasurable_const.indicator hset_comap
  have hI_int : Integrable I_j P := (integrable_const (1 : ℝ)).indicator hset
  have hUI_eq : U * I_j = {ω' : Ω | parentIdx n (M n ω') = j}.indicator U := by
    ext ω
    by_cases hω : parentIdx n (M n ω) = j <;> simp [I_j, hω]
  have hUI_int : Integrable (U * I_j) P := by
    rw [hUI_eq]
    exact hU_int.indicator hset
  have hpull : P[U * I_j | processSigma Y M n] =ᵐ[P] U * P[I_j | processSigma Y M n] :=
    condExp_mul_of_stronglyMeasurable_left hU_meas hUI_int hI_int
  have hind : P[I_j | processSigma Y M n] =ᵐ[P] fun _ ↦ ∫ ω, I_j ω ∂P := by
    have : SigmaFinite (P.trim (processSigma_le hY_meas hM_meas n)) := by infer_instance
    exact condExp_indep_eq (hM_meas n).comap_le (processSigma_le hY_meas hM_meas n)
      hI_meas_comap (indep_M_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep n)
  filter_upwards [hpull, hind] with ω hω1 hω2
  simp only [Pi.mul_apply] at hω1
  rw [hω1, hω2, integral_indicator_parentIdx_eq (hM_meas n) hj hM_law, mul_comm]

/-- Conditional expectation of $(c \cdot \|Y_n\|) \cdot 1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}}$
given $\mathcal{F}_n$: since $(Y_n, M_n)$ is independent of $\mathcal{F}_n$ and $Y_n \perp M_n$,
$\mathbb{E}[(c \|Y_n\|) 1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}} \mid \mathcal{F}_n] =
\frac{1}{n} c \mathbb{E}[\|Y_1\|]$ almost surely. -/
theorem condExp_norm_mul_indicator_parentIdx
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {K : Measure E} {n j : ℕ} (c : ℝ)
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : HasLaw (Y n) K P)
    (hj : j ∈ Icc 1 n) (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P) :
    P[(fun ω ↦ c * ‖Y n ω‖) *
        {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ)) |
        processSigma Y M n] =ᵐ[P]
      fun _ ↦ (n : ℝ)⁻¹ * (c * ∫ x, ‖x‖ ∂K) := by
  set I_j : Ω → ℝ := {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ))
  have hmPair_le : MeasurableSpace.comap (fun ω ↦ (Y n ω, M n ω)) inferInstance ≤ mΩ :=
    ((hY_meas n).prodMk (hM_meas n)).comap_le
  have hprod_meas :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y n ω, M n ω)) inferInstance]
        ((fun ω ↦ c * ‖Y n ω‖) * I_j) := by
    let g : E × ℕ → ℝ :=
      fun p ↦ (c * ‖p.1‖) * (if parentIdx n p.2 = j then (1 : ℝ) else 0)
    have hg_meas : Measurable g :=
      (measurable_const.mul (measurable_norm.comp measurable_fst)).mul
        ((measurable_of_countable (fun m ↦ if parentIdx n m = j then (1 : ℝ) else 0)).comp
          measurable_snd)
    have hcomp_eq : ((fun ω ↦ c * ‖Y n ω‖) * I_j) = g ∘ (fun ω ↦ (Y n ω, M n ω)) := by
      ext ω
      simp [g, I_j, Set.indicator_apply]
    rw [hcomp_eq]
    exact hg_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hind : P[(fun ω ↦ c * ‖Y n ω‖) * I_j | processSigma Y M n] =ᵐ[P]
      fun _ ↦ ∫ ω, (c * ‖Y n ω‖) * I_j ω ∂P := by
    have : SigmaFinite (P.trim (processSigma_le hY_meas hM_meas n)) := by infer_instance
    exact condExp_indep_eq hmPair_le (processSigma_le hY_meas hM_meas n) hprod_meas
      (indep_pair_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep n)
  have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
    ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
  have h_indep_YM : IndepFun (fun ω ↦ c * ‖Y n ω‖) I_j P := by
    have h1 : Measurable (fun y : E ↦ c * ‖y‖) :=
      (measurable_const.mul measurable_norm)
    have h2 : Measurable (fun m : ℕ ↦ if parentIdx n m = j then (1 : ℝ) else 0) :=
      measurable_of_countable _
    have hI_comp : I_j = (fun m : ℕ ↦ if parentIdx n m = j then (1 : ℝ) else 0) ∘ M n := by
      ext ω
      simp [I_j, Set.indicator_apply]
    rw [hI_comp]
    exact (indepFun_Y_M_at hYM_indep n).comp h1 h2
  have hint_eq : ∫ ω, (c * ‖Y n ω‖) * I_j ω ∂P =
      (n : ℝ)⁻¹ * (c * ∫ x, ‖x‖ ∂K) := by
    rw [h_indep_YM.integral_fun_mul_eq_mul_integral
      (((measurable_norm.comp (hY_meas n)).stronglyMeasurable.const_mul c).aestronglyMeasurable)
      ((stronglyMeasurable_const.indicator hset).aestronglyMeasurable),
      integral_const_mul, integral_norm_of_hasLaw hY_law,
      integral_indicator_parentIdx_eq (hM_meas n) hj hM_law, mul_comm]
  filter_upwards [hind] with ω hω
  rw [hω, hint_eq]

omit [IsProbabilityMeasure P] [BorelSpace E] in
/-- Integrability of `kdeBoundProcess h Y M n` for every $n \in \mathbb{N}$. -/
theorem integrable_kdeBoundProcess
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hM_meas : ∀ k, Measurable (M k))
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) (n : ℕ) :
    Integrable (kdeBoundProcess h Y M n) P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [show kdeBoundProcess h Y M 0 = 0 by ext; simp]
      exact integrable_zero _ _ _
    rcases m with _ | m
    · rw [show kdeBoundProcess h Y M 1 = 0 by ext; simp]
      exact integrable_zero _ _ _
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hfun : kdeBoundProcess h Y M (m + 1 + 1) =
        fun ω ↦ ∑ j ∈ Icc 1 (m + 1),
          {ω' : Ω | parentIdx (m + 1) (M (m + 1) ω') = j}.indicator
            (fun ω' ↦ kdeBoundProcess h Y M j ω' + h (m + 1) * ‖Y (m + 1) ω'‖) ω := by
      funext ω
      simp_rw [kdeBoundProcess_def]
      exact treeProcess_succ_eq_sum_indicator (fun r _ ↦ h r) (fun r ω' ↦ ‖Y r ω'‖) M hm1 ω
    rw [hfun]
    refine integrable_finsetSum (Icc 1 (m + 1)) fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := (mem_Icc.mp hj).2
    have hset : MeasurableSet {ω' : Ω | parentIdx (m + 1) (M (m + 1) ω') = j} :=
      ((measurable_of_countable (parentIdx (m + 1))).comp (hM_meas (m + 1)))
        (measurableSet_singleton j)
    have hW_int : Integrable (fun ω' ↦ h (m + 1) * ‖Y (m + 1) ω'‖) P :=
      (integrable_norm_of_hasLaw (hY_law (m + 1) hm1) hK_int).const_mul (h (m + 1))
    exact ((ih j (Nat.lt_succ_of_le hj_le)).add hW_int).indicator hset

omit [IsProbabilityMeasure P] [BorelSpace E] in
/-- Integrability of `recursiveBoundProcess h Y M n` for every $n \in \mathbb{N}$. -/
theorem integrable_recursiveBoundProcess
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hM_meas : ∀ k, Measurable (M k))
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) (n : ℕ) :
    Integrable (recursiveBoundProcess h Y M n) P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [show recursiveBoundProcess h Y M 0 = 0 by ext; simp]
      exact integrable_zero _ _ _
    rcases m with _ | m
    · rw [show recursiveBoundProcess h Y M 1 = 0 by ext; simp]
      exact integrable_zero _ _ _
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hfun : recursiveBoundProcess h Y M (m + 1 + 1) =
        fun ω ↦ ∑ j ∈ Icc 1 (m + 1),
          {ω' : Ω | parentIdx (m + 1) (M (m + 1) ω') = j}.indicator
            (fun ω' ↦ recursiveBoundProcess h Y M j ω' + h j * ‖Y (m + 1) ω'‖) ω := by
      funext ω
      simp_rw [recursiveBoundProcess_def]
      exact treeProcess_succ_eq_sum_indicator (fun _ p ↦ h p) (fun r ω' ↦ ‖Y r ω'‖) M hm1 ω
    rw [hfun]
    refine integrable_finsetSum (Icc 1 (m + 1)) fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := (mem_Icc.mp hj).2
    have hset : MeasurableSet {ω' : Ω | parentIdx (m + 1) (M (m + 1) ω') = j} :=
      ((measurable_of_countable (parentIdx (m + 1))).comp (hM_meas (m + 1)))
        (measurableSet_singleton j)
    have hW_int : Integrable (fun ω' ↦ h j * ‖Y (m + 1) ω'‖) P :=
      (integrable_norm_of_hasLaw (hY_law (m + 1) hm1) hK_int).const_mul (h j)
    exact ((ih j (Nat.lt_succ_of_le hj_le)).add hW_int).indicator hset

end TreeCondExp

/-! ### Section 2: Tightness for the KDE Process (Paper Section 3.2) -/

section KdeTightnessDefs

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- Sample average $J_n(\omega) = \frac{1}{n} \sum_{i=1}^n U_i(\omega)$ of the KDE majorizing
process $U_{1:\infty}$ from Section 3.2 (line 180), with $J_0(\omega) = 0$. -/
noncomputable def kdeAvgBoundProcess (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, kdeBoundProcess h Y M i ω

theorem kdeAvgBoundProcess_def (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    kdeAvgBoundProcess h Y M n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, kdeBoundProcess h Y M i ω := by
  rfl

@[simp]
theorem kdeAvgBoundProcess_zero (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    kdeAvgBoundProcess h Y M 0 ω = 0 := by
  simp [kdeAvgBoundProcess]

@[simp]
theorem kdeAvgBoundProcess_one (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    kdeAvgBoundProcess h Y M 1 ω = 0 := by
  simp [kdeAvgBoundProcess]

theorem kdeAvgBoundProcess_nonneg {h : ℕ → ℝ} (hh : ∀ n, 1 ≤ n → 0 ≤ h n)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ kdeAvgBoundProcess h Y M n ω := by
  rw [kdeAvgBoundProcess_def]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun i _ ↦ kdeBoundProcess_nonneg hh Y M i ω)

/-- One-step algebraic recurrence
$J_{n+1} = \frac{n}{n+1} J_n + \frac{1}{n+1} U_{n+1}$ for $n \ge 1$ (Section 3.2, line 183). -/
theorem kdeAvgBoundProcess_succ (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    kdeAvgBoundProcess h Y M (n + 1) ω =
      ((n : ℝ) / ((n : ℝ) + 1)) * kdeAvgBoundProcess h Y M n ω +
        ((n : ℝ) + 1)⁻¹ * kdeBoundProcess h Y M (n + 1) ω := by
  have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hnotmem : n + 1 ∉ Icc 1 n := by simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [kdeAvgBoundProcess_def, Nat.cast_add, Nat.cast_one]
  rw [hIcc, sum_insert hnotmem]
  set S : ℝ := ∑ i ∈ Icc 1 n, kdeBoundProcess h Y M i ω
  field_simp [hn_ne, hn1_ne]
  ring

/-- The deterministic step increment $c_n = \frac{1}{n+1} h_n \mathbb{E}[\|Y_1\|]$ for $n \ge 1$
(and $c_0 = 0$) from Section 3.2 (line 185). -/
noncomputable def kdeTightnessIncrement [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ) + 1)⁻¹ * (h n * ∫ x, ‖x‖ ∂K)

@[simp]
theorem kdeTightnessIncrement_zero [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ) :
    kdeTightnessIncrement K h 0 = 0 := by
  rfl

theorem kdeTightnessIncrement_of_one_le [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    kdeTightnessIncrement K h n = ((n : ℝ) + 1)⁻¹ * (h n * ∫ x, ‖x‖ ∂K) :=
  ite_eq_right_iff.mpr fun h0 ↦ by omega

theorem kdeTightnessIncrement_nonneg [MeasurableSpace E] (K : Measure E) {h : ℕ → ℝ}
    (hh : ∀ n, 1 ≤ n → 0 ≤ h n) (n : ℕ) :
    0 ≤ kdeTightnessIncrement K h n := by
  rcases n with _ | n
  · simp
  · rw [kdeTightnessIncrement_of_one_le K h (Nat.succ_le_succ (Nat.zero_le n))]
    have h1 : 0 ≤ h (n + 1) := hh (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have h2 : 0 ≤ ∫ x, ‖x‖ ∂K := integral_nonneg fun _ ↦ norm_nonneg _
    positivity

/-- Summability of $c_n = \frac{1}{n+1} h_n \mathbb{E}[\|Y_1\|]$ under $\sum_n h_n / n < \infty$
(Section 3.2, line 185). -/
theorem summable_kdeTightnessIncrement [MeasurableSpace E] (K : Measure E) {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ))) :
    Summable (kdeTightnessIncrement K h) := by
  have hEW : 0 ≤ ∫ x, ‖x‖ ∂K := integral_nonneg fun _ ↦ norm_nonneg _
  refine Summable.of_nonneg_of_le (fun n ↦ kdeTightnessIncrement_nonneg K hh_nonneg n)
    (fun n ↦ ?_) (hh_sum.mul_right (∫ x, ‖x‖ ∂K))
  rcases n with _ | n
  · simp
  · have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [kdeTightnessIncrement_of_one_le K h hn1]
    have hinv : ((n + 1 : ℕ) : ℝ) + 1 ≥ ((n + 1 : ℕ) : ℝ) := by linarith
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc (((n + 1 : ℕ) : ℝ) + 1)⁻¹ * (h (n + 1) * ∫ x, ‖x‖ ∂K)
        ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * (h (n + 1) * ∫ x, ‖x‖ ∂K) := by
          gcongr
          exact mul_nonneg (hh_nonneg (n + 1) hn1) hEW
      _ = (h (n + 1) / ((n + 1 : ℕ) : ℝ)) * ∫ x, ‖x‖ ∂K := by ring

/-- The non-negative martingale $S_n(\omega) = J_n(\omega) + \sum_{k=n}^\infty c_k$ from
Section 3.2 (line 185). -/
noncomputable def kdeTightnessMartingale [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  kdeAvgBoundProcess h Y M n ω + ∑' k : ℕ, kdeTightnessIncrement K h (k + n)

theorem kdeTightnessMartingale_def [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    kdeTightnessMartingale K h Y M n ω =
      kdeAvgBoundProcess h Y M n ω + ∑' k : ℕ, kdeTightnessIncrement K h (k + n) := by
  rfl

theorem kdeTightnessMartingale_nonneg [MeasurableSpace E] (K : Measure E) {h : ℕ → ℝ}
    (hh : ∀ n, 1 ≤ n → 0 ≤ h n) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ kdeTightnessMartingale K h Y M n ω :=
  add_nonneg (kdeAvgBoundProcess_nonneg hh Y M n ω)
    (tsum_nonneg fun k ↦ kdeTightnessIncrement_nonneg K hh (k + n))

/-- For any summable series $f : \mathbb{N} \to \mathbb{R}$, the tail sum
$\sum_{k=0}^\infty f(k + n)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, f (k + n)) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ ∑' k : ℕ, f (k + n)) =
      fun n : ℕ ↦ (∑' k : ℕ, f k) - ∑ i ∈ Finset.range n, f i := by
    ext n
    linarith [hf.sum_add_tsum_nat_add n]
  rw [heq, ← sub_self (∑' k : ℕ, f k)]
  exact tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat

/-- The tail series $\sum_{k=n}^\infty c_k$ tends to $0$ as $n \to \infty$ (Section 3.2,
line 189). -/
theorem tendsto_tsum_kdeTightnessIncrement_zero [MeasurableSpace E] (K : Measure E) {h : ℕ → ℝ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, kdeTightnessIncrement K h (k + n)) atTop (𝓝 0) :=
  tendsto_tsum_nat_add_zero (summable_kdeTightnessIncrement K hh_nonneg hh_sum)

end KdeTightnessDefs

section KdeTightness

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit mΩ in
theorem stronglyMeasurable_kdeAvgBoundProcess_processSigma
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (kdeAvgBoundProcess h Y M k) := by
  let _ : MeasurableSpace Ω := processSigma Y M n
  unfold kdeAvgBoundProcess
  refine stronglyMeasurable_const.mul
    (Finset.stronglyMeasurable_fun_sum (Icc 1 k) fun i hi ↦ ?_)
  exact stronglyMeasurable_kdeBoundProcess_processSigma h Y M
    ((mem_Icc.mp hi).2.trans hkn)

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem integrable_kdeAvgBoundProcess
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hM_meas : ∀ k, Measurable (M k))
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) (n : ℕ) :
    Integrable (kdeAvgBoundProcess h Y M n) P := by
  unfold kdeAvgBoundProcess
  exact (integrable_finsetSum (Icc 1 n) fun i _ ↦
    integrable_kdeBoundProcess h hM_meas hY_law hK_int i).const_mul _

/-- Conditional expectation of $U_{n+1}$ given $\mathcal{F}_n$ (Section 3.2, line 182):
$\mathbb{E}[U_{n+1} \mid \mathcal{F}_n] = J_n + h_n \mathbb{E}[\|Y_1\|]$ almost surely for
$n \ge 1$. -/
theorem condExp_kdeBoundProcess_succ
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) {n : ℕ} (hn : 1 ≤ n) :
    P[kdeBoundProcess h Y M (n + 1) | processSigma Y M n] =ᵐ[P]
      fun ω ↦ kdeAvgBoundProcess h Y M n ω + h n * ∫ x, ‖x‖ ∂K := by
  set I : ℕ → Ω → ℝ := fun j ↦
    {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ))
  have hfun : kdeBoundProcess h Y M (n + 1) =
      ∑ j ∈ Icc 1 n, (kdeBoundProcess h Y M j * I j + (fun ω ↦ h n * ‖Y n ω‖) * I j) := by
    ext ω
    rw [kdeBoundProcess_def,
      treeProcess_succ_eq_sum_indicator (fun r _ ↦ h r) (fun r ω' ↦ ‖Y r ω'‖) M hn ω,
      Finset.sum_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    have hsplit := congrFun (indicator_add_eq_mul_indicator_one
      (s := {ω' : Ω | parentIdx n (M n ω') = j})
      (kdeBoundProcess h Y M j) (fun ω' ↦ h n * ‖Y n ω'‖)) ω
    simpa [kdeBoundProcess_def, I] using hsplit
  have hint_term : ∀ j ∈ Icc 1 n,
      Integrable (kdeBoundProcess h Y M j * I j + (fun ω ↦ h n * ‖Y n ω‖) * I j) P := by
    intro j _
    have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
      ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
    have heq : kdeBoundProcess h Y M j * I j + (fun ω ↦ h n * ‖Y n ω‖) * I j =
        {ω' : Ω | parentIdx n (M n ω') = j}.indicator
          (fun ω' ↦ kdeBoundProcess h Y M j ω' + h n * ‖Y n ω'‖) :=
      (indicator_add_eq_mul_indicator_one _ _).symm
    rw [heq]
    exact ((integrable_kdeBoundProcess h hM_meas hY_law hK_int j).add
      ((integrable_norm_of_hasLaw (hY_law n hn) hK_int).const_mul (h n))).indicator hset
  rw [hfun]
  refine (condExp_finsetSum hint_term (processSigma Y M n)).trans ?_
  have hterm_ae : ∀ j ∈ Icc 1 n,
      P[kdeBoundProcess h Y M j * I j + (fun ω ↦ h n * ‖Y n ω‖) * I j | processSigma Y M n] =ᵐ[P]
        fun ω ↦ (n : ℝ)⁻¹ * kdeBoundProcess h Y M j ω +
          (n : ℝ)⁻¹ * (h n * ∫ x, ‖x‖ ∂K) := by
    intro j hj
    have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
      ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
    have hint1 : Integrable (kdeBoundProcess h Y M j * I j) P := by
      have heq : kdeBoundProcess h Y M j * I j =
          {ω' : Ω | parentIdx n (M n ω') = j}.indicator (kdeBoundProcess h Y M j) := by
        ext ω; by_cases hω : parentIdx n (M n ω) = j <;> simp [I, hω]
      rw [heq]
      exact (integrable_kdeBoundProcess h hM_meas hY_law hK_int j).indicator hset
    have hint2 : Integrable ((fun ω ↦ h n * ‖Y n ω‖) * I j) P := by
      have heq : (fun ω ↦ h n * ‖Y n ω‖) * I j =
          {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun ω ↦ h n * ‖Y n ω‖) := by
        ext ω; by_cases hω : parentIdx n (M n ω) = j <;> simp [I, hω]
      rw [heq]
      exact ((integrable_norm_of_hasLaw (hY_law n hn) hK_int).const_mul (h n)).indicator hset
    have h1 := condExp_mul_indicator_parentIdx hY_meas hM_meas hY_indep hM_indep hYM_indep
      hj (hM_law n hn)
      (stronglyMeasurable_kdeBoundProcess_processSigma h Y M (mem_Icc.mp hj).2)
      (integrable_kdeBoundProcess h hM_meas hY_law hK_int j)
    have h2 := condExp_norm_mul_indicator_parentIdx (h n) hY_meas hM_meas hY_indep hM_indep
      hYM_indep (hY_law n hn) hj (hM_law n hn)
    exact (condExp_add hint1 hint2 (processSigma Y M n)).trans (h1.add h2)
  have hsum_ae :
      (∑ j ∈ Icc 1 n,
        P[kdeBoundProcess h Y M j * I j + (fun ω ↦ h n * ‖Y n ω‖) * I j |
          processSigma Y M n]) =ᵐ[P]
      fun ω ↦ ∑ j ∈ Icc 1 n,
        ((n : ℝ)⁻¹ * kdeBoundProcess h Y M j ω + (n : ℝ)⁻¹ * (h n * ∫ x, ‖x‖ ∂K)) := by
    have hterm_all : ∀ᵐ ω ∂P, ∀ j ∈ Icc 1 n,
        P[kdeBoundProcess h Y M j * I j + (fun ω ↦ h n * ‖Y n ω‖) * I j |
          processSigma Y M n] ω =
        (n : ℝ)⁻¹ * kdeBoundProcess h Y M j ω + (n : ℝ)⁻¹ * (h n * ∫ x, ‖x‖ ∂K) :=
      (ae_ball_iff (Finset.countable_toSet (Icc 1 n))).mpr hterm_ae
    filter_upwards [hterm_all] with ω hω
    rw [Finset.sum_apply]
    exact sum_congr rfl fun j hj ↦ hω j hj
  filter_upwards [hsum_ae] with ω hω
  rw [hω, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← kdeAvgBoundProcess_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

/-- Conditional expectation of $J_{n+1}$ given $\mathcal{F}_n$ (Section 3.2, line 183):
$\mathbb{E}[J_{n+1} \mid \mathcal{F}_n] = J_n + c_n$ almost surely for all $n \in \mathbb{N}$. -/
theorem condExp_kdeAvgBoundProcess_succ
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) (n : ℕ) :
    P[kdeAvgBoundProcess h Y M (n + 1) | processSigma Y M n] =ᵐ[P]
      fun ω ↦ kdeAvgBoundProcess h Y M n ω + kdeTightnessIncrement K h n := by
  rcases n with _ | n
  · have hzero : kdeAvgBoundProcess h Y M 1 = 0 := by ext ω; simp
    rw [hzero, condExp_zero]
    exact ae_of_all _ fun ω ↦ by simp
  · have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hrec : kdeAvgBoundProcess h Y M (n + 1 + 1) =
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) • kdeAvgBoundProcess h Y M (n + 1) +
          ((((n + 1 : ℕ) : ℝ) + 1)⁻¹) • kdeBoundProcess h Y M (n + 1 + 1) := by
      ext ω
      exact kdeAvgBoundProcess_succ h Y M hn1 ω
    have hJ_int : Integrable (kdeAvgBoundProcess h Y M (n + 1)) P :=
      integrable_kdeAvgBoundProcess h hM_meas hY_law hK_int (n + 1)
    have hU_int : Integrable (kdeBoundProcess h Y M (n + 1 + 1)) P :=
      integrable_kdeBoundProcess h hM_meas hY_law hK_int (n + 1 + 1)
    have hJ_cond : P[kdeAvgBoundProcess h Y M (n + 1) | processSigma Y M (n + 1)] =
        kdeAvgBoundProcess h Y M (n + 1) :=
      condExp_of_stronglyMeasurable (processSigma_le hY_meas hM_meas (n + 1))
        (stronglyMeasurable_kdeAvgBoundProcess_processSigma h Y M le_rfl) hJ_int
    rw [hrec]
    refine (condExp_add (hJ_int.smul _) (hU_int.smul _) _).trans ?_
    filter_upwards [condExp_smul (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))
        (kdeAvgBoundProcess h Y M (n + 1)) (processSigma Y M (n + 1)),
      condExp_smul ((((n + 1 : ℕ) : ℝ) + 1)⁻¹)
        (kdeBoundProcess h Y M (n + 1 + 1)) (processSigma Y M (n + 1)),
      condExp_kdeBoundProcess_succ h hY_meas hM_meas hY_indep hM_indep hYM_indep
        hY_law hM_law hK_int hn1] with ω hω1 hω2 hω3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω1 hω2 ⊢
    rw [hω1, hω2, hJ_cond, hω3, kdeTightnessIncrement_of_one_le K h hn1]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1_ne]
    ring

/-- The sequence $S_n = J_n + \sum_{k=n}^\infty c_k$ is a martingale with respect to
$\mathcal{F}_n$ (Section 3.2, lines 187–189). -/
theorem martingale_kdeTightnessMartingale
    {K : Measure E} {h : ℕ → ℝ} {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)))
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) :
    Martingale (kdeTightnessMartingale K h Y M) (processFiltration hY_meas hM_meas) P := by
  have hsum_c : Summable (kdeTightnessIncrement K h) :=
    summable_kdeTightnessIncrement K hh_nonneg hh_sum
  have hadp : StronglyAdapted (processFiltration hY_meas hM_meas)
      (kdeTightnessMartingale K h Y M) := fun n ↦
    (stronglyMeasurable_kdeAvgBoundProcess_processSigma h Y M le_rfl).add_const _
  have hint : ∀ n, Integrable (kdeTightnessMartingale K h Y M n) P := fun n ↦
    (integrable_kdeAvgBoundProcess h hM_meas hY_law hK_int n).add
      (integrable_const _)
  refine martingale_nat hadp hint fun n ↦ ?_
  have hsum_shift : Summable (fun k : ℕ ↦ kdeTightnessIncrement K h (k + n)) :=
    hsum_c.comp_injective (add_left_injective n)
  have htail : ∑' k : ℕ, kdeTightnessIncrement K h (k + n) =
      kdeTightnessIncrement K h n + ∑' k : ℕ, kdeTightnessIncrement K h (k + (n + 1)) := by
    rw [hsum_shift.tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    exact tsum_congr fun k ↦ by ring_nf
  have hcond_const :
      P[fun _ : Ω ↦ ∑' k : ℕ, kdeTightnessIncrement K h (k + (n + 1)) |
        processSigma Y M n] =
      fun _ : Ω ↦ ∑' k : ℕ, kdeTightnessIncrement K h (k + (n + 1)) :=
    condExp_const (processSigma_le hY_meas hM_meas n) _
  have hcond_add := condExp_add
    (integrable_kdeAvgBoundProcess h hM_meas hY_law hK_int (n + 1))
    (integrable_const (∑' k : ℕ, kdeTightnessIncrement K h (k + (n + 1))))
    (processSigma Y M n)
  filter_upwards [hcond_add,
    condExp_kdeAvgBoundProcess_succ h hY_meas hM_meas hY_indep hM_indep hYM_indep
      hY_law hM_law hK_int n] with ω hω1 hω2
  change kdeAvgBoundProcess h Y M n ω + ∑' k : ℕ, kdeTightnessIncrement K h (k + n) =
    P[kdeAvgBoundProcess h Y M (n + 1) +
        (fun _ ↦ ∑' k : ℕ, kdeTightnessIncrement K h (k + (n + 1))) |
      processSigma Y M n] ω
  rw [hω1, Pi.add_apply, hω2, hcond_const, htail, add_assoc]

/-- Almost-sure convergence of $S_n$ and $J_n$ to the same non-negative finite limit $S(\omega)$
(Section 3.2, line 189). -/
theorem ae_tendsto_kdeAvgBoundProcess
    {K : Measure E} {h : ℕ → ℝ} {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)))
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K) :
    ∀ᵐ ω ∂P, ∃ S : ℝ, 0 ≤ S ∧
      Tendsto (fun n ↦ kdeTightnessMartingale K h Y M n ω) atTop (𝓝 S) ∧
      Tendsto (fun n ↦ kdeAvgBoundProcess h Y M n ω) atTop (𝓝 S) := by
  have hmart := martingale_kdeTightnessMartingale hh_nonneg hh_sum hY_meas hM_meas
    hY_indep hM_indep hYM_indep hY_law hM_law hK_int
  set c0 : ℝ := ∑' k : ℕ, kdeTightnessIncrement K h k
  have hbdd : ∀ n : ℕ,
      eLpNorm (kdeTightnessMartingale K h Y M n) 1 P ≤ (Real.toNNReal c0 : ℝ≥0∞) := by
    intro n
    have hint_n : Integrable (kdeTightnessMartingale K h Y M n) P := hmart.integrable n
    have hnonneg_n : ∀ ω, 0 ≤ kdeTightnessMartingale K h Y M n ω :=
      kdeTightnessMartingale_nonneg K hh_nonneg Y M n
    have heq_int : ∫ ω, kdeTightnessMartingale K h Y M n ω ∂P = c0 := by
      have hset_eq := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
      simp only [Measure.restrict_univ] at hset_eq
      rw [← hset_eq]
      simp [kdeTightnessMartingale, c0]
    rw [eLpNorm_one_eq_lintegral_eNorm hint_n.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_n]
    have hnorm_eq : (fun ω ↦ ‖kdeTightnessMartingale K h Y M n ω‖) =
        kdeTightnessMartingale K h Y M n := by
      ext ω
      exact Real.norm_of_nonneg (hnonneg_n ω)
    rw [hnorm_eq, heq_int]
    rfl
  have hae := hmart.submartingale.ae_tendsto_limitProcess
    ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)
  have htail := tendsto_tsum_kdeTightnessIncrement_zero K hh_nonneg hh_sum
  filter_upwards [hae] with ω hω
  set S : ℝ := (processFiltration hY_meas hM_meas).limitProcess
    (kdeTightnessMartingale K h Y M) P ω
  have hS_nonneg : 0 ≤ S :=
    ge_of_tendsto hω (Eventually.of_forall fun n ↦
      kdeTightnessMartingale_nonneg K hh_nonneg Y M n ω)
  have hJ_eq : (fun n ↦ kdeAvgBoundProcess h Y M n ω) =
      fun n ↦ kdeTightnessMartingale K h Y M n ω -
        ∑' k : ℕ, kdeTightnessIncrement K h (k + n) := by
    ext n
    simp [kdeTightnessMartingale]
  refine ⟨S, hS_nonneg, hω, ?_⟩
  rw [hJ_eq, ← sub_zero S]
  exact hω.sub htail

end KdeTightness

section KdeMarkovTightness

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise Markov tail bound for a single shifted-rescaled kernel component:
for any $x \in E$, $u \ge \|x\|$, $b \ge 0$, and $r > 0$,
$r \cdot (K.\mathrm{map}(y \mapsto x + b \bullet y)).\mathrm{real}(\{z : r < \|z\|\}) \le
u + b \int \|y\|\,dK$. -/
theorem mul_measureReal_norm_gt_kdeKernelComponent_le
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {x : E} {u b r : ℝ} (hux : ‖x‖ ≤ u) (hb : 0 ≤ b) (hr : 0 < r) :
    r * (kdeKernelComponent K x b).real {z : E | r < ‖z‖} ≤
      u + b * ∫ y, ‖y‖ ∂K := by
  have hmeas_set : MeasurableSet {z : E | r < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [measureReal_def, kdeKernelComponent_def, Measure.map_apply (by fun_prop) hmeas_set]
  have hsub : (fun y : E ↦ x + b • y) ⁻¹' {z : E | r < ‖z‖} ⊆
      {y : E | r ≤ u + b * ‖y‖} := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
    calc r ≤ ‖x + b • y‖ := hy.le
      _ ≤ ‖x‖ + ‖b • y‖ := norm_add_le _ _
      _ = ‖x‖ + b * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
      _ ≤ u + b * ‖y‖ := by gcongr
  have hu_nonneg : 0 ≤ u := (norm_nonneg x).trans hux
  have hf_nonneg : 0 ≤ᵐ[K] fun y : E ↦ u + b * ‖y‖ :=
    ae_of_all _ fun y ↦ add_nonneg hu_nonneg (mul_nonneg hb (norm_nonneg y))
  have hf_int : Integrable (fun y : E ↦ u + b * ‖y‖) K :=
    (integrable_const u).add (hK_int.const_mul b)
  calc r * (K ((fun y : E ↦ x + b • y) ⁻¹' {z : E | r < ‖z‖})).toReal
      ≤ r * (K {y : E | r ≤ u + b * ‖y‖}).toReal := by
        gcongr
        exact measure_ne_top _ _
    _ = r * K.real {y : E | r ≤ u + b * ‖y‖} := by rw [measureReal_def]
    _ ≤ ∫ y, (u + b * ‖y‖) ∂K :=
        mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int r
    _ = u + b * ∫ y, ‖y‖ ∂K := by
        rw [integral_add (integrable_const u) (hK_int.const_mul b),
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul]

omit mΩ in
/-- Pointwise Markov tail bound for the KDE predictive measure $P_n(\omega)$ (Section 3.2,
lines 192–194): for $n \ge 1$ and $r > 0$,
$P_n(\omega).\mathrm{real}(\{z : r < \|z\|\}) \le
(J_n(\omega) + h_n \int \|y\|\,dK) / r$. -/
theorem measureReal_kdePredMeasure_norm_gt_le
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} (hh : ∀ k, 1 ≤ k → 0 ≤ h k)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {r : ℝ} (hr : 0 < r) :
    (kdePredMeasure K h (kdeProcess h Y M) n ω).real {z : E | r < ‖z‖} ≤
      (kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K) / r := by
  rw [le_div_iff₀ hr, mul_comm _ r]
  rw [measureReal_def, kdePredMeasure_of_one_le K h (kdeProcess h Y M) hn ω]
  simp only [smul_apply, sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _), ← mul_assoc,
    mul_comm r (n : ℝ)⁻¹, mul_assoc]
  have hsum : ∑ i ∈ Icc 1 n,
      r * (kdeKernelComponent K (kdeProcess h Y M i ω) (h n) {z : E | r < ‖z‖}).toReal ≤
      ∑ i ∈ Icc 1 n, (kdeBoundProcess h Y M i ω + h n * ∫ y, ‖y‖ ∂K) := by
    refine sum_le_sum fun i _ ↦ ?_
    rw [← measureReal_def]
    exact mul_measureReal_norm_gt_kdeKernelComponent_le K hK_int
      (norm_kdeProcess_le_kdeBoundProcess hh Y M i ω) (hh n hn) hr
  rw [← mul_sum] at hsum
  have hn_pos : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  calc (n : ℝ)⁻¹ *
        (r * ∑ i ∈ Icc 1 n,
          (kdeKernelComponent K (kdeProcess h Y M i ω) (h n) {z : E | r < ‖z‖}).toReal)
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, (kdeBoundProcess h Y M i ω + h n * ∫ y, ‖y‖ ∂K) :=
        mul_le_mul_of_nonneg_left hsum hn_pos
    _ = kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K := by
        rw [sum_add_distrib, mul_add, ← kdeAvgBoundProcess_def, sum_const,
          Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

omit mΩ in
/-- The paper's explicit $2\varepsilon$ tail bound at threshold $R = S / \varepsilon + 1$
(Section 3.2, lines 190–194): when $0 \le S$, $0 < \varepsilon$, $|J_n(\omega) - S| < \varepsilon$,
and $h_n \int \|y\|\,dK < \varepsilon$,
$P_n(\omega).\mathrm{real}(\{z : S / \varepsilon + 1 < \|z\|\}) \le 2 \varepsilon$. -/
theorem measureReal_kdePredMeasure_gt_threshold_le_two_mul_eps
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} (hh : ∀ k, 1 ≤ k → 0 ≤ h k)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {S ε : ℝ} (hS : 0 ≤ S) (hε : 0 < ε)
    (hJ : |kdeAvgBoundProcess h Y M n ω - S| < ε)
    (hh_eps : h n * ∫ y, ‖y‖ ∂K < ε) :
    (kdePredMeasure K h (kdeProcess h Y M) n ω).real {z : E | S / ε + 1 < ‖z‖} ≤ 2 * ε := by
  have hr : 0 < S / ε + 1 := by positivity
  have h1 := measureReal_kdePredMeasure_norm_gt_le K hK_int hh Y M hn ω hr
  have hJ_lt : kdeAvgBoundProcess h Y M n ω < S + ε := by
    linarith [(abs_lt.mp hJ).2]
  have hdenom : S / ε + 1 = (S + ε) / ε := by
    field_simp [hε.ne']
  have hnum_le : kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K ≤ S + ε + ε := by
    linarith
  calc (kdePredMeasure K h (kdeProcess h Y M) n ω).real {z : E | S / ε + 1 < ‖z‖}
      ≤ (kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K) / (S / ε + 1) := h1
    _ ≤ (S + ε + ε) / ((S + ε) / ε) := by
        rw [← hdenom]
        exact div_le_div_of_nonneg_right hnum_le hr.le
    _ = ε * ((S + ε) / (S + ε) + ε / (S + ε)) := by
        have hSe : S + ε ≠ 0 := by positivity
        field_simp [hε.ne', hSe]
    _ ≤ 2 * ε := by
        have hSe_pos : 0 < S + ε := by positivity
        have hdiv1 : (S + ε) / (S + ε) = 1 := div_self hSe_pos.ne'
        have hdiv2 : ε / (S + ε) ≤ 1 := (div_le_one hSe_pos).mpr (by linarith)
        nlinarith

omit [NormedSpace ℝ E] in
/-- General criterion converting a Markov tail bound $\mu_n(\{z : r < \|z\|\}) \le a_n / r$ with
$a_n \to S$ into tightness of $\{\mu_n\}_{n \in \mathbb{N}}$ on any proper normed space $E$. -/
theorem isTightMeasureSet_range_of_measureReal_norm_gt_le [ProperSpace E]
    (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    {a : ℕ → ℝ} {S : ℝ} (ha_nonneg : ∀ n, 1 ≤ n → 0 ≤ a n)
    (ha_lim : Tendsto a atTop (𝓝 S))
    (hbound : ∀ n, 1 ≤ n → ∀ r : ℝ, 0 < r → (μ n).real {z : E | r < ‖z‖} ≤ a n / r) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  have hS_nonneg : 0 ≤ S :=
    ge_of_tendsto ha_lim ((eventually_ge_atTop 1).mono fun n hn ↦ ha_nonneg n hn)
  have hlim_le : ∀ r : ℝ, 0 < r →
      limsup (fun n ↦ μ n {z : E | r < ‖z‖}) atTop ≤ ENNReal.ofReal ((S + 1) / r) := by
    intro r hr
    refine limsup_le_of_le (by isBoundedDefault) ?_
    have ha_lt : ∀ᶠ n in atTop, a n < S + 1 :=
      ha_lim.eventually (gt_mem_nhds (lt_add_one S))
    filter_upwards [eventually_ge_atTop 1, ha_lt] with n hn han
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ n) _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (μ n).real {z : E | r < ‖z‖} ≤ a n / r := hbound n hn r hr
      _ ≤ (S + 1) / r := by gcongr
  have hzero : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((S + 1) / r)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  exact (eventually_gt_atTop 0).mono hlim_le

end KdeMarkovTightness

end Papers.arxiv_2605_14008

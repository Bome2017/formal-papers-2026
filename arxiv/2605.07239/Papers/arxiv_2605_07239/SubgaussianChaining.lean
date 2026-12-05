module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2605_07239.Defs

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Metric Covering Bounds, Sub-Gaussian Chaining, and Anchored Uniform Convergence

Covering-number bridges and volumetric bounds on finite-dimensional normed spaces, Hoeffding
sub-Gaussian increment bounds for Lipschitz losses, multiscale dyadic chaining tail bounds, and
anchored uniform convergence sample complexity bounds under polynomial metric entropy.

## Main declarations

- `Papers.arxiv_2605_07239.isCover_toNNReal_iff`,
  `Papers.arxiv_2605_07239.externalCoveringNumber_toNNReal_eq`,
  `Papers.arxiv_2605_07239.isSeparableProcess_of_finite`,
  `Papers.arxiv_2605_07239.isSeparableProcess_of_continuous`: cover and separability bridges.
- `Papers.arxiv_2605_07239.coveringNumber_le_volumetric`,
  `Papers.arxiv_2605_07239.externalCoveringNumber_le_volumetric`: volumetric covering bounds.
- `Papers.arxiv_2605_07239.hasSubgaussianMGF_lipschitzOnWith_sub_integral`,
  `Papers.arxiv_2605_07239.hasSubgaussianIncrement_of_lipschitzOnWith`,
  `Papers.arxiv_2605_07239.hasSubgaussianIncrement_anchoredLoss_of_lipschitzOnWith`: Hoeffding
  sub-Gaussian increment bounds for Lipschitz losses.
- `Papers.arxiv_2605_07239.subgaussian_chaining_sup_sub_le`,
  `Papers.arxiv_2605_07239.subgaussian_euclidean_ball_sup_le`,
  `Papers.arxiv_2605_07239.anchoredUCSampleComplexity_le_of_covering`: Dudley chaining tail bounds
  and $O((R^2/\varepsilon^2)(h + \log(1/\delta)))$ anchored UC sample complexity.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`): Remark 5.2, Definition B.3,
Lemma B.4, Lemma B.5,
and Lemmas E.2–E.3.

## Formalization Notes

None.
-/

public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_07239

/-! ### 1. Metric Covering Bridges, Volumetric Bounds, and Doob Separability -/
/-- Characterization of `Metric.IsCover (Real.toNNReal r) A C` ($r \ge 0$) via closed $r$-balls. -/
lemma isCover_toNNReal_iff {T : Type*} [PseudoMetricSpace T] {r : ℝ} (hr : 0 ≤ r) {A C : Set T} :
    Metric.IsCover (Real.toNNReal r) A C ↔ ∀ u ∈ A, ∃ v ∈ C, dist u v ≤ r := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]; refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨v, hv, huv⟩ := mem_iUnion₂.mp (h hu)
    exact ⟨v, hv, by simpa [Real.coe_toNNReal r hr] using Metric.mem_closedBall.mp huv⟩
  · obtain ⟨v, hv, huv⟩ := h u hu; exact mem_iUnion₂.mpr ⟨v, hv,
      Metric.mem_closedBall.mpr (by simpa [Real.coe_toNNReal r hr] using huv)⟩

/-- Finite-cover infimum formula for `Metric.externalCoveringNumber (Real.toNNReal r) A`. -/
lemma externalCoveringNumber_toNNReal_eq {T : Type*} [PseudoMetricSpace T] {r : ℝ} (hr : 0 ≤ r)
    (A : Set T) : Metric.externalCoveringNumber (Real.toNNReal r) A =
      ⨅ (C : Finset T) (_ : ∀ u ∈ A, ∃ v ∈ C, dist u v ≤ r), (C.card : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun C hC ↦ (Metric.IsCover.externalCoveringNumber_le_encard
    ((isCover_toNNReal_iff hr).mpr fun u hu ↦ hC u hu)).trans_eq
      (Set.encard_coe_eq_coe_finsetCard C)) (le_iInf₂ fun C hC ↦ ?_)
  rcases eq_top_or_lt_top C.encard with htop | hlt; · simp [htop]
  classical
  let F := (Set.encard_lt_top_iff.mp hlt).toFinset
  have hFC : (F : Set T) = C := Set.Finite.coe_toFinset _
  refine (iInf₂_le F fun u hu ↦ ?_).trans_eq (by rw [← Set.encard_coe_eq_coe_finsetCard, hFC])
  obtain ⟨v, hv, huv⟩ := (isCover_toNNReal_iff hr).mp hC u hu
  exact ⟨v, Finset.mem_coe.mp (hFC.symm ▸ hv), huv⟩

/-- On `Set.univ`, external and internal covering numbers coincide at every scale $\varepsilon$. -/
private lemma externalCoveringNumber_univ_eq_coveringNumber {T : Type*} [PseudoEMetricSpace T]
    (ε : ℝ≥0) : Metric.externalCoveringNumber ε (Set.univ : Set T) =
      Metric.coveringNumber ε (Set.univ : Set T) :=
  le_antisymm (Metric.externalCoveringNumber_le_coveringNumber ε univ)
    (le_iInf₂ fun C hC ↦ (iInf₂_le C (subset_univ C)).trans (iInf_le _ hC))

/-- Every stochastic process indexed by a finite topological space is Doob separable. -/
theorem isSeparableProcess_of_finite {T Ω : Type*} [TopologicalSpace T] [Finite T]
    [MeasurableSpace Ω] (G : T → Ω → ℝ) (P : Measure Ω) :
    ProbabilityTheory.IsSeparableProcess G P :=
  ⟨univ, Set.to_countable univ, dense_univ,
    ae_of_all P fun _ z _ hU ↦ subset_closure ⟨z, ⟨mem_univ z, mem_of_mem_nhds hU⟩, rfl⟩⟩

/-- Every stochastic process on a separable space with continuous sample paths is Doob separable. -/
theorem isSeparableProcess_of_continuous {T Ω : Type*} [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [MeasurableSpace Ω] {G : T → Ω → ℝ} (P : Measure Ω)
    (hcont : ∀ ω, Continuous (fun t ↦ G t ω)) : ProbabilityTheory.IsSeparableProcess G P :=
  isSeparableProcess_of_ae_continuous (Eventually.of_forall hcont)

/-- Volumetric internal covering bound $N^{\mathrm{int}}(r, K) \le (1 + 2R/r)^{\dim E}$. -/
theorem coveringNumber_le_volumetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK_ne : K.Nonempty) {R : ℝ} (hK_rad : ∀ x ∈ K, ‖x‖ ≤ R)
    {r : ℝ} (hr : 0 < r) : (Metric.coveringNumber (Real.toNNReal r) K : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * R / r) ^ Module.finrank ℝ E) := by
  obtain ⟨x₀, hx₀⟩ := hK_ne; have hR0 : 0 ≤ R := (norm_nonneg x₀).trans (hK_rad x₀ hx₀)
  have hsub : K ⊆ Metric.closedBall (0 : E) (Real.toNNReal R) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal R hR0]; exact hK_rad x hx
  have hr_ne : Real.toNNReal r ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
  refine (TauCeti.coveringNumber_le_of_subset_closedBall hr_ne hsub).trans_eq ?_
  have hbase : (1 + 2 * R / r : ℝ) = ((1 + 2 * Real.toNNReal R / Real.toNNReal r : ℝ≥0) : ℝ) := by
    push_cast; rw [Real.coe_toNNReal R hR0, Real.coe_toNNReal r hr.le]
  rw [ENNReal.ofReal_pow (by positivity), hbase, ENNReal.ofReal_coe_nnreal]
  simp [ENNReal.coe_div hr_ne]

/-- Volumetric external covering bound $N(r, K) \le (1 + 2R/r)^{\dim E}$ on $K \subseteq E$. -/
theorem externalCoveringNumber_le_volumetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK_ne : K.Nonempty) {R : ℝ} (hK_rad : ∀ x ∈ K, ‖x‖ ≤ R)
    {r : ℝ} (hr : 0 < r) : (Metric.externalCoveringNumber (Real.toNNReal r) K : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * R / r) ^ Module.finrank ℝ E) :=
  (ENat.toENNReal_le.mpr (Metric.externalCoveringNumber_le_coveringNumber _ K)).trans
    (coveringNumber_le_volumetric hK_ne hK_rad hr)

/-! ### 2. Lipschitz Losses Imply Sub-Gaussian Increments (Hoeffding's Lemma) -/
private lemma hasSubgaussianMGF_lipschitz_aemeasurable {E Z : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D] {X : Set E} {f : E → Z → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ z, LipschitzOnWith (Real.toNNReal L) (fun x ↦ f x z) X)
    {x : E} (hx : x ∈ X) {y : E} (hy : y ∈ X) (hxy : AEMeasurable (fun z ↦ f x z - f y z) D) :
    HasSubgaussianMGF (fun z ↦ f x z - f y z - ∫ z', (f x z' - f y z') ∂D)
      (Real.toNNReal (L ^ 2 * ‖x - y‖ ^ 2)) D := by
  let B : ℝ := L * ‖x - y‖; have hbnd : ∀ z, f x z - f y z ∈ Icc (-B) B := fun z ↦ by
    have hd := (hlip z).dist_le_mul x hx y hy
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL] at hd; exact abs_le.mp hd
  have hpar : ((‖B - -B‖₊ / 2) ^ 2 : ℝ≥0) = Real.toNNReal (L ^ 2 * ‖x - y‖ ^ 2) := by
    ext; push_cast; rw [Real.coe_toNNReal _ (by positivity), sub_neg_eq_add, ← two_mul,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hL (norm_nonneg _)))]; ring
  exact hpar ▸ hasSubgaussianMGF_of_mem_Icc (μ := D) hxy (ae_of_all D hbnd)
private lemma measurable_anchoredLoss {E Z : Type*} [Zero E] [MeasurableSpace Z] {f : E → Z → ℝ}
    {x : E} (hx : Measurable (f x)) (h0 : Measurable (f 0)) : Measurable (anchoredLoss f x) := by
  rw [show anchoredLoss f x = fun z ↦ f x z - f 0 z from funext fun _ ↦ anchoredLoss_apply _ _ _]
  exact hx.sub h0
private lemma lipschitzOnWith_anchoredLoss {E Z : Type*} [SeminormedAddCommGroup E] {X : Set E}
    {f : E → Z → ℝ} {L : ℝ≥0} {z : Z} (h : LipschitzOnWith L (fun x ↦ f x z) X) :
    LipschitzOnWith L (fun x ↦ anchoredLoss f x z) X :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [anchoredLoss_apply, Real.dist_eq, sub_sub_sub_cancel_right] using h.dist_le_mul x hx y hy

/-- Normed-space Hoeffding increment bound for $L$-Lipschitz sample losses ($L \ge 0$). -/
theorem hasSubgaussianMGF_lipschitzOnWith_sub_integral {E Z : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D] {X : Set E} {f : E → Z → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hmeas : ∀ x ∈ X, Measurable (f x))
    (hlip : ∀ z, LipschitzOnWith (Real.toNNReal L) (fun x ↦ f x z) X) {x : E} (hx : x ∈ X)
    {y : E} (hy : y ∈ X) : HasSubgaussianMGF (fun z ↦ f x z - f y z - ∫ z', (f x z' - f y z') ∂D)
      (Real.toNNReal (L ^ 2 * ‖x - y‖ ^ 2)) D :=
  hasSubgaussianMGF_lipschitz_aemeasurable hL hlip hx hy
    ((hmeas x hx).sub (hmeas y hy)).aemeasurable

/-- Pointwise $L$-Lipschitz $D$-integrable losses satisfy `HasSubgaussianIncrement X f L D`. -/
theorem hasSubgaussianIncrement_of_lipschitzOnWith {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (D : Measure Z) [IsProbabilityMeasure D] (hint : ∀ x ∈ X, Integrable (f x) D)
    (hlip : ∀ z, LipschitzOnWith (Real.toNNReal L) (fun x ↦ f x z) X) :
    HasSubgaussianIncrement X f L D := by
  rw [hasSubgaussianIncrement_iff]; intro x hx y hy
  have heq : ∫ z', (f x z' - f y z') ∂D = populationLoss f D x - populationLoss f D y := by
    simp only [populationLoss_apply]; exact integral_sub (hint x hx) (hint y hy)
  exact (hasSubgaussianMGF_lipschitz_aemeasurable hL hlip hx hy ((hint x hx).aemeasurable.sub
    (hint y hy).aemeasurable)).congr (ae_of_all D fun _ ↦ by rw [heq]; ring)

/-- Measurable $L$-Lipschitz $f$ on $X \ni 0$ satisfies `HasSubgaussianIncrement` on $\bar{f}$. -/
theorem hasSubgaussianIncrement_anchoredLoss_of_lipschitzOnWith {d : ℕ} {Z : Type*}
    [MeasurableSpace Z] {X : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (D : Measure Z) [IsProbabilityMeasure D] (hmeas : ∀ x ∈ X, Measurable (f x))
    (hlip : ∀ z, LipschitzOnWith (Real.toNNReal L) (fun x ↦ f x z) X) :
    HasSubgaussianIncrement X (anchoredLoss f) L D :=
  hasSubgaussianIncrement_of_lipschitzOnWith hL D (fun x hx ↦ Integrable.of_bound
    (measurable_anchoredLoss (hmeas x hx) (hmeas 0 h0)).aestronglyMeasurable (L * ‖x‖)
    (ae_of_all D fun z ↦ by
      simpa [anchoredLoss_apply, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL] using
        (hlip z).dist_le_mul x hx 0 h0)) fun z ↦ lipschitzOnWith_anchoredLoss (hlip z)

/-! ### 3. Multiscale Dyadic Chaining on Compact Metric Spaces and Euclidean Balls -/
private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
private lemma nat_add_one_le_pow_aux (m : ℕ) : (m : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ m := by
  induction m with | zero => norm_num | succ m _ =>
    push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := m)]
private lemma cov_lt_top {T : Type*} [PseudoMetricSpace T] [CompactSpace T] {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (univ : Set T) < ⊤ := by
  obtain ⟨N, hsub, hfin, hcov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hr.ne' (isCompact_univ (X := T))
  exact (hcov.coveringNumber_le_encard hsub).trans_lt (Set.encard_lt_top_iff.mpr hfin)
private lemma covNat_pos {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] {r : ℝ≥0}
    (hr : 0 < r) : 0 < (Metric.coveringNumber r (univ : Set T)).toNat :=
  Nat.pos_of_ne_zero fun h0 ↦ (Metric.coveringNumber_pos_iff.mpr univ_nonempty).ne'
    ((ENat.natCast_toNat (cov_lt_top (T := T) hr).ne).symm.trans (by rw [h0]; rfl))
private lemma isSeparableProcess_comp {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω]
    {G : T → Ω → ℝ} {P : Measure Ω} (hsep : IsSeparableProcess G P) {φ : Ω → ℝ → ℝ}
    (hφ : ∀ ω, Continuous (φ ω)) : IsSeparableProcess (fun t ω ↦ φ ω (G t ω)) P := by
  obtain ⟨D, hDc, hDd, hDae⟩ := hsep; refine ⟨D, hDc, hDd, ?_⟩
  filter_upwards [hDae] with ω hω z U hU
  rw [← show φ ω '' ((fun y ↦ G y ω) '' (D ∩ U)) = (fun y ↦ φ ω (G y ω)) '' (D ∩ U) by ext; simp]
  exact image_closure_subset_closure_image (hφ ω) (mem_image_of_mem (φ ω) (hω z U hU))
private noncomputable abbrev covNat (T : Type*) [PseudoMetricSpace T] (r : ℝ) : ℕ :=
  (Metric.coveringNumber (Real.toNNReal r) (univ : Set T)).toNat
private noncomputable abbrev entFun (T : Type*) [PseudoMetricSpace T] (ε : ℝ) : ℝ :=
  √(Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε) (univ : Set T)).toNat : ℝ))
private noncomputable def chainScale (Δ : ℝ) (k : ℕ) : ℝ := Δ * (2 : ℝ)⁻¹ ^ k
private noncomputable def chainTau (T : Type*) [PseudoMetricSpace T] (Δ : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  3 * chainScale Δ (m + 1) * √(2 * (Real.log (2 * (covNat T (chainScale Δ (m + 1)) : ℝ) ^ 2) +
    v ^ 2 + ((m : ℝ) + 1) * Real.log 2))
private lemma chainTau_summable_and_le {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [Nonempty T] {Δ : ℝ} (hΔ : 0 < Δ) (hint : IntegrableOn (entFun T) (Ioc 0 Δ)) {v : ℝ}
    (hv : 0 ≤ v) : Summable (fun m ↦ chainTau T Δ m v) ∧
      ∑' m, chainTau T Δ m v ≤ 12 * (∫ ε in Ioc 0 Δ, entFun T ε) + 6 * v * Δ + 24 * Δ := by
  let N : ℕ → ℕ := fun m ↦ covNat T (chainScale Δ (m + 1))
  let f : ℕ → ℝ := fun m ↦ chainScale Δ (m + 1) * √(Real.log (N m : ℝ))
  have hf_nn : ∀ m, 0 ≤ f m := fun _ ↦
    mul_nonneg (mul_nonneg hΔ.le (by positivity)) (Real.sqrt_nonneg _)
  have hpart : ∀ K : ℕ, ∑ m ∈ Finset.range K, f m ≤ 2 * ∫ ε in Ioc 0 Δ, entFun T ε := fun K ↦ by
    let J : ℕ → Set ℝ := fun m ↦ Ioc (chainScale Δ (m + 2)) (chainScale Δ (m + 1))
    have hJ_sub : ∀ m, J m ⊆ Ioc 0 Δ := fun m _ hε ↦ ⟨lt_trans (mul_pos hΔ (by positivity)) hε.1,
      hε.2.trans (mul_le_of_le_one_right hΔ.le (pow_le_one₀ (by positivity) (by norm_num)))⟩
    have hdisj : (Finset.range K : Set ℕ).Pairwise (Function.onFun Disjoint J) := by
      have hd : ∀ i j : ℕ, i < j → Disjoint (J i) (J j) := fun i j _ ↦
        disjoint_left.mpr fun _ hi hj ↦ by
          have hp : chainScale Δ (j + 1) ≤ chainScale Δ (i + 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hΔ.le
          linarith [hi.1, hj.2]
      exact fun a _ b _ h ↦ (lt_or_gt_of_ne h).elim (hd a b) fun hba ↦ (hd b a hba).symm
    have hterm : ∀ m ∈ Finset.range K, f m ≤ 2 * ∫ ε in J m, entFun T ε := fun m _ ↦ by
      let c : ℝ := √(Real.log (N m : ℝ))
      have hle_end : chainScale Δ (m + 2) ≤ chainScale Δ (m + 1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)) hΔ.le
      have hmono : ∫ _ in J m, c ≤ ∫ ε in J m, entFun T ε := setIntegral_mono_on
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hint.mono_set (hJ_sub m))
        measurableSet_Ioc fun ε hε ↦ by
          have hcov_ε := cov_lt_top (T := T) (Real.toNNReal_pos.mpr
            (lt_trans (mul_pos hΔ (by positivity)) hε.1))
          have hnat := ENat.toNat_le_toNat (Metric.coveringNumber_anti (A := (univ : Set T))
            (Real.toNNReal_mono hε.2)) hcov_ε.ne
          dsimp only [c, N, entFun]; rw [externalCoveringNumber_univ_eq_coveringNumber]
          rcases Nat.eq_zero_or_pos (covNat T (chainScale Δ (m + 1))) with h0 | hpos
          · rw [h0]; simp [Real.sqrt_nonneg]
          exact Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hnat))
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_end, smul_eq_mul] at hmono
      linarith [show f m = 2 * ((chainScale Δ (m + 1) - chainScale Δ (m + 2)) * c) by
        dsimp only [f, c]; simp only [chainScale, pow_succ]; ring]
    exact ((Finset.sum_le_sum hterm).trans_eq ((Finset.mul_sum _ _ _).symm.trans (congrArg (2 * ·)
      (integral_biUnion_finset (Finset.range K) (fun _ _ ↦ measurableSet_Ioc) hdisj
        fun m _ ↦ hint.mono_set (hJ_sub m)).symm))).trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
        (iUnion₂_subset fun m _ ↦ hJ_sub m).eventuallySubset) zero_le_two)
  have hdy_sum := summable_of_sum_range_le hf_nn hpart
  have hdy_le := Real.tsum_le_of_sum_range_le hf_nn hpart
  have hle_term : ∀ m, chainTau T Δ m v ≤ 6 * f m + 6 * v * Δ * (2 : ℝ)⁻¹ ^ (m + 1) +
      6 * Δ * (3 / 4 : ℝ) ^ m := fun m ↦ by
    have hN1 : (0 : ℝ) < N m := Nat.cast_pos.mpr (covNat_pos
      (Real.toNNReal_pos.mpr (mul_pos hΔ (by positivity) : 0 < chainScale Δ (m + 1))))
    let a : ℝ := √(Real.log (N m : ℝ)); let c : ℝ := (3 / 2 : ℝ) ^ m
    have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
    have hrad : √(2 * (Real.log (2 * (N m : ℝ) ^ 2) + v ^ 2 + ((m : ℝ) + 1) * Real.log 2)) ≤
        2 * a + 2 * v + 4 * c := by
      rw [Real.sqrt_le_left (by positivity), Real.log_mul two_ne_zero (pow_pos hN1 2).ne',
        Real.log_pow]; have ha2 : a ^ 2 = Real.log (N m : ℝ) := Real.sq_sqrt
          (Real.log_natCast_nonneg (N m))
      have hm_le := nat_add_one_le_pow_aux m; push_cast; nlinarith [log_two_le_one,
        Real.sqrt_nonneg (Real.log (N m : ℝ)), sq_nonneg v, sq_nonneg (c - 1),
        Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_left hrad
      (mul_nonneg (by norm_num) (mul_nonneg hΔ.le (by positivity)) : 0 ≤ 3 * chainScale Δ (m + 1))
    have hprod : 3 * chainScale Δ (m + 1) * (4 * c) = 6 * Δ * (3 / 4 : ℝ) ^ m := by
      dsimp only [c, chainScale]; rw [pow_succ, show 3 * (Δ * ((2 : ℝ)⁻¹ ^ m * 2⁻¹)) *
        (4 * (3 / 2 : ℝ) ^ m) = 6 * Δ * ((2 : ℝ)⁻¹ * (3 / 2 : ℝ)) ^ m by rw [mul_pow]; ring]
      norm_num
    have hv_eq : 3 * chainScale Δ (m + 1) * (2 * v) = 6 * v * Δ * (2 : ℝ)⁻¹ ^ (m + 1) := by
      simp only [chainScale]; ring
    change 3 * chainScale Δ (m + 1) * _ ≤ _; dsimp only [f]; linarith [hmul, hprod, hv_eq]
  have hsum1 := hdy_sum.mul_left 6; have hsum2_eq : (fun m : ℕ ↦ 6 * v * Δ * (2 : ℝ)⁻¹ ^ (m + 1)) =
      fun m ↦ (3 * v * Δ) * (2 : ℝ)⁻¹ ^ m := funext fun m ↦ by rw [pow_succ]; ring
  have hsum2 : Summable (fun m : ℕ ↦ 6 * v * Δ * (2 : ℝ)⁻¹ ^ (m + 1)) :=
    hsum2_eq ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum3 : Summable (fun m : ℕ ↦ 6 * Δ * (3 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (6 * Δ)
  have hτ_nn : ∀ m, 0 ≤ chainTau T Δ m v := fun _ ↦
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hΔ.le (by positivity))) (Real.sqrt_nonneg _)
  have hτ_s := Summable.of_nonneg_of_le hτ_nn hle_term ((hsum1.add hsum2).add hsum3)
  refine ⟨hτ_s, (hτ_s.tsum_le_tsum hle_term ((hsum1.add hsum2).add hsum3)).trans ?_⟩
  rw [Summable.tsum_add (hsum1.add hsum2) hsum3, Summable.tsum_add hsum1 hsum2, hsum2_eq,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
      (by norm_num), tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; linarith
private lemma measureReal_iUnion_chainBad_le {T Ω : Type*} [PseudoMetricSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : T → Ω → ℝ}
    (hG : IsSubgaussianIncrementProcess G 1 P) {Δ : ℝ} (hΔ : 0 < Δ) (Q : ℕ → Finset (T × T))
    (hQ_ne : ∀ m, (Q m).Nonempty)
    (hQ_dist : ∀ m, ∀ p ∈ Q m, dist p.1 p.2 ≤ 3 * chainScale Δ (m + 1))
    (hQ_card : ∀ m, ((Q m).card : ℝ) ≤ (covNat T (chainScale Δ (m + 1)) : ℝ) ^ 2) (v : ℝ) :
    P.real (⋃ m : ℕ, {ω | ∃ p ∈ Q m, chainTau T Δ m v < |G p.1 ω - G p.2 ω|}) ≤
      Real.exp (-v ^ 2) := by
  have hterm : ∀ m, P {ω | ∃ p ∈ Q m, chainTau T Δ m v < |G p.1 ω - G p.2 ω|} ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * Real.exp (-v ^ 2)) := fun m ↦ by
    let s_m : ℝ := 3 * chainScale Δ (m + 1); let c : ℝ≥0 := Real.toNNReal s_m ^ 2
    have hs_pos : 0 < s_m := mul_pos (by norm_num) (mul_pos hΔ (by positivity))
    have hsubg : ∀ p ∈ Q m, HasSubgaussianMGF (fun ω ↦ G p.1 ω - G p.2 ω) c P := fun p hp ↦
      (hG.hasSubgaussianMGF_sub p.1 p.2).mono (pow_le_pow_left' (by
        rw [one_mul, ← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal _ hs_pos.le]
        exact hQ_dist m p hp) 2)
    let δ : ℝ := v ^ 2 + ((m : ℝ) + 1) * Real.log 2; have hδ : 0 ≤ δ :=
      add_nonneg (sq_nonneg v) (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))
    have hle_τ : √(2 * (c : ℝ) * (Real.log (2 * ((Q m).card : ℝ)) + δ)) ≤ chainTau T Δ m v := by
      rw [show (c : ℝ) = s_m ^ 2 by simp [c, Real.coe_toNNReal _ hs_pos.le], show 2 * s_m ^ 2 *
        (Real.log (2 * ((Q m).card : ℝ)) + δ) = s_m ^ 2 * (2 * (Real.log (2 *
          ((Q m).card : ℝ)) + δ)) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs_pos.le]
      refine mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)) hs_pos.le
      have hlog := Real.log_le_log (by have := (hQ_ne m).card_pos; positivity)
        (mul_le_mul_of_nonneg_left (hQ_card m) zero_le_two); dsimp only [δ]; linarith
    have hsub : {ω | ∃ p ∈ Q m, chainTau T Δ m v < |G p.1 ω - G p.2 ω|} ⊆
        {ω | √(2 * (c : ℝ) * (Real.log (2 * ((Q m).card : ℝ)) + δ)) <
          (Q m).sup' (hQ_ne m) (fun p ↦ |G p.1 ω - G p.2 ω|)} := fun ω ⟨p, hp, hlt⟩ ↦
      (hle_τ.trans_lt hlt).trans_le (Finset.le_sup' (fun q : T × T ↦ |G q.1 ω - G q.2 ω|) hp)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; refine ENNReal.ofReal_le_ofReal <|
      (measureReal_mono hsub).trans <| (measure_sup'_abs_gt_sqrt_le_of_hasSubgaussianMGF (hQ_ne m)
        hsubg hδ).trans_eq <| by simp only [δ]; rw [show -(v ^ 2 + ((m : ℝ) + 1) * Real.log 2) =
          -(((m + 1 : ℕ) : ℝ) * Real.log 2) + -v ^ 2 by push_cast; ring,
          Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two, inv_pow]
  have hgeom_eq : (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * Real.exp (-v ^ 2)) =
      fun m ↦ (2⁻¹ * Real.exp (-v ^ 2)) * (2 : ℝ)⁻¹ ^ m := funext fun m ↦ by rw [pow_succ]; ring
  have hgeom : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * Real.exp (-v ^ 2)) :=
    hgeom_eq ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (Real.exp_pos _).le).mp <|
    (measure_iUnion_le _).trans <| (tsum_le_tsum hterm).trans_eq <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom, hgeom_eq, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring_nf
private lemma dudleyLinteg_lt_top {T : Type*} [PseudoMetricSpace T] [CompactSpace T] {Δ : ℝ}
    (hΔ : 0 < Δ) (hint : IntegrableOn (entFun T) (Ioc 0 Δ)) :
    dudleyEntropyLinteg (univ : Set T) 1 < ⊤ := by
  let δ : ℝ := min 1 Δ; have hpt : ∀ ε : ℝ, 0 < ε →
      (metricEntropy (univ : Set T) ε) ^ (1 / 2 : ℝ) = ENNReal.ofReal (entFun T ε) := fun ε hε ↦ by
    have hne := (cov_lt_top (T := T) (Real.toNNReal_pos.mpr hε)).ne; dsimp only [entFun]
    rw [externalCoveringNumber_univ_eq_coveringNumber, metricEntropy_eq_ofReal_log hne,
      ENNReal.ofReal_rpow_of_nonneg (Real.log_natCast_nonneg _) (by norm_num), Real.sqrt_eq_rpow]
  have hp1 : ∫⁻ ε in Ioc 0 δ, (metricEntropy (univ : Set T) ε) ^ (1 / 2 : ℝ) < ⊤ := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun ε hε ↦ hpt ε hε.1),
      ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set (Ioc_subset_Ioc_right
        (min_le_right 1 Δ))) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]; exact ENNReal.ofReal_lt_top
  have hp2 : ∫⁻ ε in Ioc δ 1, (metricEntropy (univ : Set T) ε) ^ (1 / 2 : ℝ) < ⊤ :=
    (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (entFun T δ)) measurableSet_Ioc fun _ hε ↦
      (ENNReal.rpow_le_rpow (metricEntropy_antitone univ hε.1.le) (by norm_num)).trans_eq
        (hpt δ (lt_min zero_lt_one hΔ))).trans_lt <| by
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
  exact (lintegral_mono_set (fun x hx ↦ (le_or_gt x δ).elim (fun hle ↦ Or.inl ⟨hx.1, hle⟩)
    (fun hgt ↦ Or.inr ⟨hgt, hx.2⟩))).trans_lt
    ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hp1, hp2⟩))

/-- High-probability sub-Gaussian chaining supremum bound on a nonempty compact metric space $T$:
$\sup_{s, t \in T} |G_s - G_t| \le C (\int_0^\Delta \sqrt{\log N(\varepsilon, T)}\,d\varepsilon +
u \Delta)$ holds with probability at least $1 - 2 e^{-u^2}$ for all $u \ge 0$. -/
theorem subgaussian_chaining_sup_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
      {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {G : T → Ω → ℝ},
      (∀ t, Measurable (G t)) → ProbabilityTheory.IsSeparableProcess G P →
      (∀ s t : T, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (G s ω - G t ω))) P ∧
        ∫ ω, Real.exp (lam * (G s ω - G t ω)) ∂P ≤ Real.exp (lam ^ 2 * dist s t ^ 2 / 2)) →
      IntegrableOn (fun ε : ℝ ↦ √(Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
        (Set.univ : Set T)).toNat : ℝ))) (Set.Ioc 0 (Metric.diam (Set.univ : Set T))) →
      ∀ {u : ℝ}, 0 ≤ u → 1 - 2 * Real.exp (-u ^ 2) ≤ P.real {ω | ∀ s t : T, |G s ω - G t ω| ≤
        C * ((∫ ε in (0 : ℝ)..Metric.diam (Set.univ : Set T), √(Real.log
          ((Metric.externalCoveringNumber (Real.toNNReal ε) (Set.univ : Set T)).toNat : ℝ))) +
            u * Metric.diam (Set.univ : Set T))} := by
  refine ⟨108, by norm_num, ?_⟩; intro T _ _ _ Ω _ P _ G hmeas hsep hmgf hint u hu; classical
  set Δ : ℝ := Metric.diam (univ : Set T); have hΔ_nn : 0 ≤ Δ := Metric.diam_nonneg
  set I : ℝ := ∫ ε in (0 : ℝ)..Δ, entFun T ε
  have hI_eq : I = ∫ ε in Ioc 0 Δ, entFun T ε := intervalIntegral.integral_of_le hΔ_nn
  have hI_nn : 0 ≤ I := hI_eq ▸ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  by_cases htriv : 1 - 2 * Real.exp (-u ^ 2) ≤ 0; · exact htriv.trans measureReal_nonneg
  push Not at htriv; have hu_half : 1 ≤ 2 * u := by nlinarith [Real.add_one_le_exp (-u ^ 2)]
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have huniv : {ω | ∀ s t : T, |G s ω - G t ω| ≤ 108 * (I + u * Δ)} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro s t
      have hdist : dist s t ≤ 0 := hΔ0 ▸ Metric.dist_le_diam_of_mem
        (isCompact_univ (X := T)).isBounded (mem_univ s) (mem_univ t)
      rw [dist_le_zero.mp hdist, sub_self, abs_zero]; positivity
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-u ^ 2)]
  · obtain ⟨t₀⟩ := ‹Nonempty T›; let X : T → Ω → ℝ := fun z ω ↦ G z ω - G t₀ ω
    have hG_inc : IsSubgaussianIncrementProcess G 1 P := ⟨hmeas, fun s t ↦ ⟨fun l ↦ (hmgf s t l).1,
      fun l ↦ ((hmgf s t l).2).trans_eq (congrArg Real.exp (by push_cast; ring))⟩⟩
    have hX_inc : IsSubgaussianIncrementProcess X 1 P := ⟨fun z ↦ (hmeas z).sub (hmeas t₀),
      fun s t ↦ (hG_inc.hasSubgaussianMGF_sub s t).congr (Y := fun ω ↦ X s ω - X t ω)
        (ae_of_all P fun _ ↦ by dsimp [X]; ring)⟩
    have hX_bdd : ∀ z : T, HasSubgaussianMGF (X z) (Real.toNNReal Δ ^ 2) P := fun z ↦
      (hG_inc.hasSubgaussianMGF_sub z t₀).mono (pow_le_pow_left' (by
        rw [one_mul, ← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal Δ hΔ_nn]
        exact Metric.dist_le_diam_of_mem (isCompact_univ (X := T)).isBounded
          (mem_univ z) (mem_univ t₀)) 2)
    have hX_cont : ∀ᵐ ω ∂P, Continuous (fun z ↦ X z ω) :=
      (hX_inc.ae_continuous_and_bounds_of_isSeparableProcess (dudleyLinteg_lt_top hΔ_pos hint)
        hX_bdd (isSeparableProcess_comp hsep fun ω ↦
          continuous_id.sub (continuous_const (y := G t₀ ω)))).1
    have hcov_lt : ∀ m : ℕ, Metric.coveringNumber (Real.toNNReal (chainScale Δ (m + 1)))
        (univ : Set T) < ⊤ := fun _ ↦
      cov_lt_top (Real.toNNReal_pos.mpr (mul_pos hΔ_pos (by positivity)))
    choose C_succ _ _ hC_card hC_cov using fun m ↦
      exists_finset_isCover_of_coveringNumber_lt_top (univ_nonempty (α := T)) (hcov_lt m)
    have hπ_ex : ∀ m z, ∃ x ∈ C_succ m, dist z x ≤ chainScale Δ (m + 1) := fun m z ↦ by
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hC_cov m (mem_univ z))
      have hsc_nn : 0 ≤ chainScale Δ (m + 1) := mul_nonneg hΔ_pos.le (by positivity)
      exact ⟨x, hx, by simpa [Metric.mem_closedBall, Real.coe_toNNReal _ hsc_nn] using hzx⟩
    choose π_succ hπ_succ_mem hπ_succ_dist using hπ_ex
    let C : ℕ → Finset T := fun k ↦ Nat.casesOn k {t₀} C_succ
    let π : ℕ → T → T := fun k z ↦ Nat.casesOn k t₀ (fun m ↦ π_succ m z)
    have hπ_mem : ∀ k z, π k z ∈ C k := fun k z ↦ by
      cases k with | zero => exact Finset.mem_singleton_self t₀ | succ m => exact hπ_succ_mem m z
    have hπ_dist : ∀ k z, dist z (π k z) ≤ chainScale Δ k := fun k z ↦ by
      cases k with | succ m => exact hπ_succ_dist m z | zero =>
        simpa [π, chainScale] using
          Metric.dist_le_diam_of_mem (isCompact_univ (X := T)).isBounded (mem_univ z) (mem_univ t₀)
    let N : ℕ → ℕ := fun k ↦ covNat T (chainScale Δ k)
    have hC_le_N : ∀ k, (C k).card ≤ N k := fun k ↦ by
      cases k with | succ m => exact (hC_card m).le | zero =>
        exact covNat_pos (T := T) (Real.toNNReal_pos.mpr (by simpa [chainScale]))
    have hN_mono : ∀ m, N m ≤ N (m + 1) := fun m ↦ ENat.toNat_le_toNat
      (Metric.coveringNumber_anti (Real.toNNReal_mono (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)) hΔ_pos.le)))
      (hcov_lt m).ne
    let A : ℕ → Finset (T × T) := fun m ↦
      (C (m + 1) ×ˢ C m).filter (fun p ↦ dist p.1 p.2 ≤ 3 * chainScale Δ (m + 1))
    have hA_mem : ∀ m z, (π (m + 1) z, π m z) ∈ A m := fun m z ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hπ_mem (m + 1) z, hπ_mem m z⟩, ?_⟩
      have hsc : chainScale Δ m = 2 * chainScale Δ (m + 1) := by simp [chainScale, pow_succ]; ring
      linarith [dist_triangle_left (π (m + 1) z) (π m z) z, hπ_dist (m + 1) z, hπ_dist m z]
    have hA_card : ∀ m, ((A m).card : ℝ) ≤ (N (m + 1) : ℝ) ^ 2 := fun m ↦ by
      have h1 := (Finset.card_filter_le (C (m + 1) ×ˢ C m)
        (fun p ↦ dist p.1 p.2 ≤ 3 * chainScale Δ (m + 1))).trans_eq (Finset.card_product _ _)
      have h2 := Nat.mul_le_mul (hC_le_N (m + 1)) ((hC_le_N m).trans (hN_mono m))
      exact_mod_cast (h1.trans h2).trans_eq (sq (N (m + 1))).symm
    let BadA : Set Ω := ⋃ m, {ω | ∃ p ∈ A m, chainTau T Δ m u < |G p.1 ω - G p.2 ω|}
    have hBadA_meas : MeasurableSet BadA := MeasurableSet.iUnion fun m ↦ by
      rw [show {ω | ∃ p ∈ A m, chainTau T Δ m u < |G p.1 ω - G p.2 ω|} =
        ⋃ p ∈ A m, {ω | chainTau T Δ m u < |G p.1 ω - G p.2 ω|} by ext; simp]
      exact MeasurableSet.biUnion (A m).countable_toSet fun p _ ↦
        ((hmeas p.1).sub (hmeas p.2)).norm measurableSet_Ioi
    have hBadA_prob : P.real BadA ≤ Real.exp (-u ^ 2) := measureReal_iUnion_chainBad_le hG_inc
      hΔ_pos A (fun m ↦ ⟨_, hA_mem m t₀⟩) (fun _ _ hp ↦ (Finset.mem_filter.mp hp).2) hA_card u
    obtain ⟨hτ_u_sum, hτ_u_le⟩ := chainTau_summable_and_le hΔ_pos hint hu
    have hsum_bound : 2 * ∑' m, chainTau T Δ m u ≤ 108 * (I + u * Δ) := by
      rw [← hI_eq] at hτ_u_le; nlinarith [hu_half, hΔ_pos, hI_nn]
    let Ω_cont : Set Ω := {ω | Continuous (fun z ↦ X z ω)}
    have hπ_tendsto : ∀ z : T, Tendsto (fun L ↦ π L z) atTop (𝓝 z) := fun z ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hlim : Tendsto (fun L : ℕ ↦ chainScale Δ L) atTop (𝓝 0) := by
        simpa [chainScale] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num)).const_mul Δ
      obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε; refine ⟨L₀, fun L hL ↦ ?_⟩
      have hlt := hL₀ L hL; have hnn : 0 ≤ chainScale Δ L := mul_nonneg hΔ_pos.le (by positivity)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      exact dist_comm z (π L z) ▸ (hπ_dist L z).trans_lt hlt
    have hgood_sub : Ω_cont ∩ BadAᶜ ⊆ {ω | ∀ s t : T, |G s ω - G t ω| ≤ 108 * (I + u * Δ)} := by
      rintro ω ⟨hcont, hnotA⟩ s t
      have hstep : ∀ m, ∀ p ∈ A m, |G p.1 ω - G p.2 ω| ≤ chainTau T Δ m u := fun m p hp ↦
        not_lt.mp fun hlt ↦ hnotA (mem_iUnion.mpr ⟨m, p, hp, hlt⟩)
      have hanchor : ∀ z : T, |X z ω| ≤ ∑' m, chainTau T Δ m u := fun z ↦ by
        refine le_of_tendsto ((hcont.tendsto z).comp (hπ_tendsto z)).abs
          (Eventually.of_forall fun L ↦ ?_)
        have htel : X (π L z) ω = ∑ m ∈ Finset.range L, (G (π (m + 1) z) ω - G (π m z) ω) := by
          simpa [X, π] using (Finset.sum_range_sub (fun m ↦ G (π m z) ω) L).symm
        change |X (π L z) ω| ≤ _; rw [htel]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun m _ ↦ hstep m _ (hA_mem m z)).trans
            (hτ_u_sum.sum_le_tsum (Finset.range L) fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num)
              (mul_nonneg hΔ_pos.le (by positivity))) (Real.sqrt_nonneg _))
      have htri : |G s ω - G t ω| ≤ |X s ω| + |X t ω| := by
        rw [show G s ω - G t ω = X s ω - X t ω by dsimp [X]; ring]; exact abs_sub _ _
      linarith [hanchor s, hanchor t, hsum_bound]
    have hnull : P Ω_contᶜ = 0 := ae_iff.mp hX_cont
    have hmeas_eq : P (Ω_cont ∩ BadAᶜ) = P BadAᶜ := le_antisymm (measure_mono inter_subset_right)
      ((measure_mono (t := (Ω_cont ∩ BadAᶜ) ∪ Ω_contᶜ) fun ω hω ↦
        (Classical.em (ω ∈ Ω_cont)).imp (fun h ↦ ⟨h, hω⟩) id).trans
        ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
    have hprob_compl : 1 - 2 * Real.exp (-u ^ 2) ≤ P.real BadAᶜ := by
      rw [probReal_compl_eq_one_sub hBadA_meas]; linarith [hBadA_prob, Real.exp_pos (-u ^ 2)]
    exact (hprob_compl.trans_eq (by simp [Measure.real, hmeas_eq])).trans
      (measureReal_mono hgood_sub)
private lemma subgaussian_chaining_anchored_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : Type*} [MetricSpace T] [CompactSpace T] (t₀ : T)
      {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {R h : ℝ},
      0 < R → 1 ≤ h → Metric.diam (univ : Set T) ≤ 2 * R →
      (∀ ε ∈ Ioc (0 : ℝ) (Metric.diam (univ : Set T)),
        (Metric.coveringNumber (Real.toNNReal ε) (univ : Set T) : ℝ≥0∞) ≤
          ENNReal.ofReal ((12 * R / ε) ^ h)) →
      ∀ {H : T → Ω → ℝ}, (∀ x, Measurable (H x)) → IsSeparableProcess H P → (∀ ω, H t₀ ω = 0) →
      (∀ x y : T, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (H x ω - H y ω))) P ∧
        ∫ ω, Real.exp (lam * (H x ω - H y ω)) ∂P ≤ Real.exp (lam ^ 2 * dist x y ^ 2 / 2)) →
      ∀ {s : ℝ}, 0 < s →
        1 - Real.exp (-s) ≤ P.real {ω | ∀ x : T, |H x ω| ≤ C * R * (√h + √s)} := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := subgaussian_chaining_sup_sub_le; refine ⟨12 * C₀, by positivity, ?_⟩
  intro T _ _ t₀ Ω _ P _ R h hR hh hΔ_le hcov H hmeas hsep hH0 hmgf s hs
  have _ : Nonempty T := ⟨t₀⟩; set Δ : ℝ := Metric.diam (univ : Set T)
  have hΔ_nn : 0 ≤ Δ := Metric.diam_nonneg; let c : ℝ := 3 * √h * R ^ (1 / 4 : ℝ)
  have hdom_pt : ∀ ε ∈ Ioc 0 Δ, entFun T ε ≤ c * ε ^ (-(1 / 4 : ℝ)) := fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1; let y : ℝ := 12 * R / ε; have hy : 0 < y := div_pos (by positivity)
      hε0; have hcov_lt := cov_lt_top (T := T) (Real.toNNReal_pos.mpr hε0)
    have htoNat_le : ((Metric.externalCoveringNumber (Real.toNNReal ε) (univ : Set T)).toNat : ℝ) ≤
        y ^ h := by
      rw [externalCoveringNumber_univ_eq_coveringNumber]
      have heq : (Metric.coveringNumber (Real.toNNReal ε) (univ : Set T) : ℝ≥0∞) =
          ENNReal.ofReal ((Metric.coveringNumber (Real.toNNReal ε) (univ : Set T)).toNat : ℝ) := by
        cases hc : Metric.coveringNumber (Real.toNNReal ε) (univ : Set T) with
        | top => exact False.elim (hcov_lt.ne hc) | coe _ => simp
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq ▸ hcov ε hε)
    have hN_pos : (0 : ℝ) <
        (Metric.externalCoveringNumber (Real.toNNReal ε) (univ : Set T)).toNat :=
      externalCoveringNumber_univ_eq_coveringNumber _ (T := T) ▸
        Nat.cast_pos.mpr (covNat_pos (Real.toNNReal_pos.mpr hε0))
    let w : ℝ := R ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ)); have hw_pos : 0 < w := by positivity
    have hw4 : w ^ 4 = R / ε := by
      dsimp only [w]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
        ← Real.rpow_mul hε0.le, div_eq_mul_inv]; norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]
    have hlog_y : Real.log y ≤ (3 * w) ^ 2 := by
      have hle_y : y ≤ (4 * w ^ 2) ^ 2 := by
        rw [show (4 * w ^ 2) ^ 2 = 16 * w ^ 4 by ring, hw4]; dsimp only [y]; rw [mul_div_assoc]
        linarith [div_pos hR hε0]
      have h1 := Real.log_le_log hy hle_y; rw [Real.log_pow] at h1; push_cast at h1
      nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * w ^ 2), sq_nonneg w]
    have hlog_N : Real.log ((Metric.externalCoveringNumber (Real.toNNReal ε)
        (univ : Set T)).toNat : ℝ) ≤ (c * ε ^ (-(1 / 4 : ℝ))) ^ 2 := by
      refine (((Real.log_le_log hN_pos htoNat_le).trans_eq (Real.log_rpow hy h)).trans
        (mul_le_mul_of_nonneg_left hlog_y (by linarith))).trans_eq ?_
      have hsq_h : (√h) ^ 2 = h := Real.sq_sqrt (by linarith)
      dsimp only [c, w]; linear_combination 9 * w ^ 2 * hsq_h.symm
    exact (Real.sqrt_le_left (by positivity)).mpr hlog_N
  have hdom_iInt : IntervalIntegrable (fun ε : ℝ ↦ c * ε ^ (-(1 / 4 : ℝ))) volume 0 Δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 4))).const_mul c
  have hg_meas : AEStronglyMeasurable (entFun T) (volume.restrict (Ioc 0 Δ)) := by
    refine (Real.continuous_sqrt.measurable.comp
      (measurable_metricEntropy (univ : Set T)).ennreal_toReal).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    have hne := (cov_lt_top (T := T) (Real.toNNReal_pos.mpr hε.1)).ne
    dsimp only [Function.comp_def, entFun]; rw [externalCoveringNumber_univ_eq_coveringNumber,
      metricEntropy_eq_ofReal_log hne, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  have hint : IntegrableOn (entFun T) (Ioc 0 Δ) := hdom_iInt.1.mono' hg_meas
    ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hdom_pt ε hε)
  have hint_le : ∫ ε in Ioc 0 Δ, entFun T ε ≤ c * ((4 / 3 : ℝ) * Δ ^ (3 / 4 : ℝ)) := by
    refine (setIntegral_mono_on hint hdom_iInt.1 measurableSet_Ioc hdom_pt).trans_eq ?_
    rw [← intervalIntegral.integral_of_le hΔ_nn, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4))),
      show (-(1 / 4 : ℝ) + 1) = 3 / 4 by norm_num, Real.zero_rpow (by norm_num), sub_zero]; ring
  have hΔ_rpow : Δ ^ (3 / 4 : ℝ) ≤ 2 * R ^ (3 / 4 : ℝ) := (Real.rpow_le_rpow hΔ_nn hΔ_le
    (by norm_num)).trans <| (Real.mul_rpow zero_le_two hR.le).trans_le <| mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2))
      (by positivity)
  have hR_prod : R ^ (1 / 4 : ℝ) * R ^ (3 / 4 : ℝ) = R := by rw [← Real.rpow_add hR]; norm_num
  have hI_le : (∫ ε in (0 : ℝ)..Δ, entFun T ε) ≤ 8 * R * √h := by
    rw [intervalIntegral.integral_of_le hΔ_nn]; exact (hint_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hΔ_rpow (by positivity)) (by positivity : 0 ≤ c))).trans_eq
      (by dsimp only [c]; linear_combination 8 * √h * hR_prod)
  let u : ℝ := √(s + Real.log 2); have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hprob := hC₀ P hmeas hsep hmgf hint hu_nn
  rw [show 1 - 2 * Real.exp (-u ^ 2) = 1 - Real.exp (-s) by
    dsimp only [u]; rw [Real.sq_sqrt (add_nonneg hs.le (Real.log_nonneg one_le_two)), neg_add,
      Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log zero_lt_two]; ring] at hprob
  refine hprob.trans (measureReal_mono fun ω hω x ↦ ?_); have hpair := hω x t₀
  rw [hH0 ω, sub_zero] at hpair; have hu_le : u ≤ √h + √s := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [log_two_le_one, Real.sq_sqrt
      (by positivity : 0 ≤ h), Real.sq_sqrt hs.le, Real.sqrt_nonneg h, Real.sqrt_nonneg s]
  have hinner : 8 * R * √h + u * (2 * R) ≤ 12 * R * (√h + √s) := by
    nlinarith [mul_le_mul_of_nonneg_right hu_le (by positivity : 0 ≤ 2 * R), hR,
      Real.sqrt_nonneg h, Real.sqrt_nonneg s]
  exact (hpair.trans (mul_le_mul_of_nonneg_left ((add_le_add hI_le
    (mul_le_mul_of_nonneg_left hΔ_le hu_nn)).trans hinner) hC₀_pos.le)).trans_eq (by ring)

/-- Euclidean-ball specialization of sub-Gaussian chaining: on compact $A \subseteq
\overline{B}_2(x_0, R) \subseteq \mathbb{R}^d$ with $x_0 \in A$ and $G_{x_0} = 0$,
$\sup_{x \in A} G_x \le C a R (\sqrt{d} + \sqrt{t})$ holds with probability $\ge 1 - e^{-t}$. -/
theorem subgaussian_euclidean_ball_sup_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {x₀ : EuclideanSpace ℝ (Fin d)} {R a : ℝ}, 0 ≤ R → 0 < a →
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, IsCompact A → ∀ (hx₀ : x₀ ∈ A),
      A ⊆ Metric.closedBall x₀ R → ∀ {G : A → Ω → ℝ}, (∀ x : A, Measurable (G x)) →
      ProbabilityTheory.IsSeparableProcess G P → (∀ ω, G ⟨x₀, hx₀⟩ ω = 0) →
      (∀ x y : A, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (G x ω - G y ω))) P ∧
        ∫ ω, Real.exp (lam * (G x ω - G y ω)) ∂P ≤
          Real.exp (lam ^ 2 * a ^ 2 * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ 2 / 2)) →
      ∀ {t : ℝ}, 0 < t →
        1 - Real.exp (-t) ≤ P.real {ω | ∀ x : A, G x ω ≤ C * a * R * (√(d : ℝ) + √t)} := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := subgaussian_chaining_anchored_le; refine ⟨C₁, hC₁_pos, ?_⟩
  intro d Ω _ P _ x₀ R a hR ha A hA_comp hx₀ hA_sub G hmeas hsep hG0 hmgf t ht
  by_cases hdeg : d = 0 ∨ R = 0
  · have huniv : {ω | ∀ x : A, G x ω ≤ C₁ * a * R * (√(d : ℝ) + √t)} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro x
      have hx_eq : x = ⟨x₀, hx₀⟩ := Subtype.ext <| by
        rcases hdeg with rfl | rfl; · exact Subsingleton.elim x.1 x₀
        exact dist_le_zero.mp (Metric.mem_closedBall.mp (hA_sub x.2))
      rw [hx_eq, hG0 ω]; positivity
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-t)]
  · push Not at hdeg; have hd_pos : 0 < d := Nat.pos_of_ne_zero hdeg.1
    have hR_pos : 0 < R := lt_of_le_of_ne hR hdeg.2.symm
    have _ : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
    let G' : A → Ω → ℝ := fun x ω ↦ a⁻¹ * G x ω
    have hG'_mgf : ∀ x y : A, ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (G' x ω - G' y ω))) P ∧
        ∫ ω, Real.exp (lam * (G' x ω - G' y ω)) ∂P ≤ Real.exp (lam ^ 2 * dist x y ^ 2 / 2) :=
      fun x y lam ↦ by
        rw [show (fun ω ↦ Real.exp (lam * (G' x ω - G' y ω))) = fun ω ↦ Real.exp ((lam * a⁻¹) *
          (G x ω - G y ω)) from funext fun _ ↦ congrArg Real.exp (by dsimp [G']; ring)]
        obtain ⟨hi, hm⟩ := hmgf x y (lam * a⁻¹); exact ⟨hi, hm.trans_eq
          (congrArg Real.exp (by rw [Subtype.dist_eq, dist_eq_norm]; field_simp [ha.ne']))⟩
    have hΔ_le : Metric.diam (univ : Set A) ≤ 2 * R := Metric.diam_le_of_forall_dist_le
      (by positivity) fun x _ y _ ↦ by
        rw [Subtype.dist_eq]; linarith [dist_triangle_right x.1 y.1 x₀,
          Metric.mem_closedBall.mp (hA_sub x.2), Metric.mem_closedBall.mp (hA_sub y.2)]
    have hcov_A : ∀ ε ∈ Ioc (0 : ℝ) (Metric.diam (univ : Set A)),
        (Metric.coveringNumber (Real.toNNReal ε) (univ : Set A) : ℝ≥0∞) ≤
          ENNReal.ofReal ((12 * R / ε) ^ (d : ℝ)) := fun ε hε ↦ by
      have hε0 : 0 < ε := hε.1; let φ : A → EuclideanSpace ℝ (Fin d) := fun x ↦ x.1 - x₀
      have hφ_iso : Isometry φ := fun x y ↦ by simp [φ, edist_dist, Subtype.dist_eq, dist_eq_norm]
      have hvol := coveringNumber_le_volumetric (K := φ '' (univ : Set A))
        ⟨0, ⟨x₀, hx₀⟩, mem_univ _, sub_self x₀⟩ (by
          rintro _ ⟨x, _, rfl⟩
          simpa [φ, dist_eq_norm] using Metric.mem_closedBall.mp (hA_sub x.2)) hε0
      rw [hφ_iso.coveringNumber_image, finrank_euclideanSpace_fin] at hvol
      have hbase : 1 + 2 * R / ε ≤ 12 * R / ε := by
        have h1 : 1 ≤ 2 * R / ε := (one_le_div hε0).mpr (hε.2.trans hΔ_le)
        rw [mul_div_assoc, mul_div_assoc] at *; linarith [div_nonneg hR_pos.le hε0.le]
      exact hvol.trans (ENNReal.ofReal_le_ofReal
        ((pow_le_pow_left₀ (by positivity) hbase d).trans_eq (Real.rpow_natCast _ d).symm))
    refine (hC₁ ⟨x₀, hx₀⟩ P hR_pos (by exact_mod_cast hd_pos) hΔ_le hcov_A
      (fun x ↦ measurable_const.mul (hmeas x))
      (isSeparableProcess_comp hsep fun _ ↦ continuous_const.mul continuous_id)
      (fun ω ↦ by simp [hG0 ω]) hG'_mgf ht).trans (measureReal_mono fun ω hω x ↦ ?_)
    have hfin := mul_le_mul_of_nonneg_left ((le_abs_self (G' x ω)).trans (hω x)) ha.le
    dsimp only [G'] at hfin; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hfin; linarith

/-! ### 4. Anchored Uniform Convergence Sample Complexity Under Covering Growth -/
/-- High-probability anchored uniform convergence sample complexity bound under polynomial covering
growth $N(\eta R, K) \le (3/\eta)^h$: $m_K^{\mathrm{a-UC}}(\varepsilon, \delta; \mathfrak{D}) \le
\lceil C (R^2 / \varepsilon^2) (h + \log(1/\delta)) \rceil$. -/
theorem anchoredUCSampleComplexity_le_of_covering :
    ∃ C : ℝ, 0 < C ∧ ∀ {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace Z] {K : Set E}, IsCompact K → (0 : E) ∈ K →
      ∀ {R : ℝ}, 0 < R → (∀ x ∈ K, ‖x‖ ≤ R) → ∀ {f : E → Z → ℝ}, (∀ x ∈ K, Measurable (f x)) →
      (∀ z, LipschitzOnWith 1 (fun x ↦ f x z) K) → ∀ {h : ℝ}, 1 ≤ h →
      (∀ η : ℝ, 0 < η → η < 1 → (Metric.externalCoveringNumber (Real.toNNReal (η * R)) K : ℝ≥0∞) ≤
        ENNReal.ofReal ((3 / η) ^ h)) →
      ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 → anchoredUCSampleComplexity K f ε δ 𝔇 ≤
        Nat.ceil (C * (R ^ 2 / ε ^ 2) * (h + Real.log (1 / δ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := subgaussian_chaining_anchored_le
  refine ⟨(2 * C₁) ^ 2, by positivity, ?_⟩
  intro E Z _ _ _ _ K hK_comp h0 R hR hK_rad f hmeas hlip h hh hcov 𝔇 hprob ε δ hε hδ0 hδ1
  let s : ℝ := Real.log (1 / δ); have hs : 0 < s := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let C : ℝ := (2 * C₁) ^ 2; let m : ℕ := Nat.ceil (C * (R ^ 2 / ε ^ 2) * (h + s))
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  refine anchoredUCSampleComplexity_le_of_isUCSampleSize (isUCSampleSize_iff.mpr ⟨hm_pos, ?_⟩)
  intro D hD; have _ : IsProbabilityMeasure D := hprob D hD; classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let P : Measure (Fin m → Z) := Measure.pi fun _ : Fin m ↦ D; let fBar := anchoredLoss f
  have hfBar_meas : ∀ x ∈ K, Measurable (fBar x) := fun x hx ↦
    measurable_anchoredLoss (hmeas x hx) (hmeas 0 h0)
  have hlipK : ∀ z, LipschitzWith 1 (fun x : K ↦ fBar x.1 z) := fun z ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [fBar, anchoredLoss_apply, Real.dist_eq, Subtype.dist_eq, sub_sub_sub_cancel_right]
        using (hlip z).dist_le_mul x.1 x.2 y.1 y.2
  have hlip_bar : ∀ z, LipschitzOnWith (Real.toNNReal 1) (fun x ↦ fBar x z) K := fun z ↦
    Real.toNNReal_one.symm ▸ lipschitzOnWith_anchoredLoss (hlip z)
  have hfBar_int : ∀ x : K, Integrable (fBar x.1) D := fun x ↦
    Integrable.of_bound (hfBar_meas x.1 x.2).aestronglyMeasurable R (ae_of_all D fun z ↦ by
      simpa [fBar, anchoredLoss_apply, Real.dist_eq, dist_zero_right] using
        ((hlip z).dist_le_mul x.1 x.2 0 h0).trans (by simpa using hK_rad x.1 x.2))
  have hpop_cont : Continuous (fun x : K ↦ populationLoss fBar D x.1) :=
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, populationLoss_apply,
        populationLoss_apply, ← integral_sub (hfBar_int x) (hfBar_int y)]
      refine (norm_integral_le_integral_norm (fun z : Z ↦ fBar x.1 z - fBar y.1 z)).trans ?_
      exact (integral_mono_of_nonneg (ae_of_all D fun _ ↦ norm_nonneg _)
        (integrable_const ‖x.1 - y.1‖) (ae_of_all D fun z ↦ by
          simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using (hlipK z).dist_le_mul x y)
            ).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul, dist_eq_norm]))
  let G : K → (Fin m → Z) → ℝ := fun x S ↦
    √(m : ℝ) * (populationLoss fBar D x.1 - empiricalLoss fBar S x.1)
  have hG_meas : ∀ x : K, Measurable (G x) := fun x ↦ by
    dsimp only [G]; simp_rw [empiricalLoss_apply]; exact measurable_const.mul
      (measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (hfBar_meas x.1 x.2).comp (measurable_pi_apply i))))
  have hsum_cont : ∀ (S : Fin m → Z) (u : Finset (Fin m)),
      Continuous (fun x : K ↦ ∑ i ∈ u, fBar x.1 (S i)) := fun S u ↦
    Finset.induction_on u continuous_const fun i u hi ih ↦ by
      simp_rw [Finset.sum_insert hi]; exact Continuous.add (hlipK (S i)).continuous ih
  have hG_sep : ProbabilityTheory.IsSeparableProcess G P :=
    isSeparableProcess_of_continuous P fun S ↦ by
      dsimp only [G]; simp_rw [empiricalLoss_apply]
      exact continuous_const.mul (hpop_cont.sub (continuous_const.mul (hsum_cont S Finset.univ)))
  have hG_mgf : ∀ x y : K, ∀ lam : ℝ, Integrable (fun S ↦ Real.exp (lam * (G x S - G y S))) P ∧
      ∫ S, Real.exp (lam * (G x S - G y S)) ∂P ≤ Real.exp (lam ^ 2 * dist x y ^ 2 / 2) :=
    fun x y lam ↦ by
      let g : Z → ℝ := fun z ↦
        fBar x.1 z - fBar y.1 z - (populationLoss fBar D x.1 - populationLoss fBar D y.1)
      have hg_meas : Measurable g :=
        ((hfBar_meas x.1 x.2).sub (hfBar_meas y.1 y.2)).sub measurable_const
      have hpar1 : Real.toNNReal (1 ^ 2 * ‖x.1 - y.1‖ ^ 2) = nndist x y ^ 2 :=
        NNReal.coe_injective <| by
          push_cast; rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, dist_eq_norm]; ring
      have hsubg_1 : HasSubgaussianMGF g (nndist x y ^ 2) D :=
        (hpar1 ▸ hasSubgaussianMGF_lipschitzOnWith_sub_integral (D := D) zero_le_one hfBar_meas
          hlip_bar x.2 y.2).congr (ae_of_all D fun _ ↦ by
            simp only [g, populationLoss_apply, integral_sub (hfBar_int x) (hfBar_int y)])
      have hsum := HasSubgaussianMGF.sum_of_iIndepFun
        (iIndepFun_pi (μ := fun _ : Fin m ↦ D) fun _ ↦ hg_meas.aemeasurable) (s := Finset.univ)
        fun i _ ↦ HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
          (by rw [(measurePreserving_eval (fun _ : Fin m ↦ D) i).map_eq]; exact hsubg_1)
      have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos; let α : ℝ := -(√(m : ℝ))⁻¹
      have hc_m : NNReal.mk (α ^ 2) (sq_nonneg α) * ∑ _i : Fin m, nndist x y ^ 2 =
          nndist x y ^ 2 := NNReal.coe_injective <| by
        push_cast; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          α]; rw [neg_sq, inv_pow, Real.sq_sqrt hm_r.le]; field_simp [hm_r.ne']
      have hscaled : HasSubgaussianMGF (fun S ↦ G x S - G y S) (nndist x y ^ 2) P :=
        (hc_m ▸ hsum.const_mul α).congr (ae_of_all P fun S ↦ by
          dsimp only [α, g, G]; rw [empiricalLoss_apply, empiricalLoss_apply,
            Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_r.ne', (Real.sqrt_pos.mpr hm_r).ne']; rw [Real.sq_sqrt hm_r.le]; ring)
      exact ⟨hscaled.integrable_exp_mul lam,
        (hscaled.mgf_le lam).trans_eq (congrArg Real.exp (by push_cast; ring))⟩
  have hΔ_le : Metric.diam (univ : Set K) ≤ 2 * R := Metric.diam_le_of_forall_dist_le
    (by positivity) fun x _ y _ ↦ by
      rw [Subtype.dist_eq, dist_eq_norm]; exact (norm_sub_le x.1 y.1).trans
        ((add_le_add (hK_rad x.1 x.2) (hK_rad y.1 y.2)).trans_eq (two_mul R).symm)
  have hcov_K : ∀ r ∈ Ioc (0 : ℝ) (Metric.diam (univ : Set K)),
      (Metric.coveringNumber (Real.toNNReal r) (univ : Set K) : ℝ≥0∞) ≤
        ENNReal.ofReal ((12 * R / r) ^ h) := fun r hr ↦ by
    have hr_pos : 0 < r := hr.1; have hr_le : r ≤ 2 * R := hr.2.trans hΔ_le; let η := r / (3 * R)
    rw [← isometry_subtype_coe.coveringNumber_image,
      show ((Subtype.val : K → E) '' (univ : Set K)) = K by ext; simp]
    have hle2 : 2 * Real.toNNReal (η * R) ≤ Real.toNNReal r := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal r hr_pos.le]; dsimp only [η]; field_simp [hR.ne']; linarith
    have h3η : 3 / η ≤ 12 * R / r := by
      rw [show 3 / η = 9 * R / r by dsimp [η]; field_simp [hR.ne', hr_pos.ne']; ring]
      gcongr; norm_num
    exact ((ENat.toENNReal_le.mpr ((Metric.coveringNumber_anti hle2).trans
      (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ K))).trans
      (hcov η (div_pos hr_pos (by positivity)) ((div_lt_one (by positivity)).mpr (by linarith)))
        ).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h3η (by linarith)))
  have hG0 : ∀ S : Fin m → Z, G ⟨0, h0⟩ S = 0 := fun S ↦ by
    change √(m : ℝ) * (populationLoss (anchoredLoss f) D 0 - empiricalLoss (anchoredLoss f) S 0) = 0
    rw [populationLoss_anchoredLoss_zero, empiricalLoss_anchoredLoss_zero, sub_self, mul_zero]
  have hprob_G := hC₁ ⟨0, h0⟩ P hR hh hΔ_le hcov_K hG_meas hG_sep hG0 hG_mgf hs
  rw [show 1 - Real.exp (-s) = 1 - δ by
    dsimp only [s]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]] at hprob_G
  refine hprob_G.trans (measureReal_mono fun S hS x hx ↦ ?_); have hgx := hS ⟨x, hx⟩
  dsimp only [G] at hgx; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hgx
  have hcs : √h + √s ≤ 2 * √(h + s) := by
    nlinarith [sq_nonneg (√h - √s), sq_nonneg (2 * √(h + s) - (√h + √s)), Real.sq_sqrt
      (by linarith : 0 ≤ h), Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity : 0 ≤ h + s),
      Real.sqrt_nonneg (h + s)]
  have htarget_sq : (2 * C₁ * R * √(h + s)) ^ 2 ≤ (√(m : ℝ) * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow (2 * C₁) R, mul_pow (√(m : ℝ)) ε,
      Real.sq_sqrt (Nat.cast_nonneg m)]
    have hm_mul := mul_le_mul_of_nonneg_right (Nat.le_ceil _ : C * (R ^ 2 / ε ^ 2) * (h + s) ≤
      (m : ℝ)) (sq_nonneg ε)
    linarith [show C * (R ^ 2 / ε ^ 2) * (h + s) * ε ^ 2 = (2 * C₁) ^ 2 * R ^ 2 * (h + s) by
      dsimp [C]; field_simp [hε.ne']]
  have htarget : C₁ * R * (√h + √s) ≤ √(m : ℝ) * ε := by
    have h1 : C₁ * R * (√h + √s) ≤ 2 * C₁ * R * √(h + s) :=
      (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
    nlinarith [h1, (show 0 ≤ √(m : ℝ) * ε by positivity),
      sq_nonneg (2 * C₁ * R * √(h + s) - √(m : ℝ) * ε)]
  exact le_of_mul_le_mul_left (hgx.trans htarget) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos))

end Papers.arxiv_2605_07239

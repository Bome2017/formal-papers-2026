module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Pareto.Basic
public import PaperLib.Analysis.Asymptotics.RegularVariation

/-!
# Regular Variation, Max-Stable Distributions, and Polar Exponent Measures

Formalizes univariate regular variation, Pareto($\alpha$) survival scaling, positive-orthant unit
spheres, unit-Fréchet max-stable distributions, and polar exponent / angular tail measures from
Section 3.2 and Section 3.3 of Lavinia Ghita, Dhruv Desai, Jake Goldberg, and Roman Yokunda Enzmann,
*"Low-Rank Dependence Decomposition via Accelerated Symmetric Non-negative Matrix Factorization"*
(`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24518».IsResnickRegularlyVarying`,
  `Papers.«arxiv-2607.24518».isResnickRegularlyVarying_iff_isRegularlyVarying`,
  `Papers.«arxiv-2607.24518».paretoMeasure_one_real_Ioi_of_one_le`,
  `Papers.«arxiv-2607.24518».tendsto_paretoMeasure_scaled_tail`: univariate regular variation and
  Pareto($\alpha$) survival scaling.
* `Papers.«arxiv-2607.24518».posOrthantSphere`,
  `Papers.«arxiv-2607.24518».IsUnitFrechetNormalized`,
  `Papers.«arxiv-2607.24518».integrable_coord_posOrthantSphere`,
  `Papers.«arxiv-2607.24518».integrable_coord_mul_posOrthantSphere`,
  `Papers.«arxiv-2607.24518».mevExponent`, `Papers.«arxiv-2607.24518».mevDistribution`,
  `Papers.«arxiv-2607.24518».mevDistribution_max_stable`,
  `Papers.«arxiv-2607.24518».tendsto_mevDistribution_marginal`: positive-orthant unit sphere and
  unit-Fréchet max-stable distributions.
* `Papers.«arxiv-2607.24518».polarExponentMeasure`, `Papers.«arxiv-2607.24518».upperCornerSet`,
  `Papers.«arxiv-2607.24518».angularTailMeasure`,
  `Papers.«arxiv-2607.24518».polarExponentMeasure_upperCornerSet`,
  `Papers.«arxiv-2607.24518».polarCone`, `Papers.«arxiv-2607.24518».polarExponentMeasure_polarCone`,
  `Papers.«arxiv-2607.24518».eq_of_polarExponentMeasure_eq`: polar exponent measure and angular
  uniqueness.

## Source correspondence

* Section 3.2 (`\label{regvar}`, `\label{max_regvar}`, `\label{polar}`, lines 339–360) and
  Section 3.3 (lines 367–371, 392): univariate regular variation, max-stable laws, and polar
  exponent measures.
-/
public section
namespace Papers.arxiv_2607_24518
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology
/-! ## 1. Univariate Regular Variation, Normalizing Sequences, and Pareto Survival -/
/-- Measurable non-negative regular variation $U \in RV_\alpha$: $U(tx)/U(t) \to x^\alpha$. -/
def IsResnickRegularlyVarying (U : ℝ → ℝ) (α : ℝ) : Prop :=
  Measurable U ∧ (∀ t > 0, 0 ≤ U t) ∧ ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (x ^ α))
theorem isResnickRegularlyVarying_def (U : ℝ → ℝ) (α : ℝ) : IsResnickRegularlyVarying U α =
    (Measurable U ∧ (∀ t > 0, 0 ≤ U t) ∧
      ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (x ^ α))) := by rfl
@[simp, grind =] theorem isResnickRegularlyVarying_iff (U : ℝ → ℝ) (α : ℝ) :
    IsResnickRegularlyVarying U α ↔ Measurable U ∧ (∀ t > 0, 0 ≤ U t) ∧
      ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (x ^ α)) := by rfl
/-- Equivalence of `IsResnickRegularlyVarying` with `Asymptotics.IsRegularlyVarying`. -/
theorem isResnickRegularlyVarying_iff_isRegularlyVarying (U : ℝ → ℝ) (α : ℝ) :
    IsResnickRegularlyVarying U α ↔
      Measurable U ∧ (∀ t > 0, 0 ≤ U t) ∧ Asymptotics.IsRegularlyVarying U α := by
  rw [isResnickRegularlyVarying_iff, Asymptotics.isRegularlyVarying_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hnn ↦ ⟨fun hlim ↦ ⟨?_, ?_⟩, fun hrv ↦ ?_⟩
  · have h1 := hlim 1 zero_lt_one; rw [Real.one_rpow] at h1
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp h1).1 0 zero_lt_one] with t ht hq
    exact lt_of_le_of_ne (hnn t ht)
      (Ne.symm fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, div_zero] at hq))
  · exact fun c hc ↦ by simpa only [mul_comm c] using hlim c hc
  · exact fun x hx ↦ by simpa only [mul_comm x] using hrv.2 x hx
/-- For slowly varying $L$, $x \mapsto L(x) x^{1/\alpha}$ belongs to $RV_{1/\alpha}$. -/
theorem isRegularlyVarying_slowlyVarying_mul_rpow_inv {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (α : ℝ) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ L x * x ^ (1 / α)) (1 / α) := by
  simpa only [mul_comm] using hL.rpow_mul (1 / α)
/-- Canonical normalizing representation $b(x) = L(x) x^{1/\alpha}$ for $b \in RV_{1/\alpha}$. -/
theorem exists_slowlyVarying_of_isRegularlyVarying_inv {b : ℝ → ℝ} {α : ℝ}
    (hb : Asymptotics.IsRegularlyVarying b (1 / α)) :
    ∃ L : ℝ → ℝ, Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, b x = L x * x ^ (1 / α)) ∧
      ∀ N : ℕ, 0 < N → b (N : ℝ) = L (N : ℝ) * (N : ℝ) ^ (1 / α) := by
  have hc {x : ℝ} (hx : 0 < x) : b x * x ^ (-(1 / α)) * x ^ (1 / α) = b x := by
    rw [mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]
  exact ⟨fun x ↦ b x * x ^ (-(1 / α)), by simpa only [mul_comm] using
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hb,
    fun x hx ↦ (hc hx).symm, fun N hN ↦ (hc (Nat.cast_pos.mpr hN)).symm⟩
/-- Exact survival formula for `ProbabilityTheory.paretoMeasure 1 α` ($\alpha > 0$). -/
theorem paretoMeasure_one_real_Ioi {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (paretoMeasure 1 α).real (Ioi x) = if x < 1 then 1 else x ^ (-α) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα x]
  split_ifs with hx; · ring
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (not_lt.mp hx)
  rw [one_div, Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le]; ring
/-- For $x \ge 1$ and $\alpha > 0$, `(paretoMeasure 1 α).real (Ioi x) = x ^ (-α)`. -/
theorem paretoMeasure_one_real_Ioi_of_one_le {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 1 ≤ x) :
    (paretoMeasure 1 α).real (Ioi x) = x ^ (-α) := by
  rw [paretoMeasure_one_real_Ioi hα x, ite_eq_right (not_lt.mpr hx)]
/-- The survival function of `paretoMeasure 1 α` ($\alpha > 0$) belongs to $RV_{-\alpha}$. -/
theorem isResnickRegularlyVarying_paretoMeasure_survival {α : ℝ} (hα : 0 < α) :
    IsResnickRegularlyVarying (fun x : ℝ ↦ (paretoMeasure 1 α).real (Ioi x)) (-α) := by
  rw [funext (paretoMeasure_one_real_Ioi hα)]
  refine ⟨Measurable.ite measurableSet_Iio measurable_const (measurable_id.pow_const (-α)),
    fun t ht ↦ ?_, fun x hx ↦ tendsto_const_nhds.congr' ?_⟩
  · dsimp only; split_ifs; exacts [zero_le_one, Real.rpow_nonneg ht.le (-α)]
  · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / x)] with t ht1 htx
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have htx1 : 1 ≤ t * x := by
      have hm := mul_le_mul_of_nonneg_right htx hx.le; rwa [one_div_mul_cancel hx.ne'] at hm
    symm; rw [ite_eq_right (not_lt.mpr htx1), ite_eq_right (not_lt.mpr ht1),
      Real.mul_rpow ht_pos.le hx.le, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht_pos (-α)).ne']
/-- Scaled tail $N \mathbb{P}(Z > z N^{1/\alpha}) \to z^{-\alpha}$ for `paretoMeasure 1 α`. -/
theorem tendsto_paretoMeasure_scaled_tail {α : ℝ} (hα : 0 < α) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (paretoMeasure 1 α).real (Ioi (z * (N : ℝ) ^ (1 / α))))
      atTop (𝓝 (z ^ (-α))) := by
  have hr := (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hr.eventually_ge_atTop (1 / z)] with N hN hNz
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hzN1 : 1 ≤ z * (N : ℝ) ^ (1 / α) := by
    have hm := mul_le_mul_of_nonneg_left hNz hz.le; rwa [mul_one_div_cancel hz.ne'] at hm
  rw [paretoMeasure_one_real_Ioi_of_one_le hα hzN1,
    Real.mul_rpow hz.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
    (by field_simp [hα.ne'] : 1 / α * (-α) = -1), Real.rpow_neg_one, mul_comm (z ^ (-α)),
    ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
/-! ## 2. Positive-Orthant Unit Sphere and Unit-Fréchet Max-Stable Distributions -/
/-- Positive orthant of the Euclidean unit sphere $\mathbb{S}_+^{n-1}$. -/
def posOrthantSphere (n : Type*) [Fintype n] : Set (EuclideanSpace ℝ n) :=
  {w | (∀ i, 0 ≤ w i) ∧ ‖w‖ = 1}
theorem posOrthantSphere_def (n : Type*) [Fintype n] :
    posOrthantSphere n = {w | (∀ i, 0 ≤ w i) ∧ ‖w‖ = 1} := by rfl
@[simp, grind =] theorem mem_posOrthantSphere_iff {n : Type*} [Fintype n] {w : EuclideanSpace ℝ n} :
    w ∈ posOrthantSphere n ↔ (∀ i, 0 ≤ w i) ∧ ‖w‖ = 1 := by rfl
/-- Coordinatewise characterization of $\mathbb{S}_+^{n-1}$ via $\sum_{i=1}^n w_i^2 = 1$. -/
theorem mem_posOrthantSphere_iff_sum_sq {n : Type*} [Fintype n] {w : EuclideanSpace ℝ n} :
    w ∈ posOrthantSphere n ↔ (∀ i, 0 ≤ w i) ∧ ∑ i : n, (w i) ^ 2 = 1 := by
  rw [mem_posOrthantSphere_iff]; refine and_congr_right fun _ ↦ ?_
  have hsq : ‖w‖ ^ 2 = ∑ i : n, (w i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [← hsq]; exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg w]⟩
/-- The positive-orthant unit sphere $\mathbb{S}_+^{n-1}$ is topologically closed. -/
theorem isClosed_posOrthantSphere (n : Type*) [Fintype n] : IsClosed (posOrthantSphere n) := by
  have heq : posOrthantSphere n =
      (⋂ i : n, (fun w : EuclideanSpace ℝ n ↦ w i) ⁻¹' Ici 0) ∩ Metric.sphere 0 1 := by
    ext w; simp [posOrthantSphere]
  exact heq ▸ (isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)).inter
    Metric.isClosed_sphere
/-- The positive-orthant unit sphere $\mathbb{S}_+^{n-1}$ is compact. -/
theorem isCompact_posOrthantSphere (n : Type*) [Fintype n] : IsCompact (posOrthantSphere n) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).of_isClosed_subset
    (isClosed_posOrthantSphere n) fun _ hw ↦ by simp [hw.2]
/-- The positive-orthant unit sphere $\mathbb{S}_+^{n-1}$ is Borel measurable. -/
@[measurability] theorem measurableSet_posOrthantSphere (n : Type*) [Fintype n] :
    MeasurableSet (posOrthantSphere n) := (isClosed_posOrthantSphere n).measurableSet
/-- Every coordinate of $\bm{w} \in \mathbb{S}_+^{n-1}$ satisfies $w_i \le 1$. -/
theorem coord_le_one_of_mem_posOrthantSphere {n : Type*} [Fintype n]
    {w : EuclideanSpace ℝ n} (hw : w ∈ posOrthantSphere n) (i : n) : w i ≤ 1 := by
  have hle := PiLp.norm_apply_le w i; rwa [hw.2, Real.norm_of_nonneg (hw.1 i)] at hle
/-- Every $\bm{w} \in \mathbb{S}_+^{n-1}$ has at least one strictly positive coordinate. -/
theorem exists_coord_pos_of_mem_posOrthantSphere {n : Type*} [Fintype n]
    {w : EuclideanSpace ℝ n} (hw : w ∈ posOrthantSphere n) : ∃ i : n, 0 < w i := by
  by_contra h; push Not at h; have hw0 : w = 0 := by ext i; exact le_antisymm (h i) (hw.1 i)
  linarith [hw.2, show ‖w‖ = 0 by simp [hw0]]
/-- Marginal unit-Fréchet standardization predicate $\int w_i \, d\mathcal{H}(\bm{w}) = 1$. -/
def IsUnitFrechetNormalized {n : Type*} (H : Measure (EuclideanSpace ℝ n)) : Prop :=
  ∀ i : n, ∫ w, w i ∂H = 1
theorem isUnitFrechetNormalized_def {n : Type*} (H : Measure (EuclideanSpace ℝ n)) :
    IsUnitFrechetNormalized H = (∀ i : n, ∫ w, w i ∂H = 1) := by rfl
@[simp, grind =] theorem isUnitFrechetNormalized_iff {n : Type*}
    {H : Measure (EuclideanSpace ℝ n)} : IsUnitFrechetNormalized H ↔ ∀ i : n, ∫ w, w i ∂H = 1 := by
  rfl
/-- Every coordinate $w \mapsto w_i$ is integrable on any finite measure supported on
$\mathbb{S}_+^{n-1}$. -/
theorem integrable_coord_posOrthantSphere {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) (i : n) : Integrable (fun w : EuclideanSpace ℝ n ↦ w i) H :=
  (integrable_const (1 : ℝ)).mono' (PiLp.continuous_apply 2 _ i).measurable.aestronglyMeasurable <|
    (ae_iff.mpr hH).mono fun _ hw ↦
      (Real.norm_of_nonneg (hw.1 i)).trans_le (coord_le_one_of_mem_posOrthantSphere hw i)
/-- Every coordinate product $w \mapsto w_i w_q$ is integrable on any finite measure supported on
$\mathbb{S}_+^{n-1}$. -/
theorem integrable_coord_mul_posOrthantSphere {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) (i q : n) :
    Integrable (fun w : EuclideanSpace ℝ n ↦ w i * w q) H := by
  refine (integrable_const (1 : ℝ)).mono'
    (((PiLp.continuous_apply 2 _ i).measurable.mul
      (PiLp.continuous_apply 2 _ q).measurable).aestronglyMeasurable)
    ((ae_iff.mpr hH).mono fun w hw ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hw.1 i) (hw.1 q))]
  exact (mul_le_mul_of_nonneg_left (coord_le_one_of_mem_posOrthantSphere hw q) (hw.1 i)).trans
    (by rw [mul_one]; exact coord_le_one_of_mem_posOrthantSphere hw i)
/-- Under unit-Fréchet normalization on $\mathbb{S}_+^{n-1}$, total mass is $\le n$. -/
theorem measureReal_univ_le_card_of_isUnitFrechetNormalized {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) (hnorm : IsUnitFrechetNormalized H) :
    H.real univ ≤ (Fintype.card n : ℝ) := by
  have hint := integrable_coord_posOrthantSphere hH
  have hs : ∫ w, (∑ i : n, w i) ∂H = (Fintype.card n : ℝ) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    simp [isUnitFrechetNormalized_iff.mp hnorm]
  rw [(by simp : H.real univ = ∫ _, (1 : ℝ) ∂H), ← hs]
  refine integral_mono_ae (integrable_const 1)
    (integrable_finsetSum Finset.univ fun i _ ↦ hint i) ((ae_iff.mpr hH).mono fun w hw ↦ ?_)
  rw [← (mem_posOrthantSphere_iff_sum_sq.mp hw).2]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hw.1 i, coord_le_one_of_mem_posOrthantSphere hw i]
private theorem sup'_mul_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) : s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp only [zero_mul, Finset.sup'_const]
  · refine le_antisymm
      (Finset.sup'_le hs _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc)
      ((le_div_iff₀' hcp).mp <| Finset.sup'_le hs _ fun i hi ↦
        (le_div_iff₀' hcp).mpr (Finset.le_sup' (fun j ↦ c * f j) hi))
private theorem measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using hf i
  | cons i t _ ht ih => exact (funext fun ω ↦ Finset.sup'_cons ht (fun j ↦ f j ω)) ▸ (hf i).max ih
/-- MEV exponent $V(\bm{x}) = \int_{\mathbb{S}_+^{n-1}} \max_i (w_i / x_i) \, d\mathcal{H}$. -/
noncomputable def mevExponent {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (x : n → ℝ) : ℝ :=
  ∫ w, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / x i) ∂H
theorem mevExponent_def {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (x : n → ℝ) :
    mevExponent H x = ∫ w, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / x i) ∂H := by rfl
/-- Standardized unit-Fréchet MEV distribution $G(\bm{x}) = \exp(-V(\bm{x}))$. -/
noncomputable def mevDistribution {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (x : n → ℝ) : ℝ := Real.exp (-mevExponent H x)
theorem mevDistribution_def {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (x : n → ℝ) :
    mevDistribution H x = Real.exp (-mevExponent H x) := by rfl
/-- Homogeneity of degree $-1$ of the MEV exponent: $V(c \bm{x}) = c^{-1} V(\bm{x})$ for $c > 0$. -/
theorem mevExponent_smul {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (x : n → ℝ) {c : ℝ} (hc : 0 < c) :
    mevExponent H (fun i ↦ c * x i) = c⁻¹ * mevExponent H x := by
  rw [mevExponent_def, mevExponent_def, ← integral_const_mul]; congr 1; ext w
  have hd : (fun i ↦ w i / (c * x i)) = fun i ↦ c⁻¹ * (w i / x i) := by ext i; ring
  rw [hd, sup'_mul_nonneg _ _ _ (inv_pos.mpr hc).le]
/-- Max-stability $G(N \bm{x})^N = G(\bm{x})$ for every integer sample size $N \ge 1$. -/
theorem mevDistribution_max_stable {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (x : n → ℝ) {N : ℕ} (hN : 0 < N) :
    (mevDistribution H (fun i ↦ (N : ℝ) * x i)) ^ N = mevDistribution H x := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mevDistribution_def, mevDistribution_def, mevExponent_smul H x hNp, ← Real.exp_nat_mul]
  congr 1; rw [mul_neg, mul_inv_cancel_left₀ hNp.ne']
/-- Under `IsUnitFrechetNormalized H`, sending $x_j \to \infty$ ($j \ne i_0$) gives $\exp(-1/z)$. -/
theorem tendsto_mevDistribution_marginal {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H] (hH : H (posOrthantSphere n)ᶜ = 0)
    (hnorm : IsUnitFrechetNormalized H) (i₀ : n) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun M : ℝ ↦ mevDistribution H (fun i ↦ if i = i₀ then z else M))
      atTop (𝓝 (Real.exp (-z⁻¹))) := by
  suffices hV : Tendsto
      (fun M : ℝ ↦ mevExponent H (fun i ↦ if i = i₀ then z else M)) atTop (𝓝 z⁻¹) from
    (Real.continuous_exp.tendsto (-z⁻¹)).comp hV.neg
  have hint0 : Integrable (fun w : EuclideanSpace ℝ n ↦ w i₀ / z) H :=
    (integrable_coord_posOrthantSphere hH i₀).div_const z
  have hval0 : ∫ w, (w i₀ / z) ∂H = z⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, isUnitFrechetNormalized_iff.mp hnorm i₀, one_mul]
  have hub {M : ℝ} (hM : 0 < M) {w : EuclideanSpace ℝ n} (hw : w ∈ posOrthantSphere n) :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / (if i = i₀ then z else M)) ≤
        w i₀ / z + 1 / M := Finset.sup'_le _ _ fun i _ ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]; exact le_add_of_nonneg_right (one_div_nonneg.mpr hM.le)
    · simp only [hi, ↓reduceIte]; exact le_add_of_nonneg_of_le (div_nonneg (hw.1 i₀) hz.le)
        (div_le_div_of_nonneg_right (coord_le_one_of_mem_posOrthantSphere hw i) hM.le)
  have hintM {M : ℝ} (hM : 0 < M) : Integrable (fun w : EuclideanSpace ℝ n ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / (if i = i₀ then z else M))) H := by
    refine (integrable_const (1 / z + 1 / M)).mono' (measurable_finset_sup' _ _ fun i ↦
      ((PiLp.continuous_apply 2 _ i).measurable.div_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hH] with w hw
    rw [Real.norm_of_nonneg (le_trans (by simp [div_nonneg (hw.1 i₀) hz.le])
      (Finset.le_sup' (fun i ↦ w i / (if i = i₀ then z else M)) (Finset.mem_univ i₀)))]
    exact (hub hM hw).trans (add_le_add_left
      (div_le_div_of_nonneg_right (coord_le_one_of_mem_posOrthantSphere hw i₀) hz.le) _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [one_div, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (H.real univ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM; rw [← hval0, mevExponent_def]
    exact integral_mono_ae hint0 (hintM hM) (Eventually.of_forall fun w ↦ by
      simpa only [↓reduceIte] using
        Finset.le_sup' (fun i ↦ w i / (if i = i₀ then z else M)) (Finset.mem_univ i₀))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have h_up : ∫ w, (w i₀ / z + 1 / M) ∂H = z⁻¹ + H.real univ * M⁻¹ := by
      rw [integral_add hint0 (integrable_const _), hval0, integral_const, smul_eq_mul, one_div,
        mul_comm]
    rw [← h_up, mevExponent_def]
    exact integral_mono_ae (hintM hM) (hint0.add (integrable_const _))
      ((ae_iff.mpr hH).mono fun _ hw ↦ hub hM hw)
/-! ## 3. Polar Exponent Measure, Homogeneous Scaling, and Angular Uniqueness -/
private noncomputable abbrev radialParetoMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1)))
/-- Polar exponent measure $\nu_{\bm{X}}$ pushing forward
$(\alpha r^{-\alpha-1} dr) \otimes \mathcal{H}$ under $(r, \bm{w}) \mapsto r \bm{w}$. -/
noncomputable def polarExponentMeasure {n : Type*}
    (H : Measure (EuclideanSpace ℝ n)) (α : ℝ) : Measure (EuclideanSpace ℝ n) :=
  ((radialParetoMeasure α).prod H).map (fun p : ℝ × EuclideanSpace ℝ n ↦ p.1 • p.2)
theorem polarExponentMeasure_def {n : Type*}
    (H : Measure (EuclideanSpace ℝ n)) (α : ℝ) : polarExponentMeasure H α =
      (((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal (α * r ^ (-α - 1)))).prod H).map
          (fun p : ℝ × EuclideanSpace ℝ n ↦ p.1 • p.2) := by rfl
private theorem measurable_polarMul {n : Type*} [Finite n] :
    Measurable (fun p : ℝ × EuclideanSpace ℝ n ↦ p.1 • p.2) := by
  cases nonempty_fintype n; exact continuous_smul.measurable
private theorem radialParetoMeasure_Ioi {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : 0 < c) :
    radialParetoMeasure α (Ioi c) = ENNReal.ofReal (c ^ (-α)) := by
  have _ := isProbabilityMeasure_paretoMeasure hc hα
  have hcdf : cdf (paretoMeasure c α) c = 0 := by
    simp [TauCeti.Probability.cdf_paretoMeasure_eq hc hα c, div_self hc.ne', Real.one_rpow]
  have h1 : paretoMeasure c α (Ioi c) = 1 := (ENNReal.toReal_eq_one_iff _).mp <| by
    change (paretoMeasure c α).real (Ioi c) = 1
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, hcdf,
      sub_zero]
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Ioi] at h1
  have h_eq : (∫⁻ r in Ioi c, ENNReal.ofReal (paretoPDFReal c α r)) =
      ENNReal.ofReal (c ^ α) * radialParetoMeasure α (Ioi c) := by
    rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi hc.le),
      ← lintegral_const_mul (ENNReal.ofReal (c ^ α)) (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [paretoPDFReal, ite_eq_left_iff.mpr fun hn ↦ absurd hr.out.le hn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le α), (by ring : -(α + 1) = -α - 1)]
    congr 1; ring
  have hm := congrArg (ENNReal.ofReal (c ^ (-α)) * ·) (h_eq ▸ h1)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le (-α)), ← Real.rpow_add hc,
    neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul, mul_one] at hm
private theorem map_mul_radialParetoMeasure (α : ℝ) {b : ℝ} (hb : 0 < b) :
    (radialParetoMeasure α).map (b * ·) = ENNReal.ofReal (b ^ α) • radialParetoMeasure α := by
  ext S hS; rw [Measure.map_apply (measurable_const_mul b) hS, smul_apply, smul_eq_mul,
    withDensity_apply _ (measurable_const_mul b hS), withDensity_apply _ hS,
    Measure.restrict_restrict (measurable_const_mul b hS), Measure.restrict_restrict hS]
  have hpre : (b * ·) ⁻¹' S ∩ Ioi 0 = (b * ·) ⁻¹' (S ∩ Ioi 0) := by
    ext r; exact and_congr_right fun _ ↦ ⟨mul_pos hb, (mul_pos_iff_of_pos_left hb).mp⟩
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (α * (b⁻¹ * u) ^ (-α - 1))
  have h_comp : ∫⁻ r in (b * ·) ⁻¹' (S ∩ Ioi 0), ENNReal.ofReal (α * r ^ (-α - 1)) =
      ∫⁻ u in S ∩ Ioi 0, g u ∂(volume.map (b * ·)) := by
    rw [Measure.restrict_map (measurable_const_mul b) (hS.inter measurableSet_Ioi),
      lintegral_map (by fun_prop : Measurable g) (measurable_const_mul b)]
    exact setLIntegral_congr_fun (measurable_const_mul b (hS.inter measurableSet_Ioi)) fun r _ ↦ by
      dsimp only [g]; rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  rw [hpre, h_comp, Real.map_volume_mul_left hb.ne', abs_of_pos (inv_pos.mpr hb),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have h_in : ∫⁻ u in S ∩ Ioi 0, g u = ENNReal.ofReal ((b⁻¹) ^ (-α - 1)) *
      ∫⁻ u in S ∩ Ioi 0, ENNReal.ofReal (α * u ^ (-α - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun (hS.inter measurableSet_Ioi) fun u hu ↦ ?_
    dsimp only [g]; rw [Real.mul_rpow (inv_pos.mpr hb).le hu.2.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.mpr hb).le _)]; congr 1; ring
  rw [h_in, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hb).le]; congr 2
  rw [(by rw [Real.rpow_add (inv_pos.mpr hb), Real.rpow_one] :
    b⁻¹ * (b⁻¹) ^ (-α - 1) = (b⁻¹) ^ (1 + (-α - 1))), (by ring : (1 : ℝ) + (-α - 1) = -α),
    Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv]
/-- Homogeneous scaling $\nu_{\bm{X}}(a C) = a^{-\alpha} \nu_{\bm{X}}(C)$ for $a > 0$, Borel $C$. -/
theorem polarExponentMeasure_smul_set {n : Type*} [Finite n]
    (H : Measure (EuclideanSpace ℝ n)) [SFinite H] (α : ℝ) {a : ℝ} (ha : 0 < a)
    {C : Set (EuclideanSpace ℝ n)} (hC : MeasurableSet C) :
    polarExponentMeasure H α ((a • ·) '' C) =
      ENNReal.ofReal (a ^ (-α)) * polarExponentMeasure H α C := by
  cases nonempty_fintype n
  have himg : (a • ·) '' C = (a⁻¹ • ·) ⁻¹' C := by
    ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [mem_preimage, inv_smul_smul₀ ha.ne'],
      fun hy ↦ ⟨a⁻¹ • y, hy, smul_inv_smul₀ ha.ne' y⟩⟩
  have hE := measurable_polarMul hC
  rw [polarExponentMeasure, Measure.map_apply measurable_polarMul
    (himg ▸ (continuous_const_smul a⁻¹).measurable hC),
    Measure.map_apply measurable_polarMul hC, himg, (by ext ⟨r, w⟩; simp [smul_smul] :
      (fun p : ℝ × EuclideanSpace ℝ n ↦ p.1 • p.2) ⁻¹' ((a⁻¹ • ·) ⁻¹' C) =
        (Prod.map (a⁻¹ * ·) id) ⁻¹' ((fun p : ℝ × EuclideanSpace ℝ n ↦ p.1 • p.2) ⁻¹' C)),
    ← Measure.map_apply ((measurable_const_mul a⁻¹).prodMap measurable_id) hE,
    ← Measure.map_prod_map _ _ (measurable_const_mul a⁻¹) measurable_id,
    map_mul_radialParetoMeasure α (inv_pos.mpr ha), Measure.map_id, Measure.prod_apply hE,
    Measure.prod_apply hE, lintegral_smul_measure, smul_eq_mul, Real.inv_rpow ha.le,
    Real.rpow_neg ha.le]
/-- Additivity of `polarExponentMeasure` in the angular measure $\mathcal{H}$. -/
theorem polarExponentMeasure_add {n : Type*} [Finite n]
    (H₁ H₂ : Measure (EuclideanSpace ℝ n)) [SFinite H₁] [SFinite H₂] (α : ℝ) :
    polarExponentMeasure (H₁ + H₂) α = polarExponentMeasure H₁ α + polarExponentMeasure H₂ α := by
  rw [polarExponentMeasure, polarExponentMeasure, polarExponentMeasure, Measure.prod_add,
    Measure.map_add _ _ measurable_polarMul]
/-- Non-negative scalar linearity of `polarExponentMeasure` in $\mathcal{H}$. -/
theorem polarExponentMeasure_smul_measure {n : Type*} [Finite n]
    (H : Measure (EuclideanSpace ℝ n)) [SFinite H] (α : ℝ) (c : ℝ≥0∞) :
    polarExponentMeasure (c • H) α = c • polarExponentMeasure H α := by
  ext S hS; have hE := measurable_polarMul hS
  rw [polarExponentMeasure, polarExponentMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_polarMul hS, Measure.map_apply measurable_polarMul hS,
    Measure.prod_apply_symm hE, Measure.prod_apply_symm hE, lintegral_smul_measure, smul_eq_mul]
@[simp, grind =] theorem polarExponentMeasure_zero {n : Type*} (α : ℝ) :
    polarExponentMeasure (0 : Measure (EuclideanSpace ℝ n)) α = 0 := by simp [polarExponentMeasure]
/-- Upper-tail box complement $[0, \bm{x}]^c = \{\bm{y} : \exists i, x_i < y_i\}$. -/
def upperCornerSet {n : Type*} (x : n → ℝ) : Set (EuclideanSpace ℝ n) := {y | ∃ i, x i < y i}
theorem upperCornerSet_def {n : Type*} (x : n → ℝ) :
    upperCornerSet x = {y | ∃ i, x i < y i} := by rfl
@[simp, grind =] theorem mem_upperCornerSet_iff {n : Type*} {x : n → ℝ} {y : EuclideanSpace ℝ n} :
    y ∈ upperCornerSet x ↔ ∃ i, x i < y i := by rfl
/-- Every upper-corner set $[0, \bm{x}]^c$ is open in `EuclideanSpace ℝ n`. -/
theorem isOpen_upperCornerSet {n : Type*} [Finite n] (x : n → ℝ) : IsOpen (upperCornerSet x) := by
  cases nonempty_fintype n
  exact (by ext y; simp :
    upperCornerSet x = ⋃ i : n, (fun y : EuclideanSpace ℝ n ↦ y i) ⁻¹' Ioi (x i)) ▸
      isOpen_iUnion fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
/-- Every upper-corner set $[0, \bm{x}]^c$ is Borel measurable. -/
@[measurability] theorem measurableSet_upperCornerSet {n : Type*} [Finite n] (x : n → ℝ) :
    MeasurableSet (upperCornerSet x) := (isOpen_upperCornerSet x).measurableSet
/-- Angular integral $\int \max_i (w_i^\alpha / x_i^\alpha) \, d\mathcal{H}$ for $[0, \bm{x}]^c$. -/
noncomputable def angularTailMeasure {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (α : ℝ) (x : n → ℝ) : ℝ :=
  ∫ w, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w i) ^ α / (x i) ^ α) ∂H
theorem angularTailMeasure_def {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (α : ℝ) (x : n → ℝ) : angularTailMeasure H α x =
      ∫ w, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w i) ^ α / (x i) ^ α) ∂H := by rfl
/-- Scaling $\nu_{\bm{X}}([0, a \bm{x}]^c) = a^{-\alpha} \nu_{\bm{X}}([0, \bm{x}]^c)$ ($a > 0$). -/
theorem angularTailMeasure_smul_vec {n : Type*} [Fintype n] [Nonempty n]
    (H : Measure (EuclideanSpace ℝ n)) (α : ℝ) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {a : ℝ} (ha : 0 < a) :
    angularTailMeasure H α (fun i ↦ a * x i) = a ^ (-α) * angularTailMeasure H α x := by
  rw [angularTailMeasure_def, angularTailMeasure_def, ← integral_const_mul]; congr 1; ext w
  have hd : (fun i ↦ (w i) ^ α / (a * x i) ^ α) =
      fun i ↦ a ^ (-α) * ((w i) ^ α / (x i) ^ α) := by
    ext i; rw [Real.mul_rpow ha.le (hx i).le, Real.rpow_neg ha.le, div_mul_eq_div_div_swap,
      inv_mul_eq_div]
  rw [hd, sup'_mul_nonneg _ _ _ (Real.rpow_nonneg ha.le (-α))]
private theorem rpow_finset_sup'_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {α : ℝ} (hα : 0 < α) :
    (s.sup' hs f) ^ α = s.sup' hs (fun i ↦ (f i) ^ α) := by
  rcases hs with ⟨i₀, hi₀⟩
  have h_sup : 0 ≤ s.sup' ⟨i₀, hi₀⟩ f := le_trans (hf i₀ hi₀) (Finset.le_sup' f hi₀)
  have h_pow : 0 ≤ s.sup' ⟨i₀, hi₀⟩ (fun i ↦ (f i) ^ α) :=
    le_trans (Real.rpow_nonneg (hf i₀ hi₀) α) (Finset.le_sup' (fun i ↦ (f i) ^ α) hi₀)
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun i hi ↦ Real.rpow_le_rpow (hf i hi) (Finset.le_sup' f hi) hα.le)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg h_sup α) h_pow (inv_pos.mpr hα),
    ← Real.rpow_mul h_sup, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hf i hi) α)
    (Finset.le_sup' (fun j ↦ (f j) ^ α) hi) (inv_pos.mpr hα).le
  rwa [← Real.rpow_mul (hf i hi), mul_inv_cancel₀ hα.ne', Real.rpow_one] at h1
/-- Integrability of the angular tail integrand $\max_i (w_i^\alpha / x_i^\alpha)$ on any finite
measure supported on $\mathbb{S}_+^{n-1}$ for $\alpha > 0$ and $\bm{x} > 0$. -/
theorem integrable_angularTailIntegrand {n : Type*} [Fintype n] [Nonempty n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) {α : ℝ} (hα : 0 < α) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    Integrable (fun w : EuclideanSpace ℝ n ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w i) ^ α / (x i) ^ α)) H := by
  refine (integrable_const (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 / (x i) ^ α))).mono'
    (measurable_finset_sup' _ _ fun i ↦
      (((PiLp.continuous_apply 2 _ i).measurable).pow_const α).div_const _).aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr hH] with w hw; obtain ⟨i₀⟩ := ‹Nonempty n›
  rw [Real.norm_of_nonneg (le_trans (div_nonneg (Real.rpow_nonneg (hw.1 i₀) α)
    (Real.rpow_nonneg (hx i₀).le α))
    (Finset.le_sup' (fun i ↦ (w i) ^ α / (x i) ^ α) (Finset.mem_univ i₀)))]
  exact Finset.sup'_le _ _ fun i _ ↦ le_trans (div_le_div_of_nonneg_right
    (Real.rpow_le_one (hw.1 i) (coord_le_one_of_mem_posOrthantSphere hw i) hα.le)
    (Real.rpow_nonneg (hx i).le α)) (Finset.le_sup' (fun j ↦ 1 / (x j) ^ α) (Finset.mem_univ i))
/-- Exact evaluation of `polarExponentMeasure H α` on $[0, \bm{x}]^c$ in `ℝ≥0∞`. -/
theorem polarExponentMeasure_upperCornerSet_ennreal {n : Type*} [Fintype n] [Nonempty n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) {α : ℝ} (hα : 0 < α) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    polarExponentMeasure H α (upperCornerSet x) = ENNReal.ofReal (angularTailMeasure H α x) := by
  rw [polarExponentMeasure, Measure.map_apply measurable_polarMul (measurableSet_upperCornerSet x),
    Measure.prod_apply_symm (measurable_polarMul (measurableSet_upperCornerSet x)),
    angularTailMeasure_def]
  have hae : ∀ᵐ w ∂H, w ∈ posOrthantSphere n := ae_iff.mpr hH
  have hae_nn : 0 ≤ᵐ[H] fun w : EuclideanSpace ℝ n ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (w i) ^ α / (x i) ^ α) :=
    hae.mono fun w hw ↦ by
      obtain ⟨i₀⟩ := ‹Nonempty n›
      exact le_trans (div_nonneg (Real.rpow_nonneg (hw.1 i₀) α) (Real.rpow_nonneg (hx i₀).le α))
        (Finset.le_sup' (fun i ↦ (w i) ^ α / (x i) ^ α) (Finset.mem_univ i₀))
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_angularTailIntegrand hH hα hx) hae_nn]
  refine lintegral_congr_ae (hae.mono fun w hw ↦ ?_)
  let s : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / x i)
  have hs_pos : 0 < s := by
    obtain ⟨i₀, hi₀⟩ := exists_coord_pos_of_mem_posOrthantSphere hw
    exact lt_of_lt_of_le (div_pos hi₀ (hx i₀))
      (Finset.le_sup' (fun i ↦ w i / x i) (Finset.mem_univ i₀))
  have hsm : MeasurableSet {r : ℝ | r • w ∈ upperCornerSet x} :=
    ((continuous_id.smul continuous_const).measurable) (measurableSet_upperCornerSet x)
  have hseq : {r : ℝ | r • w ∈ upperCornerSet x} ∩ Ioi 0 = Ioi s⁻¹ ∩ Ioi 0 := by
    ext r; simp only [mem_inter_iff, mem_ofPred_eq, mem_upperCornerSet_iff, PiLp.smul_apply,
      smul_eq_mul, mem_Ioi]; refine and_congr_left fun hr ↦ ?_
    rw [inv_lt_iff_one_lt_mul₀' hs_pos, mul_comm s r, ← sup'_mul_nonneg _ _ _ hr.le,
      Finset.lt_sup'_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, ?_⟩⟩
    · have h1 := (div_lt_div_iff_of_pos_right (hx i)).mpr hi
      rw [div_self (hx i).ne'] at h1; exact h1.trans_eq (mul_div_assoc r (w i) (x i))
    · apply (div_lt_div_iff_of_pos_right (hx i)).mp
      rw [div_self (hx i).ne']; exact hi.trans_eq (mul_div_assoc r (w i) (x i)).symm
  change radialParetoMeasure α {r : ℝ | r • w ∈ upperCornerSet x} = _
  rw [withDensity_apply _ hsm, Measure.restrict_restrict hsm, hseq,
    ← Measure.restrict_restrict measurableSet_Ioi, ← withDensity_apply _ measurableSet_Ioi,
    radialParetoMeasure_Ioi hα (inv_pos.mpr hs_pos), Real.inv_rpow hs_pos.le,
    Real.rpow_neg hs_pos.le, inv_inv,
    rpow_finset_sup'_nonneg _ _ (fun i _ ↦ div_nonneg (hw.1 i) (hx i).le) hα]
  exact congrArg ENNReal.ofReal
    (Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ Real.div_rpow (hw.1 i) (hx i).le α)
/-- Exact upper-corner formula $\nu_{\bm{X}}([0, \bm{x}]^c) = \int \max_i (w_i^\alpha / x_i^\alpha)
\, d\mathcal{H}(\bm{w})$ for $\bm{x} > 0$. -/
theorem polarExponentMeasure_upperCornerSet {n : Type*} [Fintype n] [Nonempty n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) {α : ℝ} (hα : 0 < α) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    (polarExponentMeasure H α).real (upperCornerSet x) = angularTailMeasure H α x := by
  rw [Measure.real, polarExponentMeasure_upperCornerSet_ennreal hH hα hx, ENNReal.toReal_ofReal]
  rw [angularTailMeasure_def]; refine integral_nonneg_of_ae ((ae_iff.mpr hH).mono fun w hw ↦ ?_)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact le_trans (div_nonneg (Real.rpow_nonneg (hw.1 i₀) α) (Real.rpow_nonneg (hx i₀).le α))
    (Finset.le_sup' (fun i ↦ (w i) ^ α / (x i) ^ α) (Finset.mem_univ i₀))
/-- Polar cone $\{y \in \mathbb{R}^n : r_0 < \|y\|_2 \land \|y\|_2^{-1} y \in B\}$. -/
def polarCone {n : Type*} [Fintype n] (r₀ : ℝ) (B : Set (EuclideanSpace ℝ n)) :
    Set (EuclideanSpace ℝ n) := {y | r₀ < ‖y‖ ∧ ‖y‖⁻¹ • y ∈ B}
theorem polarCone_def {n : Type*} [Fintype n] (r₀ : ℝ) (B : Set (EuclideanSpace ℝ n)) :
    polarCone r₀ B = {y | r₀ < ‖y‖ ∧ ‖y‖⁻¹ • y ∈ B} := by rfl
@[simp, grind =] theorem mem_polarCone_iff {n : Type*} [Fintype n] {r₀ : ℝ}
    {B : Set (EuclideanSpace ℝ n)} {y : EuclideanSpace ℝ n} :
    y ∈ polarCone r₀ B ↔ r₀ < ‖y‖ ∧ ‖y‖⁻¹ • y ∈ B := by rfl
/-- Every polar cone over a Borel measurable angular set $B$ is Borel measurable. -/
theorem measurableSet_polarCone {n : Type*} [Fintype n] (r₀ : ℝ)
    {B : Set (EuclideanSpace ℝ n)} (hB : MeasurableSet B) : MeasurableSet (polarCone r₀ B) :=
  (continuous_norm.measurable measurableSet_Ioi).inter
    (((continuous_norm.measurable.inv).smul measurable_id) hB)
/-- Polar cone evaluation $\nu_{\bm{X}}(\mathrm{polarCone}\ r_0\ B) = r_0^{-\alpha} \mathcal{H}(B)$
in `ℝ≥0∞`. -/
theorem polarExponentMeasure_polarCone {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) {α : ℝ} (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {B : Set (EuclideanSpace ℝ n)} (hB : MeasurableSet B) :
    polarExponentMeasure H α (polarCone r₀ B) = ENNReal.ofReal (r₀ ^ (-α)) * H B := by
  rw [polarExponentMeasure, Measure.map_apply measurable_polarMul (measurableSet_polarCone r₀ hB),
    Measure.prod_apply_symm (measurable_polarMul (measurableSet_polarCone r₀ hB)),
    ← lintegral_indicator_const hB]
  refine lintegral_congr_ae ((ae_iff.mpr hH).mono fun w hw ↦ ?_)
  have hsm : MeasurableSet {r : ℝ | r • w ∈ polarCone r₀ B} :=
    ((continuous_id.smul continuous_const).measurable) (measurableSet_polarCone r₀ hB)
  change radialParetoMeasure α {r : ℝ | r • w ∈ polarCone r₀ B} = _
  rw [withDensity_apply _ hsm, Measure.restrict_restrict hsm]
  by_cases hwB : w ∈ B
  · have h_eq : {r : ℝ | r • w ∈ polarCone r₀ B} ∩ Ioi 0 = Ioi r₀ ∩ Ioi 0 := by
      ext r; simp only [mem_inter_iff, mem_ofPred_eq, mem_polarCone_iff, mem_Ioi]
      refine and_congr_left fun hr ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg hr.le, hw.2, mul_one, smul_smul, inv_mul_cancel₀ hr.ne',
        one_smul]; exact and_iff_left hwB
    rw [indicator_of_mem hwB, h_eq, ← Measure.restrict_restrict measurableSet_Ioi,
      ← withDensity_apply _ measurableSet_Ioi, radialParetoMeasure_Ioi hα hr₀]
  · rw [indicator_of_notMem hwB, (by
      ext r; simp only [mem_inter_iff, mem_ofPred_eq, mem_polarCone_iff, mem_Ioi,
        mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, h2⟩ hr
      rw [norm_smul, Real.norm_of_nonneg hr.le, hw.2, mul_one, smul_smul, inv_mul_cancel₀ hr.ne',
        one_smul] at h2; exact hwB h2 : {r : ℝ | r • w ∈ polarCone r₀ B} ∩ Ioi 0 = ∅),
      Measure.restrict_empty, lintegral_zero_measure]
/-- Real-valued polar cone formula $\nu_{\bm{X}}(\{y : r_0 < \|y\|_2,\, \|y\|_2^{-1} y \in B\})
= r_0^{-\alpha} \mathcal{H}(B)$. -/
theorem polarExponentMeasure_polarCone_real {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) {α : ℝ} (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {B : Set (EuclideanSpace ℝ n)} (hB : MeasurableSet B) :
    (polarExponentMeasure H α).real (polarCone r₀ B) = r₀ ^ (-α) * H.real B := by
  rw [Measure.real, polarExponentMeasure_polarCone hH hα hr₀ hB, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr₀.le (-α)), Measure.real]
/-- Angular measure uniqueness from equality of polar exponent measures ($\alpha > 0$). -/
theorem eq_of_polarExponentMeasure_eq {n : Type*} [Fintype n]
    {H₁ H₂ : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H₁] [IsFiniteMeasure H₂]
    (hH₁ : H₁ (posOrthantSphere n)ᶜ = 0) (hH₂ : H₂ (posOrthantSphere n)ᶜ = 0)
    {α : ℝ} (hα : 0 < α) (heq : polarExponentMeasure H₁ α = polarExponentMeasure H₂ α) :
    H₁ = H₂ := by
  ext B hB; have h1 := polarExponentMeasure_polarCone hH₁ hα zero_lt_one hB
  have h2 := polarExponentMeasure_polarCone hH₂ hα zero_lt_one hB
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1 h2; rw [← h1, heq, h2]
/-- Restricted angular measure uniqueness on $\mathbb{S}_+^{n-1}$ from polar exponent equality. -/
theorem eq_restrict_posOrthantSphere_of_polarExponentMeasure_eq {n : Type*} [Fintype n]
    {H₁ H₂ : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H₁] [IsFiniteMeasure H₂]
    (hH₁ : H₁ (posOrthantSphere n)ᶜ = 0) (hH₂ : H₂ (posOrthantSphere n)ᶜ = 0)
    {α : ℝ} (hα : 0 < α) (heq : polarExponentMeasure H₁ α = polarExponentMeasure H₂ α) :
    H₁.restrict (posOrthantSphere n) = H₂.restrict (posOrthantSphere n) := by
  rw [eq_of_polarExponentMeasure_eq hH₁ hH₂ hα heq]
/-- The complement of the non-negative orthant is Borel measurable in `EuclideanSpace ℝ n`. -/
@[measurability] theorem measurableSet_not_nonneg {n : Type*} [Finite n] :
    MeasurableSet {y : EuclideanSpace ℝ n | ¬ ∀ i, 0 ≤ y i} := by
  cases nonempty_fintype n
  exact (by ext y; simp : {y : EuclideanSpace ℝ n | ¬ ∀ i, 0 ≤ y i} =
    (⋂ i : n, (fun y : EuclideanSpace ℝ n ↦ y i) ⁻¹' Ici (0 : ℝ))ᶜ) ▸
      (isClosed_iInter fun i : n ↦
        (isClosed_Ici : IsClosed (Ici (0 : ℝ))).preimage
          (PiLp.continuous_apply 2 _ i)).measurableSet.compl
/-- `polarExponentMeasure H α` vanishes outside the non-negative orthant when `H` is supported on
$\mathbb{S}_+^{n-1}$. -/
theorem polarExponentMeasure_not_nonneg_eq_zero {n : Type*} [Fintype n]
    {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) (α : ℝ) :
    polarExponentMeasure H α {y | ¬ ∀ i, 0 ≤ y i} = 0 := by
  have hm := measurableSet_not_nonneg (n := n)
  rw [polarExponentMeasure, Measure.map_apply measurable_polarMul hm,
    Measure.prod_apply_symm (measurable_polarMul hm), ← lintegral_zero (μ := H)]
  refine lintegral_congr_ae ((ae_iff.mpr hH).mono fun w hw ↦ ?_)
  have hsm : MeasurableSet {r : ℝ | ¬ ∀ i, 0 ≤ (r • w) i} :=
    ((continuous_id.smul continuous_const).measurable) hm
  change radialParetoMeasure α {r : ℝ | ¬ ∀ i, 0 ≤ (r • w) i} = 0
  rw [withDensity_apply _ hsm, Measure.restrict_restrict hsm]
  have hemp : {r : ℝ | ¬ ∀ i, 0 ≤ (r • w) i} ∩ Ioi 0 = ∅ := by
    ext r; simp only [mem_inter_iff, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mem_Ioi,
      mem_empty_iff_false, iff_false, not_and]
    exact fun hnot hr ↦ hnot fun i ↦ mul_nonneg hr.le (hw.1 i)
  rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
/-- Every positive coordinate hyperplane `{y | y i = c}` ($c > 0$) is null for
`polarExponentMeasure H α`. -/
theorem polarExponentMeasure_coord_eq_zero {n : Type*} [Finite n]
    (H : Measure (EuclideanSpace ℝ n)) [SFinite H] (α : ℝ) (i : n) {c : ℝ} (hc : 0 < c) :
    polarExponentMeasure H α {y | y i = c} = 0 := by
  cases nonempty_fintype n
  have hm : MeasurableSet {y : EuclideanSpace ℝ n | y i = c} :=
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i)).measurableSet
  rw [polarExponentMeasure, Measure.map_apply measurable_polarMul hm,
    Measure.prod_apply_symm (measurable_polarMul hm), ← lintegral_zero (μ := H)]
  refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hsm : MeasurableSet {r : ℝ | (r • w) i = c} :=
    ((continuous_id.smul continuous_const).measurable) hm
  change radialParetoMeasure α {r : ℝ | (r • w) i = c} = 0
  rw [withDensity_apply _ hsm, Measure.restrict_restrict hsm, Measure.restrict_eq_zero.mpr ?_,
    lintegral_zero_measure]
  by_cases hwi : w i = 0
  · rw [(by ext r; simp [hwi, hc.ne] : {r : ℝ | (r • w) i = c} ∩ Ioi 0 = ∅), measure_empty]
  · exact measure_mono_null (t := {c / w i})
      (fun r hr ↦ by rw [mem_singleton_iff, eq_div_iff hwi]; exact hr.1) Real.volume_singleton
end Papers.arxiv_2607_24518

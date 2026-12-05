module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.Preliminaries

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Classical Bias and Robust Classical Rigidity for the Grothendieck Game

This module formalizes Section 3 (`Classical Rigidity`) of arXiv:2610.06755v1 for the
$n$-dimensional Grothendieck game $G_n$:

1. **Deterministic Moment Vectors and Classical Bias** (Section 3.1):
   - `detMomentVec`: the spherical first-moment vector
     $T_f = \mathbb{E}_{x \sim \sigma_n}[f(x) x] \in \mathbb{R}^n$.
   - `grothendieckGame_detBias_eq_inner_detMomentVec_div`:
     $\beta(G_n, (a, b)) = \langle T_a, T_b \rangle / z_n$.
   - `norm_detMomentVec_le`: $\|T_f\|_2 \le z_n$ for every
     measurable $f : S^{n-1} \to [-1, 1]$.
   - `halfspaceDetStrategy`, `detMomentVec_halfspaceDetStrategy_a`,
     `detMomentVec_halfspaceDetStrategy_b`, `grothendieckGame_detBias_halfspaceDetStrategy`:
     the optimal halfspace strategy $a_c(x) = \mathrm{sgn}\langle c, x \rangle$,
     $b_c(y) = \mathrm{sgn}\langle c, y \rangle$.
   - `grothendieckGame_optDetBias`, `grothendieckGame_optClassicalBias`:
     $\beta_{\mathrm{cl}}(G_n) = \beta_{\mathrm{det}}(G_n) = z_n$.
   - `grothendieckGame_detBias_eq_zConst_iff`: exact almost-everywhere characterization of optimal
     deterministic strategies as halfspace strategies.
2. **Spherical Small-Ball Constant and Inequality** (Section 3.2):
   - `classicalRigidityConst`: the constant $K_1 = K_2 = 1$, $K_n = (n - 1) z_n$ ($n \ge 3$).
   - `prob_abs_eval_le_of_le_one` and
     `prob_abs_inner_le_of_le_one`: $\Pr_{x \sim \sigma_n}(|\langle c, x \rangle| \le \delta)
     \le K_n \delta$ for $0 \le \delta \le 1$.
   - `one_le_classicalRigidityConst`, `classicalRigidityConst_le_sqrt`,
     `one_div_two_mul_classicalRigidityConst_le_zConst`: bounds $1 \le K_n$, $K_n \le \sqrt{n}$
     ($n \ge 3$), and $\frac{1}{2 K_n} \le z_n$.
3. **Robust Classical Rigidity** (Section 3.2):
   - `weighted_errors_eq` and `weighted_error_ge_sq_div`:
     weighted disagreement identity and layer-cake lower bound.
   - `classical_rigidity`: every $\varepsilon$-optimal
     deterministic strategy is within $2\sqrt{z_n K_n}\sqrt{\varepsilon}$ of a halfspace strategy.
   - `classical_rigidity_shared_randomness`: extension via Jensen's inequality to classical
     strategies with shared randomness.

## Source correspondence

- `main.tex` lines 57–234:
  - Section 3.1 (lines 69–112): `detMomentVec`,
    `grothendieckGame_detBias_eq_inner_detMomentVec_div`,
    `norm_detMomentVec_le`, `halfspaceDetStrategy`,
    `grothendieckGame_optDetBias`, `grothendieckGame_optClassicalBias`,
    `grothendieckGame_detBias_eq_zConst_iff`.
  - Section 3.2 (lines 113–234): `classicalRigidityConst`,
    `prob_abs_eval_le_of_le_one`,
    `prob_abs_inner_le_of_le_one`, `one_le_classicalRigidityConst`,
    `classicalRigidityConst_le_sqrt`, `one_div_two_mul_classicalRigidityConst_le_zConst`,
    `weighted_errors_eq`, `weighted_error_ge_sq_div`,
    `classical_rigidity`,
    `classical_rigidity_shared_randomness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
/-! ### Private Geometric and Analytic Helpers -/

/-- Helper definition: in dimension $n \ge 1$, the first standard basis vector on `Sphere n`. -/
private noncomputable def basisSphere {n : ℕ} (hn : 1 ≤ n) : Sphere n :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp
    nlinarith [norm_nonneg (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))]⟩

/-- Helper lemma: every coordinate of a point on `Sphere n` has absolute value at most $1$. -/
private lemma abs_eval_sphere_le_one {n : ℕ} (i : Fin n) (x : Sphere n) :
    |(x : EuclideanSpace ℝ (Fin n)) i| ≤ 1 :=
  calc |(x : EuclideanSpace ℝ (Fin n)) i|
      ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin n)) i
    _ = 1 := norm_coe_sphere x

/-- Helper lemma: on `Sphere 1`, every coordinate has absolute value $1$. -/
private lemma abs_eval_sphere_one (i : Fin 1) (x : Sphere 1) :
    |(x : EuclideanSpace ℝ (Fin 1)) i| = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 1))
  rw [norm_coe_sphere, one_pow, Fintype.sum_unique, Real.norm_eq_abs] at hsq
  have hi : (default : Fin 1) = i := Subsingleton.elim _ _
  rw [hi] at hsq
  nlinarith [abs_nonneg ((x : EuclideanSpace ℝ (Fin 1)) i)]

/-- Helper lemma: for any unit vector $c \in S^{n-1}$ ($n \ge 1$), there is a measure-preserving
orthogonal transformation of $S^{n-1}$ sending $\langle c, x \rangle$ to the $0$-th coordinate. -/
private lemma exists_sphere_rotation_coord {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    ∃ fs : Sphere n → Sphere n,
      Measurable fs ∧
      (sigmaMeasure n).map fs = sigmaMeasure n ∧
      ∀ x : Sphere n,
        ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          (fs x : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, by omega⟩
  obtain ⟨f, hf⟩ :=
    TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (c : EuclideanSpace ℝ (Fin n)) i₀
  let eFin : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n := finCongr hfin
  let f' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    f.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin)
  let fs : Sphere n → Sphere n := Subtype.map f' fun x hx ↦ by simpa using hx
  refine ⟨fs, f'.continuous.measurable.subtype_map _, f'.map_uniformSphereMeasure, fun x ↦ ?_⟩
  rw [hf (x : EuclideanSpace ℝ (Fin n)), norm_coe_sphere, one_mul]
  rfl

/-- Helper lemma: measurability of $x \mapsto \langle c, x \rangle$ on `Sphere n`. -/
private lemma measurable_inner_sphere {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x : Sphere n ↦ ⟪c, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
  continuous_inner.measurable.comp (measurable_const.prodMk continuous_subtype_val.measurable)

/-- Helper lemma: for any measurable $f : S^{n-1} \to [-1, 1]$, $x \mapsto f(x) x$ is integrable
with respect to $\sigma_n$. -/
private lemma integrable_smul_coe_sphere {n : ℕ} (hn : 1 ≤ n) {f : Sphere n → ℝ}
    (hf_meas : Measurable f) (hf_abs : ∀ x, |f x| ≤ 1) :
    Integrable (fun x : Sphere n ↦ f x • (x : EuclideanSpace ℝ (Fin n))) (sigmaMeasure n) := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  refine Integrable.of_bound
    (hf_meas.smul continuous_subtype_val.measurable).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_coe_sphere, mul_one]
  exact hf_abs x

/-- Helper lemma: $x \mapsto |\langle c, x \rangle|$ is integrable with respect to $\sigma_n$. -/
private lemma integrable_abs_inner_sphere {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    Integrable
      (fun x : Sphere n ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|)
      (sigmaMeasure n) := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  refine Integrable.of_bound
    (continuous_abs.measurable.comp (measurable_inner_sphere _)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_inner_coe_sphere_le_one c x

/-- Helper lemma: $\mathrm{sgn}(t) \cdot t = |t|$ for every $t \in \mathbb{R}$. -/
private lemma sgn_mul_self_arg (t : ℝ) : sgn t * t = |t| := by
  conv_lhs => arg 2; rw [← sgn_mul_abs t]
  rw [← mul_assoc, sgn_mul_self, one_mul]

/-- Helper lemma: $x \mapsto f(x) \langle c, x \rangle$ is integrable for measurable $f$ with
$|f(x)| \le 1$. -/
private lemma integrable_mul_inner_sphere {n : ℕ} (hn : 1 ≤ n) (c : Sphere n)
    {f : Sphere n → ℝ} (hf_meas : Measurable f) (hf_abs : ∀ x, |f x| ≤ 1) :
    Integrable
      (fun x : Sphere n ↦ f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ)
      (sigmaMeasure n) := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  refine Integrable.of_bound (hf_meas.mul (measurable_inner_sphere _)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |f x| * |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|
      ≤ 1 * 1 := mul_le_mul (hf_abs x) (abs_inner_coe_sphere_le_one c x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Helper lemma: $\mathbb{E}_{x \sim \sigma_n}[|\langle c, x \rangle|] = z_n$. -/
private lemma integral_abs_inner_left_sigmaMeasure {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    (∫ x : Sphere n,
      |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| ∂sigmaMeasure n) =
      zConst n := by
  simpa only [real_inner_comm (c : EuclideanSpace ℝ (Fin n))] using
    integral_abs_inner_sigmaMeasure hn c

/-- Helper lemma: reflection $R_c(x) = 2\langle c, x \rangle c - x$ across the line $\mathbb{R} c$
for a unit vector $c \in S^{n-1}$. -/
private noncomputable def lineReflection {n : ℕ} (c : Sphere n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let cVec : EuclideanSpace ℝ (Fin n) := c
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ (2 * ⟪cVec, x⟫_ℝ) • cVec - x
      map_add' := fun x y ↦ by simp only [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; ring_nf }
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp [L]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_coe_sphere, mul_one, sq_abs,
        inner_smul_left]
      simp only [conj_trivial]
      ring
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  have hinv : ∀ x, L (L x) = x := fun x ↦ by
    have hc : ⟪cVec, cVec⟫_ℝ = 1 := inner_coe_sphere_self c
    dsimp [L]
    rw [inner_sub_right, inner_smul_right, hc, mul_one,
      show 2 * (2 * ⟪cVec, x⟫_ℝ - ⟪cVec, x⟫_ℝ) = 2 * ⟪cVec, x⟫_ℝ by ring]
    abel
  { toLinearEquiv := LinearEquiv.ofLinearMap L L (LinearMap.ext hinv) (LinearMap.ext hinv)
    norm_map' := hnorm }

/-- Helper lemma: for $a > 0$, `(betaMeasure a a).real (Icc u₀ u₁)` equals the integral of
`betaPDFReal a a` over `Icc u₀ u₁`. -/
private lemma betaMeasure_real_Icc_eq_integral {a : ℝ} (ha : 0 < a) (u₀ u₁ : ℝ) :
    (betaMeasure a a).real (Icc u₀ u₁) = ∫ t in Icc u₀ u₁, betaPDFReal a a t := by
  have h1 : (betaMeasure a a).real (Icc u₀ u₁) =
      ∫ t, (Icc u₀ u₁).indicator (fun _ ↦ (1 : ℝ)) t ∂betaMeasure a a := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, TauCeti.Probability.integral_betaMeasure_eq ha ha]
  have hrew : (fun t : ℝ ↦ betaPDFReal a a t • (Icc u₀ u₁).indicator (fun _ ↦ (1 : ℝ)) t) =
      (Icc u₀ u₁).indicator (betaPDFReal a a) := by
    ext t
    by_cases ht : t ∈ Icc u₀ u₁ <;> simp [ht]
  rw [hrew, integral_indicator measurableSet_Icc]

/-- The equator $\{x \in S^{n-1} : \langle c, x \rangle = 0\}$ is $\sigma_n$-null for every
$n \ge 1$ and $c \in S^{n-1}$. -/
theorem measure_inner_eq_zero_sigmaMeasure {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    sigmaMeasure n
      {x : Sphere n | ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0} =
      0 := by
  obtain ⟨fs, hfs_meas, hfs_map, hfs_coord⟩ := exists_sphere_rotation_coord hn c
  let j₀ : Fin n := ⟨0, hn⟩
  have hpre :
      {x : Sphere n | ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0} =
        fs ⁻¹' {y : Sphere n | (y : EuclideanSpace ℝ (Fin n)) j₀ = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, hfs_coord x]
    rfl
  have hset_meas : MeasurableSet {y : Sphere n | (y : EuclideanSpace ℝ (Fin n)) j₀ = 0} :=
    isClosed_eq ((PiLp.continuous_apply 2 _ j₀).comp continuous_subtype_val) continuous_const
      |>.measurableSet
  rw [hpre, ← Measure.map_apply hfs_meas hset_meas, hfs_map]
  by_cases hn1 : n = 1
  · subst hn1
    have hempty : {y : Sphere 1 | (y : EuclideanSpace ℝ (Fin 1)) j₀ = 0} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      have h1 := abs_eval_sphere_one j₀ y
      rw [hy, abs_zero] at h1
      norm_num at h1
    rw [hempty, measure_empty]
  · have hn2 : 2 ≤ n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    let g : Sphere n → ℝ := fun y ↦ ((y : EuclideanSpace ℝ (Fin n)) j₀ + 1) / 2
    have hg_meas : Measurable g := by fun_prop
    have hpre2 : {y : Sphere n | (y : EuclideanSpace ℝ (Fin n)) j₀ = 0} =
        g ⁻¹' {(1 / 2 : ℝ)} := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, g]
      constructor <;> intro h <;> linarith
    rw [hpre2, ← Measure.map_apply hg_meas (measurableSet_singleton _)]
    change ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u ↦ (u.val j₀ + 1) / 2)) {(1 / 2 : ℝ)} = 0
    rw [TauCeti.Probability.map_add_one_div_two_eval_uniformSphereMeasure j₀,
      TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton _)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- Almost every point $x \sim \sigma_n$ satisfies $\langle c, x \rangle \ne 0$. -/
theorem ae_inner_ne_zero_sigmaMeasure {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    ∀ᵐ x : Sphere n ∂sigmaMeasure n,
      ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ≠ 0 := by
  rw [ae_iff]
  have hset :
      {x : Sphere n | ¬ ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ≠ 0} =
      {x : Sphere n | ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0} := by
    ext x
    simp
  rw [hset]
  exact measure_inner_eq_zero_sigmaMeasure hn c

/-! ### 1. Deterministic Moment Vectors and Classical Bias -/

/-- The spherical first-moment vector $T_f = \mathbb{E}_{x \sim \sigma_n}[f(x) x] \in \mathbb{R}^n$
associated with a response function $f : S^{n-1} \to \mathbb{R}$. -/
noncomputable def detMomentVec {n : ℕ} (f : Sphere n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ x : Sphere n, f x • (x : EuclideanSpace ℝ (Fin n)) ∂sigmaMeasure n

/-- Definitional expansion of `detMomentVec`. -/
lemma detMomentVec_def {n : ℕ} (f : Sphere n → ℝ) :
    detMomentVec f = ∫ x : Sphere n, f x • (x : EuclideanSpace ℝ (Fin n)) ∂sigmaMeasure n := by
  rfl

/-- Inner product of any vector $c \in \mathbb{R}^n$ with `detMomentVec f` for a measurable
bounded function $f : S^{n-1} \to [-1, 1]$. -/
lemma inner_detMomentVec {n : ℕ} (hn : 1 ≤ n) {f : Sphere n → ℝ}
    (hf_meas : Measurable f) (hf_abs : ∀ x, |f x| ≤ 1) (c : EuclideanSpace ℝ (Fin n)) :
    ⟪c, detMomentVec f⟫_ℝ =
      ∫ x : Sphere n, f x * ⟪c, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ∂sigmaMeasure n := by
  rw [detMomentVec_def, ← integral_inner (integrable_smul_coe_sphere hn hf_meas hf_abs) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_smul_right]

/-- The bias of a deterministic strategy $S = (a, b)$ in the Grothendieck game $G_n$ equals
$\langle T_a, T_b \rangle / z_n$. -/
theorem grothendieckGame_detBias_eq_inner_detMomentVec_div {n : ℕ} (hn : 1 ≤ n)
    (S : DetStrategy (Sphere n) (Sphere n)) :
    (grothendieckGame n hn).detBias S =
      ⟪detMomentVec S.a, detMomentVec S.b⟫_ℝ / zConst n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  rw [grothendieckGame_detBias_eq]
  have hrew : (fun p : Sphere n × Sphere n ↦
      (⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ / zConst n) *
        (S.a p.1 * S.b p.2)) =
      fun p ↦ (S.a p.1 * S.b p.2 *
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) / zConst n := by
    ext p; ring
  rw [hrew, integral_div]
  congr 1
  have hint : Integrable
      (fun p : Sphere n × Sphere n ↦
        S.a p.1 * S.b p.2 *
          ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ)
      ((sigmaMeasure n).prod (sigmaMeasure n)) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact (((S.measurable_a.comp measurable_fst).mul (S.measurable_b.comp measurable_snd)).mul
        (continuous_inner.measurable.comp
          ((continuous_subtype_val.comp continuous_fst).measurable.prodMk
            (continuous_subtype_val.comp continuous_snd).measurable))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, S.abs_a, S.abs_b, one_mul, one_mul]
      exact abs_inner_coe_sphere_le_one p.1 p.2
  rw [integral_prod _ hint]
  have hinner_y (x : Sphere n) :
      (∫ y : Sphere n,
        S.a x * S.b y * ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ
        ∂sigmaMeasure n) =
        ⟪detMomentVec S.b, S.a x • (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    have hmul : (fun y : Sphere n ↦
        S.a x * S.b y * ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ) =
        fun y ↦ S.a x * (S.b y *
          ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
      ext y; ring
    rw [hmul, integral_const_mul,
      ← inner_detMomentVec hn S.measurable_b (fun y ↦ (S.abs_b y).le),
      real_inner_comm, inner_smul_right]
  simp_rw [hinner_y]
  rw [integral_inner (integrable_smul_coe_sphere hn S.measurable_a (fun x ↦ (S.abs_a x).le)),
    ← detMomentVec_def, real_inner_comm]

/-- For every measurable function $f : S^{n-1} \to [-1, 1]$ ($n \ge 1$), the moment vector
$T_f = \mathbb{E}_{x \sim \sigma_n}[f(x) x]$ satisfies $\|T_f\|_2 \le z_n$. -/
theorem norm_detMomentVec_le {n : ℕ} (hn : 1 ≤ n) {f : Sphere n → ℝ}
    (hf_meas : Measurable f) (hf_abs : ∀ x, |f x| ≤ 1) :
    ‖detMomentVec f‖ ≤ zConst n := by
  by_cases h0 : detMomentVec f = 0
  · rw [h0, norm_zero]
    exact (zConst_pos hn).le
  · have hpos : 0 < ‖detMomentVec f‖ := norm_pos_iff.mpr h0
    let c : Sphere n := ⟨(‖detMomentVec f‖)⁻¹ • detMomentVec f, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
    have hnorm_eq : ‖detMomentVec f‖ = ⟪(c : EuclideanSpace ℝ (Fin n)), detMomentVec f⟫_ℝ := by
      change ‖detMomentVec f‖ = ⟪(‖detMomentVec f‖)⁻¹ • detMomentVec f, detMomentVec f⟫_ℝ
      rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp [hpos.ne']
    calc ‖detMomentVec f‖
        = ∫ x : Sphere n,
            f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ
            ∂sigmaMeasure n := by
          rw [hnorm_eq, inner_detMomentVec hn hf_meas hf_abs]
      _ ≤ ∫ x : Sphere n,
            |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|
            ∂sigmaMeasure n := by
          refine integral_mono (integrable_mul_inner_sphere hn c hf_meas hf_abs)
            (integrable_abs_inner_sphere hn c) fun x ↦ ?_
          calc f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ
              ≤ |f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| :=
                le_abs_self _
            _ = |f x| * |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| :=
                abs_mul _ _
            _ ≤ 1 * |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| :=
                mul_le_mul_of_nonneg_right (hf_abs x) (abs_nonneg _)
            _ = |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| := one_mul _
      _ = zConst n := integral_abs_inner_left_sigmaMeasure hn c

/-- For any deterministic strategy $S = (a, b)$, Alice's moment vector satisfies
$\|T_a\|_2 \le z_n$. -/
theorem norm_detMomentVec_a_le {n : ℕ} (hn : 1 ≤ n) (S : DetStrategy (Sphere n) (Sphere n)) :
    ‖detMomentVec S.a‖ ≤ zConst n :=
  norm_detMomentVec_le hn S.measurable_a fun x ↦ (S.abs_a x).le

/-- For any deterministic strategy $S = (a, b)$, Bob's moment vector satisfies
$\|T_b\|_2 \le z_n$. -/
theorem norm_detMomentVec_b_le {n : ℕ} (hn : 1 ≤ n) (S : DetStrategy (Sphere n) (Sphere n)) :
    ‖detMomentVec S.b‖ ≤ zConst n :=
  norm_detMomentVec_le hn S.measurable_b fun y ↦ (S.abs_b y).le

/-- Every deterministic strategy for the Grothendieck game $G_n$ has bias at most $z_n$. -/
theorem grothendieckGame_detBias_le {n : ℕ} (hn : 1 ≤ n)
    (S : DetStrategy (Sphere n) (Sphere n)) :
    (grothendieckGame n hn).detBias S ≤ zConst n := by
  have hz : 0 < zConst n := zConst_pos hn
  rw [grothendieckGame_detBias_eq_inner_detMomentVec_div hn S, div_le_iff₀ hz]
  calc ⟪detMomentVec S.a, detMomentVec S.b⟫_ℝ
      ≤ ‖detMomentVec S.a‖ * ‖detMomentVec S.b‖ := real_inner_le_norm _ _
    _ ≤ zConst n * zConst n :=
        mul_le_mul (norm_detMomentVec_a_le hn S) (norm_detMomentVec_b_le hn S)
          (norm_nonneg _) hz.le

/-- The deterministic halfspace strategy $S_c = (a_c, b_c)$ associated with a unit vector
$c \in S^{n-1}$, defined by $a_c(x) = \mathrm{sgn}\langle c, x \rangle$ and
$b_c(y) = \mathrm{sgn}\langle c, y \rangle$. -/
noncomputable def halfspaceDetStrategy (n : ℕ) (c : Sphere n) :
    DetStrategy (Sphere n) (Sphere n) where
  a x := sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ
  b y := sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ
  measurable_a := measurable_sgn.comp (measurable_inner_sphere _)
  measurable_b := measurable_sgn.comp (measurable_inner_sphere _)
  abs_a _ := abs_sgn _
  abs_b _ := abs_sgn _

/-- Evaluation of Alice's map in `halfspaceDetStrategy n c`. -/
@[simp, grind =]
lemma halfspaceDetStrategy_a (n : ℕ) (c x : Sphere n) :
    (halfspaceDetStrategy n c).a x =
      sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  rfl

/-- Evaluation of Bob's map in `halfspaceDetStrategy n c`. -/
@[simp, grind =]
lemma halfspaceDetStrategy_b (n : ℕ) (c y : Sphere n) :
    (halfspaceDetStrategy n c).b y =
      sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  rfl

/-- By rotational invariance, the moment vector of Alice's halfspace map
$a_c(x) = \mathrm{sgn}\langle c, x \rangle$ equals $z_n c$. -/
theorem detMomentVec_halfspaceDetStrategy_a {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    detMomentVec (halfspaceDetStrategy n c).a = zConst n • (c : EuclideanSpace ℝ (Fin n)) := by
  let v : EuclideanSpace ℝ (Fin n) := detMomentVec (halfspaceDetStrategy n c).a
  have hcv : ⟪(c : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = zConst n := by
    rw [inner_detMomentVec hn (halfspaceDetStrategy n c).measurable_a
      (fun x ↦ ((halfspaceDetStrategy n c).abs_a x).le)]
    calc ∫ x : Sphere n, (halfspaceDetStrategy n c).a x *
            ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ∂sigmaMeasure n
        = ∫ x : Sphere n,
            |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|
            ∂sigmaMeasure n := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [halfspaceDetStrategy_a, sgn_mul_self_arg]
      _ = zConst n := integral_abs_inner_left_sigmaMeasure hn c
  let w : EuclideanSpace ℝ (Fin n) := v - zConst n • (c : EuclideanSpace ℝ (Fin n))
  have hcw : ⟪(c : EuclideanSpace ℝ (Fin n)), w⟫_ℝ = 0 := by
    dsimp [w]
    rw [inner_sub_right, inner_smul_right, inner_coe_sphere_self, hcv, mul_one, sub_self]
  let R := lineReflection c
  let Rs : Sphere n → Sphere n := Subtype.map R fun x hx ↦ by simpa using hx
  have hRs_meas : Measurable Rs := R.continuous.measurable.subtype_map _
  have hRs_map : (sigmaMeasure n).map Rs = sigmaMeasure n := R.map_uniformSphereMeasure
  have hRc (x : Sphere n) :
      ⟪(c : EuclideanSpace ℝ (Fin n)), (Rs x : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    change ⟪(c : EuclideanSpace ℝ (Fin n)),
      (2 * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) •
        (c : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = _
    rw [inner_sub_right, inner_smul_right, inner_coe_sphere_self]
    ring
  have hRw (x : Sphere n) :
      ⟪w, (Rs x : EuclideanSpace ℝ (Fin n))⟫_ℝ = -⟪w, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    change ⟪w, (2 * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) •
        (c : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = _
    rw [inner_sub_right, inner_smul_right, real_inner_comm (c : EuclideanSpace ℝ (Fin n)) w, hcw,
      mul_zero, zero_sub]
  have hwv : ⟪w, v⟫_ℝ = 0 := by
    have h1 : ⟪w, v⟫_ℝ =
        ∫ x : Sphere n, (halfspaceDetStrategy n c).a x *
          ⟪w, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ∂sigmaMeasure n :=
      inner_detMomentVec hn (halfspaceDetStrategy n c).measurable_a
        (fun x ↦ ((halfspaceDetStrategy n c).abs_a x).le) w
    have hmeas_g : Measurable (fun y : Sphere n ↦
        (halfspaceDetStrategy n c).a y * ⟪w, (y : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
      (halfspaceDetStrategy n c).measurable_a.mul (measurable_inner_sphere w)
    have hneg : ⟪w, v⟫_ℝ = -⟪w, v⟫_ℝ := by
      conv_lhs =>
        rw [h1, ← hRs_map, integral_map hRs_meas.aemeasurable hmeas_g.aestronglyMeasurable]
      rw [h1, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [halfspaceDetStrategy_a, halfspaceDetStrategy_a, hRc x, hRw x, mul_neg]
    linarith
  have hww : ⟪w, w⟫_ℝ = 0 := by
    conv_lhs => rw [show w = v - zConst n • (c : EuclideanSpace ℝ (Fin n)) from rfl]
    rw [inner_sub_right, inner_smul_right, real_inner_comm (c : EuclideanSpace ℝ (Fin n)) w, hcw,
      mul_zero, sub_zero]
    exact hwv
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)

/-- By rotational invariance, the moment vector of Bob's halfspace map
$b_c(y) = \mathrm{sgn}\langle c, y \rangle$ equals $z_n c$. -/
theorem detMomentVec_halfspaceDetStrategy_b {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    detMomentVec (halfspaceDetStrategy n c).b = zConst n • (c : EuclideanSpace ℝ (Fin n)) :=
  detMomentVec_halfspaceDetStrategy_a hn c

/-- Every halfspace strategy `halfspaceDetStrategy n c` attains bias $z_n$ in the Grothendieck
game $G_n$. -/
theorem grothendieckGame_detBias_halfspaceDetStrategy {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    (grothendieckGame n hn).detBias (halfspaceDetStrategy n c) = zConst n := by
  have hz : zConst n ≠ 0 := (zConst_pos hn).ne'
  rw [grothendieckGame_detBias_eq_inner_detMomentVec_div hn,
    detMomentVec_halfspaceDetStrategy_a hn c, detMomentVec_halfspaceDetStrategy_b hn c,
    inner_smul_left, inner_smul_right, inner_coe_sphere_self]
  simp only [conj_trivial, mul_one]
  field_simp [hz]

/-- The optimal deterministic bias of the Grothendieck game $G_n$ equals $z_n$. -/
theorem grothendieckGame_optDetBias {n : ℕ} (hn : 1 ≤ n) :
    (grothendieckGame n hn).optDetBias = zConst n := by
  apply le_antisymm
  · rw [XORGame.optDetBias_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨S, rfl⟩
    exact grothendieckGame_detBias_le hn S
  · rw [← grothendieckGame_detBias_halfspaceDetStrategy hn (basisSphere hn)]
    exact (grothendieckGame n hn).detBias_le_optDetBias (halfspaceDetStrategy n (basisSphere hn))

/-- The optimal classical bias of the Grothendieck game $G_n$ equals $z_n$. -/
theorem grothendieckGame_optClassicalBias {n : ℕ} (hn : 1 ≤ n) :
    (grothendieckGame n hn).optClassicalBias = zConst n := by
  rw [XORGame.optClassicalBias_eq_optDetBias, grothendieckGame_optDetBias hn]

/-- A deterministic strategy $S = (a, b)$ attains the optimal bias $z_n$ in $G_n$ if and only if
its moment vectors satisfy $T_a = T_b$ and $\|T_a\|_2 = z_n$. -/
theorem grothendieckGame_detBias_eq_zConst_iff_momentVec {n : ℕ} (hn : 1 ≤ n)
    (S : DetStrategy (Sphere n) (Sphere n)) :
    (grothendieckGame n hn).detBias S = zConst n ↔
      detMomentVec S.a = detMomentVec S.b ∧ ‖detMomentVec S.a‖ = zConst n := by
  have hz : 0 < zConst n := zConst_pos hn
  rw [grothendieckGame_detBias_eq_inner_detMomentVec_div hn S, div_eq_iff hz.ne']
  constructor
  · intro hinner
    have ha : ‖detMomentVec S.a‖ ≤ zConst n := norm_detMomentVec_a_le hn S
    have hb : ‖detMomentVec S.b‖ ≤ zConst n := norm_detMomentVec_b_le hn S
    have hdiff_sq : ‖detMomentVec S.a - detMomentVec S.b‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hinner]
      nlinarith [norm_nonneg (detMomentVec S.a), norm_nonneg (detMomentVec S.b)]
    have hdiff0 : ‖detMomentVec S.a - detMomentVec S.b‖ = 0 := by
      nlinarith [norm_nonneg (detMomentVec S.a - detMomentVec S.b)]
    have heq : detMomentVec S.a = detMomentVec S.b := sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
    refine ⟨heq, ?_⟩
    rw [← heq, real_inner_self_eq_norm_sq] at hinner
    nlinarith [norm_nonneg (detMomentVec S.a)]
  · rintro ⟨heq, hnorm⟩
    rw [← heq, real_inner_self_eq_norm_sq, hnorm, sq]

/-- A deterministic strategy $S = (a, b)$ for the Grothendieck game $G_n$ attains the optimal bias
$z_n$ if and only if there exists a unit vector $c \in S^{n-1}$ such that
$a(x) = \mathrm{sgn}\langle c, x \rangle$ and $b(y) = \mathrm{sgn}\langle c, y \rangle$ for
$\sigma_n$-almost every $x$ and $y$. -/
theorem grothendieckGame_detBias_eq_zConst_iff {n : ℕ} (hn : 1 ≤ n)
    (S : DetStrategy (Sphere n) (Sphere n)) :
    (grothendieckGame n hn).detBias S = zConst n ↔
      ∃ c : Sphere n,
        (∀ᵐ x ∂sigmaMeasure n,
          S.a x = sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) ∧
        (∀ᵐ y ∂sigmaMeasure n,
          S.b y = sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
  have hz : 0 < zConst n := zConst_pos hn
  constructor
  · intro hopt
    obtain ⟨heq, hnorm⟩ := (grothendieckGame_detBias_eq_zConst_iff_momentVec hn S).mp hopt
    let c : Sphere n := ⟨(zConst n)⁻¹ • detMomentVec S.a, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hz), hnorm, inv_mul_cancel₀ hz.ne']⟩
    have hc_mul : ∀ f : Sphere n → ℝ, Measurable f → (∀ x, |f x| = 1) →
        detMomentVec f = detMomentVec S.a →
        ∀ᵐ x ∂sigmaMeasure n,
          f x = sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      intro f hf_meas hf_abs hf_eq
      let g : Sphere n → ℝ := fun x ↦
        |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| -
          f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ
      have hg_nonneg : 0 ≤ g := fun x ↦ by
        dsimp [g]
        have hle : f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
            |f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| :=
          le_abs_self _
        rw [abs_mul, hf_abs x, one_mul] at hle
        linarith
      have hint_abs := integrable_abs_inner_sphere hn c
      have hint_mul := integrable_mul_inner_sphere hn c hf_meas fun x ↦ (hf_abs x).le
      have hg_zero : ∫ x : Sphere n, g x ∂sigmaMeasure n = 0 := by
        dsimp [g]
        rw [integral_sub hint_abs hint_mul, integral_abs_inner_left_sigmaMeasure hn c,
          ← inner_detMomentVec hn hf_meas (fun x ↦ (hf_abs x).le), hf_eq]
        have h2 : ⟪(c : EuclideanSpace ℝ (Fin n)), detMomentVec S.a⟫_ℝ = zConst n := by
          change ⟪(zConst n)⁻¹ • detMomentVec S.a, detMomentVec S.a⟫_ℝ = zConst n
          rw [inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
          simp only [conj_trivial]
          field_simp [hz.ne']
        rw [h2, sub_self]
      have hae0 : g =ᵐ[sigmaMeasure n] 0 :=
        (integral_eq_zero_iff_of_nonneg hg_nonneg (hint_abs.sub hint_mul)).mp hg_zero
      filter_upwards [hae0, ae_inner_ne_zero_sigmaMeasure hn c] with x hx hne
      have hx' : f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| := by
        have hsub : g x = 0 := hx
        dsimp [g] at hsub
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [sgn_of_neg hlt]; rw [abs_of_neg hlt] at hx'; nlinarith
      · rw [sgn_of_pos hgt]; rw [abs_of_pos hgt] at hx'; nlinarith
    exact ⟨c, hc_mul S.a S.measurable_a S.abs_a rfl,
      hc_mul S.b S.measurable_b S.abs_b heq.symm⟩
  · rintro ⟨c, ha, hb⟩
    have hTa : detMomentVec S.a = detMomentVec (halfspaceDetStrategy n c).a := by
      rw [detMomentVec_def, detMomentVec_def]
      exact integral_congr_ae (ha.mono fun x hx ↦ by dsimp only; rw [hx, halfspaceDetStrategy_a])
    have hTb : detMomentVec S.b = detMomentVec (halfspaceDetStrategy n c).b := by
      rw [detMomentVec_def, detMomentVec_def]
      exact integral_congr_ae (hb.mono fun y hy ↦ by dsimp only; rw [hy, halfspaceDetStrategy_b])
    rw [grothendieckGame_detBias_eq_inner_detMomentVec_div hn S, hTa, hTb,
      ← grothendieckGame_detBias_eq_inner_detMomentVec_div hn (halfspaceDetStrategy n c),
      grothendieckGame_detBias_halfspaceDetStrategy hn c]

/-! ### 2. Small-Ball Constant and Spherical Small-Ball Inequality -/

/-- The spherical small-ball constant $K_n$ appearing in robust classical rigidity:
$K_1 = K_2 = 1$ and $K_n = (n - 1) z_n$ for $n \ge 3$. -/
noncomputable def classicalRigidityConst (n : ℕ) : ℝ :=
  if n ≤ 2 then 1 else ((n : ℝ) - 1) * zConst n

/-- Definitional expansion of `classicalRigidityConst`. -/
lemma classicalRigidityConst_def (n : ℕ) :
    classicalRigidityConst n = if n ≤ 2 then 1 else ((n : ℝ) - 1) * zConst n := by
  rfl

/-- At $n = 1$, $K_1 = 1$. -/
@[simp, grind =]
lemma classicalRigidityConst_one : classicalRigidityConst 1 = 1 := by
  simp [classicalRigidityConst_def]

/-- At $n = 2$, $K_2 = 1$. -/
@[simp, grind =]
lemma classicalRigidityConst_two : classicalRigidityConst 2 = 1 := by
  simp [classicalRigidityConst_def]

/-- For $n \ge 3$, $K_n = (n - 1) z_n$. -/
lemma classicalRigidityConst_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    classicalRigidityConst n = ((n : ℝ) - 1) * zConst n := by
  have hnot : ¬ (n ≤ 2) := by omega
  simp [classicalRigidityConst_def, hnot]

/-- Helper lemma: for $n \ge 2$ and $a = (n - 1) / 2$, the peak symmetric Beta density constant
$\frac{(1/4)^{a - 1}}{B(a, a)}$ equals $(n - 1) z_n$. -/
private lemma one_div_beta_mul_quarter_rpow_eq {n : ℕ} (hn : 2 ≤ n) :
    let a : ℝ := ((n : ℝ) - 1) / 2
    (1 / ProbabilityTheory.beta a a) * (1 / 4 : ℝ) ^ (a - 1) = ((n : ℝ) - 1) * zConst n := by
  intro a
  have ha : 0 < a := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    dsimp [a]; linarith
  have hdup := Real.Gamma_mul_Gamma_add_half a
  have h2a : 2 * a = (n : ℝ) - 1 := by dsimp [a]; ring
  have ha_half : a + 1 / 2 = (n : ℝ) / 2 := by dsimp [a]; ring
  have ha_one : a + 1 = ((n : ℝ) + 1) / 2 := by dsimp [a]; ring
  have hpow : (1 / 4 : ℝ) ^ (a - 1) = 2 * (2 : ℝ) ^ (1 - 2 * a) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-2 : ℝ) * (a - 1) = 1 + (1 - 2 * a) by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [ProbabilityTheory.beta, show a + a = 2 * a by ring, zConst_def, hpow,
    ← ha_half, ← ha_one, Real.Gamma_add_one ha.ne', ← h2a]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG2a : Real.Gamma (2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGa_half : Real.Gamma (a + 1 / 2) =
      Real.Gamma (2 * a) * (2 : ℝ) ^ (1 - 2 * a) * Real.sqrt Real.pi / Real.Gamma a := by
    rw [eq_div_iff hGa, mul_comm]
    exact hdup
  rw [hGa_half]
  field_simp [hGa, hG2a, hpi, ha.ne']

/-- Helper lemma: for $n = 2$ and $0 \le \delta < 1$, the symmetric $\mathrm{Beta}(1/2, 1/2)$
measure of $[(1 - \delta)/2, (1 + \delta)/2]$ equals $\frac{2}{\pi} \arcsin(\delta)$. -/
private lemma betaMeasure_half_Icc_eq_arcsin {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).real (Icc ((1 - δ) / 2) ((1 + δ) / 2)) =
      (2 / Real.pi) * Real.arcsin δ := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let u₀ : ℝ := (1 - δ) / 2
  let u₁ : ℝ := (1 + δ) / 2
  have hu0 : 0 < u₀ := by dsimp [u₀]; linarith
  have hu1 : u₁ < 1 := by dsimp [u₁]; linarith
  have hu01 : u₀ ≤ u₁ := by dsimp [u₀, u₁]; linarith
  rw [betaMeasure_real_Icc_eq_integral hhalf, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu01]
  let F : ℝ → ℝ := fun t ↦ (1 / Real.pi) * Real.arcsin (2 * t - 1)
  have hbeta_val : ProbabilityTheory.beta (1 / 2 : ℝ) (1 / 2 : ℝ) = Real.pi := by
    rw [ProbabilityTheory.beta]
    norm_num [Real.Gamma_one_half_eq, Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le]
  have hderiv : ∀ t ∈ uIcc u₀ u₁,
      HasDerivAt F (betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) t) t := by
    intro t ht
    rw [Set.uIcc_of_le hu01] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hu0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hF : HasDerivAt F ((1 / Real.pi) * ((1 / Real.sqrt (1 - (2 * t - 1) ^ 2)) * 2)) t := by
      have harc := (Real.hasDerivAt_arcsin (by linarith : 2 * t - 1 ≠ -1)
        (by linarith : 2 * t - 1 ≠ 1)).comp t hlin
      exact harc.const_mul (1 / Real.pi)
    have hval : (1 / Real.pi) * ((1 / Real.sqrt (1 - (2 * t - 1) ^ 2)) * 2) =
        betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) t := by
      rw [betaPDFReal]
      simp only [ht0, ht1, and_self, ↓reduceIte, hbeta_val]
      have hquad : 1 - (2 * t - 1) ^ 2 = 4 * (t * (1 - t)) := by ring
      have hsq4 : Real.sqrt (4 * (t * (1 - t))) = 2 * (Real.sqrt t * Real.sqrt (1 - t)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul ht0.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [hquad, hsq4, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg ht0.le, Real.rpow_neg (sub_nonneg.mpr ht1.le),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      have hs1t : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht1)).ne'
      field_simp [hst, hs1t, Real.pi_pos.ne']
    exact hval ▸ hF
  have hint : IntervalIntegrable (betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ)) volume u₀ u₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hu01]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hcont : ContinuousAt
        (fun s : ℝ ↦ (1 / Real.pi) * s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (-(1 / 2 : ℝ))) t := by
      refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
      · exact continuousAt_id.rpow continuousAt_const (Or.inl ht0.ne')
      · exact (continuousAt_const.sub continuousAt_id).rpow continuousAt_const
          (Or.inl (sub_pos.mpr ht1).ne')
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    have hs' : 0 < s ∧ s < 1 := hs
    rw [betaPDFReal]
    simp only [hs'.1, hs'.2, and_self, ↓reduceIte, hbeta_val]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, u₀, u₁]
  rw [show 2 * ((1 + δ) / 2) - 1 = δ by ring, show 2 * ((1 - δ) / 2) - 1 = -δ by ring,
    Real.arcsin_neg]
  ring

/-- Spherical small-ball inequality: for every $n \ge 1$,
coordinate $i \in \mathrm{Fin}\,n$, and $0 \le \delta \le 1$,
$\Pr_{x \sim \sigma_n}(|x_i| \le \delta) \le K_n \delta$. -/
theorem prob_abs_eval_le_of_le_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (sigmaMeasure n).real {x : Sphere n | |(x : EuclideanSpace ℝ (Fin n)) i| ≤ δ} ≤
      classicalRigidityConst n * δ := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  by_cases hn1 : n = 1
  · subst hn1
    rw [classicalRigidityConst_one, one_mul]
    rcases eq_or_lt_of_le hδ1 with rfl | hlt
    · exact measureReal_le_one
    · have hempty : {x : Sphere 1 | |(x : EuclideanSpace ℝ (Fin 1)) i| ≤ δ} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        rw [abs_eval_sphere_one i x]
        exact hlt
      rw [hempty, measureReal_empty]
      exact hδ0
  · have hn2 : 2 ≤ n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    let a : ℝ := ((n : ℝ) - 1) / 2
    have ha : 0 < a := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      dsimp [a]; linarith
    have : IsProbabilityMeasure (betaMeasure a a) :=
      ProbabilityTheory.isProbabilityMeasureBeta ha ha
    let g : Sphere n → ℝ := fun x ↦ ((x : EuclideanSpace ℝ (Fin n)) i + 1) / 2
    have hg_meas : Measurable g := by fun_prop
    have hpre : {x : Sphere n | |(x : EuclideanSpace ℝ (Fin n)) i| ≤ δ} =
        g ⁻¹' Icc ((1 - δ) / 2) ((1 + δ) / 2) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le, g]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hprob_eq : (sigmaMeasure n).real {x : Sphere n | |(x : EuclideanSpace ℝ (Fin n)) i| ≤ δ} =
        (betaMeasure a a).real (Icc ((1 - δ) / 2) ((1 + δ) / 2)) := by
      rw [hpre, Measure.real, ← Measure.map_apply hg_meas measurableSet_Icc]
      change (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (fun u ↦ (u.val i + 1) / 2)) (Icc ((1 - δ) / 2) ((1 + δ) / 2))).toReal = _
      rw [TauCeti.Probability.map_add_one_div_two_eval_uniformSphereMeasure i, Fintype.card_fin]
      rfl
    rw [hprob_eq]
    by_cases hn2eq : n = 2
    · subst hn2eq
      rw [classicalRigidityConst_two, one_mul]
      rcases eq_or_lt_of_le hδ1 with rfl | hlt
      · exact measureReal_le_one
      · rw [show a = 1 / 2 by dsimp [a]; norm_num, betaMeasure_half_Icc_eq_arcsin hδ0 hlt]
        have hsin : δ ≤ Real.sin (Real.pi / 2 * δ) := by
          have h1 := Real.mul_le_sin (mul_nonneg (by positivity) hδ0)
            (mul_le_of_le_one_right (by positivity) hδ1)
          have hlhs : 2 / Real.pi * (Real.pi / 2 * δ) = δ := by field_simp [Real.pi_pos.ne']
          rwa [hlhs] at h1
        have harc : Real.arcsin δ ≤ Real.pi / 2 * δ := by
          rw [Real.arcsin_le_iff_le_sin ⟨by linarith, hδ1⟩
            ⟨by nlinarith [Real.pi_pos], mul_le_of_le_one_right (by positivity) hδ1⟩]
          exact hsin
        calc (2 / Real.pi) * Real.arcsin δ
            ≤ (2 / Real.pi) * (Real.pi / 2 * δ) :=
              mul_le_mul_of_nonneg_left harc (by positivity)
          _ = δ := by field_simp [Real.pi_pos.ne']
    · have hn3 : 3 ≤ n := by omega
      rw [classicalRigidityConst_of_three_le hn3, betaMeasure_real_Icc_eq_integral ha]
      have ha1 : 0 ≤ a - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        dsimp [a]; linarith
      have hpdf_le (t : ℝ) : betaPDFReal a a t ≤ ((n : ℝ) - 1) * zConst n := by
        rw [← one_div_beta_mul_quarter_rpow_eq hn2, betaPDFReal]
        split_ifs with ht
        · rw [mul_assoc, ← Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le)]
          refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (beta_pos ha ha).le)
          refine Real.rpow_le_rpow (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) ?_ ha1
          nlinarith [sq_nonneg (t - 1 / 2)]
        · exact mul_nonneg (one_div_nonneg.mpr (beta_pos ha ha).le)
            (Real.rpow_nonneg (by norm_num) _)
      have hpdf_int : IntegrableOn (betaPDFReal a a) (Icc ((1 - δ) / 2) ((1 + δ) / 2)) volume := by
        refine IntegrableOn.of_bound measure_Icc_lt_top
          (measurable_betaPDFReal a a).aestronglyMeasurable (((n : ℝ) - 1) * zConst n)
          (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (TauCeti.Probability.betaPDFReal_nonneg ha ha t)]
        exact hpdf_le t
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ((n : ℝ) - 1) * zConst n)
          (Icc ((1 - δ) / 2) ((1 + δ) / 2)) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      calc ∫ t in Icc ((1 - δ) / 2) ((1 + δ) / 2), betaPDFReal a a t
          ≤ ∫ _ in Icc ((1 - δ) / 2) ((1 + δ) / 2), ((n : ℝ) - 1) * zConst n :=
            setIntegral_mono_on hpdf_int hconst_int measurableSet_Icc fun t _ ↦ hpdf_le t
        _ = volume.real (Icc ((1 - δ) / 2) ((1 + δ) / 2)) * (((n : ℝ) - 1) * zConst n) := by
            rw [setIntegral_const, smul_eq_mul]
        _ = ((n : ℝ) - 1) * zConst n * δ := by
            rw [Real.volume_real_Icc_of_le (by linarith)]; ring

/-- Rotation-invariant spherical small-ball inequality: for every $n \ge 1$, $c \in S^{n-1}$, and
$0 \le \delta \le 1$, $\Pr_{x \sim \sigma_n}(|\langle c, x \rangle| \le \delta) \le K_n \delta$. -/
theorem prob_abs_inner_le_of_le_one {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (sigmaMeasure n).real
      {x : Sphere n |
        |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ δ} ≤
      classicalRigidityConst n * δ := by
  obtain ⟨fs, hfs_meas, hfs_map, hfs_coord⟩ := exists_sphere_rotation_coord hn c
  let j₀ : Fin n := ⟨0, hn⟩
  have hpre :
      {x : Sphere n |
        |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ δ} =
      fs ⁻¹' {y : Sphere n | |(y : EuclideanSpace ℝ (Fin n)) j₀| ≤ δ} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, hfs_coord x]
    rfl
  have hset_meas : MeasurableSet {y : Sphere n | |(y : EuclideanSpace ℝ (Fin n)) j₀| ≤ δ} :=
    isClosed_le (continuous_abs.comp ((PiLp.continuous_apply 2 _ j₀).comp continuous_subtype_val))
      continuous_const |>.measurableSet
  rw [hpre, Measure.real, ← Measure.map_apply hfs_meas hset_meas, hfs_map]
  exact prob_abs_eval_le_of_le_one hn j₀ hδ0 hδ1

/-- For every $n \ge 1$, the small-ball constant satisfies $K_n \ge 1$. -/
theorem one_le_classicalRigidityConst {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ classicalRigidityConst n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  let j₀ : Fin n := ⟨0, hn⟩
  have h := prob_abs_eval_le_of_le_one hn j₀ zero_le_one le_rfl
  have huniv : {x : Sphere n | |(x : EuclideanSpace ℝ (Fin n)) j₀| ≤ 1} = Set.univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact abs_eval_sphere_le_one j₀ x
  rw [huniv, probReal_univ, mul_one] at h
  exact h

/-- For every $n \ge 3$, $K_n = (n - 1) z_n \le \sqrt{n}$. -/
theorem classicalRigidityConst_le_sqrt {n : ℕ} (hn : 3 ≤ n) :
    classicalRigidityConst n ≤ Real.sqrt n := by
  have hn1 : 1 ≤ n := by omega
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn1
  let j₀ : Fin n := ⟨0, hn1⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ (1 : ℝ)
  have heval (x : Sphere n) :
      ⟪e₀, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = (x : EuclideanSpace ℝ (Fin n)) j₀ := by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hsq_int :
      (∫ x : Sphere n, ((x : EuclideanSpace ℝ (Fin n)) j₀) ^ 2 ∂sigmaMeasure n) =
        1 / (n : ℝ) := by
    have h1 := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure e₀ e₀
    have hinner_self : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hinner_self, hfin] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [heval x, sq]
  have hint_sq : Integrable (fun x : Sphere n ↦ ((x : EuclideanSpace ℝ (Fin n)) j₀) ^ 2)
      (sigmaMeasure n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    have hle := abs_eval_sphere_le_one j₀ x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg ((x : EuclideanSpace ℝ (Fin n)) j₀),
      sq_abs ((x : EuclideanSpace ℝ (Fin n)) j₀)]
  have hint_abs : Integrable (fun x : Sphere n ↦ |(x : EuclideanSpace ℝ (Fin n)) j₀|)
      (sigmaMeasure n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_eval_sphere_le_one j₀ x
  have hvar_nonneg :
      0 ≤ ∫ x : Sphere n, (|(x : EuclideanSpace ℝ (Fin n)) j₀| - zConst n) ^ 2 ∂sigmaMeasure n :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand :
      (∫ x : Sphere n, (|(x : EuclideanSpace ℝ (Fin n)) j₀| - zConst n) ^ 2 ∂sigmaMeasure n) =
        1 / (n : ℝ) - (zConst n) ^ 2 := by
    have hfun : (fun x : Sphere n ↦ (|(x : EuclideanSpace ℝ (Fin n)) j₀| - zConst n) ^ 2) =
        fun x : Sphere n ↦ ((x : EuclideanSpace ℝ (Fin n)) j₀) ^ 2 -
          (2 * zConst n) * |(x : EuclideanSpace ℝ (Fin n)) j₀| + (zConst n) ^ 2 := by
      ext x
      have hsqa : |(x : EuclideanSpace ℝ (Fin n)) j₀| ^ 2 =
          ((x : EuclideanSpace ℝ (Fin n)) j₀) ^ 2 := sq_abs _
      linarith [show (|(x : EuclideanSpace ℝ (Fin n)) j₀| - zConst n) ^ 2 =
        |(x : EuclideanSpace ℝ (Fin n)) j₀| ^ 2 -
          2 * zConst n * |(x : EuclideanSpace ℝ (Fin n)) j₀| + (zConst n) ^ 2 by ring]
    have hint_mul : Integrable
        (fun x : Sphere n ↦ (2 * zConst n) * |(x : EuclideanSpace ℝ (Fin n)) j₀|)
        (sigmaMeasure n) := hint_abs.const_mul _
    have hint_sub : Integrable
        (fun x : Sphere n ↦ ((x : EuclideanSpace ℝ (Fin n)) j₀) ^ 2 -
          (2 * zConst n) * |(x : EuclideanSpace ℝ (Fin n)) j₀|)
        (sigmaMeasure n) := hint_sq.sub hint_mul
    rw [hfun, integral_add hint_sub (integrable_const _), integral_sub hint_sq hint_mul,
      integral_const_mul, integral_abs_eval_sigmaMeasure hn1 j₀, hsq_int, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    ring
  have hz_sq : (zConst n) ^ 2 ≤ 1 / (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hz_le : zConst n ≤ 1 / Real.sqrt n := by
    have hsq_rhs : (1 / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    have hinv_pos : 0 < 1 / Real.sqrt n := by positivity
    nlinarith [zConst_pos hn1, hinv_pos, hsq_rhs, hz_sq]
  rw [classicalRigidityConst_of_three_le hn]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  calc ((n : ℝ) - 1) * zConst n
      ≤ ((n : ℝ) - 1) * (1 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hz_le (by linarith)
    _ ≤ (n : ℝ) * (1 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.sqrt n := by
        rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]

/-- Layer-cake lower bound for any measurable event $E \subseteq S^{n-1}$ and unit vector
$c \in S^{n-1}$:
$\frac{\sigma_n(E)^2}{2 K_n} \le
\mathbb{E}_{x \sim \sigma_n}[\mathbf{1}_E(x) |\langle c, x \rangle|]$. -/
theorem integral_indicator_abs_inner_ge {n : ℕ} (hn : 1 ≤ n) (c : Sphere n)
    {E : Set (Sphere n)} (hE : MeasurableSet E) :
    ((sigmaMeasure n).real E) ^ 2 / (2 * classicalRigidityConst n) ≤
      ∫ x : Sphere n,
        E.indicator
          (fun x ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|) x
        ∂sigmaMeasure n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  let g : Sphere n → ℝ :=
    E.indicator (fun x ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|)
  have hg_meas : Measurable g :=
    (continuous_abs.measurable.comp (measurable_inner_sphere _)).indicator hE
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]; by_cases hx : x ∈ E <;> simp [hx]
  have hg_le1 : ∀ x, g x ≤ 1 := fun x ↦ by
    dsimp [g]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]; exact abs_inner_coe_sphere_le_one c x
    · simp [hx]
  have hg_int : Integrable g (sigmaMeasure n) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
    exact hg_le1 x
  have hlayer : (∫ x : Sphere n, g x ∂sigmaMeasure n) =
      ∫ t in Ioc (0 : ℝ) 1, (sigmaMeasure n).real {x : Sphere n | t ≤ g x} :=
    hg_int.integral_eq_integral_Ioc_meas_le
      (Filter.Eventually.of_forall hg_nn) (Filter.Eventually.of_forall hg_le1)
  let p : ℝ := (sigmaMeasure n).real E
  let K : ℝ := classicalRigidityConst n
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hK1 : 1 ≤ K := one_le_classicalRigidityConst hn
  have hKpos : 0 < K := by linarith
  have hpK0 : 0 ≤ p / K := div_nonneg hp0 hKpos.le
  have hpK1 : p / K ≤ 1 := (div_le_one hKpos).mpr (hp1.trans hK1)
  have hsub : Ioc (0 : ℝ) (p / K) ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hpK1
  have hanti : Antitone (fun t : ℝ ↦ (sigmaMeasure n).real {x : Sphere n | t ≤ g x}) :=
    fun _ _ hst ↦ measureReal_mono fun _ hx ↦ hst.trans hx
  have htail_int : IntegrableOn
      (fun t : ℝ ↦ (sigmaMeasure n).real {x : Sphere n | t ≤ g x}) (Ioc (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hanti.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hlin_int : IntegrableOn (fun t : ℝ ↦ p - K * t) (Ioc (0 : ℝ) (p / K)) volume :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Ioc (0 : ℝ) (p / K),
      p - K * t ≤ (sigmaMeasure n).real {x : Sphere n | t ≤ g x} := by
    intro t ht
    have hsplit : E ⊆ {x : Sphere n | t ≤ g x} ∪
        {x : Sphere n |
          |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ t} := by
      intro x hx
      by_cases hge : t ≤ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|
      · left; change t ≤ E.indicator _ x; simpa [Set.indicator_of_mem hx] using hge
      · right; exact (not_le.mp hge).le
    have hunion : p ≤ (sigmaMeasure n).real {x : Sphere n | t ≤ g x} +
        (sigmaMeasure n).real
          {x : Sphere n |
            |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ t} :=
      (measureReal_mono hsplit).trans (measureReal_union_le _ _)
    have hsb := prob_abs_inner_le_of_le_one hn c ht.1.le (ht.2.trans hpK1)
    linarith
  have hcalc : (∫ t in Ioc (0 : ℝ) (p / K), (p - K * t)) = p ^ 2 / (2 * K) := by
    rw [← intervalIntegral.integral_of_le hpK0]
    let F : ℝ → ℝ := fun t ↦ p * t - K * (t ^ 2 / 2)
    have hF : ∀ t ∈ uIcc (0 : ℝ) (p / K), HasDerivAt F (p - K * t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ p * s) p t := by
        simpa using (hasDerivAt_id t).const_mul p
      have h2 : HasDerivAt (fun s : ℝ ↦ K * (s ^ 2 / 2)) (K * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        simpa using hsq.const_mul K
      exact h1.sub h2
    have hint' : IntervalIntegrable (fun t : ℝ ↦ p - K * t) volume 0 (p / K) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint']
    dsimp [F]
    field_simp [hKpos.ne']
    ring
  rw [hlayer]
  calc p ^ 2 / (2 * K)
      = ∫ t in Ioc (0 : ℝ) (p / K), (p - K * t) := hcalc.symm
    _ ≤ ∫ t in Ioc (0 : ℝ) (p / K), (sigmaMeasure n).real {x : Sphere n | t ≤ g x} :=
        setIntegral_mono_on hlin_int (htail_int.mono_set hsub) measurableSet_Ioc hpt
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, (sigmaMeasure n).real {x : Sphere n | t ≤ g x} :=
        setIntegral_mono_set htail_int
          (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
          (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)

/-- For every $n \ge 1$, the normalization constant $z_n$ and small-ball constant $K_n$ satisfy
$\frac{1}{2 K_n} \le z_n$. -/
theorem one_div_two_mul_classicalRigidityConst_le_zConst {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * classicalRigidityConst n) ≤ zConst n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  have h := integral_indicator_abs_inner_ge hn (basisSphere hn) MeasurableSet.univ
  rw [probReal_univ, one_pow] at h
  have hrhs :
      (∫ x : Sphere n,
        Set.univ.indicator
          (fun x : Sphere n ↦ |⟪(basisSphere hn : EuclideanSpace ℝ (Fin n)),
            (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|) x ∂sigmaMeasure n) = zConst n := by
    simp only [Set.indicator_univ]
    exact integral_abs_inner_left_sigmaMeasure hn (basisSphere hn)
  rwa [hrhs] at h

/-! ### 3. Robust Classical Rigidity and Shared-Randomness Extension -/

/-- Weighted disagreement identity: for any deterministic
strategy $S = (a, b)$ and unit vector $c \in S^{n-1}$,
$\mathbb{E}[\mathbf{1}_{a(x) \ne \mathrm{sgn}\langle c, x \rangle} |\langle c, x \rangle|] +
\mathbb{E}[\mathbf{1}_{b(y) \ne \mathrm{sgn}\langle c, y \rangle} |\langle c, y \rangle|] =
z_n - \frac{1}{2}\langle c, T_a + T_b \rangle$. -/
theorem weighted_errors_eq {n : ℕ} (hn : 1 ≤ n) (S : DetStrategy (Sphere n) (Sphere n))
    (c : Sphere n) :
    (∫ x : Sphere n,
      {x : Sphere n |
        S.a x ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ}.indicator
        (fun x ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|) x
      ∂sigmaMeasure n) +
    (∫ y : Sphere n,
      {y : Sphere n |
        S.b y ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ}.indicator
        (fun y ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ|) y
      ∂sigmaMeasure n) =
    zConst n - (1 / 2 : ℝ) *
      ⟪(c : EuclideanSpace ℝ (Fin n)), detMomentVec S.a + detMomentVec S.b⟫_ℝ := by
  have hsingle : ∀ (f : Sphere n → ℝ), Measurable f → (∀ x, |f x| = 1) →
      (∫ x : Sphere n,
        {x : Sphere n |
          f x ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ}.indicator
          (fun x ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|) x
        ∂sigmaMeasure n) =
      (zConst n - ⟪(c : EuclideanSpace ℝ (Fin n)), detMomentVec f⟫_ℝ) / 2 := by
    intro f hf_meas hf_abs
    have hpt (x : Sphere n) :
        {x : Sphere n |
          f x ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ}.indicator
          (fun x ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|) x =
        (|⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ| -
          f x * ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) / 2 := by
      let t : ℝ := ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ
      have hfx : f x = 1 ∨ f x = -1 := eq_or_eq_neg_of_abs_eq (hf_abs x)
      have hsgn : sgn t = 1 ∨ sgn t = -1 := sgn_eq_one_or_neg_one t
      by_cases hne : f x ≠ sgn t
      · rw [Set.indicator_of_mem hne]
        change |t| = (|t| - f x * t) / 2
        have hneg : f x = -sgn t := by
          rcases hfx with h1 | h1 <;> rcases hsgn with h2 | h2 <;> simp_all
        rw [hneg, neg_mul, sgn_mul_self_arg]
        ring
      · rw [Set.indicator_of_notMem hne]
        have heq : f x = sgn t := not_ne_iff.mp hne
        change 0 = (|t| - f x * t) / 2
        rw [heq, sgn_mul_self_arg]
        ring
    simp_rw [hpt]
    rw [integral_div, integral_sub (integrable_abs_inner_sphere hn c)
        (integrable_mul_inner_sphere hn c hf_meas fun x ↦ (hf_abs x).le),
      integral_abs_inner_left_sigmaMeasure hn c,
      ← inner_detMomentVec hn hf_meas fun x ↦ (hf_abs x).le]
  rw [hsingle S.a S.measurable_a S.abs_a, hsingle S.b S.measurable_b S.abs_b, inner_add_right]
  ring

/-- Layer-cake lower bound specialized to the halfspace disagreement set
$\{x \in S^{n-1} : f(x) \ne \mathrm{sgn}\langle c, x \rangle\}$ of any measurable function $f$. -/
theorem weighted_error_ge_sq_div {n : ℕ} (hn : 1 ≤ n) {f : Sphere n → ℝ}
    (hf_meas : Measurable f) (c : Sphere n) :
    ((sigmaMeasure n).real
      {x : Sphere n |
        f x ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ}) ^ 2 /
      (2 * classicalRigidityConst n) ≤
      ∫ x : Sphere n,
        {x : Sphere n |
          f x ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ}.indicator
          (fun x ↦ |⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ|) x
        ∂sigmaMeasure n := by
  have hmeas_sgn : Measurable
      (fun x : Sphere n ↦
        sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
    measurable_sgn.comp (measurable_inner_sphere _)
  exact integral_indicator_abs_inner_ge hn c (measurableSet_eq_fun hf_meas hmeas_sgn).compl

/-- Helper definition: normalize a nonzero vector $v \in \mathbb{R}^n$ to `Sphere n`, returning
`basisSphere hn` when $v = 0$. -/
private noncomputable def normalizeOrBasis {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) : Sphere n :=
  @dite _ (v = 0) (Classical.propDecidable _)
    (fun _ ↦ basisSphere hn)
    (fun hv ↦ ⟨(‖v‖)⁻¹ • v, by
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩)

/-- Helper lemma: the normalized axis `normalizeOrBasis hn v` satisfies
$\langle \mathrm{normalizeOrBasis}(v), v \rangle = \|v\|_2$ for every $v \in \mathbb{R}^n$. -/
private lemma inner_normalizeOrBasis_self {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(normalizeOrBasis hn v : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    rw [inner_zero_right, norm_zero]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hcoe : (normalizeOrBasis hn v : EuclideanSpace ℝ (Fin n)) = (‖v‖)⁻¹ • v := by
      simp [normalizeOrBasis, hv]
    rw [hcoe, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hpos.ne']

/-- Helper lemma: `normalizeOrBasis hn : EuclideanSpace ℝ (Fin n) → Sphere n` is measurable. -/
private lemma measurable_normalizeOrBasis {n : ℕ} (hn : 1 ≤ n) :
    Measurable (normalizeOrBasis hn) := by
  classical
  have hcoe : (fun v : EuclideanSpace ℝ (Fin n) ↦
        (normalizeOrBasis hn v : EuclideanSpace ℝ (Fin n))) =
      fun v ↦ if v = 0 then (basisSphere hn : EuclideanSpace ℝ (Fin n)) else (‖v‖)⁻¹ • v := by
    ext v
    by_cases hv : v = 0
    · subst hv
      simp [normalizeOrBasis]
    · simp [normalizeOrBasis, hv]
  have hval : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦
      (normalizeOrBasis hn v : EuclideanSpace ℝ (Fin n))) := by
    rw [hcoe]
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (measurable_id.norm.inv.smul measurable_id)
  exact Measurable.subtype_mk hval

/-- Helper lemma: quantitative rigidity bound evaluated explicitly at
`normalizeOrBasis hn (detMomentVec S.a + detMomentVec S.b)`. -/
private lemma classical_rigidity_at_axis {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (S : DetStrategy (Sphere n) (Sphere n))
    (hopt : (grothendieckGame n hn).IsEpsOptimalDet ε S) :
    (sigmaMeasure n).real
      {x : Sphere n |
        S.a x ≠ sgn ⟪(normalizeOrBasis hn (detMomentVec S.a + detMomentVec S.b) :
          EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ} +
    (sigmaMeasure n).real
      {y : Sphere n |
        S.b y ≠ sgn ⟪(normalizeOrBasis hn (detMomentVec S.a + detMomentVec S.b) :
          EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ} ≤
    2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt ε := by
  let c := normalizeOrBasis hn (detMomentVec S.a + detMomentVec S.b)
  let pa := (sigmaMeasure n).real
    {x : Sphere n | S.a x ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ}
  let pb := (sigmaMeasure n).real
    {y : Sphere n | S.b y ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)),
      (y : EuclideanSpace ℝ (Fin n))⟫_ℝ}
  have hz : 0 < zConst n := zConst_pos hn
  have hK : 0 < classicalRigidityConst n := by linarith [one_le_classicalRigidityConst hn]
  have hsum_le : zConst n - (1 / 2 : ℝ) * ‖detMomentVec S.a + detMomentVec S.b‖ ≤
      zConst n * ε := by
    by_cases hε1 : ε < 1
    · rw [XORGame.isEpsOptimalDet_iff, grothendieckGame_optDetBias hn,
        grothendieckGame_detBias_eq_inner_detMomentVec_div hn S] at hopt
      have hinner : (1 - ε) * (zConst n) ^ 2 ≤ ⟪detMomentVec S.a, detMomentVec S.b⟫_ℝ := by
        have h1 := (le_div_iff₀ hz).mp hopt; nlinarith
      have hpara :
          ‖detMomentVec S.a + detMomentVec S.b‖ ^ 2 =
            ‖detMomentVec S.a - detMomentVec S.b‖ ^ 2 +
              4 * ⟪detMomentVec S.a, detMomentVec S.b⟫_ℝ := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have hnorm_sq : (2 * Real.sqrt (1 - ε) * zConst n) ^ 2 ≤
          ‖detMomentVec S.a + detMomentVec S.b‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - ε)]
        nlinarith [sq_nonneg ‖detMomentVec S.a - detMomentVec S.b‖]
      have hnorm_ge : 2 * Real.sqrt (1 - ε) * zConst n ≤
          ‖detMomentVec S.a + detMomentVec S.b‖ := by
        nlinarith [norm_nonneg (detMomentVec S.a + detMomentVec S.b), Real.sqrt_nonneg (1 - ε)]
      have hsqrt_ge : 1 - ε ≤ Real.sqrt (1 - ε) := by
        calc 1 - ε = Real.sqrt ((1 - ε) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (1 - ε) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
    · push Not at hε1
      nlinarith [norm_nonneg (detMomentVec S.a + detMomentVec S.b)]
  have hwa := weighted_error_ge_sq_div hn S.measurable_a c
  have hwb := weighted_error_ge_sq_div hn S.measurable_b c
  have hweq := weighted_errors_eq hn S c
  rw [inner_normalizeOrBasis_self hn (detMomentVec S.a + detMomentVec S.b)] at hweq
  have hsq_sum : (pa ^ 2 + pb ^ 2) / (2 * classicalRigidityConst n) ≤ zConst n * ε := by
    have h1 : pa ^ 2 / (2 * classicalRigidityConst n) + pb ^ 2 / (2 * classicalRigidityConst n) ≤
        zConst n - (1 / 2 : ℝ) * ‖detMomentVec S.a + detMomentVec S.b‖ := by linarith
    rw [← add_div] at h1
    exact h1.trans hsum_le
  have hmul : 2 * (pa ^ 2 + pb ^ 2) ≤ 4 * (zConst n * classicalRigidityConst n) * ε := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * classicalRigidityConst n)).mp hsq_sum
    linarith
  have hpab_sq : (pa + pb) ^ 2 ≤
      (2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt ε) ^ 2 := by
    have hrhs_sq : (2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt ε) ^ 2 =
        4 * (zConst n * classicalRigidityConst n) * ε := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hz.le hK.le), Real.sq_sqrt hε]; ring
    rw [hrhs_sq]
    nlinarith [sq_nonneg (pa - pb)]
  have hpa0 : 0 ≤ pa := measureReal_nonneg
  have hpb0 : 0 ≤ pb := measureReal_nonneg
  have hrhs0 : 0 ≤ 2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt ε := by
    positivity
  nlinarith

/-- Robust classical rigidity: for any $n \ge 1$,
$\varepsilon \ge 0$, and $\varepsilon$-optimal deterministic strategy $S = (a, b)$ for the
Grothendieck game $G_n$, there exists $c \in S^{n-1}$ such that
$\Pr_{x \sim \sigma_n}(a(x) \ne \mathrm{sgn}\langle c, x \rangle) +
\Pr_{y \sim \sigma_n}(b(y) \ne \mathrm{sgn}\langle c, y \rangle) \le
2\sqrt{z_n K_n}\sqrt{\varepsilon}$. -/
theorem classical_rigidity {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (S : DetStrategy (Sphere n) (Sphere n))
    (hopt : (grothendieckGame n hn).IsEpsOptimalDet ε S) :
    ∃ c : Sphere n,
      (sigmaMeasure n).real
        {x : Sphere n |
          S.a x ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ} +
      (sigmaMeasure n).real
        {y : Sphere n |
          S.b y ≠ sgn ⟪(c : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ} ≤
      2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt ε :=
  ⟨normalizeOrBasis hn (detMomentVec S.a + detMomentVec S.b),
    classical_rigidity_at_axis hn hε S hopt⟩

/-- Shared-randomness extension of robust classical rigidity: for any $n \ge 1$,
$\varepsilon \ge 0$, and $\varepsilon$-optimal classical strategy
$S = \{(a_w, b_w)\}_{w \sim \nu}$ for $G_n$, there exists a measurable map
$c : \Omega \to S^{n-1}$ such that
$\mathbb{E}_{w \sim \nu}[\Pr_{x \sim \sigma_n}(a_w(x) \ne \mathrm{sgn}\langle c_w, x \rangle) +
\Pr_{y \sim \sigma_n}(b_w(y) \ne \mathrm{sgn}\langle c_w, y \rangle)] \le
2\sqrt{z_n K_n}\sqrt{\varepsilon}$. -/
theorem classical_rigidity_shared_randomness {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (S : ClassicalStrategy (Sphere n) (Sphere n) Ω)
    (hopt : (grothendieckGame n hn).IsEpsOptimalClassical ε S) :
    ∃ c : Ω → Sphere n, Measurable c ∧
      ∫ w, ((sigmaMeasure n).real
        {x : Sphere n |
          S.a w x ≠
            sgn ⟪(c w : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ} +
        (sigmaMeasure n).real
          {y : Sphere n |
            S.b w y ≠
              sgn ⟪(c w : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ})
        ∂S.ν ≤
      2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt ε := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  have hz : 0 < zConst n := zConst_pos hn
  have hK : 0 < classicalRigidityConst n := by linarith [one_le_classicalRigidityConst hn]
  let Ta : Ω → EuclideanSpace ℝ (Fin n) := fun w ↦ detMomentVec (S.a w)
  let Tb : Ω → EuclideanSpace ℝ (Fin n) := fun w ↦ detMomentVec (S.b w)
  have hTa_meas : Measurable Ta :=
    (S.measurable_a.smul
      (continuous_subtype_val.measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right.measurable
  have hTb_meas : Measurable Tb :=
    (S.measurable_b.smul
      (continuous_subtype_val.measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right.measurable
  let c : Ω → Sphere n := fun w ↦ normalizeOrBasis hn (Ta w + Tb w)
  have hc_meas : Measurable c := (measurable_normalizeOrBasis hn).comp (hTa_meas.add hTb_meas)
  refine ⟨c, hc_meas, ?_⟩
  let errA : Ω → ℝ := fun w ↦ (sigmaMeasure n).real
    {x : Sphere n |
      S.a w x ≠ sgn ⟪(c w : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ}
  let errB : Ω → ℝ := fun w ↦ (sigmaMeasure n).real
    {y : Sphere n |
      S.b w y ≠ sgn ⟪(c w : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ}
  have hmeas_sgn_prod : Measurable (fun p : Ω × Sphere n ↦
      sgn ⟪(c p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
    measurable_sgn.comp (continuous_inner.measurable.comp
      ((continuous_subtype_val.measurable.comp (hc_meas.comp measurable_fst)).prodMk
        (continuous_subtype_val.measurable.comp measurable_snd)))
  have herrA_meas : Measurable errA :=
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (measurableSet_eq_fun S.measurable_a hmeas_sgn_prod).compl)
  have herrB_meas : Measurable errB :=
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (measurableSet_eq_fun S.measurable_b hmeas_sgn_prod).compl)
  have herr_int : Integrable (fun w ↦ errA w + errB w) S.ν := by
    refine Integrable.of_bound (herrA_meas.add herrB_meas).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hA0 : 0 ≤ errA w := measureReal_nonneg
    have hB0 : 0 ≤ errB w := measureReal_nonneg
    have hA1 : errA w ≤ 1 := measureReal_le_one
    have hB1 : errB w ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  let epsW : Ω → ℝ := fun w ↦ 1 - (grothendieckGame n hn).detBias (S.component w) / zConst n
  have hbias_eq (w : Ω) : (grothendieckGame n hn).detBias (S.component w) =
      ⟪Ta w, Tb w⟫_ℝ / zConst n := by
    rw [grothendieckGame_detBias_eq_inner_detMomentVec_div hn (S.component w)]
    rfl
  have hbias_meas : Measurable (fun w ↦ (grothendieckGame n hn).detBias (S.component w)) := by
    simp_rw [hbias_eq]
    exact (continuous_inner.measurable.comp (hTa_meas.prodMk hTb_meas)).div_const (zConst n)
  have hbias_abs (w : Ω) : |(grothendieckGame n hn).detBias (S.component w)| ≤ zConst n := by
    rw [hbias_eq w, abs_div, abs_of_pos hz, div_le_iff₀ hz]
    calc |⟪Ta w, Tb w⟫_ℝ|
        ≤ ‖Ta w‖ * ‖Tb w‖ := abs_real_inner_le_norm _ _
      _ ≤ zConst n * zConst n :=
          mul_le_mul (norm_detMomentVec_a_le hn (S.component w))
            (norm_detMomentVec_b_le hn (S.component w)) (norm_nonneg _) hz.le
  have hbias_int : Integrable (fun w ↦ (grothendieckGame n hn).detBias (S.component w)) S.ν := by
    refine Integrable.of_bound hbias_meas.aestronglyMeasurable (zConst n)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hbias_abs w
  have hepsW_nonneg (w : Ω) : 0 ≤ epsW w := by
    dsimp [epsW]
    have hdiv : (grothendieckGame n hn).detBias (S.component w) / zConst n ≤ 1 :=
      (div_le_one hz).mpr (grothendieckGame_detBias_le hn (S.component w))
    linarith
  have hepsW_le_two (w : Ω) : epsW w ≤ 2 := by
    dsimp [epsW]
    have hdiv : -1 ≤ (grothendieckGame n hn).detBias (S.component w) / zConst n := by
      rw [le_div_iff₀ hz]; linarith [(abs_le.mp (hbias_abs w)).1]
    linarith
  have hepsW_meas : Measurable epsW := measurable_const.sub (hbias_meas.div_const (zConst n))
  have hepsW_int : Integrable epsW S.ν := by
    refine Integrable.of_bound hepsW_meas.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hepsW_nonneg w)]
    exact hepsW_le_two w
  have hsqrt_int : Integrable (fun w ↦ Real.sqrt (epsW w)) S.ν := by
    refine Integrable.of_bound
      (Real.continuous_sqrt.measurable.comp hepsW_meas).aestronglyMeasurable
      (Real.sqrt 2) (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hepsW_le_two w)
  have hpt (w : Ω) : errA w + errB w ≤
      2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt (epsW w) := by
    have hcomp_opt : (grothendieckGame n hn).IsEpsOptimalDet (epsW w) (S.component w) := by
      rw [XORGame.isEpsOptimalDet_iff, grothendieckGame_optDetBias hn]
      dsimp [epsW]
      have h1 : (1 - (1 - (grothendieckGame n hn).detBias (S.component w) / zConst n)) *
          zConst n = (grothendieckGame n hn).detBias (S.component w) := by
        field_simp [hz.ne']; ring
      exact h1.le
    exact classical_rigidity_at_axis hn (hepsW_nonneg w) (S.component w) hcomp_opt
  have hint_epsW_le : ∫ w, epsW w ∂S.ν ≤ ε := by
    rw [XORGame.isEpsOptimalClassical_iff, grothendieckGame_optClassicalBias hn,
      XORGame.classicalBias_def] at hopt
    have hcalc : ∫ w, epsW w ∂S.ν =
        1 - (∫ w, (grothendieckGame n hn).detBias (S.component w) ∂S.ν) / zConst n := by
      dsimp [epsW]
      rw [integral_sub (integrable_const _) (hbias_int.div_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_div]
    rw [hcalc]
    have hdiv : 1 - ε ≤ (∫ w, (grothendieckGame n hn).detBias (S.component w) ∂S.ν) / zConst n :=
      (le_div_iff₀ hz).mpr hopt
    linarith
  have hjensen : ∫ w, Real.sqrt (epsW w) ∂S.ν ≤ Real.sqrt (∫ w, epsW w ∂S.ν) :=
    Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn
      isClosed_Ici (Filter.Eventually.of_forall hepsW_nonneg) hepsW_int hsqrt_int
  have hconst_nn : 0 ≤ 2 * Real.sqrt (zConst n * classicalRigidityConst n) := by positivity
  calc ∫ w, (errA w + errB w) ∂S.ν
      ≤ ∫ w, 2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt (epsW w) ∂S.ν :=
        integral_mono herr_int (hsqrt_int.const_mul _) hpt
    _ = 2 * Real.sqrt (zConst n * classicalRigidityConst n) * ∫ w, Real.sqrt (epsW w) ∂S.ν :=
        integral_const_mul _ _
    _ ≤ 2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt (∫ w, epsW w ∂S.ν) :=
        mul_le_mul_of_nonneg_left hjensen hconst_nn
    _ ≤ 2 * Real.sqrt (zConst n * classicalRigidityConst n) * Real.sqrt ε := by
        have hsq : Real.sqrt (∫ w, epsW w ∂S.ν) ≤ Real.sqrt ε :=
          Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg ε, by rw [Real.sq_sqrt hε]; exact hint_epsW_le⟩
        exact mul_le_mul_of_nonneg_left hsq hconst_nn

end Papers.arxiv_2610_06755

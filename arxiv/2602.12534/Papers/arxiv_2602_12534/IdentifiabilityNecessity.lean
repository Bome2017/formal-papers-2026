module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.SubGaussianFeatures
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Necessity of Observed Second-Moment Identifiability (`asmp:conservationMain`)

Formalization of `sec:asmpConservation` (`main.tex` L5053--5106) of *Linear Regression
with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved under standard
Lean axioms:

1. **Simplex-vertex distribution and model components**:
   - `simplexVertexMeasure`: uniform probability measure on the $d$ standard basis vectors
     $e_i \in \mathbb{R}^d$ ($d \ge 1$), satisfying `isSubGaussianFeature_simplexVertexMeasure`.
   - `asmpConservationSurvivalSet`: the symmetric interval $S^\star = [-1, 1] \in \mathcal{S}_1$.
   - `asmpConservationDir` and `asmpConservationParam`: $e_0 \in \mathbb{R}^d$ and the parameter
     pair $w^{(1)} = B e_0$, $w^{(2)} = -B e_0$ separated by $\|w^{(1)} - w^{(2)}\|_2 = 2 |B|$.
2. **Exact survival probabilities and uniform survival mass (`asmp:massMain`)**:
   - Gaussian reflection symmetry on $[-1, 1]$ (`gaussianReal_real_Icc_symm`), Chernoff bound
     $\zeta \le \exp(-(B - 1)^2 / 2)$ for $B \ge 1$ (`gaussianReal_real_Icc_neg_one_one_le_exp`),
     and uniform bounds $\beta \in [1/2, 1)$ on $\beta = \mathcal{N}([-1, 1]; 0, 1)$, yielding
     `hasSurvivalMass_asmpConservation` with $\alpha_0 = 1/4$ for all $d \ge 2$ and
     $B \in \mathbb{R}$.
3. **Observed covariate law and failure of `HasIdentifiableObsSecondMoment`**:
   - `obsFeatureMeasure_asmpConservation_neg`: identical observed covariate distributions under
     $w^{(1)}$ and $w^{(2)}$, with exact point masses
     `obsFeatureMeasure_asmpConservation_real_singleton_zero` and
     `obsFeatureMeasure_asmpConservation_real_singleton_ne_zero`.
   - `integral_inner_sq_obsFeatureMeasure_asmpConservation`:
     $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[\langle x, e_0 \rangle^2] = \zeta / (\alpha d)
     \le 4 \exp(-(B - 1)^2 / 2) / d$.
4. **Total-variation indistinguishability (`necessity_of_identifiability`)**:
   - Exact joint TV bound
     $\frac{1}{2} \mathrm{tvDist}(\mathcal{P}^{(1)}, \mathcal{P}^{(2)}) \le \zeta / (\alpha d)
     \le 4 \exp(-(B - 1)^2 / 2) / d$, and existential necessity theorem
     `exists_indistinguishable_truncatedModelMeasure_of_unidentifiable`.

## Main declarations

- `Papers.«arxiv-2602.12534».simplexVertexMeasure`
- `Papers.«arxiv-2602.12534».isProbabilityMeasure_simplexVertexMeasure`
- `Papers.«arxiv-2602.12534».isSubGaussianFeature_simplexVertexMeasure`
- `Papers.«arxiv-2602.12534».asmpConservationSurvivalSet`
- `Papers.«arxiv-2602.12534».isUnionOfIntervals_asmpConservationSurvivalSet`
- `Papers.«arxiv-2602.12534».asmpConservationDir`
- `Papers.«arxiv-2602.12534».asmpConservationParam`
- `Papers.«arxiv-2602.12534».hasSurvivalMass_asmpConservation`
- `Papers.«arxiv-2602.12534».obsFeatureMeasure_asmpConservation_neg`
- `Papers.«arxiv-2602.12534».obsFeatureMeasure_asmpConservation_real_singleton_zero`
- `Papers.«arxiv-2602.12534».obsFeatureMeasure_asmpConservation_real_singleton_ne_zero`
- `Papers.«arxiv-2602.12534».integral_inner_sq_obsFeatureMeasure_asmpConservation`
- `Papers.«arxiv-2602.12534».necessity_of_identifiability`
- `Papers.«arxiv-2602.12534».exists_indistinguishable_truncatedModelMeasure_of_unidentifiable`

## Source correspondence

- `sec:asmpConservation` (`main.tex` L5053--5106): all declarations in this module.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Simplex-vertex base distribution and model components -/

section SimplexVertexAndSetup

/-- Uniform distribution over the $d$ standard unit basis vectors
$\{e_i\}_{i \in \mathrm{Fin}\,d} \subseteq \mathbb{R}^d$. -/
def simplexVertexMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((d : ℝ≥0∞)⁻¹) • ∑ i : Fin d, Measure.dirac (EuclideanSpace.single i (1 : ℝ))

/-- Definitional formula for `simplexVertexMeasure`. -/
theorem simplexVertexMeasure_def (d : ℕ) :
    simplexVertexMeasure d =
      ((d : ℝ≥0∞)⁻¹) • ∑ i : Fin d, Measure.dirac (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Degeneration of `simplexVertexMeasure 0` to the zero measure. -/
@[simp]
theorem simplexVertexMeasure_zero : simplexVertexMeasure 0 = 0 := by
  simp [simplexVertexMeasure_def]

/-- Lebesgue integral against `simplexVertexMeasure d` as the uniform average over the $d$
standard basis vectors. -/
theorem lintegral_simplexVertexMeasure (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x, f x ∂(simplexVertexMeasure d) =
      (d : ℝ≥0∞)⁻¹ * ∑ i : Fin d, f (EuclideanSpace.single i (1 : ℝ)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [simplexVertexMeasure_zero]
  · rw [simplexVertexMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure,
      smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ lintegral_dirac _ f

/-- For $d \ge 1$, `simplexVertexMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_simplexVertexMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (simplexVertexMeasure d) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_simplexVertexMeasure]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d)

/-- Every function on $\mathbb{R}^d$ is integrable under `simplexVertexMeasure d`. -/
theorem integrable_simplexVertexMeasure {E : Type*} [NormedAddCommGroup E]
    (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → E) :
    Integrable f (simplexVertexMeasure d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [simplexVertexMeasure_zero]; exact integrable_zero_measure
  · have hsum : Integrable f (∑ i : Fin d, Measure.dirac (EuclideanSpace.single i (1 : ℝ))) :=
      integrable_finsetSum_measure.mpr fun i _ ↦ integrable_dirac (by simp)
    rw [simplexVertexMeasure_def]
    exact hsum.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd))

/-- Bochner integral against `simplexVertexMeasure d` as the uniform average over the $d$
standard basis vectors. -/
theorem integral_simplexVertexMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x ∂(simplexVertexMeasure d) =
      (d : ℝ)⁻¹ • ∑ i : Fin d, f (EuclideanSpace.single i (1 : ℝ)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [simplexVertexMeasure_zero]
  · rw [simplexVertexMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_dirac f (EuclideanSpace.single i (1 : ℝ))

private lemma norm_euclideanSpace_single_one (d : ℕ) (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one i

/-- `simplexVertexMeasure d` is $4$-sub-Gaussian for every $d : \mathbb{N}$. -/
theorem isSubGaussianFeature_simplexVertexMeasure (d : ℕ) :
    IsSubGaussianFeature (simplexVertexMeasure d) 4 := by
  rw [isSubGaussianFeature_def]
  refine ⟨by norm_num, integrable_simplexVertexMeasure d id, fun v hv ↦ ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · have he : eOrliczPsiNorm 2 (fun x ↦ ⟪x - ∫ x', x' ∂simplexVertexMeasure 0, v⟫_ℝ)
        (simplexVertexMeasure 0) ≤ ((4 : ℝ≥0) : ℝ≥0∞) := by
      rw [eOrliczPsiNorm_def, simplexVertexMeasure_zero]
      refine iInf_le_of_le (4 : ℝ≥0) (iInf_le_of_le (by norm_num) (iInf_le_of_le ?_ le_rfl))
      simp
    refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he, ?_⟩
    rw [psiOrliczNorm_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using he)
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    have hprob := isProbabilityMeasure_simplexVertexMeasure hd1
    set μ := ∫ x', x' ∂simplexVertexMeasure d
    have hμ_norm : ‖μ‖ ≤ 1 := by
      calc ‖μ‖ ≤ ∫ x', ‖x'‖ ∂simplexVertexMeasure d := norm_integral_le_integral_norm _
        _ = (d : ℝ)⁻¹ * ∑ i : Fin d, ‖EuclideanSpace.single i (1 : ℝ)‖ := by
            rw [integral_simplexVertexMeasure, smul_eq_mul]
        _ = 1 := by
            simp only [norm_euclideanSpace_single_one, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd)
    have hmeas : AEStronglyMeasurable (fun x : Euc d ↦ ⟪x - μ, v⟫_ℝ) (simplexVertexMeasure d) :=
      ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
    have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)
      linarith
    have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪x - μ, v⟫_ℝ| / 4) ^ (2 : ℝ)))
        ∂(simplexVertexMeasure d) ≤ 2 := by
      rw [lintegral_simplexVertexMeasure]
      have hterm : ∀ i : Fin d,
          ENNReal.ofReal (Real.exp ((|⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ| / 4) ^ (2 : ℝ)))
            ≤ 2 := fun i ↦ by
        have hnorm_sub : ‖EuclideanSpace.single i (1 : ℝ) - μ‖ ≤ 2 := by
          calc ‖EuclideanSpace.single i (1 : ℝ) - μ‖
              ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ + ‖μ‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_euclideanSpace_single_one d i).le hμ_norm
            _ = 2 := by norm_num
        have habs : |⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ| ≤ 2 := by
          calc |⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ|
              ≤ ‖EuclideanSpace.single i (1 : ℝ) - μ‖ * ‖v‖ := abs_real_inner_le_norm _ _
            _ ≤ 2 * 1 := by rw [hv]; exact mul_le_mul_of_nonneg_right hnorm_sub zero_le_one
            _ = 2 := mul_one 2
        have hsq :
            (|⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ| / 4) ^ (2 : ℝ) ≤ (1 / 4 : ℝ) := by
          rw [Real.rpow_two]
          have hdiv : |⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ| / 4 ≤ 1 / 2 := by linarith
          calc (|⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ| / 4) ^ 2
              ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
            _ = 1 / 4 := by norm_num
        calc ENNReal.ofReal
              (Real.exp ((|⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ| / 4) ^ (2 : ℝ)))
            ≤ ENNReal.ofReal (Real.exp (1 / 4 : ℝ)) :=
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsq)
          _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hexp_quarter
          _ = 2 := by norm_num
      calc (d : ℝ≥0∞)⁻¹ *
            ∑ i : Fin d, ENNReal.ofReal
              (Real.exp ((|⟪EuclideanSpace.single i (1 : ℝ) - μ, v⟫_ℝ| / 4) ^ (2 : ℝ)))
          ≤ (d : ℝ≥0∞)⁻¹ * ∑ _i : Fin d, (2 : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) zero_le
        _ = ((d : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)) * 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = 2 := by
            rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top d),
              one_mul]
    exact psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two (by norm_num) hmeas hlint

/-- The symmetric survival set $S^\star = [-1, 1]$ from `sec:asmpConservation`. -/
def asmpConservationSurvivalSet : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Definitional formula for `asmpConservationSurvivalSet`. -/
theorem asmpConservationSurvivalSet_def :
    asmpConservationSurvivalSet = Set.Icc (-1 : ℝ) 1 := by rfl

/-- Borel measurability of `asmpConservationSurvivalSet`. -/
theorem measurableSet_asmpConservationSurvivalSet :
    MeasurableSet asmpConservationSurvivalSet := by
  rw [asmpConservationSurvivalSet_def]
  exact measurableSet_Icc

/-- $S^\star = [-1, 1]$ is a union of at most $1$ interval. -/
theorem isUnionOfIntervals_asmpConservationSurvivalSet :
    IsUnionOfIntervals 1 asmpConservationSurvivalSet := by
  rw [isUnionOfIntervals_def, asmpConservationSurvivalSet_def]
  exact ⟨fun _ ↦ Set.Icc (-1 : ℝ) 1, fun _ ↦ Set.ordConnected_Icc, by rw [Set.iUnion_const]⟩

/-- First standard basis vector $e_0 \in \mathbb{R}^d$ (or $0$ when $d = 0$). -/
def asmpConservationDir (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0

/-- Definitional formula for `asmpConservationDir`. -/
theorem asmpConservationDir_def (d : ℕ) :
    asmpConservationDir d =
      if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0 := by rfl

/-- Evaluation of `asmpConservationDir d` when $d > 0$. -/
theorem asmpConservationDir_of_pos {d : ℕ} (hd : 0 < d) :
    asmpConservationDir d = EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  rw [asmpConservationDir_def]
  split_ifs
  rfl

/-- Unit Euclidean norm of `asmpConservationDir d` for $d > 0$. -/
theorem norm_asmpConservationDir {d : ℕ} (hd : 0 < d) :
    ‖asmpConservationDir d‖ = 1 := by
  rw [asmpConservationDir_of_pos hd]
  exact norm_euclideanSpace_single_one d ⟨0, hd⟩

/-- Parameter vector $w = B \cdot e_0 \in \mathbb{R}^d$ from `sec:asmpConservation`. -/
def asmpConservationParam (d : ℕ) (B : ℝ) : EuclideanSpace ℝ (Fin d) :=
  B • asmpConservationDir d

/-- Definitional formula for `asmpConservationParam`. -/
theorem asmpConservationParam_def (d : ℕ) (B : ℝ) :
    asmpConservationParam d B = B • asmpConservationDir d := by rfl

/-- Evaluation of `asmpConservationParam d B` when $d > 0$. -/
theorem asmpConservationParam_of_pos {d : ℕ} (hd : 0 < d) (B : ℝ) :
    asmpConservationParam d B = B • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  rw [asmpConservationParam_def, asmpConservationDir_of_pos hd]

/-- Negation symmetry `asmpConservationParam d (-B) = -asmpConservationParam d B`. -/
theorem asmpConservationParam_neg (d : ℕ) (B : ℝ) :
    asmpConservationParam d (-B) = -asmpConservationParam d B := by
  rw [asmpConservationParam_def, asmpConservationParam_def, neg_smul]

/-- Euclidean norm of `asmpConservationParam d B` for $d > 0$. -/
theorem norm_asmpConservationParam {d : ℕ} (hd : 0 < d) (B : ℝ) :
    ‖asmpConservationParam d B‖ = |B| := by
  rw [asmpConservationParam_def, norm_smul, norm_asmpConservationDir hd, mul_one,
    Real.norm_eq_abs]

/-- Separation between $w^{(1)} = B e_0$ and $w^{(2)} = -B e_0$ for $d > 0$. -/
theorem norm_asmpConservationParam_sub_neg {d : ℕ} (hd : 0 < d) (B : ℝ) :
    ‖asmpConservationParam d B - asmpConservationParam d (-B)‖ = 2 * |B| := by
  rw [asmpConservationParam_neg, sub_neg_eq_add, ← two_smul ℝ (asmpConservationParam d B),
    asmpConservationParam_def, smul_smul, norm_smul, norm_asmpConservationDir hd, mul_one,
    Real.norm_eq_abs, abs_mul, abs_two]

end SimplexVertexAndSetup

/-! ### Section 2: Exact survival probabilities, tail bounds, and uniform survival mass -/

section SurvivalProbabilities

/-- Reflection symmetry of the interval mass $\mathcal{N}([-1, 1]; \mu, 1)$ in $\mu$. -/
theorem gaussianReal_real_Icc_symm (μ : ℝ) :
    (gaussianReal (-μ) 1).real (Set.Icc (-1) 1) = (gaussianReal μ 1).real (Set.Icc (-1) 1) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← gaussianReal_map_neg (μ := μ) (v := 1),
    measureReal_def, Measure.map_apply measurable_neg measurableSet_Icc, hpre, ← measureReal_def]

/-- Chernoff tail bound for the survival probability at $x_0$ when $B \ge 1$:
$$\mathcal{N}([-1, 1]; B, 1) \le \exp\left(-\frac{(B - 1)^2}{2}\right).$$ -/
theorem gaussianReal_real_Icc_neg_one_one_le_exp {B : ℝ} (hB : 1 ≤ B) :
    (gaussianReal B 1).real (Set.Icc (-1) 1) ≤ Real.exp (-((B - 1) ^ 2 / 2)) := by
  set t : ℝ := B - 1
  have ht : 0 ≤ t := sub_nonneg.mpr hB
  have hle_Iic : (gaussianReal B 1).real (Set.Icc (-1) 1) ≤ (gaussianReal B 1).real (Set.Iic 1) :=
    measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
  have hshift : (gaussianReal B 1).real (Set.Iic 1) = (gaussianReal 0 1).real (Set.Iic (-t)) := by
    have hpre : (fun x : ℝ ↦ x + B) ⁻¹' Set.Iic 1 = Set.Iic (-t) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, t]; constructor <;> intro h <;> linarith
    rw [← zero_add B, ← gaussianReal_map_add_const (μ := 0) (v := 1) B,
      measureReal_def, Measure.map_apply (by fun_prop : Measurable (fun x : ℝ ↦ x + B))
        measurableSet_Iic,
      hpre, ← measureReal_def]
  have hneg : (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Ici t) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-t) = Set.Ici t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    calc (gaussianReal 0 1).real (Set.Iic (-t))
        = (gaussianReal (-0) 1).real (Set.Iic (-t)) := by rw [neg_zero]
      _ = ((gaussianReal 0 1).map (fun x ↦ -x)).real (Set.Iic (-t)) := by
          rw [gaussianReal_map_neg]
      _ = (gaussianReal 0 1).real (Set.Ici t) := by
          rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic,
            hpre, ← measureReal_def]
  have hint_ind : Integrable ((Set.Ici t).indicator (fun _ ↦ Real.exp (t ^ 2)))
      (gaussianReal 0 1) :=
    (integrable_const (Real.exp (t ^ 2))).indicator measurableSet_Ici
  have hpt : ∀ z : ℝ,
      (Set.Ici t).indicator (fun _ ↦ Real.exp (t ^ 2)) z ≤ Real.exp (t * z) := fun z ↦ by
    by_cases hz : z ∈ Set.Ici t
    · rw [Set.indicator_of_mem hz]
      exact Real.exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left hz ht)
    · rw [Set.indicator_of_notMem hz]
      exact Real.exp_nonneg _
  have hmono : Real.exp (t ^ 2) * (gaussianReal 0 1).real (Set.Ici t) ≤
      Real.exp (t ^ 2 / 2) := by
    have h1 := integral_mono hint_ind (integrable_exp_mul_gaussianReal t) hpt
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      mul_comm _ (Real.exp (t ^ 2))] at h1
    have hmgf : ∫ z : ℝ, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
      simpa [mgf, id_eq] using h
    linarith
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have hbound : (gaussianReal 0 1).real (Set.Ici t) ≤ Real.exp (-(t ^ 2 / 2)) := by
    calc (gaussianReal 0 1).real (Set.Ici t)
        = Real.exp (-(t ^ 2)) * (Real.exp (t ^ 2) * (gaussianReal 0 1).real (Set.Ici t)) := by
          rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne', one_mul]
      _ ≤ Real.exp (-(t ^ 2)) * Real.exp (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _)
      _ = Real.exp (-(t ^ 2 / 2)) := by rw [← Real.exp_add]; ring_nf
  exact hle_Iic.trans ((hshift.trans hneg).le.trans hbound)

/-- Lower bound $\mathcal{N}([-1, 1]; 0, 1) \ge 1/2$. -/
theorem one_half_le_gaussianReal_zero_one_Icc :
    (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  have hpi : Real.sqrt (2 * π) < 13 / 5 := by
    have h1 : 2 * π < (13 / 5 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
    exact (Real.sqrt_lt' (by norm_num)).mpr h1
  have hinv : (5 / 13 : ℝ) ≤ (Real.sqrt (2 * π))⁻¹ :=
    (le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
  have hmeas_eq : (gaussianReal 0 1).real (Set.Icc (-1) 1) =
      ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-1) 1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        gaussianPDFReal_nonneg 0 1 _),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hmeas_eq]
  have hint_g : IntervalIntegrable (gaussianPDFReal 0 1) volume (-1) 1 :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hint_p : IntervalIntegrable (fun x : ℝ ↦ (5 / 13 : ℝ) * (1 - x ^ 2 / 2)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hmono : ∫ x in (-1 : ℝ)..1, (5 / 13 : ℝ) * (1 - x ^ 2 / 2) ≤
      ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_p hint_g fun x hx ↦ ?_
    have hexp : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2 / 2)) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]
    have hxnn : 0 ≤ 1 - x ^ 2 / 2 := by
      have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [neg_div]
    exact (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _))
  have hval : ∫ x in (-1 : ℝ)..1, (5 / 13 : ℝ) * (1 - x ^ 2 / 2) = 25 / 39 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    norm_num
  linarith

/-- Strict upper bound $\mathcal{N}([-1, 1]; 0, 1) < 1$. -/
theorem gaussianReal_zero_one_Icc_lt_one :
    (gaussianReal 0 1).real (Set.Icc (-1) 1) < 1 := by
  have hcompl : (gaussianReal 0 1).real (Set.Icc (-1) 1) =
      1 - (gaussianReal 0 1).real (Set.Icc (-1) 1)ᶜ := by
    rw [probReal_compl_eq_one_sub measurableSet_Icc, sub_sub_cancel]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or]; exact Or.inr (not_le.mpr hx.1)
  have hpos_Ioo : 0 < (gaussianReal 0 1).real (Set.Ioo (1 : ℝ) 2) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioo 1 2),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        gaussianPDFReal_nonneg 0 1 _),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hlb : 0 < (Real.sqrt (2 * π))⁻¹ * Real.exp (-2) :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
    have hint_g : IntervalIntegrable (gaussianPDFReal 0 1) volume 1 2 :=
      (integrable_gaussianPDFReal 0 1).intervalIntegrable
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * Real.exp (-2))
        volume 1 2 := intervalIntegrable_const
    have hmono : ∫ _ in (1 : ℝ)..2, (Real.sqrt (2 * π))⁻¹ * Real.exp (-2) ≤
        ∫ x in (1 : ℝ)..2, gaussianPDFReal 0 1 x := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_c hint_g fun x hx ↦ ?_
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hsq : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
      linarith
    have hc : ∫ _ in (1 : ℝ)..2, (Real.sqrt (2 * π))⁻¹ * Real.exp (-2) =
        (Real.sqrt (2 * π))⁻¹ * Real.exp (-2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    exact hlb.trans_le (hc ▸ hmono)
  have hpos_compl : 0 < (gaussianReal 0 1).real (Set.Icc (-1) 1)ᶜ :=
    hpos_Ioo.trans_le (measureReal_mono hsub (measure_ne_top _ _))
  linarith

/-- Survival probability at $x_0 = e_0$:
$p(e_0, B e_0; [-1, 1]) = \mathcal{N}([-1, 1]; B, 1)$. -/
theorem survivalProb_single_zero_asmpConservation {d : ℕ} (hd : 0 < d) (B : ℝ) :
    survivalProb (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) (asmpConservationParam d B)
        asmpConservationSurvivalSet =
      (gaussianReal B 1).real (Set.Icc (-1) 1) := by
  rw [survivalProb_def, asmpConservationParam_of_pos hd, asmpConservationSurvivalSet_def,
    inner_smul_left, EuclideanSpace.inner_single_left]
  simp

/-- Survival probability at $x_i = e_i$ for $i \ne 0$:
$p(e_i, B e_0; [-1, 1]) = \mathcal{N}([-1, 1]; 0, 1)$. -/
theorem survivalProb_single_ne_zero_asmpConservation {d : ℕ} (hd : 0 < d) {i : Fin d}
    (hi : i ≠ ⟨0, hd⟩) (B : ℝ) :
    survivalProb (EuclideanSpace.single i (1 : ℝ)) (asmpConservationParam d B)
        asmpConservationSurvivalSet =
      (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  rw [survivalProb_def, asmpConservationParam_of_pos hd, asmpConservationSurvivalSet_def,
    inner_smul_left, EuclideanSpace.inner_single_left]
  simp [hi.symm]

/-- Exact expected survival probability for `(simplexVertexMeasure d, B e₀, [-1, 1])`:
$$\mathbb{E}_{\mathcal{D}}[p_{S^\star}(x)]
  = \frac{\zeta}{d} + \frac{d - 1}{d} \beta.$$ -/
theorem expectedSurvivalProb_asmpConservation {d : ℕ} (hd : 0 < d) (B : ℝ) :
    expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
        asmpConservationSurvivalSet =
      (gaussianReal B 1).real (Set.Icc (-1) 1) / (d : ℝ) +
        ((d - 1 : ℝ) / (d : ℝ)) * (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  rw [expectedSurvivalProb_def, integral_simplexVertexMeasure, smul_eq_mul]
  let i₀ : Fin d := ⟨0, hd⟩
  have hsplit : ∑ i : Fin d,
      survivalProb (EuclideanSpace.single i (1 : ℝ)) (asmpConservationParam d B)
        asmpConservationSurvivalSet =
      (gaussianReal B 1).real (Set.Icc (-1) 1) +
        ((d - 1 : ℕ) : ℝ) * (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      survivalProb_single_zero_asmpConservation hd B]
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        survivalProb (EuclideanSpace.single i (1 : ℝ)) (asmpConservationParam d B)
          asmpConservationSurvivalSet =
        ((d - 1 : ℕ) : ℝ) * (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
      rw [Finset.sum_congr rfl fun i hi ↦
        survivalProb_single_ne_zero_asmpConservation hd (Finset.ne_of_mem_erase hi) B]
      simp
    rw [hrest]
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hsplit, hd_cast]
  ring

/-- Symmetry of expected survival probability under $B \mapsto -B$. -/
theorem expectedSurvivalProb_asmpConservation_neg (d : ℕ) (B : ℝ) :
    expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d (-B))
        asmpConservationSurvivalSet =
      expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
        asmpConservationSurvivalSet := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [expectedSurvivalProb_def]
  · have hd0 : 0 < d := Nat.pos_of_ne_zero hd
    rw [expectedSurvivalProb_asmpConservation hd0 (-B),
      expectedSurvivalProb_asmpConservation hd0 B, gaussianReal_real_Icc_symm B]

/-- For $d \ge 2$, the expected survival probability satisfies $\alpha \ge \beta / 2$. -/
theorem expectedSurvivalProb_asmpConservation_ge_half_beta {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    (1 / 2 : ℝ) * (gaussianReal 0 1).real (Set.Icc (-1) 1) ≤
      expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
        asmpConservationSurvivalSet := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [expectedSurvivalProb_asmpConservation hd0 B]
  have hζ0 : 0 ≤ (gaussianReal B 1).real (Set.Icc (-1) 1) := measureReal_nonneg
  have hβ0 : 0 ≤ (gaussianReal 0 1).real (Set.Icc (-1) 1) := measureReal_nonneg
  have hratio : (1 / 2 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    linarith
  have hprod : (1 / 2 : ℝ) * (gaussianReal 0 1).real (Set.Icc (-1) 1) ≤
      (((d : ℝ) - 1) / (d : ℝ)) * (gaussianReal 0 1).real (Set.Icc (-1) 1) :=
    mul_le_mul_of_nonneg_right hratio hβ0
  linarith [div_nonneg hζ0 hd_pos.le]

/-- For $d \ge 2$ and every $B \in \mathbb{R}$, $\alpha < 1$. -/
theorem expectedSurvivalProb_asmpConservation_lt_one {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
      asmpConservationSurvivalSet < 1 := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  rw [expectedSurvivalProb_asmpConservation hd0 B]
  have hζ1 : (gaussianReal B 1).real (Set.Icc (-1) 1) ≤ 1 := measureReal_le_one
  have hβ1 : (gaussianReal 0 1).real (Set.Icc (-1) 1) < 1 := gaussianReal_zero_one_Icc_lt_one
  have hratio_pos : 0 < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hd_pos
  have h1 : (gaussianReal B 1).real (Set.Icc (-1) 1) / (d : ℝ) ≤ 1 / (d : ℝ) :=
    div_le_div_of_nonneg_right hζ1 hd_pos.le
  have h2 : (((d : ℝ) - 1) / (d : ℝ)) * (gaussianReal 0 1).real (Set.Icc (-1) 1) <
      ((d : ℝ) - 1) / (d : ℝ) := by
    simpa [mul_one] using mul_lt_mul_of_pos_left hβ1 hratio_pos
  have hsum : 1 / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ) = 1 := by
    field_simp [hd_pos.ne']; ring
  linarith

/-- For every $d \ge 2$ and every $B \in \mathbb{R}$, the simplex-vertex model satisfies
`HasSurvivalMass` with $\alpha_0 = 1 / 4$. -/
theorem hasSurvivalMass_asmpConservation {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    HasSurvivalMass (simplexVertexMeasure d) (asmpConservationParam d B)
      asmpConservationSurvivalSet (1 / 4) := by
  rw [hasSurvivalMass_def]
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h1 := expectedSurvivalProb_asmpConservation_ge_half_beta hd B
  have hβ : (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-1) 1) :=
    one_half_le_gaussianReal_zero_one_Icc
  linarith

end SurvivalProbabilities

/-! ### Section 3: Observed covariate law and failure of `HasIdentifiableObsSecondMoment` -/

section ObservedCovariateAndUnidentifiability

/-- Because $S^\star = [-1, 1]$ is symmetric about $0$, negating $w \mapsto -w$ leaves every
pointwise survival probability unchanged, and hence leaves `obsFeatureMeasure` identical. -/
theorem obsFeatureMeasure_asmpConservation_neg (d : ℕ) (B : ℝ) :
    obsFeatureMeasure (simplexVertexMeasure d) (asmpConservationParam d (-B))
        asmpConservationSurvivalSet =
      obsFeatureMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
        asmpConservationSurvivalSet := by
  have hsurv : ∀ x : Euc d,
      survivalProb x (asmpConservationParam d (-B)) asmpConservationSurvivalSet =
        survivalProb x (asmpConservationParam d B) asmpConservationSurvivalSet := fun x ↦ by
    rw [survivalProb_def, survivalProb_def, asmpConservationSurvivalSet_def,
      asmpConservationParam_neg, inner_neg_left, gaussianReal_real_Icc_symm]
  rw [obsFeatureMeasure_def, obsFeatureMeasure_def, expectedSurvivalProb_asmpConservation_neg]
  simp_rw [hsurv]

/-- Exact observed feature point mass at any simplex vertex $e_i$:
$$\mathcal{D}_{\mathrm{obs}}(\{e_i\})
  = \frac{p_{S^\star}(e_i)}{\alpha d}.$$ -/
theorem obsFeatureMeasure_asmpConservation_real_singleton {d : ℕ} (B : ℝ) (i : Fin d) :
    (obsFeatureMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
        asmpConservationSurvivalSet).real {EuclideanSpace.single i (1 : ℝ)} =
      survivalProb (EuclideanSpace.single i (1 : ℝ)) (asmpConservationParam d B)
          asmpConservationSurvivalSet /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ)) := by
  rw [← integral_indicator_one (measurableSet_singleton _),
    integral_obsFeatureMeasure_real _ _ measurableSet_asmpConservationSurvivalSet,
    integral_simplexVertexMeasure, smul_eq_mul]
  have hinj : ∀ j : Fin d,
      EuclideanSpace.single j (1 : ℝ) = EuclideanSpace.single i (1 : ℝ) → j = i := by
    intro j hj
    have h1 := congrArg (fun x : Euc d ↦ ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ) hj
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
      PiLp.single_apply] at h1
    by_contra hne
    simp [hne] at h1
  have hsum : ∑ j : Fin d,
      survivalProb (EuclideanSpace.single j (1 : ℝ)) (asmpConservationParam d B)
        asmpConservationSurvivalSet *
          ({EuclideanSpace.single i (1 : ℝ)} : Set (Euc d)).indicator
            (1 : Euc d → ℝ) (EuclideanSpace.single j (1 : ℝ)) =
      survivalProb (EuclideanSpace.single i (1 : ℝ)) (asmpConservationParam d B)
        asmpConservationSurvivalSet := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hnot : EuclideanSpace.single j (1 : ℝ) ∉
          ({EuclideanSpace.single i (1 : ℝ)} : Set (Euc d)) :=
        fun h ↦ hne (hinj j h)
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  ring

/-- Observed feature point mass at $x_0 = e_0$:
$\mathcal{D}_{\mathrm{obs}}(\{e_0\}) = \zeta / (\alpha d)$. -/
theorem obsFeatureMeasure_asmpConservation_real_singleton_zero {d : ℕ} (hd : 0 < d) (B : ℝ) :
    (obsFeatureMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
        asmpConservationSurvivalSet).real {EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)} =
      (gaussianReal B 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ)) := by
  rw [obsFeatureMeasure_asmpConservation_real_singleton B ⟨0, hd⟩,
    survivalProb_single_zero_asmpConservation hd B]

/-- Observed feature point mass at $x_i = e_i$ ($i \ne 0$):
$\mathcal{D}_{\mathrm{obs}}(\{e_i\}) = \beta / (\alpha d)$. -/
theorem obsFeatureMeasure_asmpConservation_real_singleton_ne_zero {d : ℕ} (hd : 0 < d)
    {i : Fin d} (hi : i ≠ ⟨0, hd⟩) (B : ℝ) :
    (obsFeatureMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
        asmpConservationSurvivalSet).real {EuclideanSpace.single i (1 : ℝ)} =
      (gaussianReal 0 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ)) := by
  rw [obsFeatureMeasure_asmpConservation_real_singleton B i,
    survivalProb_single_ne_zero_asmpConservation hd hi B]

/-- Exact observed second moment along $e_0$:
$$\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[\langle x, e_0 \rangle^2]
  = \frac{\zeta}{\alpha d}.$$ -/
theorem integral_inner_sq_obsFeatureMeasure_asmpConservation {d : ℕ} (hd : 0 < d) (B : ℝ) :
    ∫ x, ⟪x, asmpConservationDir d⟫_ℝ ^ 2
        ∂(obsFeatureMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet) =
      (gaussianReal B 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ)) := by
  rw [integral_obsFeatureMeasure_real _ _ measurableSet_asmpConservationSurvivalSet,
    integral_simplexVertexMeasure, smul_eq_mul]
  let i₀ : Fin d := ⟨0, hd⟩
  have hsum : ∑ i : Fin d,
      survivalProb (EuclideanSpace.single i (1 : ℝ)) (asmpConservationParam d B)
        asmpConservationSurvivalSet *
          ⟪EuclideanSpace.single i (1 : ℝ), asmpConservationDir d⟫_ℝ ^ 2 =
      (gaussianReal B 1).real (Set.Icc (-1) 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : ⟪EuclideanSpace.single i₀ (1 : ℝ), asmpConservationDir d⟫_ℝ = 1 := by
      rw [asmpConservationDir_of_pos hd, EuclideanSpace.inner_single_left]
      simp [i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        survivalProb (EuclideanSpace.single i (1 : ℝ)) (asmpConservationParam d B)
          asmpConservationSurvivalSet *
            ⟪EuclideanSpace.single i (1 : ℝ), asmpConservationDir d⟫_ℝ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have h0 : ⟪EuclideanSpace.single i (1 : ℝ), asmpConservationDir d⟫_ℝ = 0 := by
        rw [asmpConservationDir_of_pos hd, EuclideanSpace.inner_single_left]
        simp [i₀, hne.symm]
      simp [h0]
    rw [hi₀, one_pow, mul_one, survivalProb_single_zero_asmpConservation hd B, hrest, add_zero]
  rw [hsum]
  ring

/-- Explicit exponential upper bound on the observed second moment along $e_0$ for $d \ge 2$ and
$B \ge 1$:
$$\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[\langle x, e_0 \rangle^2]
  \le \frac{4 \exp(-(B - 1)^2 / 2)}{d}.$$ -/
theorem integral_inner_sq_obsFeatureMeasure_asmpConservation_le {d : ℕ} (hd : 2 ≤ d) {B : ℝ}
    (hB : 1 ≤ B) :
    ∫ x, ⟪x, asmpConservationDir d⟫_ℝ ^ 2
        ∂(obsFeatureMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet) ≤
      4 * Real.exp (-((B - 1) ^ 2 / 2)) / (d : ℝ) := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  rw [integral_inner_sq_obsFeatureMeasure_asmpConservation hd0 B]
  have hmass := hasSurvivalMass_asmpConservation hd B
  have hα : (1 / 4 : ℝ) ≤ expectedSurvivalProb (simplexVertexMeasure d)
      (asmpConservationParam d B) asmpConservationSurvivalSet := hmass.2.2
  have hζ := gaussianReal_real_Icc_neg_one_one_le_exp hB
  calc (gaussianReal B 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ))
      ≤ Real.exp (-((B - 1) ^ 2 / 2)) / ((1 / 4 : ℝ) * (d : ℝ)) :=
        div_le_div₀ (Real.exp_nonneg _) hζ (by positivity)
          (mul_le_mul_of_nonneg_right hα hd_pos.le)
    _ = 4 * Real.exp (-((B - 1) ^ 2 / 2)) / (d : ℝ) := by ring

/-- When $\zeta / (\alpha d) < \rho^2$, `HasIdentifiableObsSecondMoment` fails along $e_0$. -/
theorem not_hasIdentifiableObsSecondMoment_asmpConservation {d : ℕ} (hd : 2 ≤ d) {B ρ : ℝ}
    (hlt : (gaussianReal B 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ)) < ρ ^ 2) :
    ¬ HasIdentifiableObsSecondMoment (simplexVertexMeasure d) (asmpConservationParam d B)
      asmpConservationSurvivalSet ρ := by
  intro hident
  have hd0 : 0 < d := by omega
  have hbound := hident.2 (asmpConservationDir d)
  rw [norm_asmpConservationDir hd0, one_pow, mul_one,
    integral_inner_sq_obsFeatureMeasure_asmpConservation hd0 B] at hbound
  linarith

end ObservedCovariateAndUnidentifiability

/-! ### Section 4: Total-variation indistinguishability and necessity theorem -/

section TotalVariationIndistinguishability

/-- **`sec:asmpConservation` TV Indistinguishability Bound**:
The total variation distance between the truncated regression joint laws under
$w^{(1)} = B e_0$ and $w^{(2)} = -B e_0$ satisfies
$$\frac{1}{2}\,\mathrm{tvDist}(\mathcal{P}^{(1)}, \mathcal{P}^{(2)})
  \le \frac{\zeta}{\alpha d}.$$ -/
theorem necessity_of_identifiability {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    (1 / 2 : ℝ) *
        tvDist
          (truncatedModelMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
            asmpConservationSurvivalSet)
          (truncatedModelMeasure (simplexVertexMeasure d) (asmpConservationParam d (-B))
            asmpConservationSurvivalSet) ≤
      (gaussianReal B 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have _ := isProbabilityMeasure_simplexVertexMeasure hd1
  have hmass1 := hasSurvivalMass_asmpConservation hd B
  have hmass2 := hasSurvivalMass_asmpConservation hd (-B)
  have hS : MeasurableSet asmpConservationSurvivalSet := measurableSet_asmpConservationSurvivalSet
  set D := simplexVertexMeasure d
  set w1 := asmpConservationParam d B
  set w2 := asmpConservationParam d (-B)
  set SStar := asmpConservationSurvivalSet
  set Dobs := obsFeatureMeasure D w1 SStar
  have hDobs_eq : obsFeatureMeasure D w2 SStar = Dobs :=
    obsFeatureMeasure_asmpConservation_neg d B
  have _ := isProbabilityMeasure_obsFeatureMeasure D w1 hS hmass1.expectedSurvivalProb_pos
  have _ := isProbabilityMeasure_truncatedModelMeasure D w1 hS hmass1.expectedSurvivalProb_pos
  have _ := isProbabilityMeasure_truncatedModelMeasure D w2 hS hmass2.expectedSurvivalProb_pos
  set M1 := truncatedModelMeasure D w1 SStar
  set M2 := truncatedModelMeasure D w2 SStar
  set U : Set (Euc d) := {x : Euc d | ⟪asmpConservationDir d, x⟫_ℝ = 0}
  have hU : MeasurableSet U :=
    measurableSet_eq_fun ((innerSL ℝ (asmpConservationDir d)).continuous.measurable)
      measurable_const
  set E : Set (Euc d × ℝ) := Prod.fst ⁻¹' Uᶜ
  have hE : MeasurableSet E := hU.compl.preimage measurable_fst
  have hrestrict_eq : M1.restrict Eᶜ = M2.restrict Eᶜ := by
    ext T hT
    rw [Measure.restrict_apply hT, Measure.restrict_apply hT,
      show M1 = Dobs ⊗ₘ truncatedNormalKernel w1 SStar from truncatedModelMeasure_def D w1 SStar,
      show M2 = Dobs ⊗ₘ truncatedNormalKernel w2 SStar by
        dsimp only [M2]; rw [truncatedModelMeasure_def, hDobs_eq],
      Measure.compProd_apply (hT.inter hE.compl), Measure.compProd_apply (hT.inter hE.compl)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ U
    · have h0 : ⟪asmpConservationDir d, x⟫_ℝ = 0 := hx
      have hw1 : ⟪w1, x⟫_ℝ = 0 := by
        simp [w1, asmpConservationParam_def, inner_smul_left, h0]
      have hw2 : ⟪w2, x⟫_ℝ = 0 := by
        simp [w2, asmpConservationParam_def, inner_smul_left, h0]
      have hk : truncatedNormalKernel w1 SStar x = truncatedNormalKernel w2 SStar x := by
        rw [truncatedNormalKernel_apply, truncatedNormalKernel_apply,
          survivalProb_def, survivalProb_def, hw1, hw2]
      rw [hk]
    · have hpre : Prod.mk x ⁻¹' (T ∩ Eᶜ) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, E,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro _; exact hx
      rw [hpre, measure_empty, measure_empty]
  have htv_split := tvDist_restrict_add_compl (μ := M1) (ν := M2) hE
  rw [hrestrict_eq, tvDist_self, add_zero] at htv_split
  have hM1_E : (M1.restrict E).real Set.univ = Dobs.real Uᶜ := by
    rw [measureReal_restrict_apply_univ]
    change M1.real (Prod.fst ⁻¹' Uᶜ) = Dobs.real Uᶜ
    rw [measureReal_def, measureReal_def, ← Measure.fst_apply hU.compl,
      fst_truncatedModelMeasure]
  have hM2_E : (M2.restrict E).real Set.univ = Dobs.real Uᶜ := by
    rw [measureReal_restrict_apply_univ]
    change M2.real (Prod.fst ⁻¹' Uᶜ) = Dobs.real Uᶜ
    rw [measureReal_def, measureReal_def, ← Measure.fst_apply hU.compl,
      fst_truncatedModelMeasure, hDobs_eq]
  have htv_le : tvDist M1 M2 ≤ 2 * Dobs.real Uᶜ := by
    calc tvDist M1 M2 = tvDist (M1.restrict E) (M2.restrict E) := htv_split.symm
      _ ≤ (M1.restrict E).real Set.univ + (M2.restrict E).real Set.univ := tvDist_le_add
      _ = 2 * Dobs.real Uᶜ := by rw [hM1_E, hM2_E]; ring
  have hDobs_Uc : Dobs.real Uᶜ =
      (gaussianReal B 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb D w1 SStar * (d : ℝ)) := by
    rw [← integral_indicator_one hU.compl,
      integral_obsFeatureMeasure_real D w1 hS, integral_simplexVertexMeasure, smul_eq_mul]
    let i₀ : Fin d := ⟨0, hd0⟩
    have hsum : ∑ i : Fin d,
        survivalProb (EuclideanSpace.single i (1 : ℝ)) w1 SStar *
          (Uᶜ).indicator (1 : Euc d → ℝ) (EuclideanSpace.single i (1 : ℝ)) =
        (gaussianReal B 1).real (Set.Icc (-1) 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀ : EuclideanSpace.single i₀ (1 : ℝ) ∈ Uᶜ := by
        simp [U, asmpConservationDir_of_pos hd0, EuclideanSpace.inner_single_left, i₀]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          survivalProb (EuclideanSpace.single i (1 : ℝ)) w1 SStar *
            (Uᶜ).indicator (1 : Euc d → ℝ) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hmem : EuclideanSpace.single i (1 : ℝ) ∈ U := by
          simp [U, asmpConservationDir_of_pos hd0, EuclideanSpace.inner_single_left, i₀, hne.symm]
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
      rw [Set.indicator_of_mem hi₀, Pi.one_apply, mul_one,
        survivalProb_single_zero_asmpConservation hd0 B, hrest, add_zero]
    rw [hsum]
    ring
  linarith

/-- Exponentially decaying TV upper bound for $d \ge 2$ and $B \ge 1$:
$$\frac{1}{2}\,\mathrm{tvDist}(\mathcal{P}^{(1)}, \mathcal{P}^{(2)})
  \le \frac{4 \exp(-(B - 1)^2 / 2)}{d}.$$ -/
theorem necessity_of_identifiability_exp_le {d : ℕ} (hd : 2 ≤ d) {B : ℝ} (hB : 1 ≤ B) :
    (1 / 2 : ℝ) *
        tvDist
          (truncatedModelMeasure (simplexVertexMeasure d) (asmpConservationParam d B)
            asmpConservationSurvivalSet)
          (truncatedModelMeasure (simplexVertexMeasure d) (asmpConservationParam d (-B))
            asmpConservationSurvivalSet) ≤
      4 * Real.exp (-((B - 1) ^ 2 / 2)) / (d : ℝ) := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hmass := hasSurvivalMass_asmpConservation hd B
  have hα : (1 / 4 : ℝ) ≤ expectedSurvivalProb (simplexVertexMeasure d)
      (asmpConservationParam d B) asmpConservationSurvivalSet := hmass.2.2
  have hζ := gaussianReal_real_Icc_neg_one_one_le_exp hB
  refine (necessity_of_identifiability hd B).trans ?_
  calc (gaussianReal B 1).real (Set.Icc (-1) 1) /
        (expectedSurvivalProb (simplexVertexMeasure d) (asmpConservationParam d B)
          asmpConservationSurvivalSet * (d : ℝ))
      ≤ Real.exp (-((B - 1) ^ 2 / 2)) / ((1 / 4 : ℝ) * (d : ℝ)) :=
        div_le_div₀ (Real.exp_nonneg _) hζ (by positivity)
          (mul_le_mul_of_nonneg_right hα hd_pos.le)
    _ = 4 * Real.exp (-((B - 1) ^ 2 / 2)) / (d : ℝ) := by ring

/-- **Necessity of `asmp:conservationMain` (`sec:asmpConservation`)**:
For every dimension $d \ge 2$ and any thresholds $\eta > 0$, $\rho > 0$, there exist $B \ge 1$,
a base feature distribution $\mathcal{D}$, parameter vectors $w^{(1)}, w^{(2)} \in \mathbb{R}^d$,
and a $1$-interval survival set $S^\star \subseteq \mathbb{R}$ satisfying:
- `IsProbabilityMeasure D`, `IsSubGaussianFeature D 4`, `IsUnionOfIntervals 1 SStar`,
- `HasSurvivalMass D w1 SStar (1 / 4)` and `HasSurvivalMass D w2 SStar (1 / 4)`,
- parameter separation $2 B \le \|w^{(1)} - w^{(2)}\|_2$,
- failure of `HasIdentifiableObsSecondMoment` at level $\rho$ for both $w^{(1)}$ and $w^{(2)}$,
- and information-theoretic indistinguishability
  $\frac{1}{2}\,\mathrm{tvDist}(\mathcal{P}^{(1)}, \mathcal{P}^{(2)}) < \eta$. -/
theorem exists_indistinguishable_truncatedModelMeasure_of_unidentifiable {d : ℕ} (hd : 2 ≤ d)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ (B : ℝ) (D : Measure (EuclideanSpace ℝ (Fin d)))
      (w1 w2 : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ),
      1 ≤ B ∧
      IsProbabilityMeasure D ∧
      IsSubGaussianFeature D 4 ∧
      MeasurableSet SStar ∧
      IsUnionOfIntervals 1 SStar ∧
      HasSurvivalMass D w1 SStar (1 / 4) ∧
      HasSurvivalMass D w2 SStar (1 / 4) ∧
      2 * B ≤ ‖w1 - w2‖ ∧
      ∫ x, ⟪x, asmpConservationDir d⟫_ℝ ^ 2 ∂(obsFeatureMeasure D w1 SStar) < ρ ^ 2 ∧
      ¬ HasIdentifiableObsSecondMoment D w1 SStar ρ ∧
      ¬ HasIdentifiableObsSecondMoment D w2 SStar ρ ∧
      (1 / 2 : ℝ) * tvDist (truncatedModelMeasure D w1 SStar)
        (truncatedModelMeasure D w2 SStar) < η := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  set δ : ℝ := min η (ρ ^ 2)
  have hδ : 0 < δ := lt_min hη (sq_pos_of_pos hρ)
  set c : ℝ := max 1 (8 / (δ * (d : ℝ)))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_ge : 8 / (δ * (d : ℝ)) ≤ c := le_max_right _ _
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  set B : ℝ := 1 + Real.sqrt (2 * Real.log c)
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hB_exp : Real.exp (-((B - 1) ^ 2 / 2)) ≤ δ * (d : ℝ) / 8 := by
    have hsq : (B - 1) ^ 2 / 2 = Real.log c := by
      rw [show B - 1 = Real.sqrt (2 * Real.log c) by ring,
        Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg hc1))]
      ring
    rw [hsq, Real.exp_neg, Real.exp_log hc_pos]
    calc c⁻¹ ≤ (8 / (δ * (d : ℝ)))⁻¹ := inv_anti₀ (by positivity) hc_ge
      _ = δ * (d : ℝ) / 8 := by rw [inv_div]
  have hbound_δ : 4 * Real.exp (-((B - 1) ^ 2 / 2)) / (d : ℝ) < δ := by
    calc 4 * Real.exp (-((B - 1) ^ 2 / 2)) / (d : ℝ)
        ≤ 4 * (δ * (d : ℝ) / 8) / (d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB_exp (by norm_num)) hd_pos.le
      _ = δ / 2 := by field_simp [hd_pos.ne']; norm_num
      _ < δ := half_lt_self hδ
  have hsec := (integral_inner_sq_obsFeatureMeasure_asmpConservation_le hd hB1).trans_lt
    (hbound_δ.trans_le (min_le_right _ _))
  have htv := (necessity_of_identifiability_exp_le hd hB1).trans_lt
    (hbound_δ.trans_le (min_le_left _ _))
  have hnot1 : ¬ HasIdentifiableObsSecondMoment (simplexVertexMeasure d)
      (asmpConservationParam d B) asmpConservationSurvivalSet ρ := by
    intro hident
    have hbd := hident.2 (asmpConservationDir d)
    rw [norm_asmpConservationDir hd0, one_pow, mul_one] at hbd
    linarith
  have hnot2 : ¬ HasIdentifiableObsSecondMoment (simplexVertexMeasure d)
      (asmpConservationParam d (-B)) asmpConservationSurvivalSet ρ := by
    rwa [hasIdentifiableObsSecondMoment_def, obsFeatureMeasure_asmpConservation_neg,
      ← hasIdentifiableObsSecondMoment_def]
  have hnorm : 2 * B ≤ ‖asmpConservationParam d B - asmpConservationParam d (-B)‖ := by
    rw [norm_asmpConservationParam_sub_neg hd0 B, abs_of_nonneg (zero_le_one.trans hB1)]
  exact ⟨B, simplexVertexMeasure d, asmpConservationParam d B, asmpConservationParam d (-B),
    asmpConservationSurvivalSet, hB1, isProbabilityMeasure_simplexVertexMeasure hd1,
    isSubGaussianFeature_simplexVertexMeasure d, measurableSet_asmpConservationSurvivalSet,
    isUnionOfIntervals_asmpConservationSurvivalSet, hasSurvivalMass_asmpConservation hd B,
    hasSurvivalMass_asmpConservation hd (-B), hnorm, hsec, hnot1, hnot2, htv⟩

end TotalVariationIndistinguishability

end Papers.arxiv_2602_12534

end

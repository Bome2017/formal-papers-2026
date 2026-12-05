module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_31363.DroFoundations
public import Papers.arxiv_2609_31363.MpaAnalyticSets
public import Papers.arxiv_2609_31363.MpaTermination
public import Papers.arxiv_2609_31363.ParticleAscent
public import Papers.arxiv_2609_31363.ParticleCounterexample

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Outer Optimization Separation Between Particle Ascent and Multi-Start Particle Ascent

Formalization of the outer optimization separation example (`\label{sec:toy_separation}` /
`\label{app:toy_separation}`) of *Brenier Meets Adversarial Training: Optimal Transport Geometry
for Robust Learning* (`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, and the
foundational modules of this paper under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_31363

/-! ### 1. Setup and Regularity of the Toy Outer Problem -/

section Setup

/-- Two-atom empirical batch `zhat = ![ceZhat₁, ceZhat₂]`. -/
def toyZhat : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![ceZhat₁, ceZhat₂]

/-- First empirical sample `toyZhat 0 = ceZhat₁`. -/
@[simp] theorem toyZhat_zero : toyZhat 0 = ceZhat₁ := rfl

/-- Second empirical sample `toyZhat 1 = ceZhat₂`. -/
@[simp] theorem toyZhat_one : toyZhat 1 = ceZhat₂ := rfl

private lemma ceZhat₁_zero : ceZhat₁ 0 = -1 := rfl
private lemma ceZhat₁_one : ceZhat₁ 1 = 1 := rfl
private lemma ceZhat₂_zero : ceZhat₂ 0 = 1 := rfl
private lemma ceZhat₂_one : ceZhat₂ 1 = -1 := rfl

/-- Distinctness of the two empirical anchors `ceZhat₁ ≠ ceZhat₂`. -/
theorem ceZhat_ne : ceZhat₁ ≠ ceZhat₂ := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [ceZhat₁_zero, ceZhat₂_zero] at h0
  norm_num at h0

/-- The range of `toyZhat` is `{ceZhat₁, ceZhat₂}`. -/
theorem range_toyZhat : Set.range toyZhat = {ceZhat₁, ceZhat₂} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, toyZhat_zero, toyZhat_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rcases h with rfl | rfl <;> simp,
    fun h ↦ by rcases h with rfl | rfl <;> simp⟩

private lemma memLp_empirical_fin2 (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    MemLp id 2 (TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨_, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype x
  exact hasFiniteMoment_two_iff_memLp_id.1 (TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : _) hs)

/-- Empirical probability measure supported equally on `ceZhat₁` and `ceZhat₂`. -/
def toyMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype toyZhat : Measure (EuclideanSpace ℝ (Fin 2)))

/-- Definitional formula for `toyMeasure`. -/
theorem toyMeasure_def :
    toyMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype toyZhat :
        Measure (EuclideanSpace ℝ (Fin 2))) := rfl

/-- `toyMeasure` is a probability measure. -/
theorem isProbabilityMeasure_toyMeasure : IsProbabilityMeasure toyMeasure := by
  rw [toyMeasure_def]; infer_instance

/-- `toyMeasure` has finite second moment (`MemLp id 2 toyMeasure`). -/
theorem memLp_id_two_toyMeasure : MemLp id 2 toyMeasure :=
  toyMeasure_def ▸ memLp_empirical_fin2 toyZhat

/-- Outer toy loss `f(θ, z) = θ * (ceLoss z - b)`. -/
def toyLoss (b θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ := θ * (ceLoss z - b)

/-- Definitional formula for `toyLoss`. -/
theorem toyLoss_def (b θ : ℝ) : toyLoss b θ = fun z ↦ θ * (ceLoss z - b) := rfl

/-- Pointwise evaluation of `toyLoss`. -/
@[simp] theorem toyLoss_apply (b θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    toyLoss b θ z = θ * (ceLoss z - b) := rfl

/-- Discrete PA output on `toyZhat` for `lam = 3`, `η = 1 / 1000`, `t = 8000`. -/
def toyPA (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  discretePA ceGrad 3 (1 / 1000) 8000 (toyZhat i)

/-- First PA adversarial particle `toyPA 0`. -/
theorem toyPA_zero : toyPA 0 = discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₁ := rfl

/-- Second PA adversarial particle `toyPA 1`. -/
theorem toyPA_one : toyPA 1 = discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂ := rfl

/-- Offset parameter `b` chosen so the PA outer gradient vanishes at `θ = 1`. -/
def bToy : ℝ := (ceLoss (toyPA 0) + ceLoss (toyPA 1)) / 2

/-- Definitional formula for `bToy`. -/
theorem bToy_def : bToy = (ceLoss (toyPA 0) + ceLoss (toyPA 1)) / 2 := rfl

/-- One-round MPA output on `toyZhat` with `lam = 3`, `η = 1 / 1000`, `K = 8000`, `R = 1`. -/
def toyMPA : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  mpaOutput ceLoss 3 (1 / 1000) toyZhat 8000 1

/-- Definitional formula for `toyMPA`. -/
theorem toyMPA_def : toyMPA = mpaOutput ceLoss 3 (1 / 1000) toyZhat 8000 1 := rfl

/-- Nonnegativity of `ceLoss`. -/
theorem ceLoss_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ceLoss z := by
  rw [ceLoss_apply]; positivity

/-- Global upper bound `ceLoss z ≤ 700`. -/
theorem ceLoss_le_700 (z : EuclideanSpace ℝ (Fin 2)) : ceLoss z ≤ 700 := by
  rw [ceLoss_apply]
  have he1 : Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have he2 : Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  linarith

private lemma abs_mul_exp_prod_le {c u v : ℝ} (hc : 0 ≤ c) :
    |c * (Real.exp (-(u ^ 2)) * Real.exp (-(v ^ 2))) * u| ≤ c / 2 := by
  have hu : |u| * Real.exp (-(u ^ 2)) ≤ 1 / 2 := by
    have hq : 2 * |u| ≤ 1 + u ^ 2 := by
      have h := sq_nonneg (1 - |u|); rw [sub_sq, sq_abs] at h; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (u ^ 2)]
  have hv : Real.exp (-(v ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  calc c * (Real.exp (-(u ^ 2)) * Real.exp (-(v ^ 2))) * |u|
      = c * Real.exp (-(v ^ 2)) * (|u| * Real.exp (-(u ^ 2))) := by ring
    _ ≤ c * 1 * (1 / 2) := by gcongr
    _ = c / 2 := by ring

/-- Uniform Euclidean norm bound `‖ceGrad z‖ ≤ 800`. -/
theorem norm_ceGrad_le_800 (z : EuclideanSpace ℝ (Fin 2)) : ‖ceGrad z‖ ≤ 800 := by
  let u₁ := (z 0 - 6) / 8; let v₁ := z 1 - 2
  let u₂ := (z 0 + 6) / 8; let v₂ := z 1 + 2
  have he1 : Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) =
      Real.exp (-(u₁ ^ 2)) * Real.exp (-(v₁ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp [u₁, v₁]; ring
  have he2 : Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) =
      Real.exp (-(u₂ ^ 2)) * Real.exp (-(v₂ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp [u₂, v₂]; ring
  have h50 := abs_mul_exp_prod_le (u := u₁) (v := v₁) (by norm_num : (0 : ℝ) ≤ 50)
  have h125 := abs_mul_exp_prod_le (u := u₂) (v := v₂) (by norm_num : (0 : ℝ) ≤ 125)
  have h400 := abs_mul_exp_prod_le (u := v₁) (v := u₁) (by norm_num : (0 : ℝ) ≤ 400)
  have h1000 := abs_mul_exp_prod_le (u := v₂) (v := u₂) (by norm_num : (0 : ℝ) ≤ 1000)
  have hg0 : |ceGrad z 0| ≤ 88 := by
    rw [ceGrad_apply]; simp only [Matrix.cons_val_zero]; rw [he1, he2]
    rw [show 200 * (Real.exp (-(u₁ ^ 2)) * Real.exp (-(v₁ ^ 2))) * (-(z 0 - 6) / 32) =
        -(50 * (Real.exp (-(u₁ ^ 2)) * Real.exp (-(v₁ ^ 2))) * u₁) by dsimp [u₁]; ring,
      show 500 * (Real.exp (-(u₂ ^ 2)) * Real.exp (-(v₂ ^ 2))) * (-(z 0 + 6) / 32) =
        -(125 * (Real.exp (-(u₂ ^ 2)) * Real.exp (-(v₂ ^ 2))) * u₂) by dsimp [u₂]; ring]
    exact (abs_add_le _ _).trans (by simp only [abs_neg]; linarith)
  have hg1 : |ceGrad z 1| ≤ 700 := by
    rw [ceGrad_apply]; simp only [Matrix.cons_val_one]; rw [he1, he2]
    rw [show 200 * (Real.exp (-(u₁ ^ 2)) * Real.exp (-(v₁ ^ 2))) * (-2 * (z 1 - 2)) =
        -(400 * (Real.exp (-(v₁ ^ 2)) * Real.exp (-(u₁ ^ 2))) * v₁) by dsimp [v₁]; ring,
      show 500 * (Real.exp (-(u₂ ^ 2)) * Real.exp (-(v₂ ^ 2))) * (-2 * (z 1 + 2)) =
        -(1000 * (Real.exp (-(v₂ ^ 2)) * Real.exp (-(u₂ ^ 2))) * v₂) by dsimp [v₂]; ring]
    exact (abs_add_le _ _).trans (by simp only [abs_neg]; linarith)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have h0 : ceGrad z 0 ^ 2 ≤ 88 ^ 2 := sq_le_sq' (abs_le.1 hg0).1 (abs_le.1 hg0).2
  have h1 : ceGrad z 1 ^ 2 ≤ 700 ^ 2 := sq_le_sq' (abs_le.1 hg1).1 (abs_le.1 hg1).2
  linarith [show (88 : ℝ) ^ 2 + 700 ^ 2 ≤ 800 ^ 2 by norm_num]

/-- Global `800`-Lipschitz continuity of `ceLoss`. -/
theorem ceLoss_lipschitzWith : LipschitzWith 800 ceLoss := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ ↦ (hasGradientAt_iff_hasFDerivAt.1 (ceLoss_hasGradientAt x)).hasFDerivWithinAt)
    (fun x _ ↦ by simpa only [LinearIsometryEquiv.norm_map] using norm_ceGrad_le_800 x)
    (mem_univ w) (mem_univ z)

/-- `toyLoss b` is convex (affine) in `θ ∈ [0, 1]` for every `z`. -/
theorem toyLoss_convexOn (b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ ↦ toyLoss b θ z) :=
  ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [toyLoss_apply, smul_eq_mul]; ring)⟩

/-- Exact 1D derivative `HasDerivAt` of `θ ↦ toyLoss b θ z`. -/
theorem toyLoss_hasDerivAt (b θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun θ' ↦ toyLoss b θ' z) (ceLoss z - b) θ := by
  simpa only [toyLoss_apply, one_mul] using (hasDerivAt_id' θ).mul_const (ceLoss z - b)

/-- Exact Hilbert gradient `HasGradientAt` of `θ ↦ toyLoss b θ z`. -/
theorem toyLoss_hasGradientAt (b θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun θ' ↦ toyLoss b θ' z) (ceLoss z - b) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (toyLoss_hasDerivAt b θ z).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [InnerProductSpace.toDual_apply_apply]; ring

/-- Uniform outer gradient bound `|ceLoss z - b| ≤ 700 + |b|`. -/
theorem toyLoss_grad_bound (b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : |ceLoss z - b| ≤ 700 + |b| :=
  (abs_sub _ _).trans (by rw [abs_of_nonneg (ceLoss_nonneg z)]; linarith [ceLoss_le_700 z])

/-- Uniform spatial `800`-Lipschitzness of `toyLoss b θ` for all `θ ∈ [0, 1]`. -/
theorem toyLoss_lipschitzWith (b : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    LipschitzWith 800 (toyLoss b θ) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have hsub : toyLoss b θ z - toyLoss b θ w = θ * (ceLoss z - ceLoss w) := by
    simp only [toyLoss_apply]; ring
  have hlip := ceLoss_lipschitzWith.dist_le_mul z w
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat] at hlip ⊢
  rw [hsub, abs_mul, abs_of_nonneg hθ.1]
  exact (mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)).trans (by linarith)

/-- Empirical adversarial risk formula for `toyLoss b θ`. -/
theorem toyRisk_eq_empirical (b : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (zstar : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hzstar : ∀ i : Fin 2, zstar i ∈ adversarialMaximizers (toyLoss b θ) 3 (toyZhat i)) :
    adversarialRisk (toyLoss b θ) toyMeasure 3 =
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, droDualObjective (toyLoss b θ) 3 (toyZhat i) (zstar i) := by
  simpa [toyMeasure_def] using (empirical_adversarialRisk_eq (toyLoss_lipschitzWith b hθ)
    (by norm_num : (0 : ℝ) < 3) toyZhat zstar hzstar).2.1

/-- Convexity of the adversarial risk `θ ↦ adversarialRisk (toyLoss b θ) toyMeasure 3`. -/
theorem toyRisk_convexOn (b : ℝ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ ↦ adversarialRisk (toyLoss b θ) toyMeasure 3) :=
  let _ : IsProbabilityMeasure toyMeasure := isProbabilityMeasure_toyMeasure
  convexOn_adversarialRisk (convex_Icc 0 1) (toyLoss_convexOn b)
    (fun _ hθ ↦ ⟨800, toyLoss_lipschitzWith b hθ⟩) memLp_id_two_toyMeasure
    (by norm_num : (0 : ℝ) < 3)

end Setup

/-! ### 2. Linking `toyLoss bToy 1` to `ceLoss` and `ceGrad` -/

section ToyLink

/-- Shifting `ceLoss` by `-bToy` shifts `perSampleObj` by `-bToy`. -/
theorem perSampleObj_toyLoss_one (lam : ℝ) (zhat z : EuclideanSpace ℝ (Fin 2)) :
    perSampleObj (toyLoss bToy 1) lam zhat z = perSampleObj ceLoss lam zhat z - bToy := by
  simp only [perSampleObj_def, toyLoss_apply, one_mul]; ring

/-- Hilbert gradient of `ceLoss` equals `ceGrad` everywhere. -/
theorem gradient_ceLoss (z : EuclideanSpace ℝ (Fin 2)) : gradient ceLoss z = ceGrad z :=
  (ceLoss_hasGradientAt z).gradient

private lemma toyLoss_one_hasGradientAt (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (toyLoss bToy 1) (ceGrad z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((ceLoss_hasGradientAt z).hasFDerivAt.sub_const bToy).congr_of_eventuallyEq
    (.of_forall fun w ↦ by simp [toyLoss_apply])

/-- Hilbert gradient of `toyLoss bToy 1` equals `ceGrad` everywhere. -/
theorem gradient_toyLoss_one (z : EuclideanSpace ℝ (Fin 2)) :
    gradient (toyLoss bToy 1) z = ceGrad z :=
  (toyLoss_one_hasGradientAt z).gradient

/-- `ascentStep` for `toyLoss bToy 1` agrees identically with `ascentStep` for `ceLoss`. -/
theorem ascentStep_toyLoss_one (lam η : ℝ) (zhat z : EuclideanSpace ℝ (Fin 2)) :
    ascentStep (toyLoss bToy 1) lam η zhat z = ascentStep ceLoss lam η zhat z := by
  rw [ascentStep_def, ascentStep_def,
    gradient_perSampleObj lam zhat (toyLoss_one_hasGradientAt z).differentiableAt,
    gradient_perSampleObj lam zhat (ceLoss_hasGradientAt z).differentiableAt,
    gradient_toyLoss_one, gradient_ceLoss]

/-- `ascentIter` for `toyLoss bToy 1` agrees identically with `ascentIter` for `ceLoss`. -/
theorem ascentIter_toyLoss_one (lam η : ℝ) (zhat : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ascentIter (toyLoss bToy 1) lam η zhat t z₀ = ascentIter ceLoss lam η zhat t z₀ := by
  induction t with
  | zero => simp only [ascentIter_zero]
  | succ t ih => simp only [ascentIter_succ, ih, ascentStep_toyLoss_one]

/-- Starting `ascentIter ceLoss` at `zhat` equals `discretePA ceGrad`. -/
theorem ascentIter_ceLoss_self_eq_discretePA (lam η : ℝ) (t : ℕ)
    (zhat : EuclideanSpace ℝ (Fin 2)) :
    ascentIter ceLoss lam η zhat t zhat = discretePA ceGrad lam η t zhat := by
  induction t with
  | zero => simp only [ascentIter_zero, discretePA_zero]
  | succ t ih =>
    rw [ascentIter_succ, ih, discretePA_succ, ascentStep_def,
      gradient_perSampleObj lam zhat (ceLoss_hasGradientAt _).differentiableAt, gradient_ceLoss]

/-- `reassignmentIndex` is invariant under shifting the loss by `-bToy`. -/
theorem reassignmentIndex_toyLoss_one {B : ℕ} (lam : ℝ)
    (zhat z : Fin B → EuclideanSpace ℝ (Fin 2)) (i : Fin B) :
    reassignmentIndex (toyLoss bToy 1) lam zhat z i = reassignmentIndex ceLoss lam zhat z i := by
  have hiff : ∀ a b : EuclideanSpace ℝ (Fin 2),
      perSampleObj (toyLoss bToy 1) lam (zhat i) a ≤
          perSampleObj (toyLoss bToy 1) lam (zhat i) b ↔
        perSampleObj ceLoss lam (zhat i) a ≤ perSampleObj ceLoss lam (zhat i) b := fun a b ↦ by
    simp only [perSampleObj_toyLoss_one]; constructor <;> intro h <;> linarith
  by_cases hi : ∀ j : Fin B, perSampleObj ceLoss lam (zhat i) (z j) ≤
      perSampleObj ceLoss lam (zhat i) (z i)
  · rw [reassignmentIndex_eq_self (fun j ↦ (hiff _ _).2 (hi j)), reassignmentIndex_eq_self hi]
  · have hi' : ¬ ∀ j : Fin B, perSampleObj (toyLoss bToy 1) lam (zhat i) (z j) ≤
        perSampleObj (toyLoss bToy 1) lam (zhat i) (z i) := fun h ↦
      hi fun j ↦ (hiff _ _).1 (h j)
    exact le_antisymm
      (reassignmentIndex_le_of_eq_max hi' fun j ↦
        (hiff _ _).2 (perSampleObj_le_reassignmentIndex ceLoss lam zhat z i j))
      (reassignmentIndex_le_of_eq_max hi fun j ↦
        (hiff _ _).1 (perSampleObj_le_reassignmentIndex (toyLoss bToy 1) lam zhat z i j))

/-- `reassignmentOp` for `toyLoss bToy 1` agrees identically with `reassignmentOp` for
`ceLoss`. -/
theorem reassignmentOp_toyLoss_one {B : ℕ} (lam : ℝ) (zhat z : Fin B → EuclideanSpace ℝ (Fin 2)) :
    reassignmentOp (toyLoss bToy 1) lam zhat z = reassignmentOp ceLoss lam zhat z :=
  funext fun i ↦ by simp only [reassignmentOp_apply, reassignmentIndex_toyLoss_one]

/-- `mpaOutput` for `toyLoss bToy 1` agrees with `mpaOutput` for `ceLoss`. -/
theorem mpaOutput_toyLoss_one {B : ℕ} (lam η : ℝ) (zhat : Fin B → EuclideanSpace ℝ (Fin 2))
    (K R : ℕ) :
    mpaOutput (toyLoss bToy 1) lam η zhat K R = mpaOutput ceLoss lam η zhat K R := by
  have hiter : ∀ r : ℕ,
      mpaIter (toyLoss bToy 1) lam η zhat K r = mpaIter ceLoss lam η zhat K r := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      change jointAscentIter (toyLoss bToy 1) lam η zhat K
          (reassignmentOp (toyLoss bToy 1) lam zhat (mpaIter (toyLoss bToy 1) lam η zhat K r)) =
        jointAscentIter ceLoss lam η zhat K
          (reassignmentOp ceLoss lam zhat (mpaIter ceLoss lam η zhat K r))
      rw [ih, reassignmentOp_toyLoss_one]
      exact funext fun i ↦ ascentIter_toyLoss_one lam η (zhat i) K _
  change reassignmentOp (toyLoss bToy 1) lam zhat (mpaIter (toyLoss bToy 1) lam η zhat K R) =
    reassignmentOp ceLoss lam zhat (mpaIter ceLoss lam η zhat K R)
  rw [hiter R, reassignmentOp_toyLoss_one]

/-- Sample assignment-stationarity for `toyLoss bToy 1` is equivalent to that for `ceLoss`. -/
theorem isSampleAssignmentStationary_toyLoss_one_iff {B : ℕ} {lam : ℝ}
    {zhat z : Fin B → EuclideanSpace ℝ (Fin 2)} :
    IsSampleAssignmentStationary (toyLoss bToy 1) lam zhat z ↔
      IsSampleAssignmentStationary ceLoss lam zhat z := by
  simp only [isSampleAssignmentStationary_iff, perSampleObj_toyLoss_one]
  exact forall₂_congr fun _ _ ↦ by constructor <;> intro h <;> linarith

end ToyLink

/-! ### 3. Exponential Bounds and Ascent Trajectory Analysis -/

section TrajectoryBounds

private lemma exp_neg_nine_lt : Real.exp (-9) < 1 / 7600 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h9 : (7600 : ℝ) < Real.exp 9 :=
    (by norm_num : (7600 : ℝ) < (2.7 : ℝ) ^ 9).trans
      ((pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num))
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 9) (by norm_num)]
  exact h9

private lemma exp_neg_two_gt : (1 : ℝ) / 8 < Real.exp (-2) := by
  have h1 : Real.exp 1 < 2.72 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 2.72)
  have h2 : Real.exp 2 < 8 := by
    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le two_ne_zero
      _ < 8 := by norm_num
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)]
  exact h2

private lemma exp_neg_ge_pow4 {w : ℝ} (hw : w ≤ 4) : (1 - w / 4) ^ 4 ≤ Real.exp (-w) := by
  have h1 : 1 - w / 4 ≤ Real.exp (-w / 4) := by linarith [Real.add_one_le_exp (-w / 4)]
  have hpow := pow_le_pow_left₀ (by linarith) h1 4
  rwa [← Real.exp_nat_mul, show (4 : ℕ) * (-w / 4) = -w by push_cast; ring] at hpow

private lemma one_sub_le_exp_neg (u : ℝ) : 1 - u ≤ Real.exp (-u) := by
  linarith [Real.add_one_le_exp (-u)]

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
  have hd : ∀ t : ℝ, HasDerivAt g (-Real.exp (-t) + (1 - t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t :=
      (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hanti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)])
  have h0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  dsimp [g] at h0; norm_num at h0; linarith

private lemma cubic_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hd : ∀ t : ℝ, HasDerivAt g (-Real.exp (-t) + (1 - t + t ^ 2 / 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
        (-(1 - t + t ^ 2 / 2)) t :=
      ((((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t ht ↦ by linarith [exp_neg_le_quad (mem_Ici.1 (interior_subset ht))])
  have h0 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  dsimp [g] at h0; norm_num at h0; linarith

private lemma ce_e1_lt_of_y_le (x : ℝ) {y : ℝ} (hy : y ≤ -1) :
    Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) < 1 / 7600 := by
  refine (Real.exp_le_exp.2 ?_).trans_lt exp_neg_nine_lt
  have hysq : (9 : ℝ) ≤ (y - 2) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (x - 6)]

private lemma ce_e1_x_le {x y : ℝ} (hx : x ∈ Icc (-5 : ℝ) 3) (hy : y ≤ -1) :
    200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) ≤ 1 / 100 := by
  nlinarith [hx.1, hx.2, ce_e1_lt_of_y_le x hy]

private lemma affine_contract {u : ℕ → ℝ} {k₀ : ℕ} {r c B : ℝ} (hr0 : 0 ≤ r)
    (hB : r * B + c ≤ B) (hstep : ∀ k, k₀ ≤ k → u (k + 1) ≤ r * u k + c) :
    ∀ m : ℕ, u (k₀ + m) ≤ r ^ m * max (u k₀ - B) 0 + B := by
  intro m
  induction m with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]; linarith [le_max_left (u k₀ - B) 0]
  | succ m ih =>
    have h1 := hstep (k₀ + m) (Nat.le_add_right k₀ m)
    rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, pow_succ']
    nlinarith [le_max_right (u k₀ - B) 0]

private lemma pow_7_8_60 : (7 / 8 : ℝ) ^ 60 ≤ 1 / 2048 := by
  have h6 : (7 / 8 : ℝ) ^ 6 ≤ 9 / 20 := by norm_num
  calc (7 / 8 : ℝ) ^ 60 = ((7 / 8 : ℝ) ^ 6) ^ 10 := by ring
    _ ≤ (9 / 20 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) h6 10
    _ ≤ 1 / 2048 := by norm_num

private lemma ramp_down {x : ℕ → ℝ} {k₀ : ℕ} {x_hi thresh x_top step : ℝ}
    (hstep_nn : 0 ≤ step) (hx₀ : x k₀ ≤ x_top)
    (hstep : ∀ k : ℕ,
      (thresh ≤ x (k₀ + k) → x (k₀ + (k + 1)) ≤ x (k₀ + k) - step) ∧
        (x (k₀ + k) ≤ thresh → x (k₀ + (k + 1)) ≤ x_hi)) :
    ∀ m : ℕ, x (k₀ + m) ≤ x_hi ∨ x (k₀ + m) ≤ x_top - step * m := by
  intro m
  induction m with
  | zero => right; simpa using hx₀
  | succ m ih =>
    obtain ⟨hdec, hstay⟩ := hstep m
    rcases le_or_gt thresh (x (k₀ + m)) with hge | hlt
    · have h1 := hdec hge
      rcases ih with hl | hr
      · left; linarith
      · right; push_cast; linarith
    · left; exact hstay hlt.le

private lemma ascentIter_ceLoss_succ_coords (zhat z₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let x := ascentIter ceLoss 3 (1 / 1000) zhat k z₀ 0
    let y := ascentIter ceLoss 3 (1 / 1000) zhat k z₀ 1
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    ascentIter ceLoss 3 (1 / 1000) zhat (k + 1) z₀ 0 =
        x + (1 / 1000 : ℝ) * (gx - 6 * (x - zhat 0)) ∧
      ascentIter ceLoss 3 (1 / 1000) zhat (k + 1) z₀ 1 =
        y + (1 / 1000 : ℝ) * (gy - 6 * (y - zhat 1)) := by
  have hd : DifferentiableAt ℝ ceLoss (ascentIter ceLoss 3 (1 / 1000) zhat k z₀) :=
    (ceLoss_hasGradientAt _).differentiableAt
  rw [ascentIter_succ, ascentStep_def, gradient_perSampleObj 3 zhat hd, gradient_ceLoss]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ceGrad_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

private lemma pa0_step_bounds {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 3) (hy : y ∈ Icc (1 : ℝ) 2) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    x + (1 / 1000 : ℝ) * (gx - 6 * (x - (-1))) ∈ Icc (-1 : ℝ) 3 ∧
      y + (1 / 1000 : ℝ) * (gy - 6 * (y - 1)) ∈ Icc (1 : ℝ) 2 := by
  have he1_le : Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have he1_ge : (1 : ℝ) / 8 < Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) :=
    exp_neg_two_gt.trans_le (Real.exp_le_exp.2 (by nlinarith [hx.1, hx.2, hy.1, hy.2]))
  have he2_lt : Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) < 1 / 7600 :=
    (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x + 6), hy.1])).trans_lt exp_neg_nine_lt
  have he2_term : -(2 / 100 : ℝ) ≤
      500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) := by
    nlinarith [hx.1, hx.2, he2_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hx.1, hx.2, hy.1, hy.2, he1_le, he1_ge,
    Real.exp_pos (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)),
    Real.exp_pos (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)), he2_lt, he2_term]

/-- Trapping box `[-1, 3] × [1, 2]` for `toyPA 0`
(`discretePA ceGrad 3 (1/1000) 8000 ceZhat₁`). -/
theorem toyPA_zero_box :
    toyPA 0 0 ∈ Icc (-1 : ℝ) 3 ∧ toyPA 0 1 ∈ Icc (1 : ℝ) 2 := by
  have hbox : ∀ k : ℕ, ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₁ 0 ∈ Icc (-1 : ℝ) 3 ∧
      ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₁ 1 ∈ Icc (1 : ℝ) 2 := fun k ↦ by
    induction k with
    | zero => rw [ascentIter_zero, ceZhat₁_zero, ceZhat₁_one]; constructor <;> norm_num
    | succ k ih =>
      obtain ⟨hc0, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₁ ceZhat₁ k
      rw [ceZhat₁_zero] at hc0; rw [ceZhat₁_one] at hc1; rw [hc0, hc1]
      exact pa0_step_bounds ih.1 ih.2
  rw [toyPA_zero, ← ascentIter_ceLoss_self_eq_discretePA]
  exact hbox 8000

private lemma mpa_y_coarse_step {b x y : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1)
    (hx : x ∈ Icc (-5 : ℝ) 1) (hy : y ∈ Icc (-2 : ℝ) (-1)) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    let y' := y + (1 / 1000 : ℝ) * (gy - 6 * (y - b))
    y' ∈ Icc (-2 : ℝ) (-1) ∧
      y' + 2 ≤ (7 / 8 : ℝ) * (y + 2) + (6 * (b + 1) + 63 / 10) / 1000 := by
  have he1_lt := ce_e1_lt_of_y_le x hy.2
  have he2_le : Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have he2_ge : (1 : ℝ) / 8 < Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) :=
    exp_neg_two_gt.trans_le (Real.exp_le_exp.2 (by nlinarith [hx.1, hx.2, hy.1, hy.2]))
  have hcont : y + (1 / 1000 : ℝ) * (200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) *
      (-2 * (y - 2)) + 500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-2 * (y + 2)) -
      6 * (y - b)) + 2 ≤ (7 / 8 : ℝ) * (y + 2) + (6 * (b + 1) + 63 / 10) / 1000 := by
    nlinarith [hy.1, hy.2, hb.1, hb.2, he1_lt, he2_ge]
  refine ⟨⟨?_, ?_⟩, hcont⟩
  · nlinarith [hy.1, hy.2, hb.1, Real.exp_pos (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)), he2_le]
  · linarith [hy.2, hb.2]

private lemma mpa_x_coarse_step {a x_lo e2_ub x y : ℝ} (ha : a ≤ 1) (hx_lo : -5 ≤ x_lo)
    (hx : x ∈ Icc x_lo 1) (hy : y ∈ Icc (-2 : ℝ) (-1)) (he2_le1 : e2_ub ≤ 1)
    (he2_ub : Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) ≤ e2_ub)
    (hinv : 0 ≤ 500 * e2_ub * (-(x_lo + 6) / 32) - 6 * (x_lo - a)) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gx := 200 * e1 * (-(x - 6) / 32) + 500 * e2 * (-(x + 6) / 32)
    x + (1 / 1000 : ℝ) * (gx - 6 * (x - a)) ∈ Icc x_lo 1 := by
  have he1_x := ce_e1_x_le ⟨hx_lo.trans hx.1, hx.2.trans (by norm_num)⟩ hy.2
  have he1_pos : 0 < Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) := Real.exp_pos _
  have he2_ge : (1 : ℝ) / 8 < Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) :=
    exp_neg_two_gt.trans_le (Real.exp_le_exp.2 (by nlinarith [hx_lo, hx.1, hx.2, hy.1, hy.2]))
  refine ⟨?_, ?_⟩
  · nlinarith [hx_lo, hx.1, hx.2, he1_pos, he2_ub, he2_le1, hinv]
  · nlinarith [hx_lo, hx.1, hx.2, ha, he1_x, he2_ge]

private lemma mpa_y_tight_step {b w_ub x y : ℝ} (hy : y ∈ Icc (-2 : ℝ) (-185 / 100))
    (hw : (x + 6) ^ 2 / 64 + (y + 2) ^ 2 ≤ w_ub) :
    let e1 := Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2))
    let e2 := Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2))
    let gy := 200 * e1 * (-2 * (y - 2)) + 500 * e2 * (-2 * (y + 2))
    y + (1 / 1000 : ℝ) * (gy - 6 * (y - b)) + 2 ≤
      w_ub * (y + 2) + (6 * (b + 1) + 63 / 10) / 1000 := by
  have he1_lt := ce_e1_lt_of_y_le x (hy.2.trans (by norm_num))
  have he2 : 1 - w_ub ≤ Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) :=
    (by linarith : 1 - w_ub ≤ 1 - ((x + 6) ^ 2 / 64 + (y + 2) ^ 2)).trans (one_sub_le_exp_neg _)
  nlinarith [hy.1, hy.2, he1_lt, he2]

private lemma ce_exp2_lb {x y x_hi ysq_ub c : ℝ} (hx : x ≤ x_hi) (hx6 : -6 ≤ x)
    (hysq : (y + 2) ^ 2 ≤ ysq_ub) (hc : c ≤ 1 - ((x_hi + 6) ^ 2 / 64 + ysq_ub)) :
    c ≤ Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) := by
  have hxsq : (x + 6) ^ 2 ≤ (x_hi + 6) ^ 2 := by nlinarith
  exact (by linarith : c ≤ 1 - ((x + 6) ^ 2 / 64 + (y + 2) ^ 2)).trans (one_sub_le_exp_neg _)

private lemma ce_exp2_lb_pow4 {x y x_hi ysq_ub w_ub c : ℝ} (hx : x ≤ x_hi) (hx6 : -6 ≤ x)
    (hysq : (y + 2) ^ 2 ≤ ysq_ub) (hw : (x_hi + 6) ^ 2 / 64 + ysq_ub ≤ w_ub) (hw4 : w_ub ≤ 4)
    (hc : c ≤ (1 - w_ub / 4) ^ 4) :
    c ≤ Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) := by
  have hxsq : (x + 6) ^ 2 ≤ (x_hi + 6) ^ 2 := by nlinarith
  exact hc.trans ((exp_neg_ge_pow4 hw4).trans (Real.exp_le_exp.2 (by linarith)))

private lemma ce_x_ramp_bound {a x y c : ℝ} (bound : ℝ) (hx : x ∈ Icc (-5 : ℝ) 1) (hy : y ≤ -1)
    (he2 : c ≤ Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)))
    (hlin : 1 / 100 + 500 * c * (-(x + 6) / 32) - 6 * (x - a) ≤ bound) :
    x + (1 / 1000 : ℝ) *
        (200 * Real.exp (-((x - 6) ^ 2 / 64 + (y - 2) ^ 2)) * (-(x - 6) / 32) +
          500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) -
          6 * (x - a)) ≤
      x + bound / 1000 := by
  have he1 := ce_e1_x_le ⟨hx.1, hx.2.trans (by norm_num)⟩ hy
  have hm : 500 * Real.exp (-((x + 6) ^ 2 / 64 + (y + 2) ^ 2)) * (-(x + 6) / 32) ≤
      500 * c * (-(x + 6) / 32) := by
    have hx6 : -6 ≤ x := by linarith [hx.1]
    nlinarith
  linarith

private lemma mpa0_coarse_box : ∀ k : ℕ,
    ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 0 ∈ Icc (-462 / 100 : ℝ) 1 ∧
      ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 1 ∈ Icc (-2 : ℝ) (-1) := fun k ↦ by
  induction k with
  | zero => rw [ascentIter_zero, ceZhat₂_zero, ceZhat₂_one]; constructor <;> norm_num
  | succ k ih =>
    obtain ⟨hc0, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₁ ceZhat₂ k
    rw [ceZhat₁_zero] at hc0; rw [ceZhat₁_one] at hc1; rw [hc0, hc1]
    exact ⟨mpa_x_coarse_step (by norm_num) (by norm_num) ih.1 ih.2 le_rfl
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num),
      (mpa_y_coarse_step ⟨by norm_num, le_rfl⟩ ⟨by linarith [ih.1.1], ih.1.2⟩ ih.2).1⟩

private lemma mpa0_y_coarse {k : ℕ} (hk : 60 ≤ k) :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 1 ≤ (-185 / 100 : ℝ) := by
  have hc := affine_contract (u := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 1 + 2)
    (k₀ := 0) (r := 7 / 8) (c := 183 / 10000) (B := 1464 / 10000) (by norm_num) (by norm_num)
    (fun k _ ↦ by
      obtain ⟨hx, hy⟩ := mpa0_coarse_box k
      obtain ⟨_, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₁ ceZhat₂ k
      rw [ceZhat₁_one] at hc1; rw [hc1]
      have hs := (mpa_y_coarse_step ⟨by norm_num, le_rfl⟩ ⟨by linarith [hx.1], hx.2⟩ hy).2
      linarith) k
  have h0 : ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 0 ceZhat₂ 1 + 2 = 1 := by
    rw [ascentIter_zero, ceZhat₂_one]; norm_num
  have hpow : (7 / 8 : ℝ) ^ k ≤ 1 / 2048 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans pow_7_8_60
  rw [zero_add, h0, max_eq_left (by norm_num)] at hc
  nlinarith

private lemma mpa0_x_le_neg420 {k : ℕ} (hk : 2860 ≤ k) :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 0 ≤ (-420 / 100 : ℝ) := by
  have hramp := ramp_down (x := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 0)
    (k₀ := 60) (x_hi := -420 / 100) (thresh := -425 / 100) (x_top := 1) (step := 19 / 10000)
    (by norm_num) (mpa0_coarse_box 60).1.2 fun m ↦ by
    obtain ⟨hx_b, hy_b⟩ := mpa0_coarse_box (60 + m)
    have hy_ub := mpa0_y_coarse (k := 60 + m) (by omega)
    set x := ascentIter ceLoss 3 (1 / 1000) ceZhat₁ (60 + m) ceZhat₂ 0
    set y := ascentIter ceLoss 3 (1 / 1000) ceZhat₁ (60 + m) ceZhat₂ 1
    have hx : x ∈ Icc (-5 : ℝ) 1 := ⟨by linarith [hx_b.1], hx_b.2⟩
    have hysq : (y + 2) ^ 2 ≤ 225 / 10000 := by nlinarith [hy_b.1, hy_ub]
    obtain ⟨hc0, _⟩ := ascentIter_ceLoss_succ_coords ceZhat₁ ceZhat₂ (60 + m)
    rw [ceZhat₁_zero] at hc0; rw [show 60 + (m + 1) = (60 + m) + 1 by omega, hc0]
    dsimp only
    refine ⟨fun hx_ge ↦ ?_, fun hx_le ↦ ?_⟩
    · rcases le_or_gt x (-25 / 10) with ha | ha
      · have he2 := ce_exp2_lb ha (by linarith [hx.1]) hysq (by norm_num : (786 / 1000 : ℝ) ≤ _)
        exact (ce_x_ramp_bound (-19 / 10) hx (hy_ub.trans (by norm_num)) he2
          (by linarith)).trans (by linarith)
      · have he2 := ce_exp2_lb_pow4 hx.2 (by linarith [hx.1]) hysq
          (by norm_num : _ ≤ (79 / 100 : ℝ)) (by norm_num) (by norm_num : (41 / 100 : ℝ) ≤ _)
        exact (ce_x_ramp_bound (-19 / 10) hx (hy_ub.trans (by norm_num)) he2
          (by linarith)).trans (by linarith)
    · exact (ce_x_ramp_bound 25 hx (hy_ub.trans (by norm_num))
        (Real.exp_pos _).le (by linarith [hx.1])).trans (by linarith)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2860 + m = 60 + (2800 + m) by omega]
  have hm : (2800 : ℝ) ≤ ((2800 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2800 ≤ 2800 + m)
  rcases hramp (2800 + m) with hl | hr <;> [exact hl; exact hr.trans (by nlinarith)]

private lemma mpa0_y_le_neg1975 {k : ℕ} (hk : 2862 ≤ k) :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 1 ≤ (-1975 / 1000 : ℝ) := by
  have hst : ∀ m : ℕ, 2860 ≤ m →
      ascentIter ceLoss 3 (1 / 1000) ceZhat₁ (m + 1) ceZhat₂ 1 + 2 ≤
        (74 / 1000 : ℝ) * (ascentIter ceLoss 3 (1 / 1000) ceZhat₁ m ceZhat₂ 1 + 2) +
          183 / 10000 := fun m hm ↦ by
    obtain ⟨hx, hy⟩ := mpa0_coarse_box m
    have hy' : ascentIter ceLoss 3 (1 / 1000) ceZhat₁ m ceZhat₂ 1 ∈
        Icc (-2 : ℝ) (-185 / 100) := ⟨hy.1, mpa0_y_coarse (by omega)⟩
    obtain ⟨_, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₁ ceZhat₂ m
    rw [ceZhat₁_one] at hc1; rw [hc1]
    have hw : (ascentIter ceLoss 3 (1 / 1000) ceZhat₁ m ceZhat₂ 0 + 6) ^ 2 / 64 +
        (ascentIter ceLoss 3 (1 / 1000) ceZhat₁ m ceZhat₂ 1 + 2) ^ 2 ≤ 74 / 1000 := by
      nlinarith [hx.1, mpa0_x_le_neg420 hm, hy'.1, hy'.2]
    linarith [mpa_y_tight_step (b := 1) hy' hw]
  have h2862 : ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 2862 ceZhat₂ 1 ≤ (-1975 / 1000 : ℝ) := by
    have h0 : ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 2860 ceZhat₂ 1 + 2 ≤ 15 / 100 := by
      linarith [mpa0_y_coarse (k := 2860) (by omega)]
    linarith [hst 2860 (by omega), hst 2861 (by omega)]
  have hc := affine_contract (u := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 1 + 2)
    (k₀ := 2862) (r := 74 / 1000) (c := 183 / 10000) (B := 25 / 1000) (by norm_num) (by norm_num)
    (fun m hm ↦ hst m (by omega))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hc' := hc m
  rw [max_eq_right (by linarith), mul_zero, zero_add] at hc'
  linarith

private lemma mpa0_y_lower_step {y e1 e2 : ℝ} (hy1 : -2 ≤ y) (hy2 : y ≤ -1975 / 1000)
    (he1 : 0 < e1) (he2 : e2 ≤ 1) :
    -199 / 100 ≤ y + (1 / 1000 : ℝ) * (200 * e1 * (-2 * (y - 2)) +
      500 * e2 * (-2 * (y + 2)) - 6 * (y - 1)) := by
  nlinarith

/-- Attracting box `[-4.62, -4.54] × [-1.99, -1.975]` for `toyMPA 0`. -/
theorem toyMPA_zero_box :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂ 0 ∈ Icc (-462 / 100 : ℝ) (-454 / 100) ∧
      ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂ 1 ∈
        Icc (-199 / 100 : ℝ) (-1975 / 1000) := by
  have hramp := ramp_down (x := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₁ k ceZhat₂ 0)
    (k₀ := 2862) (x_hi := -454 / 100) (thresh := -455 / 100) (x_top := -420 / 100)
    (step := 4 / 10000) (by norm_num) (mpa0_x_le_neg420 (by omega)) fun m ↦ by
    obtain ⟨hx_b, hy_b⟩ := mpa0_coarse_box (2862 + m)
    have hx_ub := mpa0_x_le_neg420 (k := 2862 + m) (by omega)
    have hy_ub := mpa0_y_le_neg1975 (k := 2862 + m) (by omega)
    set x := ascentIter ceLoss 3 (1 / 1000) ceZhat₁ (2862 + m) ceZhat₂ 0
    set y := ascentIter ceLoss 3 (1 / 1000) ceZhat₁ (2862 + m) ceZhat₂ 1
    have hx : x ∈ Icc (-5 : ℝ) 1 := ⟨by linarith [hx_b.1], hx_b.2⟩
    have hysq : (y + 2) ^ 2 ≤ 625 / 1000000 := by nlinarith [hy_b.1, hy_ub]
    obtain ⟨hc0, _⟩ := ascentIter_ceLoss_succ_coords ceZhat₁ ceZhat₂ (2862 + m)
    rw [ceZhat₁_zero] at hc0; rw [show 2862 + (m + 1) = (2862 + m) + 1 by omega, hc0]
    dsimp only
    refine ⟨fun hx_ge ↦ ?_, fun hx_le ↦ ?_⟩
    · rcases le_or_gt x (-440 / 100) with ha | ha
      · have he2 := ce_exp2_lb ha (by linarith [hx.1]) hysq (by norm_num : (959 / 1000 : ℝ) ≤ _)
        exact (ce_x_ramp_bound (-4 / 10) hx (hy_ub.trans (by norm_num)) he2
          (by linarith)).trans (by linarith)
      · have he2 := ce_exp2_lb hx_ub (by linarith [hx.1]) hysq
          (by norm_num : (948 / 1000 : ℝ) ≤ _)
        exact (ce_x_ramp_bound (-4 / 10) hx (hy_ub.trans (by norm_num)) he2
          (by linarith)).trans (by linarith)
    · have he2 := ce_exp2_lb hx_le (by linarith [hx.1]) hysq (by norm_num : (959 / 1000 : ℝ) ≤ _)
      exact (ce_x_ramp_bound 2 hx (hy_ub.trans (by norm_num)) he2
        (by linarith [hx_b.1])).trans (by linarith)
  have hx_ub : ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂ 0 ≤ (-454 / 100 : ℝ) := by
    rw [show (8000 : ℕ) = 2862 + 5138 by norm_num]
    rcases hramp 5138 with hl | hr <;> [exact hl; exact hr.trans (by norm_num)]
  have hy_lo : (-199 / 100 : ℝ) ≤ ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂ 1 := by
    obtain ⟨_, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₁ ceZhat₂ 7999
    rw [ceZhat₁_one] at hc1; rw [show (8000 : ℕ) = 7999 + 1 by norm_num, hc1]
    exact mpa0_y_lower_step (mpa0_coarse_box 7999).2.1 (mpa0_y_le_neg1975 (by omega))
      (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  exact ⟨⟨(mpa0_coarse_box 8000).1.1, hx_ub⟩, ⟨hy_lo, mpa0_y_le_neg1975 (by omega)⟩⟩

private lemma mpa1_coarse_box : ∀ k : ℕ,
    ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 0 ∈ Icc (-401 / 100 : ℝ) 1 ∧
      ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 ∈ Icc (-2 : ℝ) (-1) := fun k ↦ by
  induction k with
  | zero => rw [ascentIter_zero, ceZhat₂_zero, ceZhat₂_one]; constructor <;> norm_num
  | succ k ih =>
    obtain ⟨hc0, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₂ ceZhat₂ k
    rw [ceZhat₂_zero] at hc0; rw [ceZhat₂_one] at hc1; rw [hc0, hc1]
    have hw : (618 / 10000 : ℝ) ≤
        (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 0 + 6) ^ 2 / 64 +
          (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 + 2) ^ 2 := by
      have h1 : (199 / 100 : ℝ) ^ 2 ≤
          (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 0 + 6) ^ 2 := by nlinarith [ih.1.1]
      nlinarith [sq_nonneg (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 + 2)]
    have he2_ub : Real.exp (-((ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 0 + 6) ^ 2 / 64 +
        (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 + 2) ^ 2)) ≤ 941 / 1000 :=
      (Real.exp_le_exp.2 (by linarith)).trans
        ((exp_neg_le_quad (u := 618 / 10000) (by norm_num)).trans (by norm_num))
    exact ⟨mpa_x_coarse_step le_rfl (by norm_num) ih.1 ih.2 (by norm_num) he2_ub (by norm_num),
      (mpa_y_coarse_step ⟨le_rfl, by norm_num⟩ ⟨by linarith [ih.1.1], ih.1.2⟩ ih.2).1⟩

private lemma mpa1_y_coarse {k : ℕ} (hk : 60 ≤ k) :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 ≤ (-1949 / 1000 : ℝ) := by
  have hc := affine_contract (u := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 + 2)
    (k₀ := 0) (r := 7 / 8) (c := 63 / 10000) (B := 504 / 10000) (by norm_num) (by norm_num)
    (fun k _ ↦ by
      obtain ⟨hx, hy⟩ := mpa1_coarse_box k
      obtain ⟨_, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₂ ceZhat₂ k
      rw [ceZhat₂_one] at hc1; rw [hc1]
      have hs := (mpa_y_coarse_step ⟨le_rfl, by norm_num⟩ ⟨by linarith [hx.1], hx.2⟩ hy).2
      linarith) k
  have h0 : ascentIter ceLoss 3 (1 / 1000) ceZhat₂ 0 ceZhat₂ 1 + 2 = 1 := by
    rw [ascentIter_zero, ceZhat₂_one]; norm_num
  have hpow : (7 / 8 : ℝ) ^ k ≤ 1 / 2048 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans pow_7_8_60
  rw [zero_add, h0, max_eq_left (by norm_num)] at hc
  nlinarith

private lemma mpa1_x_le_neg350 {k : ℕ} (hk : 3860 ≤ k) :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 0 ≤ (-350 / 100 : ℝ) := by
  have hramp := ramp_down (x := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 0)
    (k₀ := 60) (x_hi := -350 / 100) (thresh := -355 / 100) (x_top := 1) (step := 12 / 10000)
    (by norm_num) (mpa1_coarse_box 60).1.2 fun m ↦ by
    obtain ⟨hx_b, hy_b⟩ := mpa1_coarse_box (60 + m)
    have hy_ub := mpa1_y_coarse (k := 60 + m) (by omega)
    set x := ascentIter ceLoss 3 (1 / 1000) ceZhat₂ (60 + m) ceZhat₂ 0
    set y := ascentIter ceLoss 3 (1 / 1000) ceZhat₂ (60 + m) ceZhat₂ 1
    have hx : x ∈ Icc (-5 : ℝ) 1 := ⟨by linarith [hx_b.1], hx_b.2⟩
    have hysq : (y + 2) ^ 2 ≤ 2601 / 1000000 := by nlinarith [hy_b.1, hy_ub]
    obtain ⟨hc0, _⟩ := ascentIter_ceLoss_succ_coords ceZhat₂ ceZhat₂ (60 + m)
    rw [ceZhat₂_zero] at hc0; rw [show 60 + (m + 1) = (60 + m) + 1 by omega, hc0]
    dsimp only
    refine ⟨fun hx_ge ↦ ?_, fun hx_le ↦ ?_⟩
    · rcases le_or_gt x (-2 : ℝ) with ha | ha
      · have he2 := ce_exp2_lb ha (by linarith [hx.1]) hysq (by norm_num : (747 / 1000 : ℝ) ≤ _)
        exact (ce_x_ramp_bound (-12 / 10) hx (hy_ub.trans (by norm_num)) he2
          (by linarith)).trans (by linarith)
      · have he2 := ce_exp2_lb_pow4 hx.2 (by linarith [hx.1]) hysq
          (by norm_num : _ ≤ (77 / 100 : ℝ)) (by norm_num) (by norm_num : (42 / 100 : ℝ) ≤ _)
        exact (ce_x_ramp_bound (-12 / 10) hx (hy_ub.trans (by norm_num)) he2
          (by linarith)).trans (by linarith)
    · exact (ce_x_ramp_bound 37 hx (hy_ub.trans (by norm_num))
        (Real.exp_pos _).le (by linarith [hx.1])).trans (by linarith)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3860 + m = 60 + (3800 + m) by omega]
  have hm : (3800 : ℝ) ≤ ((3800 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 3800 ≤ 3800 + m)
  rcases hramp (3800 + m) with hl | hr <;> [exact hl; exact hr.trans (by nlinarith)]

private lemma mpa1_y_le_neg1988 {k : ℕ} (hk : 3861 ≤ k) :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 ≤ (-1988 / 1000 : ℝ) := by
  have hst : ∀ m : ℕ, 3860 ≤ m →
      ascentIter ceLoss 3 (1 / 1000) ceZhat₂ (m + 1) ceZhat₂ 1 + 2 ≤
        (101 / 1000 : ℝ) * (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ m ceZhat₂ 1 + 2) +
          63 / 10000 := fun m hm ↦ by
    obtain ⟨hx, hy⟩ := mpa1_coarse_box m
    have hy' : ascentIter ceLoss 3 (1 / 1000) ceZhat₂ m ceZhat₂ 1 ∈
        Icc (-2 : ℝ) (-185 / 100) := ⟨hy.1, (mpa1_y_coarse (by omega)).trans (by norm_num)⟩
    obtain ⟨_, hc1⟩ := ascentIter_ceLoss_succ_coords ceZhat₂ ceZhat₂ m
    rw [ceZhat₂_one] at hc1; rw [hc1]
    have hw : (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ m ceZhat₂ 0 + 6) ^ 2 / 64 +
        (ascentIter ceLoss 3 (1 / 1000) ceZhat₂ m ceZhat₂ 1 + 2) ^ 2 ≤ 101 / 1000 := by
      nlinarith [hx.1, mpa1_x_le_neg350 hm, hy.1, mpa1_y_coarse (k := m) (by omega)]
    linarith [mpa_y_tight_step (b := -1) hy' hw]
  have h3861 : ascentIter ceLoss 3 (1 / 1000) ceZhat₂ 3861 ceZhat₂ 1 ≤ (-1988 / 1000 : ℝ) := by
    have h0 : ascentIter ceLoss 3 (1 / 1000) ceZhat₂ 3860 ceZhat₂ 1 + 2 ≤ 51 / 1000 := by
      linarith [mpa1_y_coarse (k := 3860) (by omega)]
    linarith [hst 3860 (by omega)]
  have hc := affine_contract (u := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 1 + 2)
    (k₀ := 3861) (r := 101 / 1000) (c := 63 / 10000) (B := 12 / 1000) (by norm_num) (by norm_num)
    (fun m hm ↦ hst m (by omega))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hc' := hc m
  rw [max_eq_right (by linarith), mul_zero, zero_add] at hc'
  linarith

/-- Attracting box `[-4.01, -3.93] × [-2.00, -1.988]` for `toyMPA 1 = toyPA 1`. -/
theorem toyMPA_one_box :
    ascentIter ceLoss 3 (1 / 1000) ceZhat₂ 8000 ceZhat₂ 0 ∈ Icc (-401 / 100 : ℝ) (-393 / 100) ∧
      ascentIter ceLoss 3 (1 / 1000) ceZhat₂ 8000 ceZhat₂ 1 ∈
        Icc (-2 : ℝ) (-1988 / 1000) := by
  have hramp := ramp_down (x := fun k ↦ ascentIter ceLoss 3 (1 / 1000) ceZhat₂ k ceZhat₂ 0)
    (k₀ := 3861) (x_hi := -393 / 100) (thresh := -394 / 100) (x_top := -350 / 100)
    (step := 3 / 10000) (by norm_num) (mpa1_x_le_neg350 (by omega)) fun m ↦ by
    obtain ⟨hx_b, hy_b⟩ := mpa1_coarse_box (3861 + m)
    have hx_ub := mpa1_x_le_neg350 (k := 3861 + m) (by omega)
    have hy_ub := mpa1_y_le_neg1988 (k := 3861 + m) (by omega)
    set x := ascentIter ceLoss 3 (1 / 1000) ceZhat₂ (3861 + m) ceZhat₂ 0
    set y := ascentIter ceLoss 3 (1 / 1000) ceZhat₂ (3861 + m) ceZhat₂ 1
    have hx : x ∈ Icc (-5 : ℝ) 1 := ⟨by linarith [hx_b.1], hx_b.2⟩
    have hysq : (y + 2) ^ 2 ≤ 144 / 1000000 := by nlinarith [hy_b.1, hy_ub]
    obtain ⟨hc0, _⟩ := ascentIter_ceLoss_succ_coords ceZhat₂ ceZhat₂ (3861 + m)
    rw [ceZhat₂_zero] at hc0; rw [show 3861 + (m + 1) = (3861 + m) + 1 by omega, hc0]
    dsimp only
    refine ⟨fun hx_ge ↦ ?_, fun hx_le ↦ ?_⟩
    · rcases le_or_gt x (-390 / 100) with ha | ha
      · have he2 := ce_exp2_lb ha (by linarith [hx.1]) hysq
          (by norm_num : (9309 / 10000 : ℝ) ≤ _)
        exact (ce_x_ramp_bound (-3 / 10) hx (hy_ub.trans (by norm_num)) he2
          (by linarith)).trans (by linarith)
      · rcases le_or_gt x (-380 / 100) with hb | hb
        · have he2 := ce_exp2_lb hb (by linarith [hx.1]) hysq
            (by norm_num : (9242 / 10000 : ℝ) ≤ _)
          exact (ce_x_ramp_bound (-3 / 10) hx (hy_ub.trans (by norm_num)) he2
            (by linarith)).trans (by linarith)
        · have he2 := ce_exp2_lb hx_ub (by linarith [hx.1]) hysq
            (by norm_num : (902 / 1000 : ℝ) ≤ _)
          exact (ce_x_ramp_bound (-3 / 10) hx (hy_ub.trans (by norm_num)) he2
            (by linarith)).trans (by linarith)
    · have he2 := ce_exp2_lb hx_le (by linarith [hx.1]) hysq
        (by norm_num : (9309 / 10000 : ℝ) ≤ _)
      exact (ce_x_ramp_bound 2 hx (hy_ub.trans (by norm_num)) he2
        (by linarith [hx_b.1])).trans (by linarith)
  have hx_ub : ascentIter ceLoss 3 (1 / 1000) ceZhat₂ 8000 ceZhat₂ 0 ≤ (-393 / 100 : ℝ) := by
    rw [show (8000 : ℕ) = 3861 + 4139 by norm_num]
    rcases hramp 4139 with hl | hr <;> [exact hl; exact hr.trans (by norm_num)]
  exact ⟨⟨(mpa1_coarse_box 8000).1.1, hx_ub⟩,
    ⟨(mpa1_coarse_box 8000).2.1, mpa1_y_le_neg1988 (by omega)⟩⟩

end TrajectoryBounds

/-! ### 4. Particle Ascent Stalls at `θ₁ = 1` -/

section PAStalls

/-- Inexact outer gradient computed from the discrete PA map on `toyMeasure`. -/
def toyGradPA : ℝ :=
  ∫ zhat, (ceLoss (discretePA ceGrad 3 (1 / 1000) 8000 zhat) - bToy) ∂toyMeasure

/-- The PA outer gradient vanishes at `θ = 1`. -/
theorem toyGradPA_eq_zero : toyGradPA = 0 := by
  rw [toyGradPA, toyMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two, toyPA, bToy_def]
  ring

/-- Every outer PGD iterate under discrete PA remains stuck at `1`. -/
theorem pgdIter_toyPA_eq_one (α : ℝ) (e : ℕ) :
    pgdIter (Icc (0 : ℝ) 1) (fun _ z ↦ ceLoss z - bToy) toyMeasure
      (fun _ ↦ discretePA ceGrad 3 (1 / 1000) 8000) α 1 e = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change Optimization.metricProj (Icc (0 : ℝ) 1)
      (pgdIter (Icc (0 : ℝ) 1) (fun _ z ↦ ceLoss z - bToy) toyMeasure
        (fun _ ↦ discretePA ceGrad 3 (1 / 1000) 8000) α 1 e - α • toyGradPA) = 1
    rw [ih, toyGradPA_eq_zero, smul_zero, sub_zero]
    exact Optimization.metricProj_eq_self ⟨zero_le_one, le_rfl⟩

/-- Upper bound `ceLoss (toyPA 0) ≤ 201` from the trapping box `[-1, 3] × [1, 2]`. -/
theorem ceLoss_toyPA_zero_le : ceLoss (toyPA 0) ≤ 201 := by
  obtain ⟨hx, hy⟩ := toyPA_zero_box
  rw [ceLoss_apply]
  have he1 : Real.exp (-((toyPA 0 0 - 6) ^ 2 / 64 + (toyPA 0 1 - 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have he2 : Real.exp (-((toyPA 0 0 + 6) ^ 2 / 64 + (toyPA 0 1 + 2) ^ 2)) < 1 / 7600 :=
    (Real.exp_le_exp.2 (by nlinarith [hy.1, sq_nonneg (toyPA 0 0 + 6)])).trans_lt exp_neg_nine_lt
  linarith

/-- Upper bound `ceLoss (toyPA 1) ≤ 501` from the trapping box `[-4.01, -3.93] × [-2, -1.988]`. -/
theorem ceLoss_toyPA_one_le : ceLoss (toyPA 1) ≤ 501 := by
  have hbox := toyMPA_one_box
  rw [ascentIter_ceLoss_self_eq_discretePA, ← toyPA_one] at hbox
  rw [ceLoss_apply]
  have he1 := ce_e1_lt_of_y_le (toyPA 1 0) (hbox.2.2.trans (by norm_num))
  have he2 : Real.exp (-((toyPA 1 0 + 6) ^ 2 / 64 + (toyPA 1 1 + 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  linarith

/-- Upper bound `bToy ≤ 351`. -/
theorem bToy_le : bToy ≤ 351 := by
  rw [bToy_def]; linarith [ceLoss_toyPA_zero_le, ceLoss_toyPA_one_le]

/-- At `θ = 0`, the adversarial risk vanishes: `F(0) = 0`. -/
theorem toyRisk_zero : adversarialRisk (toyLoss bToy 0) toyMeasure 3 = 0 := by
  have hmax : ∀ i : Fin 2, toyZhat i ∈ adversarialMaximizers (toyLoss bToy 0) 3 (toyZhat i) :=
    fun i ↦ mem_adversarialMaximizers_iff.2 fun w ↦ by
      simp only [droDualObjective_def, toyLoss_apply, zero_mul, sub_self, norm_zero, sq, mul_zero,
        zero_sub, neg_nonpos]; positivity
  rw [toyRisk_eq_empirical bToy ⟨le_rfl, zero_le_one⟩ toyZhat hmax]
  simp [droDualObjective_def, toyLoss_apply]

/-- At `θ = 1`, the adversarial risk is at least `23` (test distribution `δ_{(-6, -2)}`). -/
theorem toyRisk_one_ge : 23 ≤ adversarialRisk (toyLoss bToy 1) toyMeasure 3 := by
  let _ : IsProbabilityMeasure toyMeasure := isProbabilityMeasure_toyMeasure
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-6, -2]
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin 2 ↦ zStar) :
      Measure (EuclideanSpace ℝ (Fin 2)))
  let γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin 2 ↦ (zStar, toyZhat i)) :
      Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
  have hν_lp : MemLp id 2 ν := memLp_empirical_fin2 _
  have hcoupl : TauCeti.IsCoupling γ ν toyMeasure := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype measurable_fst]; rfl
    · rw [Measure.snd, ← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype measurable_snd, toyMeasure_def]; rfl
  have hle := le_adversarialRisk_of_memLp (toyLoss_lipschitzWith bToy ⟨zero_le_one, le_rfl⟩)
    memLp_id_two_toyMeasure (by norm_num : (0 : ℝ) < 3) hν_lp
  have hW_le := wassDist2Sq_le_integral hν_lp memLp_id_two_toyMeasure hcoupl
  have hint_coupl : ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖p.1 - p.2‖ ^ 2 ∂γ = 42 := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (by fun_prop :
        StronglyMeasurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖p.1 - p.2‖ ^ 2)]
    simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two, toyZhat_zero, toyZhat_one]
    have hd1 : ‖zStar - ceZhat₁‖ ^ 2 = 34 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [show zStar 0 = -6 from rfl, show zStar 1 = -2 from rfl, ceZhat₁_zero, ceZhat₁_one]
      norm_num
    have hd2 : ‖zStar - ceZhat₂‖ ^ 2 = 50 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [show zStar 0 = -6 from rfl, show zStar 1 = -2 from rfl, ceZhat₂_zero, ceZhat₂_one]
      norm_num
    rw [hd1, hd2]; norm_num
  have hint_loss : ∫ z, toyLoss bToy 1 z ∂ν = ceLoss zStar - bToy := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (toyLoss_lipschitzWith bToy ⟨zero_le_one, le_rfl⟩).continuous.stronglyMeasurable]
    simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two, toyLoss_apply, one_mul]; ring
  have hloss_ge : 500 ≤ ceLoss zStar := by
    rw [ceLoss_apply, show zStar 0 = -6 from rfl, show zStar 1 = -2 from rfl]
    have hpos : 0 < 200 * Real.exp (-((-6 - 6) ^ 2 / 64 + (-2 - 2) ^ 2)) := by positivity
    norm_num; linarith
  rw [hint_loss] at hle; rw [hint_coupl] at hW_le
  linarith [bToy_le]

/-- Strict monotonicity to `1`: every `θ ∈ [0, 1)` satisfies `F(θ) < F(1)`. -/
theorem toyRisk_lt_one_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    adversarialRisk (toyLoss bToy θ) toyMeasure 3 <
      adversarialRisk (toyLoss bToy 1) toyMeasure 3 := by
  have hconv := (toyRisk_convexOn bToy).2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.2 hθ.2.le) hθ.1 (sub_add_cancel 1 θ)
  dsimp only at hconv
  have hlin : (1 - θ) • (0 : ℝ) + θ • (1 : ℝ) = θ := by simp [smul_eq_mul]
  rw [hlin, smul_eq_mul, smul_eq_mul, toyRisk_zero, mul_zero, zero_add] at hconv
  have hlt : θ * adversarialRisk (toyLoss bToy 1) toyMeasure 3 <
      1 * adversarialRisk (toyLoss bToy 1) toyMeasure 3 :=
    mul_lt_mul_of_pos_right hθ.2 (by linarith [toyRisk_one_ge])
  linarith

/-- `1` is not a minimizer of `F` on `[0, 1]`. -/
theorem one_not_isMinOn_toyRisk :
    ¬ IsMinOn (fun θ ↦ adversarialRisk (toyLoss bToy θ) toyMeasure 3) (Icc (0 : ℝ) 1) 1 := by
  intro hmin
  have h0 : adversarialRisk (toyLoss bToy 1) toyMeasure 3 ≤
      adversarialRisk (toyLoss bToy 0) toyMeasure 3 := hmin ⟨le_rfl, zero_le_one⟩
  linarith [toyRisk_zero, toyRisk_one_ge]

/-- `1` is not a local minimizer of `F` on `[0, 1]`. -/
theorem one_not_isLocalMinOn_toyRisk :
    ¬ IsLocalMinOn (fun θ ↦ adversarialRisk (toyLoss bToy θ) toyMeasure 3) (Icc (0 : ℝ) 1) 1 := by
  intro hloc
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hloc
  obtain ⟨s, hs, hle⟩ := hloc
  rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one, mem_nhdsLE_iff_exists_Ioc_subset] at hs
  obtain ⟨a, ha, has⟩ := hs
  rw [mem_Iio] at ha
  let θ := max 0 ((a + 1) / 2)
  have hθ_ico : θ ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
  have hθ_ioc : θ ∈ Ioc a 1 := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hθ_ico.2.le⟩
  have hθ_le : adversarialRisk (toyLoss bToy 1) toyMeasure 3 ≤
      adversarialRisk (toyLoss bToy θ) toyMeasure 3 := hle θ (has hθ_ioc)
  linarith [toyRisk_lt_one_of_mem_Ico hθ_ico]

/-- `1` admits no variational subgradient / KKT normal-cone / projected-gradient stationarity
certificate on `[0, 1]`. -/
theorem one_not_stationary_toyRisk (g : ℝ)
    (hg : ∀ θ ∈ Icc (0 : ℝ) 1,
      adversarialRisk (toyLoss bToy 1) toyMeasure 3 + g * (θ - 1) ≤
        adversarialRisk (toyLoss bToy θ) toyMeasure 3) :
    (¬ ∀ θ ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ ⟪g, θ - 1⟫) ∧
      -g ∉ Optimization.normalCone (Icc (0 : ℝ) 1) 1 ∧
      Optimization.projectedGradient (Icc (0 : ℝ) 1) g 1 ≠ 0 ∧
      ∀ {α : ℝ}, 0 < α → Optimization.metricProj (Icc (0 : ℝ) 1) (1 - α * g) < 1 := by
  have hg0 := hg 0 ⟨le_rfl, zero_le_one⟩
  have hg_pos : 23 ≤ g := by linarith [toyRisk_zero, toyRisk_one_ge]
  have hnot_vi : ¬ ∀ θ ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ ⟪g, θ - 1⟫ := by
    intro hvi; have h0 := hvi 0 ⟨le_rfl, zero_le_one⟩
    simp only [RCLike.inner_apply, conj_trivial] at h0; linarith
  have htfae := Optimization.criticality_tfae isClosed_Icc (convex_Icc (0 : ℝ) 1)
    ⟨zero_le_one, le_rfl⟩ g
  refine ⟨hnot_vi, mt (htfae.out 3 2).mp hnot_vi, mt (htfae.out 4 2).mp hnot_vi, fun {α} hα ↦ ?_⟩
  have hmem := Optimization.metricProj_mem (Set.nonempty_Icc.2 zero_le_one) isClosed_Icc
    (convex_Icc (0 : ℝ) 1) (1 - α * g)
  refine lt_of_le_of_ne hmem.2 fun heq ↦ ?_
  have hvi := Optimization.inner_sub_metricProj_le_zero (Set.nonempty_Icc.2 zero_le_one)
    isClosed_Icc (convex_Icc (0 : ℝ) 1) (1 - α * g) ⟨le_rfl, zero_le_one⟩
  rw [heq] at hvi; simp only [RCLike.inner_apply, conj_trivial] at hvi; nlinarith

private lemma swap_inner_eq (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ⟪T ceZhat₂ - T ceZhat₁, ceZhat₁⟫ + ⟪T ceZhat₁ - T ceZhat₂, ceZhat₂⟫ =
      -⟪T ceZhat₁ - T ceZhat₂, ceZhat₁ - ceZhat₂⟫ := by
  rw [show T ceZhat₂ - T ceZhat₁ = -(T ceZhat₁ - T ceZhat₂) by abel, inner_neg_left,
    inner_sub_right]; ring

private lemma continuous_discretePA_ceGrad :
    ∀ k : ℕ, Continuous (discretePA ceGrad 3 (1 / 1000) k) := by
  have hgrad_cont : Continuous ceGrad := by
    rw [ceGrad_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop
  intro k
  induction k with
  | zero => exact continuous_id.congr fun z ↦ (discretePA_zero ceGrad 3 (1 / 1000) z).symm
  | succ k ih =>
    have hfn : discretePA ceGrad 3 (1 / 1000) (k + 1) =
        discretePA ceGrad 3 (1 / 1000) k + (1 / 1000 : ℝ) •
          (ceGrad ∘ discretePA ceGrad 3 (1 / 1000) k -
            (2 * 3 : ℝ) • (discretePA ceGrad 3 (1 / 1000) k - id)) :=
      funext fun z ↦ discretePA_succ ceGrad 3 (1 / 1000) k z
    rw [hfn]
    exact ih.add (((hgrad_cont.comp ih).sub ((ih.sub continuous_id).const_smul _)).const_smul _)

private lemma not_isSampleAssignmentStationary_of_inner_neg
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hinner : ⟪T ceZhat₁ - T ceZhat₂, ceZhat₁ - ceZhat₂⟫ < 0) :
    ¬ IsSampleAssignmentStationary ceLoss 3 toyZhat (T ∘ toyZhat) := by
  intro hstat
  have hcm := isCyclicallyMonotoneOn_of_isSampleAssignmentStationary (by norm_num : (0 : ℝ) < 3)
    hstat
  rw [isCyclicallyMonotoneOn_iff_inner] at hcm
  have h2 := hcm 2 toyZhat (fun i ↦ ⟨i, rfl⟩) (Equiv.swap 0 1)
  simp only [Fin.sum_univ_two, toyZhat_zero, toyZhat_one, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h2
  rw [swap_inner_eq T] at h2; linarith

private lemma discretePA_comp_not_assignStat :
    ¬ IsSampleAssignmentStationary ceLoss 3 toyZhat
      (discretePA ceGrad 3 (1 / 1000) 8000 ∘ toyZhat) :=
  not_isSampleAssignmentStationary_of_inner_neg (T := discretePA ceGrad 3 (1 / 1000) 8000)
    ce_discretePA_inner_lt_zero

private lemma toyPA_eq_comp :
    toyPA = discretePA ceGrad 3 (1 / 1000) 8000 ∘ toyZhat := by
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
  funext i; rcases hfin i with rfl | rfl
  · rw [Function.comp_apply, toyPA_zero, toyZhat_zero]
  · rw [Function.comp_apply, toyPA_one, toyZhat_one]

private lemma toyPA_not_assignStat :
    ¬ IsSampleAssignmentStationary ceLoss 3 toyZhat toyPA := by
  rw [toyPA_eq_comp]
  exact discretePA_comp_not_assignStat

private lemma mongeGap_toyMeasure_pos_of_inner_neg
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hT : Measurable T)
    (hinner : ⟪T ceZhat₁ - T ceZhat₂, ceZhat₁ - ceZhat₂⟫ < 0) :
    0 < mongeGap toyMeasure T := by
  rw [toyMeasure_def, mongeGap_empirical_eq_iSup toyZhat hT]
  refine lt_of_lt_of_le ?_ (le_ciSup (Finite.bddAbove_range _) (Equiv.swap 0 1))
  simp only [Fin.sum_univ_two, toyZhat_zero, toyZhat_one, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Nat.cast_ofNat]
  rw [swap_inner_eq T]
  norm_num; linarith

private lemma mongeGap_toyPA_pos :
    0 < mongeGap toyMeasure (discretePA ceGrad 3 (1 / 1000) 8000) :=
  mongeGap_toyMeasure_pos_of_inner_neg (continuous_discretePA_ceGrad 8000).measurable
    ce_discretePA_inner_lt_zero

/-- Discrete PA violates `IsSampleAssignmentStationary` and has strictly positive empirical
Monge gap. -/
theorem toyPA_not_isSampleAssignmentStationary :
    ¬ IsSampleAssignmentStationary ceLoss 3 toyZhat toyPA ∧
      0 < mongeGap toyMeasure (discretePA ceGrad 3 (1 / 1000) 8000) :=
  ⟨toyPA_not_assignStat, mongeGap_toyPA_pos⟩

end PAStalls

/-! ### 5. Multi-Start Particle Ascent Progresses Beyond `θ₁ = 1` -/

section MPAProgresses

/-- First reassignment collapses both particles to `ceZhat₂`:
`reassignmentOp ceLoss 3 toyZhat toyZhat = ![ceZhat₂, ceZhat₂]`. -/
theorem toy_reassignmentOp_init :
    reassignmentOp ceLoss 3 toyZhat toyZhat = ![ceZhat₂, ceZhat₂] := by
  have h11 : (ceZhat₁ 0 - 6) ^ 2 / 64 + (ceZhat₁ 1 - 2) ^ 2 = 113 / 64 := by
    rw [ceZhat₁_zero, ceZhat₁_one]; norm_num
  have h12 : (ceZhat₁ 0 + 6) ^ 2 / 64 + (ceZhat₁ 1 + 2) ^ 2 = 601 / 64 := by
    rw [ceZhat₁_zero, ceZhat₁_one]; norm_num
  have h21 : (ceZhat₂ 0 - 6) ^ 2 / 64 + (ceZhat₂ 1 - 2) ^ 2 = 601 / 64 := by
    rw [ceZhat₂_zero, ceZhat₂_one]; norm_num
  have h22 : (ceZhat₂ 0 + 6) ^ 2 / 64 + (ceZhat₂ 1 + 2) ^ 2 = 113 / 64 := by
    rw [ceZhat₂_zero, ceZhat₂_one]; norm_num
  have hnorm : ‖ceZhat₂ - ceZhat₁‖ ^ 2 = 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [ceZhat₁_zero, ceZhat₁_one, ceZhat₂_zero, ceZhat₂_one]; norm_num
  have he_lo : (1 : ℝ) / 8 < Real.exp (-(113 / 64)) :=
    exp_neg_two_gt.trans_le (Real.exp_le_exp.2 (by norm_num))
  have he_hi : Real.exp (-(601 / 64)) < 1 / 7600 :=
    (Real.exp_le_exp.2 (by norm_num)).trans_lt exp_neg_nine_lt
  have h0_lt : perSampleObj ceLoss 3 ceZhat₁ ceZhat₁ < perSampleObj ceLoss 3 ceZhat₁ ceZhat₂ := by
    rw [perSampleObj_def, perSampleObj_def, ceLoss_apply, ceLoss_apply, h11, h12, h21, h22,
      sub_self, norm_zero, hnorm]; linarith
  have h1_lt : perSampleObj ceLoss 3 ceZhat₂ ceZhat₁ < perSampleObj ceLoss 3 ceZhat₂ ceZhat₂ := by
    rw [perSampleObj_def, perSampleObj_def, ceLoss_apply, ceLoss_apply, h11, h12, h21, h22,
      sub_self, norm_zero, norm_sub_rev, hnorm]; linarith
  have hfin : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> [left; right] <;> rfl
  funext i
  rcases hfin i with rfl | rfl
  · have hge := perSampleObj_le_reassignmentIndex ceLoss 3 toyZhat toyZhat 0 1
    have hidx : reassignmentIndex ceLoss 3 toyZhat toyZhat 0 = 1 := by
      rcases hfin (reassignmentIndex ceLoss 3 toyZhat toyZhat 0) with hj | hj
      · rw [hj] at hge; exact absurd hge (not_le_of_gt h0_lt)
      · exact hj
    rw [reassignmentOp_apply, hidx]; rfl
  · have hmax : ∀ j : Fin 2, perSampleObj ceLoss 3 (toyZhat 1) (toyZhat j) ≤
        perSampleObj ceLoss 3 (toyZhat 1) (toyZhat 1) := fun j ↦ by
      rcases hfin j with rfl | rfl <;> [exact h1_lt.le; exact le_rfl]
    rw [reassignmentOp_apply, reassignmentIndex_eq_self hmax]; rfl

private lemma perSampleObj_subinterval_lb {x₀ x₁ y₀ y₁ xh yh : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hx : z 0 ∈ Icc x₀ x₁) (hy : z 1 ∈ Icc y₀ y₁) (hx0 : -6 ≤ x₀) (hx1 : x₁ ≤ xh)
    (hy0 : -2 ≤ y₀) (hy1 : y₁ ≤ yh) :
    let w_hi : ℝ := (x₁ + 6) ^ 2 / 64 + (y₁ + 2) ^ 2
    500 * (1 - w_hi + w_hi ^ 2 / 2 - w_hi ^ 3 / 6) - 3 * ((x₀ - xh) ^ 2 + (y₀ - yh) ^ 2) ≤
      perSampleObj ceLoss 3 (WithLp.toLp 2 ![xh, yh] : EuclideanSpace ℝ (Fin 2)) z := by
  dsimp only; rw [perSampleObj_def, ceLoss_apply]
  have he1_pos : 0 < 200 * Real.exp (-((z 0 - 6) ^ 2 / 64 + (z 1 - 2) ^ 2)) := by positivity
  have hw_le : (z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2 ≤ (x₁ + 6) ^ 2 / 64 + (y₁ + 2) ^ 2 := by
    have h1 : (z 0 + 6) ^ 2 ≤ (x₁ + 6) ^ 2 := by nlinarith [hx.1, hx.2, hx0]
    have h2 : (z 1 + 2) ^ 2 ≤ (y₁ + 2) ^ 2 := by nlinarith [hy.1, hy.2, hy0]
    linarith
  have he2 : 1 - ((x₁ + 6) ^ 2 / 64 + (y₁ + 2) ^ 2) +
        ((x₁ + 6) ^ 2 / 64 + (y₁ + 2) ^ 2) ^ 2 / 2 -
        ((x₁ + 6) ^ 2 / 64 + (y₁ + 2) ^ 2) ^ 3 / 6 ≤
      Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) :=
    (cubic_le_exp_neg (by positivity)).trans (Real.exp_le_exp.2 (by linarith))
  have hpen : ‖z - (WithLp.toLp 2 ![xh, yh] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      (x₀ - xh) ^ 2 + (y₀ - yh) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : (z 0 - xh) ^ 2 ≤ (x₀ - xh) ^ 2 := by nlinarith [hx.1, hx.2, hx1]
    have h2 : (z 1 - yh) ^ 2 ≤ (y₀ - yh) ^ 2 := by nlinarith [hy.1, hy.2, hy1]
    linarith
  linarith

private lemma perSampleObj_subinterval_ub {x₀ x₁ y₀ y₁ xh yh : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hx : z 0 ∈ Icc x₀ x₁) (hy : z 1 ∈ Icc y₀ y₁) (hx0 : -6 ≤ x₀) (hx1 : x₁ ≤ xh)
    (hy0 : -2 ≤ y₀) (hy1 : y₁ ≤ yh) (hy_neg1 : y₁ ≤ -1) :
    let w_lo : ℝ := (x₀ + 6) ^ 2 / 64 + (y₀ + 2) ^ 2
    perSampleObj ceLoss 3 (WithLp.toLp 2 ![xh, yh] : EuclideanSpace ℝ (Fin 2)) z ≤
      200 * (1 / 7600) + 500 * (1 - w_lo + w_lo ^ 2 / 2) -
        3 * ((x₁ - xh) ^ 2 + (y₁ - yh) ^ 2) := by
  dsimp only; rw [perSampleObj_def, ceLoss_apply]
  have he1 := ce_e1_lt_of_y_le (z 0) (hy.2.trans hy_neg1)
  have hw_ge : (x₀ + 6) ^ 2 / 64 + (y₀ + 2) ^ 2 ≤ (z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2 := by
    have h1 : (x₀ + 6) ^ 2 ≤ (z 0 + 6) ^ 2 := by nlinarith [hx.1, hx.2, hx0]
    have h2 : (y₀ + 2) ^ 2 ≤ (z 1 + 2) ^ 2 := by nlinarith [hy.1, hy.2, hy0]
    linarith
  have he2 : Real.exp (-((z 0 + 6) ^ 2 / 64 + (z 1 + 2) ^ 2)) ≤
      1 - ((x₀ + 6) ^ 2 / 64 + (y₀ + 2) ^ 2) +
        ((x₀ + 6) ^ 2 / 64 + (y₀ + 2) ^ 2) ^ 2 / 2 :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_quad (by positivity))
  have hpen : (x₁ - xh) ^ 2 + (y₁ - yh) ^ 2 ≤
      ‖z - (WithLp.toLp 2 ![xh, yh] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : (x₁ - xh) ^ 2 ≤ (z 0 - xh) ^ 2 := by nlinarith [hx.1, hx.2, hx1]
    have h2 : (y₁ - yh) ^ 2 ≤ (z 1 - yh) ^ 2 := by nlinarith [hy.1, hy.2, hy1]
    linarith
  linarith

/-- For anchor `ceZhat₁`, the first MPA particle strictly beats the second particle. -/
theorem perSampleObj_zhat1_mpa0_gt_mpa1 :
    perSampleObj ceLoss 3 ceZhat₁ (discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂) <
      perSampleObj ceLoss 3 ceZhat₁ (ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂) := by
  let z0 := ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂
  let z1 := discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂
  obtain ⟨hx0, hy0⟩ := toyMPA_zero_box
  have hbox1 := toyMPA_one_box; rw [ascentIter_ceLoss_self_eq_discretePA] at hbox1
  obtain ⟨hx1, hy1⟩ := hbox1
  have hz0_lb : (41804 / 100 : ℝ) < perSampleObj ceLoss 3 ceZhat₁ z0 := by
    rcases le_or_gt (z0 0) (-458 / 100) with hL | hR
    · have h := perSampleObj_subinterval_lb (x₀ := -462 / 100) (x₁ := -458 / 100)
        (y₀ := -199 / 100) (y₁ := -1975 / 1000) (xh := -1) (yh := 1) ⟨hx0.1, hL⟩ hy0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change _ ≤ perSampleObj ceLoss 3 ceZhat₁ z0 at h; norm_num at h; linarith
    · have h := perSampleObj_subinterval_lb (x₀ := -458 / 100) (x₁ := -454 / 100)
        (y₀ := -199 / 100) (y₁ := -1975 / 1000) (xh := -1) (yh := 1) ⟨hR.le, hx0.2⟩ hy0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change _ ≤ perSampleObj ceLoss 3 ceZhat₁ z0 at h; norm_num at h; linarith
  have hz1_ub : perSampleObj ceLoss 3 ceZhat₁ z1 < (41688 / 100 : ℝ) := by
    rcases le_or_gt (z1 0) (-397 / 100) with hL | hR
    · have h := perSampleObj_subinterval_ub (x₀ := -401 / 100) (x₁ := -397 / 100)
        (y₀ := -2) (y₁ := -1988 / 1000) (xh := -1) (yh := 1) ⟨hx1.1, hL⟩ hy1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change perSampleObj ceLoss 3 ceZhat₁ z1 ≤ _ at h; norm_num at h; linarith
    · have h := perSampleObj_subinterval_ub (x₀ := -397 / 100) (x₁ := -393 / 100)
        (y₀ := -2) (y₁ := -1988 / 1000) (xh := -1) (yh := 1) ⟨hR.le, hx1.2⟩ hy1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change perSampleObj ceLoss 3 ceZhat₁ z1 ≤ _ at h; norm_num at h; linarith
  exact hz1_ub.trans (by linarith)

/-- For anchor `ceZhat₂`, the second MPA particle strictly beats the first particle. -/
theorem perSampleObj_zhat2_mpa1_gt_mpa0 :
    perSampleObj ceLoss 3 ceZhat₂ (ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂) <
      perSampleObj ceLoss 3 ceZhat₂ (discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂) := by
  let z0 := ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂
  let z1 := discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂
  obtain ⟨hx0, hy0⟩ := toyMPA_zero_box
  have hbox1 := toyMPA_one_box; rw [ascentIter_ceLoss_self_eq_discretePA] at hbox1
  obtain ⟨hx1, hy1⟩ := hbox1
  have hz0_ub : perSampleObj ceLoss 3 ceZhat₂ z0 < (38962 / 100 : ℝ) := by
    rcases le_or_gt (z0 0) (-458 / 100) with hL | hR
    · have h := perSampleObj_subinterval_ub (x₀ := -462 / 100) (x₁ := -458 / 100)
        (y₀ := -199 / 100) (y₁ := -1975 / 1000) (xh := 1) (yh := -1) ⟨hx0.1, hL⟩ hy0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change perSampleObj ceLoss 3 ceZhat₂ z0 ≤ _ at h; norm_num at h; linarith
    · have h := perSampleObj_subinterval_ub (x₀ := -458 / 100) (x₁ := -454 / 100)
        (y₀ := -199 / 100) (y₁ := -1975 / 1000) (xh := 1) (yh := -1) ⟨hR.le, hx0.2⟩ hy0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change perSampleObj ceLoss 3 ceZhat₂ z0 ≤ _ at h; norm_num at h; linarith
  have hz1_lb : (39044 / 100 : ℝ) < perSampleObj ceLoss 3 ceZhat₂ z1 := by
    rcases le_or_gt (z1 0) (-397 / 100) with hL | hR
    · have h := perSampleObj_subinterval_lb (x₀ := -401 / 100) (x₁ := -397 / 100)
        (y₀ := -2) (y₁ := -1988 / 1000) (xh := 1) (yh := -1) ⟨hx1.1, hL⟩ hy1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change _ ≤ perSampleObj ceLoss 3 ceZhat₂ z1 at h; norm_num at h; linarith
    · have h := perSampleObj_subinterval_lb (x₀ := -397 / 100) (x₁ := -393 / 100)
        (y₀ := -2) (y₁ := -1988 / 1000) (xh := 1) (yh := -1) ⟨hR.le, hx1.2⟩ hy1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change _ ≤ perSampleObj ceLoss 3 ceZhat₂ z1 at h; norm_num at h; linarith
  exact hz0_ub.trans (by linarith)

/-- The pair of converged MPA particles is sample assignment-stationary on `toyZhat`. -/
theorem isSampleAssignmentStationary_toyMPA :
    IsSampleAssignmentStationary ceLoss 3 toyZhat
      ![ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂,
        discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂] := fun i j ↦ by
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
  rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
  · exact le_rfl
  · exact perSampleObj_zhat1_mpa0_gt_mpa1.le
  · exact perSampleObj_zhat2_mpa1_gt_mpa0.le
  · exact le_rfl

private lemma jointAscentIter_apply' {B : ℕ} (f_loss : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam η : ℝ) (zhat z : Fin B → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin B) :
    jointAscentIter f_loss lam η zhat t z i = ascentIter f_loss lam η (zhat i) t (z i) := rfl

/-- Explicit closed form of `toyMPA = mpaOutput ceLoss 3 (1/1000) toyZhat 8000 1`. -/
theorem toyMPA_eq :
    toyMPA = ![ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂,
      discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂] := by
  have h1 : mpaIter ceLoss 3 (1 / 1000) toyZhat 8000 1 =
      ![ascentIter ceLoss 3 (1 / 1000) ceZhat₁ 8000 ceZhat₂,
        discretePA ceGrad 3 (1 / 1000) 8000 ceZhat₂] := by
    change jointAscentIter ceLoss 3 (1 / 1000) toyZhat 8000
        (reassignmentOp ceLoss 3 toyZhat toyZhat) = _
    rw [toy_reassignmentOp_init]
    have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
    funext i; rw [jointAscentIter_apply']
    rcases hfin i with rfl | rfl
    · simp only [toyZhat_zero, Matrix.cons_val_zero]
    · simp only [toyZhat_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        ascentIter_ceLoss_self_eq_discretePA]
  rw [toyMPA_def]
  change reassignmentOp ceLoss 3 toyZhat (mpaIter ceLoss 3 (1 / 1000) toyZhat 8000 1) = _
  rw [h1]
  exact reassignmentOp_eq_self_of_isSampleAssignmentStationary isSampleAssignmentStationary_toyMPA

/-- `toyMPA 0` lies in `[-4.62, -4.54] × [-1.99, -1.975]`. -/
theorem toyMPA_zero_mem_box :
    toyMPA 0 0 ∈ Icc (-462 / 100 : ℝ) (-454 / 100) ∧
      toyMPA 0 1 ∈ Icc (-199 / 100 : ℝ) (-1975 / 1000) := by
  rw [toyMPA_eq]; exact toyMPA_zero_box

/-- `toyMPA 1` equals `toyPA 1` and lies in `[-4.01, -3.93] × [-2.00, -1.988]`. -/
theorem toyMPA_one_eq_toyPA_one : toyMPA 1 = toyPA 1 := by rw [toyMPA_eq, toyPA_one]; rfl

/-- `toyMPA` is also sample assignment-stationary for `toyLoss bToy 1`. -/
theorem isSampleAssignmentStationary_toyMPA_toyLoss :
    IsSampleAssignmentStationary (toyLoss bToy 1) 3 toyZhat toyMPA := by
  rw [isSampleAssignmentStationary_toyLoss_one_iff, toyMPA_eq]
  exact isSampleAssignmentStationary_toyMPA

/-- Borel-measurable MPA transport map `T_mpa` extending `toyMPA` off `{ceZhat₁, ceZhat₂}` by
`0`. -/
def toyMPAMap (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if z = ceZhat₁ then toyMPA 0 else if z = ceZhat₂ then toyMPA 1 else 0

/-- Evaluation of `toyMPAMap` at `ceZhat₁`. -/
@[simp] theorem toyMPAMap_zhat1 : toyMPAMap ceZhat₁ = toyMPA 0 := by simp [toyMPAMap]

/-- Evaluation of `toyMPAMap` at `ceZhat₂`. -/
@[simp] theorem toyMPAMap_zhat2 : toyMPAMap ceZhat₂ = toyMPA 1 := by
  simp [toyMPAMap, ceZhat_ne.symm]

/-- `toyMPAMap` is Borel measurable. -/
theorem measurable_toyMPAMap : Measurable toyMPAMap :=
  Measurable.ite (measurableSet_singleton ceZhat₁) measurable_const
    (Measurable.ite (measurableSet_singleton ceZhat₂) measurable_const measurable_const)

/-- `toyMPAMap` is cyclically monotone on `{ceZhat₁, ceZhat₂}` and has zero empirical Monge
gap. -/
theorem toyMPAMap_isCyclicallyMonotoneOn :
    IsCyclicallyMonotoneOn toyMPAMap {ceZhat₁, ceZhat₂} ∧ mongeGap toyMeasure toyMPAMap = 0 := by
  have hcomp : toyMPAMap ∘ toyZhat = toyMPA := by
    have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
    funext i; rcases hfin i with rfl | rfl <;> simp [toyZhat_zero, toyZhat_one]
  have hstat : IsSampleAssignmentStationary ceLoss 3 toyZhat (toyMPAMap ∘ toyZhat) := by
    rw [hcomp, toyMPA_eq]; exact isSampleAssignmentStationary_toyMPA
  refine ⟨?_, ?_⟩
  · rw [← range_toyZhat]
    exact isCyclicallyMonotoneOn_of_isSampleAssignmentStationary (by norm_num : (0 : ℝ) < 3) hstat
  · rw [toyMeasure_def]
    exact mongeGap_empirical_eq_zero_of_isSampleAssignmentStationary
      (by norm_num : (0 : ℝ) < 3) toyZhat measurable_toyMPAMap hstat

/-- Loss lower bound `450 < ceLoss (toyMPA 0)` on the attracting box of `toyMPA 0`. -/
theorem ceLoss_toyMPA_zero_gt : 450 < ceLoss (toyMPA 0) := by
  obtain ⟨hx, hy⟩ := toyMPA_zero_mem_box
  rw [ceLoss_apply]
  have hpos : 0 < 200 * Real.exp (-((toyMPA 0 0 - 6) ^ 2 / 64 + (toyMPA 0 1 - 2) ^ 2)) := by
    positivity
  have he2 : 965 / 1000 ≤ Real.exp (-((toyMPA 0 0 + 6) ^ 2 / 64 + (toyMPA 0 1 + 2) ^ 2)) :=
    (by nlinarith [hx.1, hx.2, hy.1, hy.2] :
      (965 / 1000 : ℝ) ≤ 1 - ((toyMPA 0 0 + 6) ^ 2 / 64 + (toyMPA 0 1 + 2) ^ 2)).trans
      (one_sub_le_exp_neg _)
  linarith

/-- Inexact outer gradient computed from the MPA map `toyMPAMap` on `toyMeasure`. -/
def toyGradMPA : ℝ :=
  ∫ zhat, (ceLoss (toyMPAMap zhat) - bToy) ∂toyMeasure

/-- Closed form `toyGradMPA = (ceLoss (toyMPA 0) - ceLoss (toyPA 0)) / 2`. -/
theorem toyGradMPA_eq : toyGradMPA = (ceLoss (toyMPA 0) - ceLoss (toyPA 0)) / 2 := by
  rw [toyGradMPA, toyMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two, toyZhat_zero, toyZhat_one,
    toyMPAMap_zhat1, toyMPAMap_zhat2, toyMPA_one_eq_toyPA_one, bToy_def]
  ring

/-- Strictly positive outer gradient `toyGradMPA > 0` under MPA. -/
theorem toyGradMPA_pos : 0 < toyGradMPA := by
  rw [toyGradMPA_eq]; linarith [ceLoss_toyMPA_zero_gt, ceLoss_toyPA_zero_le]

/-- Single outer PGD step from `θ₁ = 1` under MPA makes strict progress `θ₂ < 1` for every step
size `α > 0`. -/
theorem pgdIter_toyMPA_step_one_lt_one {α : ℝ} (hα : 0 < α) :
    pgdIter (Icc (0 : ℝ) 1) (fun _ z ↦ ceLoss z - bToy) toyMeasure (fun _ ↦ toyMPAMap) α 1 1 =
        Optimization.metricProj (Icc (0 : ℝ) 1) (1 - α * toyGradMPA) ∧
      Optimization.metricProj (Icc (0 : ℝ) 1) (1 - α * toyGradMPA) < 1 := by
  refine ⟨rfl, ?_⟩
  have hlt : 1 - α * toyGradMPA < 1 := by linarith [mul_pos hα toyGradMPA_pos]
  rcases le_or_gt 0 (1 - α * toyGradMPA) with h0 | h0
  · have hp : Optimization.metricProj (Icc (0 : ℝ) 1) (1 - α * toyGradMPA) =
        1 - α * toyGradMPA := Optimization.metricProj_eq_self ⟨h0, hlt.le⟩
    rwa [hp]
  · have hproj : Optimization.metricProj (Icc (0 : ℝ) 1) (1 - α * toyGradMPA) = 0 := by
      symm
      rw [Optimization.eq_metricProj_iff (Set.nonempty_Icc.2 zero_le_one) isClosed_Icc
        (convex_Icc 0 1)]
      refine ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
      simp only [RCLike.inner_apply, conj_trivial, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hy.1 h0.le
    rw [hproj]; exact zero_lt_one

end MPAProgresses

end Papers.arxiv_2609_31363

end

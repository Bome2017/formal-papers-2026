module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import PaperLib.MeasureTheory.OptimalTransport.BrenierTangent

import Papers.arxiv_2606_30574.Structural
import all PaperLib.MeasureTheory.OptimalTransport.BrenierTangent
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Polynomial Separation Between Valid Transport and Optimal Transport

Formalization of Lemma 4 (`lem:twopoint-separation`), rotating half-disks (`fig:rotating-halves`),
Lemma 5 (`lem:rotating-geometry`), and Theorem 1 (`thm:john-polynomial-separation`) from
Balakrishnan (`arXiv:2606.30574v1`).
-/

public section

noncomputable section

open Filter InformationTheory InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_30574

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev μD := unitDiskUniformMeasure

section TwoPointSeparation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

private lemma sq_le_four_max_sq {a b c : ℝ≥0∞} (h : a ≤ b + c) :
    a ^ (2 : ℝ) ≤ 4 * max (b ^ (2 : ℝ)) (c ^ (2 : ℝ)) := by
  have h1 := ENNReal.rpow_le_rpow (h.trans ((add_le_add (le_max_left _ _)
    (le_max_right _ _)).trans_eq (two_mul _).symm)) (by norm_num : (0 : ℝ) ≤ 2)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 by norm_num,
    Monotone.map_max fun _ _ h ↦ ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)] at h1

private lemma lot_eq_eLpNorm_sq {μ : Measure E} {f g : E → E} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) : lot μ f g = eLpNorm (fun x ↦ g x - f x) 2 μ ^ (2 : ℝ) := by
  have hsub : AEStronglyMeasurable (fun x ↦ g x - f x) μ := (hg.sub hf).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hsub, ENNReal.toReal_ofNat,
    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
    ENNReal.rpow_one, lot_eq_lintegral_enorm_sub_sq]

private lemma lot_triangle_max_le (μ : Measure E) {T₀ T₁ S : E → E} (hT₀ : StronglyMeasurable T₀)
    (hT₁ : StronglyMeasurable T₁) (hS : StronglyMeasurable S) :
    lot μ T₀ T₁ ≤ 4 * max (lot μ T₀ S) (lot μ T₁ S) := by
  have h1 := (le_of_eq (congrArg (eLpNorm · 2 μ) (show (fun x ↦ T₁ x - T₀ x) =
    (fun x ↦ S x - T₀ x) + (fun x ↦ T₁ x - S x) by ext; simp))).trans (eLpNorm_add_le (by norm_num))
  rw [show (fun x ↦ T₁ x - S x) = -(fun x ↦ S x - T₁ x) by ext; simp, eLpNorm_neg] at h1
  simpa [lot_eq_eLpNorm_sq hT₀ hT₁, lot_eq_eLpNorm_sq hT₀ hS, lot_eq_eLpNorm_sq hT₁ hS] using
    sq_le_four_max_sq h1

private lemma lecam_two_point_aux {α : Type*} [MeasurableSpace α] {n : ℕ} {ν₀ ν₁ : Measure α}
    {f₀ f₁ : (Fin n → α) → ℝ≥0∞} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) {Δ : ℝ≥0∞}
    (htri : ∀ y, Δ ≤ 4 * max (f₀ y) (f₁ y)) : minimaxTestingError n ν₀ ν₁ * (Δ / 4) ≤
      max (∫⁻ y, f₀ y ∂(iidSampleMeasure n ν₀)) (∫⁻ y, f₁ y ∂(iidSampleMeasure n ν₁)) := by
  let ψ : (Fin n → α) → Fin 2 := fun y ↦ if f₀ y ≤ f₁ y then 0 else 1
  have hψ : Measurable ψ := .ite (measurableSet_le hf₀ hf₁) measurable_const measurable_const
  have hb (i : Fin 2) (ν : Measure α) (f : (Fin n → α) → ℝ≥0∞) (hc : ∀ y, ψ y ≠ i → Δ / 4 ≤ f y) :
      iidSampleMeasure n ν {y | ψ y ≠ i} * (Δ / 4) ≤ ∫⁻ y, f y ∂(iidSampleMeasure n ν) := by
    rw [← mul_comm (Δ / 4), ← setLIntegral_const]
    exact (setLIntegral_mono' (hψ (measurableSet_singleton i)).compl hc).trans
      (setLIntegral_le_lintegral _ _)
  have hb₀ := hb 0 ν₀ f₀ fun y hy ↦ ENNReal.div_le_of_le_mul <| by
    have hlt : f₁ y < f₀ y := not_le.1 fun h ↦ hy (by simp [ψ, h])
    simpa [max_eq_left hlt.le, mul_comm] using htri y
  have hb₁ := hb 1 ν₁ f₁ fun y hy ↦ ENNReal.div_le_of_le_mul <| by
    have hle : f₀ y ≤ f₁ y := by_contra fun h ↦ hy (by simp [ψ, h])
    simpa [max_eq_right hle, mul_comm] using htri y
  refine (mul_le_mul' (minimaxTestingError_le n ν₀ ν₁ hψ) le_rfl).trans ?_
  rcases le_total (iidSampleMeasure n ν₀ {y | ψ y ≠ 0}) (iidSampleMeasure n ν₁ {y | ψ y ≠ 1})
    with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]]
  · exact hb₁.trans (le_max_right _ _)
  · exact hb₀.trans (le_max_left _ _)

/-- **Two-point reduction (Lemma 4, explicit-target OT-risk lower bound).** -/
theorem twopoint_rot_lower [OpensMeasurableSpace E] [SecondCountableTopology E] {n : ℕ}
    {μ ν₀ ν₁ : Measure E} [IsProbabilityMeasure μ] {T₀ T₁ : E → E}
    (hT₀ : Measurable T₀) (hT₁ : Measurable T₁) :
    minimaxTestingError n ν₀ ν₁ * (lot μ T₀ T₁ / 4) ≤
      ⨅ (T_hat : (Fin n → E) → E → E) (_ : Measurable (Function.uncurry T_hat)),
        max (rot n μ ν₀ T₀ T_hat) (rot n μ ν₁ T₁ T_hat) := by
  refine le_iInf₂ fun T_hat hT_hat ↦ ?_
  have hm {T : E → E} (hT : Measurable T) : Measurable fun y ↦ lot μ T (T_hat y) := by
    simp_rw [lot_def]; exact Measurable.lintegral_prod_left ((measurable_edist.comp
      ((hT_hat.comp measurable_swap).prodMk (hT.comp measurable_fst))).pow_const 2)
  simpa only [rot_def] using lecam_two_point_aux (hm hT₀) (hm hT₁) fun y ↦ lot_triangle_max_le μ
    hT₀.stronglyMeasurable hT₁.stronglyMeasurable
    (hT_hat.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable

/-- **Two-point reduction (Lemma 4, OT minimax risk lower bound).** -/
theorem twopoint_ot_lower [OpensMeasurableSpace E] [SecondCountableTopology E] {n : ℕ}
    {μ ν₀ ν₁ : Measure E} [IsProbabilityMeasure μ] {T₀ T₁ : E → E}
    (hT₀ : IsQuadraticOTMap μ ν₀ T₀) (hT₁ : IsQuadraticOTMap μ ν₁ T₁)
    (huniq₀ : ∀ T : E → E, IsQuadraticOTMap μ ν₀ T → T =ᵐ[μ] T₀)
    (huniq₁ : ∀ T : E → E, IsQuadraticOTMap μ ν₁ T → T =ᵐ[μ] T₁) :
    minimaxTestingError n ν₀ ν₁ * (lot μ T₀ T₁ / 4) ≤ otminimaxrisk n μ {ν₀, ν₁} := by
  rw [otminimaxrisk_def]; refine (twopoint_rot_lower (isQuadraticOTMap_iff.1 hT₀).1
    (isQuadraticOTMap_iff.1 hT₁).1).trans (iInf₂_mono fun T_hat _ ↦ ?_)
  have heq {ν : Measure E} {T' : E → E} (hT : IsQuadraticOTMap μ ν T')
      (hu : ∀ T, IsQuadraticOTMap μ ν T → T =ᵐ[μ] T') : rot n μ ν T' T_hat = otRisk n μ ν T_hat :=
    by simp only [otRisk_def, rot_def]; congr 1; ext y; exact (otLoss_eq_lot (T_hat y) hT hu).symm
  rw [heq hT₀ huniq₀, heq hT₁ huniq₁]; exact max_le (le_iSup₂_of_le ν₀ (Set.mem_insert _ _) le_rfl)
    (le_iSup₂_of_le ν₁ (Set.mem_insert_of_mem _ rfl) le_rfl)

/-- **Two-point reduction (Lemma 4, valid-map minimax risk upper bound).** -/
theorem twopoint_valid_upper {n : ℕ} {μ ν₀ ν₁ : Measure E} [IsProbabilityMeasure μ]
    {S₀ S₁ : E → E} (hS₀ : IsValidTransportMap μ ν₀ S₀) (hS₁ : IsValidTransportMap μ ν₁ S₁) :
    validminimaxrisk n μ {ν₀, ν₁} ≤ lot μ S₁ S₀ := by
  let T_hat : (Fin n → E) → E → E := fun _ ↦ S₀
  refine (validminimaxrisk_le n μ {ν₀, ν₁} (show Measurable (Function.uncurry T_hat) from
    (isValidTransportMap_iff.1 hS₀).1.comp measurable_snd)).trans (iSup₂_le fun ν hν ↦ ?_)
  have : IsProbabilityMeasure ν₁ := hS₁.hasLaw.isProbabilityMeasure_iff.1 inferInstance
  rcases Set.mem_insert_iff.1 hν with rfl | hν₁
  · have hl0 : lvalid μ ν S₀ = 0 :=
      le_antisymm ((lvalid_le_lintegral hS₀).trans_eq (by simp)) bot_le
    simp [rvalid_def, T_hat, hl0]
  · rw [Set.mem_singleton_iff.1 hν₁, rvalid_def]
    exact (lintegral_mono fun _ ↦ (lvalid_le_lintegral hS₁).trans_eq (lot_def _ _ _).symm).trans_eq
      (by dsimp [T_hat]; rw [lintegral_const, measure_univ, mul_one])

/-- Infimum form of the valid-map minimax upper bound in Lemma 4 (`lem:twopoint-separation`). -/
theorem twopoint_valid_upper_iInf {n : ℕ} {μ ν₀ ν₁ : Measure E} [IsProbabilityMeasure μ] :
    validminimaxrisk n μ {ν₀, ν₁} ≤ ⨅ (S₀ : E → E) (_ : IsValidTransportMap μ ν₀ S₀)
      (S₁ : E → E) (_ : IsValidTransportMap μ ν₁ S₁), lot μ S₁ S₀ :=
  le_iInf₂ fun _ hS₀ ↦ le_iInf₂ fun _ hS₁ ↦ twopoint_valid_upper hS₀ hS₁

/-- **Le Cam two-point lower bound for `wtwominimaxrisk`.** -/
theorem twopoint_wtwo_lower [PolishSpace E] [BorelSpace E] {n : ℕ} (ν₀ ν₁ : Measure E)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    minimaxTestingError n ν₀ ν₁ * (wassersteinEDist 2 ν₀ ν₁ ^ (2 : ℝ) / 4) ≤
      wtwominimaxrisk n {ν₀, ν₁} := by
  refine le_wtwominimaxrisk fun ν_hat hν_hat ↦ ?_
  let g (p : ProbabilityMeasure E) (y : Fin n → E) : ℝ≥0∞ :=
    wassersteinEDist 2 (ν_hat y : Measure E) p
  have hg (p : ProbabilityMeasure E) : Measurable fun y ↦ g p y ^ (2 : ℝ) :=
    ((TauCeti.measurable_wassersteinEDist (X := E) 2).comp
      (hν_hat.prodMk (measurable_const (a := p)))).pow_const 2
  refine (lecam_two_point_aux (ν₀ := ν₀) (ν₁ := ν₁) (hg ⟨ν₀, ‹_›⟩) (hg ⟨ν₁, ‹_›⟩) fun y ↦
    sq_le_four_max_sq ?_).trans (max_le (le_iSup₂_of_le ν₀ (Set.mem_insert _ _) le_rfl)
      (le_iSup₂_of_le ν₁ (Set.mem_insert_of_mem _ rfl) le_rfl))
  dsimp [g]; rw [wassersteinEDist_comm measurable_edist 2 (ν_hat y : Measure E) ν₀]
  exact wassersteinEDist_triangle measurable_edist (by norm_num) ν₀ (ν_hat y : Measure E) ν₁

end TwoPointSeparation

section RotatingHalfDisks

private lemma unitDiskUniformMeasure_eq : unitDiskUniformMeasure =
    (volume (Metric.ball (0 : R2) 1))⁻¹ • (volume : Measure R2).restrict (Metric.ball 0 1) := rfl

/-- Unit direction vector `u_θ = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def u_theta (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]
theorem u_theta_zero : u_theta 0 = !₂[1, 0] := by ext i; fin_cases i <;> simp [u_theta]
@[simp] theorem norm_u_theta (θ : ℝ) : ‖u_theta θ‖ = 1 := by
  nlinarith [norm_nonneg (u_theta θ), show ‖u_theta θ‖ ^ 2 = 1 by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, u_theta, Real.cos_sq_add_sin_sq]]
theorem u_theta_ne_zero (θ : ℝ) : u_theta θ ≠ 0 := fun h ↦ by simpa [h] using norm_u_theta θ
theorem inner_u_theta (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ⟪x, u_theta θ⟫_ℝ = x 0 * Real.cos θ + x 1 * Real.sin θ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, u_theta, mul_comm]
@[simp] theorem inner_u_theta_zero (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, u_theta 0⟫_ℝ = x 0 := by
  rw [inner_u_theta, Real.cos_zero, Real.sin_zero]; ring
theorem inner_u_theta_self (θ₁ θ₂ : ℝ) : ⟪u_theta θ₁, u_theta θ₂⟫_ℝ = Real.cos (θ₁ - θ₂) := by
  rw [inner_u_theta, u_theta]; simp [Real.cos_sub]

/-- Counterclockwise rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)`. -/
def rotMap (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L (α : ℝ) : R2 →ₗ[ℝ] R2 :=
    { toFun := fun x ↦
        !₂[Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hinv (α : ℝ) (x : R2) : L (-α) (L α x) = x := by
    ext i; fin_cases i <;> simp [L, Real.cos_neg, Real.sin_neg] <;>
      [linear_combination x 0 * Real.cos_sq_add_sin_sq α;
       linear_combination x 1 * Real.cos_sq_add_sin_sq α]
  LinearIsometryEquiv.mk
    (LinearEquiv.mk (L θ) (L (-θ)) (hinv θ) fun y ↦ by simpa using hinv (-θ) y)
    fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      simp [L, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

@[simp] theorem rotMap_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : rotMap θ x =
    !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1] := by simp [rotMap]
theorem rotMap_add (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotMap (α + β) x = rotMap α (rotMap β x) := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
@[simp] theorem rotMap_symm_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotMap θ).symm x = rotMap (-θ) x := by
  symm; rw [LinearIsometryEquiv.eq_symm_apply, ← rotMap_add, add_neg_cancel]
  ext i; fin_cases i <;> simp
theorem rotMap_u_theta (α θ : ℝ) : rotMap α (u_theta θ) = u_theta (α + θ) := by
  ext i; fin_cases i <;> simp [u_theta, Real.cos_add, Real.sin_add]

theorem measurePreserving_rotMap_unitDisk (θ : ℝ) :
    MeasurePreserving (rotMap θ) unitDiskUniformMeasure unitDiskUniformMeasure := by
  rw [unitDiskUniformMeasure_eq]
  refine MeasurePreserving.smul_measure ⟨(rotMap θ).continuous.measurable, ?_⟩ _
  ext s hs; have hpre : rotMap θ ⁻¹' Metric.ball (0 : R2) 1 = Metric.ball 0 1 := by
    ext x; simp only [mem_preimage, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  rw [Measure.map_apply (rotMap θ).continuous.measurable hs, Measure.restrict_apply
    ((rotMap θ).continuous.measurable hs), Measure.restrict_apply hs,
    show rotMap θ ⁻¹' s ∩ Metric.ball 0 1 = rotMap θ ⁻¹' (s ∩ Metric.ball 0 1) by
      rw [Set.preimage_inter, hpre]]
  exact (rotMap θ).measurePreserving.measure_preimage
    (hs.inter measurableSet_ball).nullMeasurableSet

/-- Transport map `T_θ(x) = x + a sgn(x · u_θ) u_θ` on `EuclideanSpace ℝ (Fin 2)`. -/
def T_rot (a θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + (a * if 0 ≤ ⟪x, u_theta θ⟫_ℝ then (1 : ℝ) else -1) • u_theta θ
@[fun_prop] theorem measurable_T_rot (a θ : ℝ) : Measurable (T_rot a θ) :=
  measurable_id.add ((measurable_const.mul (.ite (measurableSet_le measurable_const
    (by fun_prop : Continuous fun x : R2 ↦ ⟪x, u_theta θ⟫_ℝ).measurable)
    measurable_const measurable_const)).smul_const (u_theta θ))

/-- Target measure `ν_θ = (T_θ)_# μ` on `EuclideanSpace ℝ (Fin 2)`. -/
def ν_rot (a θ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) := unitDiskUniformMeasure.map (T_rot a θ)
instance instIsProbabilityMeasure_ν_rot (a θ : ℝ) : IsProbabilityMeasure (ν_rot a θ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_T_rot a θ).aemeasurable).mpr inferInstance

private lemma ae_norm_T_rot_le (a θ : ℝ) :
    ∀ᵐ x ∂unitDiskUniformMeasure, ‖T_rot a θ x‖ ≤ 1 + |a| := by
  rw [unitDiskUniformMeasure_eq]
  refine ((ae_restrict_mem measurableSet_ball).filter_mono (Measure.ae_smul_measure_le _)).mono
    fun x hx ↦ (norm_add_le _ _).trans <| by
      have h1 : ‖(a * if 0 ≤ ⟪x, u_theta θ⟫_ℝ then (1 : ℝ) else -1) • u_theta θ‖ = |a| := by
        rw [norm_smul, norm_u_theta, mul_one, Real.norm_eq_abs, abs_mul]; split_ifs <;> simp
      rw [mem_ball_zero_iff] at hx; linarith

theorem hasFiniteMoment_ν_rot (a θ : ℝ) : HasFiniteMoment 2 (ν_rot a θ) :=
  hasFiniteMoment_of_ae_mem_of_isBounded (0 : R2) (Metric.isBounded_ball (r := 1 + |a| + 1)) <| by
    rw [ν_rot, ae_map_iff (p := fun y ↦ y ∈ Metric.ball (0 : R2) (1 + |a| + 1))
      (measurable_T_rot a θ).aemeasurable measurableSet_ball]
    exact (ae_norm_T_rot_le a θ).mono fun _ hx ↦ by rw [mem_ball_zero_iff]; linarith

theorem T_rot_rotMap (a α θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    T_rot a (α + θ) (rotMap α x) = rotMap α (T_rot a θ x) := by
  simp only [T_rot, map_add, map_smul, ← rotMap_u_theta α θ, (rotMap α).inner_map_map]

theorem ν_rot_eq_map_rotMap (a θ : ℝ) : ν_rot a θ = (ν_rot a 0).map (rotMap θ) := by
  rw [ν_rot, ν_rot, Measure.map_map (rotMap θ).continuous.measurable (measurable_T_rot a 0),
    show rotMap θ ∘ T_rot a 0 = T_rot a θ ∘ rotMap θ from funext fun x ↦ by
      simpa using (T_rot_rotMap a θ 0 x).symm,
    ← Measure.map_map (measurable_T_rot a θ) (rotMap θ).continuous.measurable,
    (measurePreserving_rotMap_unitDisk θ).map_eq]

/-- Convex Brenier potential `φ_θ(x) = ‖x‖² / 2 + a |x · u_θ|` generating `T_rot a θ`. -/
def φ_rot (a θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2 / 2 + a * |⟪x, u_theta θ⟫_ℝ|

theorem convexOn_φ_rot {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) : ConvexOn ℝ Set.univ (φ_rot a θ) := by
  have hn : ConvexOn ℝ Set.univ (fun x : R2 ↦ ‖x‖) := convexOn_norm convex_univ
  let L : R2 →ₗ[ℝ] ℝ := (innerSL ℝ (u_theta θ)).toLinearMap
  exact ConvexOn.add (by simpa [div_eq_mul_inv, mul_comm] using
      (hn.pow (fun _ _ ↦ norm_nonneg _) 2).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    (by simpa [L, Real.norm_eq_abs, real_inner_comm] using
      ((convexOn_norm convex_univ).comp_linearMap L).smul ha)

private lemma volume_inner_eq_zero {v : R2} (hv : v ≠ 0) :
    (volume : Measure R2) {x | ⟪x, v⟫_ℝ = 0} = 0 := by
  let S : Submodule ℝ R2 := LinearMap.ker (innerSL ℝ v : R2 →ₗ[ℝ] ℝ)
  have hSne : S ≠ ⊤ := fun ht ↦ hv (inner_self_eq_zero.1 (show v ∈ S from ht ▸ Submodule.mem_top))
  rw [show {x : R2 | ⟪x, v⟫_ℝ = 0} = (S : Set _) by ext x; simp [S, real_inner_comm]]
  exact Measure.addHaar_submodule volume S hSne
private lemma ae_inner_ne_zero_of_ne_zero {v : R2} (hv : v ≠ 0) : ∀ᵐ x ∂μD, ⟪x, v⟫_ℝ ≠ 0 :=
  ae_iff.2 <| by
    simpa [not_not] using unitDiskUniformMeasure_absolutelyContinuous (volume_inner_eq_zero hv)
private lemma hasGradientAt_φ_rot_of_inner_ne_zero {a θ : ℝ} {x : R2}
    (hx : ⟪x, u_theta θ⟫_ℝ ≠ 0) : HasGradientAt (φ_rot a θ) (T_rot a θ x) x := by
  have h1 : HasFDerivAt (fun y : R2 ↦ ‖y‖ ^ 2 / 2) (InnerProductSpace.toDual ℝ R2 x) x :=
    (((TauCeti.hasGradientAt_norm_sq_sub (0 : R2) x).hasFDerivAt.const_mul
      (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv, mul_comm])).congr_fderiv
        (by rw [← map_smul, sub_zero, smul_smul]; norm_num)
  have hsum (c : ℝ) : HasGradientAt (fun y : R2 ↦ ‖y‖ ^ 2 / 2 + c * ⟪y, u_theta θ⟫_ℝ)
      (x + c • u_theta θ) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact h1.add (((InnerProductSpace.toDual ℝ R2 (c • u_theta θ)).hasFDerivAt
      (x := x)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]))
  have hcont : Continuous fun y : R2 ↦ ⟪y, u_theta θ⟫_ℝ := by fun_prop
  rcases hx.lt_or_gt with hneg | hpos
  · simpa [T_rot, not_le.2 hneg] using (hsum (-a)).congr_of_eventuallyEq (Eventually.mono
      ((isOpen_lt hcont continuous_const).mem_nhds hneg) fun y hy ↦ by
        rw [φ_rot, abs_of_neg hy]; ring)
  · simpa [T_rot, hpos.le] using (hsum a).congr_of_eventuallyEq (Eventually.mono
      ((isOpen_lt continuous_const hcont).mem_nhds hpos) fun y hy ↦ by rw [φ_rot, abs_of_pos hy])

/-- For `a ≥ 0`, `T_rot a θ` is a quadratic Kantorovich optimal transport map from
`unitDiskUniformMeasure` to `ν_rot a θ`. -/
theorem isQuadraticOTMap_T_rot {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) :
    IsQuadraticOTMap unitDiskUniformMeasure (ν_rot a θ) (T_rot a θ) := by
  let μ := μD; let u : R2 → EReal := fun x ↦ (φ_rot a θ x : EReal)
  have hu_conv : Convex ℝ {p : R2 × ℝ | u p.1 ≤ (p.2 : EReal)} := by
    simpa [u, EReal.coe_le_coe_iff] using convexOn_iff_convex_epigraph.1 (convexOn_φ_rot ha θ)
  have hae_grad : (∇ fun x ↦ (u x).toReal) =ᵐ[μ] T_rot a θ :=
    (ae_inner_ne_zero_of_ne_zero (u_theta_ne_zero θ)).mono fun x hx ↦ by
      simpa [u] using (hasGradientAt_φ_rot_of_inner_ne_zero (a := a) hx).gradient
  have hdiff : ∀ᵐ x ∂μ, u x ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x :=
    (ae_inner_ne_zero_of_ne_zero (u_theta_ne_zero θ)).mono fun x hx ↦ ⟨EReal.coe_ne_top _,
      by simpa [u] using (hasGradientAt_φ_rot_of_inner_ne_zero (a := a) hx).differentiableAt⟩
  have hopt := (isKantorovichOptimalTransportMap_gradient
    unitDiskUniformMeasure_hasFiniteMoment.memLp_id (hasFiniteMoment_ν_rot a θ).memLp_id
    hu_conv (fun _ ↦ EReal.coe_ne_bot _) hdiff
    ⟨(TauCeti.measurable_gradient _).aemeasurable, by rw [Measure.map_congr hae_grad]; rfl⟩).congr
    hae_grad.symm
  have hplan := isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
    ((isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hopt.toHasLaw
      continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).1 hopt)
  exact (isQuadraticOTMap_iff).2 ⟨measurable_T_rot a θ,
    (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      ⟨(measurable_T_rot a θ).aemeasurable, rfl⟩
      (measurable_edist.pow_const 2).aemeasurable).2 hplan⟩

/-- `unitDiskUniformMeasure`-a.e. uniqueness of quadratic OT maps to `ν_rot a θ`. -/
theorem isQuadraticOTMap_ν_rot_unique {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) :
    ∀ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsQuadraticOTMap unitDiskUniformMeasure (ν_rot a θ) T →
        T =ᵐ[unitDiskUniformMeasure] T_rot a θ := by
  intro T hT; let μ := μD; have hT₀ := isQuadraticOTMap_T_rot ha θ
  let toPlan {S : R2 → R2} (hS : IsQuadraticOTMap μ (ν_rot a θ) S) :=
    isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two
      ((isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
        (isQuadraticOTMap_iff.1 hS).2.toHasLaw
        (measurable_edist.pow_const 2).aemeasurable).1 (isQuadraticOTMap_iff.1 hS).2)
  have hfin : transportCost (fun z : R2 × R2 ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      μ (ν_rot a θ) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (transportCost_le_lintegral (isCoupling_prod μ (ν_rot a θ)) _)
    rw [(isCoupling_prod μ (ν_rot a θ)).lintegral_norm_sub_sq_div_two
      unitDiskUniformMeasure_hasFiniteMoment.memLp_id (hasFiniteMoment_ν_rot a θ).memLp_id]
    exact ENNReal.ofReal_ne_top
  exact (graphPlan_eq_graphPlan_iff (isQuadraticOTMap_iff.1 hT).1.aemeasurable
    (isQuadraticOTMap_iff.1 hT₀).1.aemeasurable).1 (IsOptimalCoupling.unique
      unitDiskUniformMeasure_absolutelyContinuous (toPlan hT) (toPlan hT₀) hfin)

end RotatingHalfDisks

section RotatingGeometry

private def v_ray (φ : ℝ) : R2 := u_theta (φ + π / 2)
private def sector (α β : ℝ) : Set R2 := {x | 0 < ⟪x, v_ray α⟫_ℝ ∧ ⟪x, v_ray β⟫_ℝ < 0}
private lemma measurableSet_sector (α β : ℝ) : MeasurableSet (sector α β) :=
  ((isOpen_lt continuous_const (by fun_prop : Continuous fun x : R2 ↦ ⟪x, v_ray α⟫_ℝ)).inter
    (isOpen_lt (by fun_prop : Continuous fun x : R2 ↦ ⟪x, v_ray β⟫_ℝ)
      continuous_const)).measurableSet
private lemma rotMap_v_ray (α φ : ℝ) : rotMap α (v_ray φ) = v_ray (α + φ) := by
  simpa [v_ray, add_assoc] using rotMap_u_theta α (φ + π / 2)
private lemma inner_v_ray (x : R2) (φ : ℝ) :
    ⟪x, v_ray φ⟫_ℝ = -x 0 * Real.sin φ + x 1 * Real.cos φ := by
  rw [v_ray, inner_u_theta, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
private lemma v_ray_add_pi_div_two (φ : ℝ) : v_ray (φ + π / 2) = -u_theta φ := by
  ext i; fin_cases i <;> simp [v_ray, u_theta, add_assoc, Real.cos_add_pi, Real.sin_add_pi]
private lemma v_ray_add_pi (φ : ℝ) : v_ray (φ + π) = -v_ray φ := by
  ext i; rw [v_ray, add_right_comm, u_theta, PiLp.neg_apply, v_ray, u_theta]; fin_cases i <;> simp
private lemma sector_measure_shift (α β φ : ℝ) :
    unitDiskUniformMeasure (sector (α + φ) (β + φ)) = unitDiskUniformMeasure (sector α β) := by
  have hpre : rotMap (-φ) ⁻¹' sector α β = sector (α + φ) (β + φ) := by
    ext x; have hinv (ψ : ℝ) : ⟪rotMap (-φ) x, v_ray ψ⟫_ℝ = ⟪x, v_ray (ψ + φ)⟫_ℝ := by
      have h0 : rotMap (-φ) (rotMap φ (v_ray ψ)) = v_ray ψ := by
        rw [← rotMap_add, neg_add_cancel]; ext i; fin_cases i <;> simp
      conv_lhs => rw [← h0, (rotMap (-φ)).inner_map_map, rotMap_v_ray, add_comm φ ψ]
    simp only [mem_preimage, sector, mem_ofPred_eq, hinv]
  rw [← hpre]; exact (measurePreserving_rotMap_unitDisk (-φ)).measure_preimage
    (measurableSet_sector α β).nullMeasurableSet
private lemma sector_measure_add {α γ β : ℝ} (hαγ : α < γ) (hγβ : γ < β) (hspan : β - α ≤ π / 2) :
    unitDiskUniformMeasure (sector α β) =
      unitDiskUniformMeasure (sector α γ) + unitDiskUniformMeasure (sector γ β) := by
  have hs {u v : ℝ} (h1 : u < v) (h2 : v - u ≤ π / 2) : 0 < Real.sin (v - u) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hba := hs (hαγ.trans hγβ) hspan; have hbg := hs hγβ (by linarith)
  have hga := hs hαγ (by linarith)
  have hinner (x : R2) : Real.sin (β - α) * ⟪x, v_ray γ⟫_ℝ =
      Real.sin (β - γ) * ⟪x, v_ray α⟫_ℝ + Real.sin (γ - α) * ⟪x, v_ray β⟫_ℝ := by
    have hcombo : Real.sin (β - α) • v_ray γ =
        Real.sin (β - γ) • v_ray α + Real.sin (γ - α) • v_ray β := by
      ext i; fin_cases i <;> simp [v_ray, u_theta, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, Real.sin_sub] <;> ring
    simpa only [inner_add_right, real_inner_smul_right] using congrArg (⟪x, ·⟫_ℝ) hcombo
  have hae : sector α β =ᵐ[unitDiskUniformMeasure] (sector α γ ∪ sector γ β : Set _) := by
    filter_upwards [ae_inner_ne_zero_of_ne_zero (u_theta_ne_zero (γ + π / 2))] with x hxg
    simp only [mem_union, sector, mem_ofPred_eq]
    exact ⟨fun ⟨ha, hb⟩ ↦ hxg.lt_or_gt.elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr ⟨h, hb⟩),
      fun h ↦ h.elim (fun ⟨ha, hg⟩ ↦ ⟨ha, by have := hinner x; nlinarith⟩)
        (fun ⟨hg, hb⟩ ↦ ⟨by have := hinner x; nlinarith, hb⟩)⟩
  rw [measure_congr hae, measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
    dsimp [sector] at h1 h2; exact absurd h1.2 (not_lt.2 h2.1.le)) (measurableSet_sector γ β)]
private lemma sector_pi_div_two : unitDiskUniformMeasure (sector 0 (π / 2)) = 4⁻¹ := by
  let S : Fin 4 → Set R2 := fun i ↦ sector ((i : ℕ) * (π / 2)) (((i : ℕ) + 1) * (π / 2))
  let Q : Fin 4 → Set R2 := ![{x | 0 < x 1 ∧ -x 0 < 0}, {x | 0 < -x 0 ∧ -x 1 < 0},
    {x | 0 < -x 1 ∧ x 0 < 0}, {x | 0 < x 0 ∧ x 1 < 0}]
  have hSQ (i : Fin 4) : S i = Q i := by
    fin_cases i <;> ext x <;> simp [S, Q, sector, inner_v_ray, Real.sin_add, Real.cos_add,
      show (1 + 1 : ℝ) * (π / 2) = π by ring, show (2 : ℝ) * (π / 2) = π by ring,
      show (2 + 1 : ℝ) * (π / 2) = π + π / 2 by ring,
      show (3 : ℝ) * (π / 2) = π + π / 2 by ring, show (3 + 1 : ℝ) * (π / 2) = 2 * π by ring]
  have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rw [hSQ] at h1 h2
      fin_cases i <;> fin_cases j <;> first | exact hij rfl | (dsimp [Q] at h1 h2; linarith)
  have huniv : (Set.univ : Set R2) =ᵐ[unitDiskUniformMeasure] ⋃ i : Fin 4, S i := by
    filter_upwards [ae_inner_ne_zero_of_ne_zero (u_theta_ne_zero 0),
      ae_inner_ne_zero_of_ne_zero (u_theta_ne_zero (π / 2))] with x hx0 hx1
    simp only [inner_u_theta, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_one, mul_zero, add_zero, zero_add] at hx0 hx1
    simp only [mem_univ, mem_iUnion, true_iff, hSQ]
    rcases hx0.lt_or_gt with h0 | h0 <;> rcases hx1.lt_or_gt with h1 | h1
    · exact ⟨2, by linarith, h0⟩
    · exact ⟨1, by linarith, by linarith⟩
    · exact ⟨3, h0, h1⟩
    · exact ⟨0, h1, by linarith⟩
  have hS (i : Fin 4) : unitDiskUniformMeasure (S i) = unitDiskUniformMeasure (sector 0 (π / 2)) :=
    by simpa [S, add_mul, add_comm] using sector_measure_shift 0 (π / 2) ((i : ℕ) * (π / 2))
  have hsum : (1 : ℝ≥0∞) = 4 * unitDiskUniformMeasure (sector 0 (π / 2)) := calc
    (1 : ℝ≥0∞) = unitDiskUniformMeasure Set.univ := measure_univ.symm
    _ = unitDiskUniformMeasure (⋃ i ∈ (Finset.univ : Finset (Fin 4)), S i) := by
        rw [measure_congr huniv]; simp
    _ = ∑ i : Fin 4, unitDiskUniformMeasure (S i) :=
        measure_biUnion_finset (fun _ _ _ _ hij ↦ hdisj hij) fun _ _ ↦ measurableSet_sector _ _
    _ = 4 * unitDiskUniformMeasure (sector 0 (π / 2)) := by simp [hS, Finset.sum_const]
  simpa [← mul_assoc, ENNReal.inv_mul_cancel] using (congrArg ((4 : ℝ≥0∞)⁻¹ * ·) hsum).symm
private lemma sector_measure_eq {θ : ℝ} (h0 : 0 ≤ θ) (hle : θ ≤ π / 2) :
    unitDiskUniformMeasure (sector 0 θ) = ENNReal.ofReal (θ / (2 * π)) := by
  let f : ℝ → ℝ := fun t ↦ (unitDiskUniformMeasure (sector 0 t)).toReal
  have hf0 : f 0 = 0 := by
    simp [f, show sector 0 0 = ∅ by ext x; exact ⟨fun h ↦ h.1.asymm h.2, False.elim⟩]
  have hf_pi2 : f (π / 2) = 1 / 4 := by simp [f, sector_pi_div_two]
  have hf_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ π / 2) :
      f (s + t) = f s + f t := by
    rcases hs.eq_or_lt with rfl | hs'; · simp [hf0]
    rcases ht.eq_or_lt with rfl | ht'; · simp [hf0]
    dsimp [f]; rw [sector_measure_add hs' (by linarith) (by linarith),
      show sector s (s + t) = sector (0 + s) (t + s) by ring_nf, sector_measure_shift 0 t s,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hf_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ π / 2) : f s ≤ f t := by
    have ha := hf_add hs (sub_nonneg.2 hst) (by linarith); rw [add_sub_cancel] at ha
    linarith [ENNReal.toReal_nonneg (a := unitDiskUniformMeasure (sector 0 (t - s)))]
  have hf_mul (t : ℝ) (ht : 0 ≤ t) : ∀ m : ℕ, (m : ℝ) * t ≤ π / 2 → f (m * t) = m * f t := by
    intro m hm; induction m with
    | zero => simp [hf0]
    | succ m ih =>
      have h1 : (m : ℝ) * t + t ≤ π / 2 := by push_cast at hm; linarith
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf_add (by positivity) ht h1,
        ih (by linarith)]; ring
  have hf_val : f θ = θ / (2 * π) := by
    rcases hle.eq_or_lt with rfl | hlt; · rw [hf_pi2]; field_simp; ring
    have hbound (n : ℕ) : |f θ - θ / (2 * π)| ≤ (π / 2 / (2 : ℝ) ^ n) / (2 * π) := by
      set δ := π / 2 / (2 : ℝ) ^ n; set k := Nat.floor (θ / δ); have hδ : 0 < δ := by positivity
      have hfl := Nat.floor_le (div_nonneg h0 hδ.le); have hfu := Nat.lt_floor_add_one (θ / δ)
      have hdn : ((2 ^ n : ℕ) : ℝ) * δ = π / 2 := by dsimp [δ]; push_cast; field_simp
      have hk_nat : k < 2 ^ n := by
        rw [← Nat.cast_lt (α := ℝ)]; push_cast
        exact hfl.trans_lt ((div_lt_iff₀ hδ).2 (hlt.trans_eq (by dsimp [δ]; field_simp)))
      have hbase : f δ = δ / (2 * π) := by
        have hp := hf_mul δ hδ.le (2 ^ n) hdn.le; rw [hdn, hf_pi2] at hp
        calc f δ = (1 / 4) / (2 ^ n : ℕ) := (eq_div_iff (by positivity)).2 (by linarith [hp])
          _ = δ / (2 * π) := by dsimp [δ]; push_cast; field_simp; ring
      have hθ_lo : (k : ℝ) * δ ≤ θ := (le_div_iff₀ hδ).1 hfl
      have hθ_hi : θ ≤ ((k + 1 : ℕ) : ℝ) * δ :=
        by rw [Nat.cast_add, Nat.cast_one]; exact ((div_lt_iff₀ hδ).1 hfu).le
      have hk1_le : ((k + 1 : ℕ) : ℝ) * δ ≤ π / 2 := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hk_nat : ((k + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℕ))
        hδ.le).trans_eq hdn
      have hf_lo := (hf_mul δ hδ.le k (hθ_lo.trans hle)).symm ▸ hf_mono (by positivity) hθ_lo hle
      have hf_hi := (hf_mono h0 hθ_hi hk1_le).trans_eq (hf_mul δ hδ.le (k + 1) hk1_le)
      rw [hbase] at hf_lo hf_hi; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hf_hi hθ_hi
      have h1 : (k : ℝ) * (δ / (2 * π)) ≤ θ / (2 * π) :=
        (div_le_div_of_nonneg_right hθ_lo (by positivity)).trans_eq' (by ring)
      have h2 : θ / (2 * π) ≤ (k : ℝ) * (δ / (2 * π)) + δ / (2 * π) :=
        (div_le_div_of_nonneg_right hθ_hi (by positivity)).trans_eq (by ring)
      rw [abs_sub_le_iff]; constructor <;> linarith
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto (by simpa [zero_div] using
      ((tendsto_const_nhds (x := π / 2)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).div_const (2 * π))
      (Eventually.of_forall hbound)))
  rw [← hf_val]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Exact closed-form `L²(μ)` squared distance between `T_rot a 0` and `T_rot a θ` for
`0 < θ ≤ π / 4`. -/
theorem lot_T_rot_zero_eq {a : ℝ} (_ha : 0 ≤ a) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π / 4) :
    lot unitDiskUniformMeasure (T_rot a 0) (T_rot a θ) = ENNReal.ofReal (4 * a ^ 2 *
      (Real.sin (θ / 2) ^ 2 * (1 - θ / π) + Real.cos (θ / 2) ^ 2 * (θ / π))) := by
  classical
  let W₁ := sector (π / 2) (π / 2 + θ); let W₂ := sector (3 * π / 2) (3 * π / 2 + θ)
  let W := W₁ ∪ W₂
  have hW_meas : MeasurableSet W := (measurableSet_sector _ _).union (measurableSet_sector _ _)
  have hW_sh (α : ℝ) : unitDiskUniformMeasure (sector α (α + θ)) = ENNReal.ofReal (θ / (2 * π)) :=
    by rw [show α = 0 + α by ring, show 0 + α + θ = θ + α by ring, sector_measure_shift 0 θ α]
       exact sector_measure_eq hθ0.le (by linarith [Real.pi_pos])
  have hW_disj : Disjoint W₁ W₂ := Set.disjoint_left.2 fun x hx1 hx2 ↦ by
    have h1 : 0 < -x 0 := by simpa [W₁, sector, inner_v_ray] using hx1.1
    have h2 : 0 < x 0 := by simpa [show 3 * π / 2 = π / 2 + π by ring,
      v_ray_add_pi, inner_neg_right, inner_v_ray] using hx2.1
    linarith
  have hW_m : unitDiskUniformMeasure W = ENNReal.ofReal (θ / π) := by
    rw [measure_union hW_disj (measurableSet_sector _ _), hW_sh _, hW_sh _,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h1θ : 0 ≤ 1 - θ / π := sub_nonneg.2 ((div_le_one Real.pi_pos).2 (by linarith [Real.pi_pos]))
  have hWc_m : unitDiskUniformMeasure Wᶜ = ENNReal.ofReal (1 - θ / π) := by
    rw [measure_compl hW_meas (measure_ne_top _ _), measure_univ, hW_m,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (by positivity)]
  have hnorm_formula (x : R2) (hx0 : x 0 ≠ 0) (hxθ : ⟪x, u_theta θ⟫_ℝ ≠ 0) :
      ‖T_rot a θ x - T_rot a 0 x‖ ^ 2 = if x ∈ W then
        4 * a ^ 2 * Real.cos (θ / 2) ^ 2 else 4 * a ^ 2 * Real.sin (θ / 2) ^ 2 := by
    let s₀ : ℝ := if 0 ≤ ⟪x, u_theta 0⟫_ℝ then 1 else -1
    let sθ : ℝ := if 0 ≤ ⟪x, u_theta θ⟫_ℝ then 1 else -1
    have hs_sq : s₀ ^ 2 = 1 ∧ sθ ^ 2 = 1 :=
      ⟨by dsimp [s₀]; split_ifs <;> norm_num, by dsimp [sθ]; split_ifs <;> norm_num⟩
    have hs_cases : sθ * s₀ = -1 ∨ sθ * s₀ = 1 := by dsimp [sθ, s₀]; split_ifs <;> norm_num
    have hsq : ‖T_rot a θ x - T_rot a 0 x‖ ^ 2 = 2 * a ^ 2 * (1 - sθ * s₀ * Real.cos θ) := by
      rw [show T_rot a θ x - T_rot a 0 x = (a * sθ) • u_theta θ - (a * s₀) • u_theta 0 from by
          simp only [T_rot, sθ, s₀]; abel,
        norm_sub_sq_real, norm_smul, norm_u_theta, mul_one, norm_smul, norm_u_theta, mul_one,
        real_inner_smul_left, real_inner_smul_right, inner_u_theta_self, sub_zero,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linear_combination a ^ 2 * hs_sq.2 + a ^ 2 * hs_sq.1
    have hmemW : x ∈ W ↔ sθ * s₀ = -1 := by
      have hv1 : ⟪x, v_ray (π / 2)⟫_ℝ = -x 0 := by simp [inner_v_ray]
      have hv2 : ⟪x, v_ray (π / 2 + θ)⟫_ℝ = -⟪x, u_theta θ⟫_ℝ := by
        rw [add_comm (π / 2) θ, v_ray_add_pi_div_two, inner_neg_right]
      have hv3 : ⟪x, v_ray (3 * π / 2)⟫_ℝ = x 0 := by
        rw [show 3 * π / 2 = π / 2 + π by ring, v_ray_add_pi, inner_neg_right, hv1, neg_neg]
      have hv4 : ⟪x, v_ray (3 * π / 2 + θ)⟫_ℝ = ⟪x, u_theta θ⟫_ℝ := by
        rw [show 3 * π / 2 + θ = (θ + π / 2) + π by ring, v_ray_add_pi, inner_neg_right,
          v_ray_add_pi_div_two, inner_neg_right, neg_neg]
      simp only [W, W₁, W₂, mem_union, sector, mem_ofPred_eq, hv1, hv2, hv3, hv4]
      rcases hx0.lt_or_gt with h0 | h0 <;> rcases hxθ.lt_or_gt with hθ | hθ <;>
        simp [sθ, s₀, inner_u_theta_zero, h0, hθ, h0.le, hθ.le, not_le.2, h0.asymm, hθ.asymm] <;>
        norm_num
    have hc2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hc2
    rw [hsq]; split_ifs with hxW
    · rw [hmemW.1 hxW]; linear_combination 2 * a ^ 2 * hc2
    · rw [hs_cases.resolve_left (mt hmemW.2 hxW)]
      linear_combination -2 * a ^ 2 * hc2 - 4 * a ^ 2 * Real.sin_sq_add_cos_sq (θ / 2)
  rw [lot_eq_lintegral_enorm_sub_sq, ← lintegral_add_compl _ hW_meas]
  have hae : ∀ᵐ x ∂unitDiskUniformMeasure, x 0 ≠ 0 ∧ ⟪x, u_theta θ⟫_ℝ ≠ 0 :=
    ((ae_inner_ne_zero_of_ne_zero (u_theta_ne_zero 0)).mono fun _ hx ↦ by
      rwa [← inner_u_theta_zero]).and (ae_inner_ne_zero_of_ne_zero (u_theta_ne_zero θ))
  have hset (S : Set R2) (hS : MeasurableSet S) (c : ℝ)
      (hc : ∀ᵐ x ∂unitDiskUniformMeasure, x ∈ S → ‖T_rot a θ x - T_rot a 0 x‖ ^ 2 = c) :
      ∫⁻ x in S, ‖T_rot a θ x - T_rot a 0 x‖ₑ ^ (2 : ℝ) ∂unitDiskUniformMeasure =
        ENNReal.ofReal c * unitDiskUniformMeasure S := by
    rw [← setLIntegral_const, ← lintegral_indicator hS, ← lintegral_indicator hS]
    refine lintegral_congr_ae (hc.mono fun x hx ↦ ?_); by_cases hxS : x ∈ S
    · simp only [indicator_of_mem hxS, ← ofReal_norm, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _), hx hxS]
    · simp [hxS]
  rw [hset W hW_meas (4 * a ^ 2 * Real.cos (θ / 2) ^ 2)
      (hae.mono fun x ⟨h0, hθ⟩ hw ↦ by simp [hnorm_formula x h0 hθ, hw]),
    hset Wᶜ hW_meas.compl (4 * a ^ 2 * Real.sin (θ / 2) ^ 2)
      (hae.mono fun x ⟨h0, hθ⟩ (hw : x ∉ W) ↦ by simp [hnorm_formula x h0 hθ, hw]),
    hW_m, hWc_m, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) h1θ)]; congr 1; ring

/-- Quantitative two-sided linear bounds for `lot μ (T_rot a 0) (T_rot a θ)` on `(0, π / 4]`. -/
theorem lot_T_rot_zero_bounds {a : ℝ} (ha : 0 < a) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π / 4) :
    ENNReal.ofReal ((2 * a ^ 2 / π) * θ) ≤ lot unitDiskUniformMeasure (T_rot a 0) (T_rot a θ) ∧
      lot unitDiskUniformMeasure (T_rot a 0) (T_rot a θ) ≤ ENNReal.ofReal (8 * a ^ 2 * θ) := by
  rw [lot_T_rot_zero_eq ha.le hθ0 hθpi]
  have hcos : 1 / 2 ≤ Real.cos (θ / 2) ^ 2 := by
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos] : θ / 2 ≤ π / 4); rw [Real.cos_pi_div_four] at hle
    nlinarith [pow_le_pow_left₀ (by positivity) hle 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin : Real.sin (θ / 2) ^ 2 ≤ θ := by
    have h : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    nlinarith [Real.pi_lt_four]
  have h1θ : 0 ≤ 1 - θ / π := sub_nonneg.2 ((div_le_one Real.pi_pos).2 (by linarith [Real.pi_pos]))
  have hθpi1 : θ / π ≤ θ := div_le_self hθ0.le (by linarith [Real.pi_gt_three])
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · have : (1 / 2 : ℝ) * (θ / π) ≤
        Real.sin (θ / 2) ^ 2 * (1 - θ / π) + Real.cos (θ / 2) ^ 2 * (θ / π) := by
      nlinarith [sq_nonneg (Real.sin (θ / 2)), div_pos hθ0 Real.pi_pos]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left this (by positivity))
  · have : Real.sin (θ / 2) ^ 2 * (1 - θ / π) + Real.cos (θ / 2) ^ 2 * (θ / π) ≤ 2 * θ := by
      nlinarith [sq_nonneg (Real.sin (θ / 2)), Real.cos_sq_le_one (θ / 2),
        sq_nonneg (Real.cos (θ / 2)), div_nonneg hθ0.le Real.pi_pos.le]
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)

private lemma norm_rotMap_sub_le (θ : ℝ) (y : R2) : ‖rotMap θ y - y‖ ≤ |θ| * ‖y‖ := by
  have hinner : ⟪rotMap θ y, y⟫_ℝ = Real.cos θ * ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, rotMap_apply,
      EuclideanSpace.real_norm_sq_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_trivial, Fin.isValue]; ring
  have hsub : ‖rotMap θ y - y‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, hinner]
    have hc2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hc2
    linear_combination -2 * ‖y‖ ^ 2 * hc2 - 4 * ‖y‖ ^ 2 * Real.sin_sq_add_cos_sq (θ / 2)
  have hsq : ‖rotMap θ y - y‖ ^ 2 ≤ (|θ| * ‖y‖) ^ 2 := by
    have hs : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc ‖rotMap θ y - y‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 * ‖y‖ ^ 2 := hsub
      _ ≤ 4 * (θ / 2) ^ 2 * ‖y‖ ^ 2 := by gcongr
      _ = (|θ| * ‖y‖) ^ 2 := by rw [mul_pow, sq_abs]; ring
  exact le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg _) (norm_nonneg _))

/-- Quadratic Wasserstein upper bound `W₂²(ν_θ, ν₀) ≤ (a + 1)² θ²` (Lemma 5, part 2). -/
theorem wassersteinEDist_sq_ν_rot_le {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) :
    wassersteinEDist 2 (ν_rot a θ) (ν_rot a 0) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((a + 1) ^ 2 * θ ^ 2) := by
  have hw := (wassersteinEDist_sq_le_lvalid (ν_rot a 0) (ν_rot a 0)
    (rotMap θ).continuous.measurable).trans
    (lvalid_le_lintegral (T := id) (isValidTransportMap_iff.2 ⟨measurable_id, Measure.map_id⟩))
  rw [← ν_rot_eq_map_rotMap a θ] at hw
  have hae : ∀ᵐ y ∂(ν_rot a 0), ‖y‖ ≤ a + 1 := by
    rw [ν_rot, ae_map_iff (p := fun y : R2 ↦ ‖y‖ ≤ a + 1) (measurable_T_rot a 0).aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet]
    exact (ae_norm_T_rot_le a 0).mono fun _ hx ↦ by rwa [abs_of_nonneg ha, add_comm] at hx
  refine hw.trans ?_
  calc ∫⁻ y, edist (rotMap θ y) (id y) ^ (2 : ℝ) ∂(ν_rot a 0)
      ≤ ∫⁻ _, ENNReal.ofReal ((a + 1) ^ 2 * θ ^ 2) ∂(ν_rot a 0) := by
        refine lintegral_mono_ae (hae.mono fun y hy ↦ ?_)
        rw [id_eq, eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_rotMap_sub_le θ y) 2).trans_eq
          (by rw [mul_pow, sq_abs, mul_comm])).trans (by gcongr)
    _ = ENNReal.ofReal ((a + 1) ^ 2 * θ ^ 2) := by simp

private def halfDiskPos (a : ℝ) : Set R2 := {y | ‖y - a • u_theta 0‖ < 1 ∧ a < y 0}
private def halfDiskNeg (a : ℝ) : Set R2 := {y | ‖y + a • u_theta 0‖ < 1 ∧ y 0 < -a}
private def omegaZero (a : ℝ) : Set R2 := halfDiskPos a ∪ halfDiskNeg a
private def omegaTheta (a θ : ℝ) : Set R2 := rotMap (-θ) ⁻¹' omegaZero a
private lemma isOpen_halfDiskPos (a : ℝ) : IsOpen (halfDiskPos a) :=
  (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun y : R2 ↦ y 0))
private lemma isOpen_halfDiskNeg (a : ℝ) : IsOpen (halfDiskNeg a) :=
  (isOpen_lt (continuous_id.add continuous_const).norm continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous fun y : R2 ↦ y 0) continuous_const)
private lemma isOpen_omegaZero (a : ℝ) : IsOpen (omegaZero a) :=
  (isOpen_halfDiskPos a).union (isOpen_halfDiskNeg a)
private lemma isOpen_omegaTheta (a θ : ℝ) : IsOpen (omegaTheta a θ) :=
  (isOpen_omegaZero a).preimage (rotMap (-θ)).continuous
private lemma ν_rot_zero_eq_withDensity {a : ℝ} (ha : 0 ≤ a) : ν_rot a 0 =
    (volume : Measure R2).withDensity ((omegaZero a).indicator fun _ ↦ (ENNReal.ofReal π)⁻¹) := by
  have hnull0 : (volume : Measure R2) {x | x 0 = 0} = 0 := by
    simpa [inner_u_theta_zero] using volume_inner_eq_zero (u_theta_ne_zero 0)
  have hvol_ball : (volume : Measure R2) (Metric.ball 0 1) = ENNReal.ofReal π := by
    rw [EuclideanSpace.volume_ball_fin_two]; simp
  ext S hS; rw [ν_rot, Measure.map_apply (measurable_T_rot a 0) hS, unitDiskUniformMeasure_eq,
    smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_T_rot a 0 hS), hvol_ball,
    withDensity_apply _ hS, ← lintegral_indicator hS, Set.indicator_indicator,
    lintegral_indicator (hS.inter (isOpen_omegaZero a).measurableSet), lintegral_const,
    Measure.restrict_apply_univ]
  congr 1; let Bp := Metric.ball (0 : R2) 1 ∩ {x | 0 < x 0}
  let Bn := Metric.ball (0 : R2) 1 ∩ {x | x 0 < 0}
  have hu00 : (u_theta 0) 0 = 1 := by simp [u_theta_zero]
  have hp : T_rot a 0 ⁻¹' S ∩ Bp = (fun x ↦ a • u_theta 0 + x) ⁻¹' (S ∩ halfDiskPos a) := by
    ext x; simp only [mem_inter_iff, mem_preimage, Bp, mem_ball_zero_iff, mem_ofPred_eq,
      halfDiskPos, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu00, mul_one]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by simpa [T_rot, h3.le, add_comm] using h1,
        by simpa [add_sub_cancel_left] using h2, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ have hx0 : 0 < x 0 := by linarith
        ⟨by simpa [T_rot, hx0.le, add_comm] using h1, by simpa [add_sub_cancel_left] using h2, hx0⟩⟩
  have hn : T_rot a 0 ⁻¹' S ∩ Bn = (fun x ↦ (-a) • u_theta 0 + x) ⁻¹' (S ∩ halfDiskNeg a) := by
    ext x; simp only [mem_inter_iff, mem_preimage, Bn, mem_ball_zero_iff, mem_ofPred_eq,
      halfDiskNeg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu00, mul_one]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by simpa [T_rot, not_le.2 h3, neg_smul, add_comm] using h1,
        by simpa [neg_smul, add_assoc] using h2, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ have hx0 : x 0 < 0 := by linarith
        ⟨by simpa [T_rot, not_le.2 hx0, neg_smul, add_comm] using h1,
          by simpa [neg_smul, add_assoc] using h2, hx0⟩⟩
  have hB_ae : (T_rot a 0 ⁻¹' S ∩ Metric.ball 0 1 : Set _) =ᵐ[volume]
      ((T_rot a 0 ⁻¹' S ∩ Bp) ∪ (T_rot a 0 ⁻¹' S ∩ Bn)) :=
    (ae_iff.2 (by simpa using hnull0)).mono fun x (hx0 : x 0 ≠ 0) ↦ by
      rcases lt_or_gt_of_ne hx0 with h | h <;> simp [Bp, Bn, h, h.not_gt]
  rw [measure_congr hB_ae, measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      dsimp [Bp] at h1; dsimp [Bn] at h2; exact lt_asymm h1.2.2 h2.2.2)
      ((measurable_T_rot a 0 hS).inter (measurableSet_ball.inter (isOpen_lt
        (by fun_prop : Continuous fun x : R2 ↦ x 0) continuous_const).measurableSet)),
    hp, hn, measure_preimage_add, measure_preimage_add, ← measure_union
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        dsimp [halfDiskPos] at h1; dsimp [halfDiskNeg] at h2
        have : a < _ := h1.2.2; have : _ < -a := h2.2.2; linarith)
      (hS.inter (isOpen_halfDiskNeg a).measurableSet)]
  congr 1; ext y; simp [omegaZero, and_or_left]
private lemma ν_rot_eq_withDensity {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) : ν_rot a θ =
    (volume : Measure R2).withDensity
      ((omegaTheta a θ).indicator fun _ ↦ (ENNReal.ofReal π)⁻¹) := by
  ext S hS; have hm : Measurable (rotMap θ) := (rotMap θ).continuous.measurable
  have hpre : rotMap θ ⁻¹' (S ∩ omegaTheta a θ) = (rotMap θ ⁻¹' S) ∩ omegaZero a := by
    ext x; simp only [mem_preimage, mem_inter_iff, omegaTheta, ← rotMap_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
  rw [ν_rot_eq_map_rotMap a θ, Measure.map_apply hm hS, ν_rot_zero_eq_withDensity ha,
    withDensity_apply _ (hm hS), withDensity_apply _ hS]
  simp only [← lintegral_indicator (hm hS), ← lintegral_indicator hS, Set.indicator_indicator]
  rw [lintegral_indicator ((hm hS).inter (isOpen_omegaZero a).measurableSet),
    lintegral_indicator (hS.inter (isOpen_omegaTheta a θ).measurableSet), lintegral_const,
    lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← hpre,
    (rotMap θ).measurePreserving.measure_preimage
      (hS.inter (isOpen_omegaTheta a θ).measurableSet).nullMeasurableSet]
private lemma halfDiskPos_diff_volume_le {a θ : ℝ} (ha : 1 < a) (hθ0 : 0 < θ)
    (hbig : (a + 1) * θ < 1) : (volume : Measure R2).real (halfDiskPos a \ omegaTheta a θ) ≤
      2 * (π + 1) * ((a + 1) * θ) := by
  set r := (a + 1) * θ; have hr0 : 0 < r := mul_pos (by linarith) hθ0
  let A := Metric.ball (a • u_theta 0) 1 \ Metric.ball (a • u_theta 0) (1 - r)
  let B := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
    Set.Icc (fun i : Fin 2 ↦ if i = 0 then a else -1) (fun i : Fin 2 ↦ if i = 0 then a + r else 1)
  have hcover : halfDiskPos a \ omegaTheta a θ ⊆ A ∪ B := by
    rintro y ⟨⟨hyb, hy0⟩, hyθ⟩
    have hy_norm : ‖y‖ < a + 1 := by
      have : ‖a • u_theta 0‖ = a := by simp [norm_smul, abs_of_pos (by linarith : 0 < a)]
      linarith [norm_le_norm_sub_add y (a • u_theta 0)]
    set z := rotMap (-θ) y
    have hzy : ‖z - y‖ < r := by
      have h1 := norm_rotMap_sub_le (-θ) y; rw [abs_neg, abs_of_pos hθ0] at h1
      exact h1.trans_lt (by dsimp [r]; nlinarith)
    have hz_not : z ∉ halfDiskPos a := fun hz ↦ hyθ (Or.inl hz)
    simp only [halfDiskPos, mem_ofPred_eq, not_and, not_lt] at hz_not
    by_cases hball : 1 ≤ ‖z - a • u_theta 0‖
    · refine Or.inl ⟨by rw [mem_ball_iff_norm]; exact hyb, ?_⟩
      rw [mem_ball_iff_norm, not_lt]
      linarith [norm_sub_le_norm_sub_add_norm_sub z y (a • u_theta 0)]
    · push Not at hball; have hz0 := hz_not hball
      have h1 : |y 1| ≤ ‖y - a • u_theta 0‖ := by
        simpa [u_theta_zero] using PiLp.norm_apply_le (y - a • u_theta 0) 1
      have h0 : |z 0 - y 0| ≤ ‖z - y‖ := PiLp.norm_apply_le (z - y) 0
      refine Or.inr ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
        first | exact hy0.le | exact (abs_le.1 (h1.trans hyb.le)).1 |
          (change y 0 ≤ a + r; linarith [(abs_le.1 (h0.trans hzy.le)).1]) |
          exact (abs_le.1 (h1.trans hyb.le)).2
  have hA_vol : (volume : Measure R2).real A ≤ 2 * π * r := by
    have hsub := Metric.ball_subset_ball (x := a • u_theta 0) (show 1 - r ≤ 1 by linarith)
    rw [Measure.real_def, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
      EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le, show 0 ≤ 1 - r by linarith]; nlinarith [Real.pi_pos, sq_nonneg r]
  have hB_meas : (volume : Measure R2) B = ENNReal.ofReal r * ENNReal.ofReal 2 := by
    rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, add_sub_cancel_left]; norm_num
  have hfinA : (volume : Measure R2) A ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  have hfinB : (volume : Measure R2) B ≠ ∞ :=
    hB_meas ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hB_vol : (volume : Measure R2).real B = 2 * r := by
    simp [Measure.real_def, hB_meas, hr0.le]; ring
  calc (volume : Measure R2).real (halfDiskPos a \ omegaTheta a θ) ≤ volume.real (A ∪ B) :=
        measureReal_mono hcover (measure_union_lt_top hfinA.lt_top hfinB.lt_top).ne
    _ ≤ volume.real A + volume.real B := measureReal_union_le A B
    _ ≤ 2 * (π + 1) * r := by linarith

/-- Hellinger squared-distance upper bound `H²(ν_θ, ν₀) ≤ C_H θ` (Lemma 5, part 3). -/
theorem hellingerSqDist_ν_rot_le {a : ℝ} (ha : 1 < a) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π / 4) :
    hellingerSqDist (ν_rot a θ) (ν_rot a 0) ≤ (4 * (π + 1) * (a + 1) / π) * θ := by
  by_cases hbig : 1 ≤ (a + 1) * θ
  · have hH1 : hellingerSqDist (ν_rot a θ) (ν_rot a 0) ≤ 1 := by
      rw [hellingerSqDist_def]; linarith [hellingerAffinity_nonneg (ν_rot a θ) (ν_rot a 0)]
    have hc : 1 ≤ 4 * (π + 1) / π := (one_le_div Real.pi_pos).2 (by linarith [Real.pi_pos])
    calc hellingerSqDist (ν_rot a θ) (ν_rot a 0) ≤ 1 * ((a + 1) * θ) := by linarith
      _ ≤ (4 * (π + 1) / π) * ((a + 1) * θ) := by gcongr
      _ = _ := by ring
  push Not at hbig
  have hν₀_eq := ν_rot_zero_eq_withDensity (by linarith : 0 ≤ a)
  have hνθ_eq := ν_rot_eq_withDensity (by linarith : 0 ≤ a) θ
  have hrn₀ := hν₀_eq ▸ Measure.rnDeriv_withDensity volume
    (measurable_const.indicator (isOpen_omegaZero a).measurableSet)
  have hrnθ := hνθ_eq ▸ Measure.rnDeriv_withDensity volume
    (measurable_const.indicator (isOpen_omegaTheta a θ).measurableSet)
  have hfin_o : (volume : Measure R2) (omegaZero a) ≠ ∞ := by
    have hsub : omegaZero a ⊆ Metric.ball (a • u_theta 0) 1 ∪ Metric.ball ((-a) • u_theta 0) 1 := by
      rintro y (⟨hy, _⟩ | ⟨hy, _⟩); · exact Or.inl hy
      · exact Or.inr (by rwa [mem_ball_iff_norm, neg_smul, sub_neg_eq_add])
    exact ne_top_of_le_ne_top (measure_union_lt_top measure_ball_lt_top measure_ball_lt_top).ne
      (measure_mono hsub)
  have hae : (fun y ↦ √(((ν_rot a θ).rnDeriv volume y).toReal *
        ((ν_rot a 0).rnDeriv volume y).toReal)) =ᵐ[volume]
      (omegaZero a ∩ omegaTheta a θ).indicator fun _ ↦ π⁻¹ := by
    filter_upwards [hrnθ, hrn₀] with y hyθ hy₀; rw [hyθ, hy₀]
    have hpi : ((ENNReal.ofReal π)⁻¹).toReal = π⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]
    by_cases h0 : y ∈ omegaZero a <;> by_cases hθ : y ∈ omegaTheta a θ <;>
      simp [h0, hθ, hpi, Real.sqrt_mul_self (inv_nonneg.2 Real.pi_pos.le)]
  have haff_eq : hellingerAffinity (ν_rot a θ) (ν_rot a 0) =
      π⁻¹ * volume.real (omegaZero a ∩ omegaTheta a θ) := by
    rw [hellingerAffinity_eq_integral_of_ac (hνθ_eq ▸ withDensity_absolutelyContinuous _ _)
        (hν₀_eq ▸ withDensity_absolutelyContinuous _ _), integral_congr_ae hae, integral_indicator
        ((isOpen_omegaZero a).measurableSet.inter (isOpen_omegaTheta a θ).measurableSet),
      setIntegral_const, smul_eq_mul, mul_comm]
  have h1_eq : (1 : ℝ) = π⁻¹ * volume.real (omegaZero a) := by
    have hu := congrArg ENNReal.toReal (show ν_rot a 0 Set.univ = 1 from measure_univ)
    rw [hν₀_eq, withDensity_apply _ MeasurableSet.univ, ← lintegral_indicator MeasurableSet.univ,
      indicator_univ, lintegral_indicator (isOpen_omegaZero a).measurableSet, lintegral_const,
      Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_one] at hu
    simpa [Measure.real_def] using hu.symm
  have hsdiff := measureReal_sdiff_add_inter (μ := (volume : Measure R2))
    (s := omegaZero a) (isOpen_omegaTheta a θ).measurableSet hfin_o
  have hneg_eq : (volume : Measure R2) (halfDiskNeg a \ omegaTheta a θ) =
      volume (halfDiskPos a \ omegaTheta a θ) := by
    let negIso : R2 ≃ₗᵢ[ℝ] R2 := LinearIsometryEquiv.neg ℝ
    have hnp (z : R2) : -z ∈ halfDiskPos a ↔ z ∈ halfDiskNeg a := by
      have hn : ‖-z - a • u_theta 0‖ = ‖z + a • u_theta 0‖ := by
        rw [sub_eq_add_neg, ← neg_add, norm_neg]
      simp [halfDiskPos, halfDiskNeg, hn, lt_neg]
    have hpre : negIso ⁻¹' (halfDiskPos a \ omegaTheta a θ) = halfDiskNeg a \ omegaTheta a θ := by
      ext y; have hmem (z : R2) : -z ∈ omegaZero a ↔ z ∈ omegaZero a := by
        have hnn : -z ∈ halfDiskNeg a ↔ z ∈ halfDiskPos a := by simpa using (hnp (-z)).symm
        simp only [omegaZero, mem_union, hnp, hnn, or_comm]
      change (-y ∈ halfDiskPos a ∧ rotMap (-θ) (-y) ∉ omegaZero a) ↔
        y ∈ halfDiskNeg a ∧ rotMap (-θ) y ∉ omegaZero a
      rw [hnp, map_neg (rotMap (-θ)) y, hmem]
    rw [← hpre]; exact negIso.measurePreserving.measure_preimage
      ((isOpen_halfDiskPos a).measurableSet.diff
        (isOpen_omegaTheta a θ).measurableSet).nullMeasurableSet
  have htot_vol : (volume : Measure R2).real (omegaZero a \ omegaTheta a θ) ≤
      4 * (π + 1) * ((a + 1) * θ) := by
    have hsub : omegaZero a \ omegaTheta a θ ⊆
        (halfDiskPos a \ omegaTheta a θ) ∪ (halfDiskNeg a \ omegaTheta a θ) := by
      rintro y ⟨hy1 | hy1, hy2⟩ <;> [exact Or.inl ⟨hy1, hy2⟩; exact Or.inr ⟨hy1, hy2⟩]
    have hfinP : (volume : Measure R2) (halfDiskPos a \ omegaTheta a θ) ≠ ∞ :=
      ne_top_of_le_ne_top hfin_o (measure_mono (sdiff_subset.trans subset_union_left))
    calc (volume : Measure R2).real (omegaZero a \ omegaTheta a θ)
        ≤ volume.real ((halfDiskPos a \ omegaTheta a θ) ∪ (halfDiskNeg a \ omegaTheta a θ)) :=
          measureReal_mono hsub (measure_union_lt_top hfinP.lt_top (hneg_eq ▸ hfinP).lt_top).ne
      _ ≤ volume.real (halfDiskPos a \ omegaTheta a θ) +
            volume.real (halfDiskNeg a \ omegaTheta a θ) := measureReal_union_le _ _
      _ = 2 * volume.real (halfDiskPos a \ omegaTheta a θ) := by
          simp_rw [Measure.real_def, hneg_eq]; ring
      _ ≤ 4 * (π + 1) * ((a + 1) * θ) := by linarith [halfDiskPos_diff_volume_le ha hθ0 hbig]
  rw [hellingerSqDist_def, haff_eq,
    show (1 : ℝ) - π⁻¹ * volume.real (omegaZero a ∩ omegaTheta a θ) =
      π⁻¹ * volume.real (omegaZero a \ omegaTheta a θ) by rw [h1_eq, ← hsdiff]; ring]
  exact (mul_le_mul_of_nonneg_left htot_vol (by positivity)).trans_eq (by ring)

/-- Bundled statement of Lemma 5 (`lem:rotating-geometry`). -/
theorem rotating_geometry_lemma5 {a : ℝ} (ha : 1 < a) :
    ∃ c_map C_map C_w2 C_H : ℝ, 0 < c_map ∧ c_map ≤ C_map ∧ 0 < C_w2 ∧ 0 < C_H ∧
      ∀ θ ∈ Set.Ioc 0 (π / 4),
        ENNReal.ofReal (c_map * θ) ≤ lot unitDiskUniformMeasure (T_rot a 0) (T_rot a θ) ∧
        lot unitDiskUniformMeasure (T_rot a 0) (T_rot a θ) ≤ ENNReal.ofReal (C_map * θ) ∧
        wassersteinEDist 2 (ν_rot a θ) (ν_rot a 0) ^ (2 : ℝ) ≤ ENNReal.ofReal (C_w2 * θ ^ 2) ∧
        hellingerSqDist (ν_rot a θ) (ν_rot a 0) ≤ C_H * θ := by
  have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  refine ⟨2 * a ^ 2 / π, 8 * a ^ 2, (a + 1) ^ 2, 4 * (π + 1) * (a + 1) / π, by positivity,
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hpi).trans (by nlinarith),
    by positivity, by positivity, fun θ ⟨hθ0, hθpi⟩ ↦
      ⟨(lot_T_rot_zero_bounds (by linarith) hθ0 hθpi).1,
       (lot_T_rot_zero_bounds (by linarith) hθ0 hθpi).2,
       wassersteinEDist_sq_ν_rot_le (by linarith) θ, hellingerSqDist_ν_rot_le ha hθ0 hθpi⟩⟩

end RotatingGeometry

section PolynomialSeparationTheorem

private lemma hellingerAffinity_iidSampleMeasure {α : Type*} [MeasurableSpace α] (n : ℕ)
    (ν₀ ν₁ : Measure α) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    hellingerAffinity (iidSampleMeasure n ν₀) (iidSampleMeasure n ν₁) =
      hellingerAffinity ν₀ ν₁ ^ n := by
  let ξ := ν₀ + ν₁; let Ξ := Measure.pi fun _ : Fin n ↦ ξ
  have h0ξ : ν₀ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν₁
  have h1ξ : ν₁ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' ν₀
  have hpi (P : Measure α) [IsProbabilityMeasure P] (hP : P ≪ ξ) :
      iidSampleMeasure n P = Ξ.withDensity fun y ↦ ∏ i : Fin n, P.rnDeriv ξ (y i) := by
    have hwd := (Measure.withDensity_rnDeriv_eq P ξ hP).symm
    have (_ : Fin n) : SigmaFinite (ξ.withDensity (P.rnDeriv ξ)) := hwd ▸ inferInstance
    rw [iidSampleMeasure_def, show (fun _ : Fin n ↦ P) = _ from funext fun _ ↦ hwd]
    exact TauCeti.pi_withDensity _ fun _ ↦ Measure.measurable_rnDeriv P ξ
  have hrn (P : Measure α) [IsProbabilityMeasure P] (hP : P ≪ ξ) :
      (iidSampleMeasure n P).rnDeriv Ξ =ᵐ[Ξ] fun y ↦ ∏ i : Fin n, P.rnDeriv ξ (y i) :=
    (hpi P hP).symm ▸ Measure.rnDeriv_withDensity _ (Finset.measurable_prod Finset.univ fun i _ ↦
      (Measure.measurable_rnDeriv P ξ).comp (measurable_pi_apply i))
  have hcongr : (fun y : Fin n → α ↦ √(((iidSampleMeasure n ν₀).rnDeriv Ξ y).toReal *
        ((iidSampleMeasure n ν₁).rnDeriv Ξ y).toReal)) =ᵐ[Ξ]
      fun y ↦ ∏ i : Fin n, √((ν₀.rnDeriv ξ (y i)).toReal * (ν₁.rnDeriv ξ (y i)).toReal) := by
    filter_upwards [hrn ν₀ h0ξ, hrn ν₁ h1ξ] with y hy₀ hy₁
    rw [hy₀, hy₁, ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rw [hellingerAffinity_eq_integral_of_ac (hpi ν₀ h0ξ ▸ withDensity_absolutelyContinuous _ _)
      (hpi ν₁ h1ξ ▸ withDensity_absolutelyContinuous _ _), integral_congr_ae hcongr]
  dsimp only [Ξ]; rw [MeasureTheory.integral_fintype_prod_eq_pow (fun x ↦
    √((ν₀.rnDeriv ξ x).toReal * (ν₁.rnDeriv ξ x).toReal)), Fintype.card_fin,
    ← hellingerAffinity_eq_integral_of_ac h0ξ h1ξ]

/-- Le Cam lower bound on `minimaxTestingError` from Hellinger affinity. -/
theorem le_minimaxTestingError_of_hellingerAffinity {α : Type*} [MeasurableSpace α]
    {n : ℕ} {ν₀ ν₁ : Measure α} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ hellingerAffinity ν₀ ν₁ ^ n) :
    ENNReal.ofReal ((1 - √(1 - ρ ^ 2)) / 2) ≤ minimaxTestingError n ν₀ ν₁ := by
  let P₀ := iidSampleMeasure n ν₀; let P₁ := iidSampleMeasure n ν₁
  have htv : tvStat P₀ P₁ ≤ √(1 - ρ ^ 2) :=
    (tvStat_le_sqrt_one_sub_sq_hellingerAffinity P₀ P₁).trans (Real.sqrt_le_sqrt <| by
      linarith [pow_le_pow_left₀ hρ0
        (hρ.trans_eq (hellingerAffinity_iidSampleMeasure n ν₀ ν₁).symm) 2])
  refine le_minimaxTestingError fun ψ hψ ↦ ?_
  let A : Set (Fin n → α) := {y | ψ y ≠ 0}
  have hA : MeasurableSet A := (hψ (measurableSet_singleton 0)).compl
  have hdiv_ne : etvDist P₁ P₀ / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top P₁ P₀) (by norm_num)
  have htv_event : P₁ A ≤ P₀ A + etvDist P₁ P₀ / 2 := (etvDist_le_two_mul_iff (by simp)).mp
    (by rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]) A hA
  have htv_real : P₁.real A ≤ P₀.real A + tvStat P₀ P₁ := by
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top P₀ A, hdiv_ne⟩) htv_event
    rw [ENNReal.toReal_add (measure_ne_top P₀ A) hdiv_ne, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      etvDist_comm] at hr; simpa only [tvStat_def, tvDist, Measure.real_def] using hr
  have hle1 : P₁.real Aᶜ ≤ P₁.real {y | ψ y ≠ 1} := measureReal_mono fun y hy ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_not, A] at hy ⊢; simp [hy]
  have h1c : P₁.real Aᶜ = 1 - P₁.real A := probReal_compl_eq_one_sub hA
  have hmax : (1 - √(1 - ρ ^ 2)) / 2 ≤ max (P₀.real A) (P₁.real {y | ψ y ≠ 1}) := by
    linarith [le_max_left (P₀.real A) (P₁.real {y | ψ y ≠ 1}),
      le_max_right (P₀.real A) (P₁.real {y | ψ y ≠ 1})]
  refine (ENNReal.ofReal_le_ofReal hmax).trans ?_; rw [ENNReal.ofReal_max, Measure.real_def,
    Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Distinctness of `ν_rot 2 θ` and `ν_rot 2 0` for `θ ∈ Ioc 0 (π / 4)`. -/
theorem ν_rot_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π / 4) : ν_rot 2 θ ≠ ν_rot 2 0 := by
  let p : R2 := !₂[2 + Real.sin θ / 4, -1 / 2]
  let U : Set R2 := halfDiskPos 2 ∩ {y | (rotMap (-θ) y) 0 ∈ Set.Ioo (-2 : ℝ) 2}
  have hU_open : IsOpen U := (isOpen_halfDiskPos 2).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : R2 ↦ (rotMap (-θ) y) 0))
  have hsin0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin1 := Real.sin_le_one θ; have hcos_hi := Real.cos_le_one θ
  have hcos_lo : 1 / 2 < Real.cos θ := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθpi
    rw [Real.cos_pi_div_four] at h1
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpU : p ∈ U := ⟨⟨lt_of_pow_lt_pow_left₀ 2 zero_le_one <| by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, u_theta_zero, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]; nlinarith [sq_nonneg (Real.sin θ)],
    by simp [p]; linarith⟩, by
    have hq0 : (rotMap (-θ) p) 0 = 2 * Real.cos θ - Real.sin θ * (2 - Real.cos θ) / 4 := by
      simp [rotMap_apply, p, Real.cos_neg, Real.sin_neg]; ring
    change _ ∈ Set.Ioo _ _; rw [hq0, Set.mem_Ioo]; constructor <;> nlinarith⟩
  have hν₀_pos : 0 < ν_rot 2 0 U := by
    have hind : ∫⁻ y in U, (omegaZero 2).indicator (fun _ ↦ (ENNReal.ofReal π)⁻¹) y ∂volume =
        ∫⁻ _ in U, (ENNReal.ofReal π)⁻¹ ∂volume :=
      setLIntegral_congr_fun hU_open.measurableSet fun y hy ↦ by simp [omegaZero, hy.1]
    rw [ν_rot_zero_eq_withDensity (by norm_num), withDensity_apply _ hU_open.measurableSet, hind,
      setLIntegral_const]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (hU_open.measure_pos volume ⟨p, hpU⟩).ne'
  have hνθ_zero : ν_rot 2 θ U = 0 := by
    have hind : ∫⁻ y in U, (omegaTheta 2 θ).indicator (fun _ ↦ (ENNReal.ofReal π)⁻¹) y ∂volume =
        ∫⁻ _ in U, 0 ∂volume := setLIntegral_congr_fun hU_open.measurableSet fun y hy ↦ by
      have : y ∉ omegaTheta 2 θ :=
        fun h ↦ by rcases h with ⟨_, hz⟩ | ⟨_, hz⟩ <;> linarith [hy.2.1, hy.2.2]
      simp [this]
    rw [ν_rot_eq_withDensity (by norm_num) θ, withDensity_apply _ hU_open.measurableSet, hind,
      lintegral_zero]
  intro heq; rw [← heq, hνθ_zero] at hν₀_pos; exact lt_irrefl 0 hν₀_pos

/-- **Theorem 1 (`thm:john-polynomial-separation`, Balakrishnan arXiv:2606.30574v1).** -/
theorem john_polynomial_separation :
    ∃ κ c_ot C_ot C_val c_ratio : ℝ, ∃ N₀ : ℕ,
      0 < κ ∧ κ ≤ π / 4 ∧ 0 < c_ot ∧ c_ot ≤ C_ot ∧ 0 < C_val ∧ 0 < c_ratio ∧
      ∀ n : ℕ, N₀ ≤ n →
        let θ_n := κ / (n : ℝ)
        let 𝔑_n : Set (Measure (EuclideanSpace ℝ (Fin 2))) := {ν_rot 2 0, ν_rot 2 θ_n}
        ENNReal.ofReal (c_ot / n) ≤ otminimaxrisk n unitDiskUniformMeasure 𝔑_n ∧
        otminimaxrisk n unitDiskUniformMeasure 𝔑_n ≤ ENNReal.ofReal (C_ot / n) ∧
        0 < validminimaxrisk n unitDiskUniformMeasure 𝔑_n ∧
        validminimaxrisk n unitDiskUniformMeasure 𝔑_n ≤ ENNReal.ofReal (C_val / (n : ℝ) ^ 2) ∧
        c_ratio * (n : ℝ) ≤ (otminimaxrisk n unitDiskUniformMeasure 𝔑_n).toReal /
          (validminimaxrisk n unitDiskUniformMeasure 𝔑_n).toReal := by
  obtain ⟨c_map, C_map, _, C_H, hc_map, hcC_map, _, hC_H, hgeom⟩ :=
    rotating_geometry_lemma5 (a := 2) (by norm_num)
  let κ := min (π / 4) (1 / (4 * C_H)); have hκ_pos : 0 < κ := by positivity
  let c_ot := c_map * κ / 32; let C_ot := C_map * κ; let C_val := 9 * κ ^ 2
  let c_ratio := c_ot / C_val
  refine ⟨κ, c_ot, C_ot, C_val, c_ratio, 1, hκ_pos, min_le_left _ _, by positivity,
    by dsimp [c_ot, C_ot]; nlinarith [hcC_map, hκ_pos], by positivity, by positivity, fun n hn ↦ ?_⟩
  intro θ_n 𝔑_n; have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hθ_pos : 0 < θ_n := div_pos hκ_pos hn_pos
  have hθ_pi4 : θ_n ≤ π / 4 := (div_le_self hκ_pos.le hn_ge1).trans (min_le_left _ _)
  obtain ⟨hlot_lo, hlot_hi, _, hH_hi⟩ := hgeom θ_n ⟨hθ_pos, hθ_pi4⟩
  have hH_n : hellingerSqDist (ν_rot 2 θ_n) (ν_rot 2 0) ≤ 1 / (4 * (n : ℝ)) := hH_hi.trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le)
      hC_H.le).trans_eq (by field_simp))
  have haff_lo : 3 / 4 ≤ hellingerAffinity (ν_rot 2 0) (ν_rot 2 θ_n) ^ n := by
    have h1 : 1 - 1 / (4 * (n : ℝ)) ≤ hellingerAffinity (ν_rot 2 0) (ν_rot 2 θ_n) := by
      rw [hellingerSqDist_comm, hellingerSqDist_def] at hH_n; linarith
    have h14 : (1 / (4 * (n : ℝ)) : ℝ) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h34 : (3 / 4 : ℝ) = 1 + n * (-(1 / (4 * (n : ℝ)))) := by field_simp; ring
    have h34_le : 3 / 4 ≤ (1 - 1 / (4 * (n : ℝ))) ^ n := by
      simpa [sub_eq_add_neg, h34] using
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (4 * (n : ℝ)))) n
    exact h34_le.trans (pow_le_pow_left₀ (by linarith) h1 n)
  have hsq : √(1 - (3 / 4 : ℝ) ^ 2) ≤ 3 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have htest : ENNReal.ofReal (1 / 8) ≤ minimaxTestingError n (ν_rot 2 0) (ν_rot 2 θ_n) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans
      (le_minimaxTestingError_of_hellingerAffinity (n := n) (by norm_num) haff_lo)
  have hot_lo : ENNReal.ofReal (c_ot / n) ≤ otminimaxrisk n μD 𝔑_n := by
    refine (le_of_eq ?_).trans ((mul_le_mul' htest (ENNReal.div_le_div_right hlot_lo 4)).trans
      (twopoint_ot_lower (n := n) (isQuadraticOTMap_T_rot (by norm_num) 0)
        (isQuadraticOTMap_T_rot (by norm_num) θ_n) (isQuadraticOTMap_ν_rot_unique (by norm_num) 0)
        (isQuadraticOTMap_ν_rot_unique (by norm_num) θ_n)))
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]; congr 1; dsimp [c_ot, θ_n]; ring
  have hot_hi : otminimaxrisk n μD 𝔑_n ≤ ENNReal.ofReal (C_ot / n) := by
    let T_hat : (Fin n → R2) → R2 → R2 := fun _ ↦ T_rot 2 0
    refine (otminimaxrisk_le n μD 𝔑_n (show Measurable (Function.uncurry T_hat) from
      (measurable_T_rot 2 0).comp measurable_snd)).trans (iSup₂_le fun ν hν ↦ ?_)
    rw [otRisk_def]; rcases Set.mem_insert_iff.1 hν with rfl | hν1
    · have hl : ∀ y, otLoss μD (ν_rot 2 0) (T_hat y) = 0 := fun _ ↦ by
        rw [otLoss_eq_lot _ (isQuadraticOTMap_T_rot (by norm_num) 0)
          (isQuadraticOTMap_ν_rot_unique (by norm_num) 0)]; simp [T_hat, lot_def]
      simp [hl]
    · rw [Set.mem_singleton_iff.1 hν1]
      have hl (y : Fin n → R2) :
          otLoss μD (ν_rot 2 θ_n) (T_hat y) = lot μD (T_rot 2 0) (T_rot 2 θ_n) := by
        rw [otLoss_eq_lot _ (isQuadraticOTMap_T_rot (by norm_num) θ_n)
          (isQuadraticOTMap_ν_rot_unique (by norm_num) θ_n)]
        simp only [lot_def]; congr 1; ext x; rw [edist_comm]
      simpa [hl, C_ot, θ_n, mul_div_assoc'] using hlot_hi
  have hval_hi : validminimaxrisk n μD 𝔑_n ≤ ENNReal.ofReal (C_val / (n : ℝ) ^ 2) := by
    let S₀ := T_rot 2 0; let S₁ := rotMap θ_n ∘ T_rot 2 0
    have hS₀ := (isQuadraticOTMap_T_rot (by norm_num : (0 : ℝ) ≤ 2) 0).isValidTransportMap
    have hS₁ : IsValidTransportMap μD (ν_rot 2 θ_n) S₁ :=
      isValidTransportMap_iff.2 ⟨(rotMap θ_n).continuous.measurable.comp (measurable_T_rot 2 0),
        by rw [← Measure.map_map (rotMap θ_n).continuous.measurable (measurable_T_rot 2 0),
          ← ν_rot, ← ν_rot_eq_map_rotMap]⟩
    refine (twopoint_valid_upper hS₀ hS₁).trans ?_
    have hae : ∀ᵐ x ∂μD, ‖S₀ x‖ ≤ 3 :=
      (ae_norm_T_rot_le 2 0).mono fun _ hx ↦ by norm_num at hx; exact hx
    rw [lot_eq_lintegral_enorm_sub_sq]
    calc ∫⁻ x, ‖S₀ x - S₁ x‖ₑ ^ (2 : ℝ) ∂μD
        ≤ ∫⁻ _, ENNReal.ofReal (C_val / (n : ℝ) ^ 2) ∂μD := by
          refine lintegral_mono_ae (hae.mono fun x hx ↦ ?_)
          rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnr : ‖S₀ x - S₁ x‖ ≤ θ_n * ‖S₀ x‖ := by
            rw [norm_sub_rev]; have hnr' := norm_rotMap_sub_le θ_n (S₀ x)
            rwa [abs_of_pos hθ_pos] at hnr'
          calc ‖S₀ x - S₁ x‖ ^ 2 ≤ (θ_n * ‖S₀ x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnr 2
            _ ≤ (θ_n * 3) ^ 2 := by gcongr
            _ = C_val / (n : ℝ) ^ 2 := by dsimp [C_val, θ_n]; ring
      _ = ENNReal.ofReal (C_val / (n : ℝ) ^ 2) := by simp
  have hval_pos : 0 < validminimaxrisk n μD 𝔑_n := by
    have hw2_pos : 0 < wassersteinEDist 2 (ν_rot 2 0) (ν_rot 2 θ_n) := by
      rw [pos_iff_ne_zero, ne_eq, TauCeti.wassersteinEDist_eq_zero_iff (by norm_num) (by simp) _ _]
      exact (ν_rot_ne_zero hθ_pos hθ_pi4).symm
    have h1 : 0 < minimaxTestingError n (ν_rot 2 0) (ν_rot 2 θ_n) *
        (wassersteinEDist 2 (ν_rot 2 0) (ν_rot 2 θ_n) ^ (2 : ℝ) / 4) := by
      rw [ENNReal.rpow_two]; exact ENNReal.mul_pos
        (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) htest).ne'
        (ENNReal.div_ne_zero.2 ⟨pow_ne_zero 2 hw2_pos.ne', by norm_num⟩)
    exact h1.trans_le ((twopoint_wtwo_lower (ν_rot 2 0) (ν_rot 2 θ_n)).trans
      (wtwominimaxrisk_le_validminimaxrisk n μD 𝔑_n))
  have hvr : 0 < (validminimaxrisk n μD 𝔑_n).toReal :=
    ENNReal.toReal_pos hval_pos.ne' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hval_hi)
  have hC_val : C_val ≠ 0 := by positivity
  refine ⟨hot_lo, hot_hi, hval_pos, hval_hi, (le_div_iff₀ hvr).2 ?_⟩
  calc c_ratio * (n : ℝ) * (validminimaxrisk n μD 𝔑_n).toReal
      ≤ c_ratio * (n : ℝ) * (C_val / (n : ℝ) ^ 2) := by
        gcongr; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hval_hi
    _ = c_ot / n := by dsimp [c_ratio]; field_simp
    _ ≤ (otminimaxrisk n μD 𝔑_n).toReal := (ENNReal.ofReal_le_iff_le_toReal
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hot_hi)).1 hot_lo

end PolynomialSeparationTheorem

end Papers.arxiv_2606_30574

end

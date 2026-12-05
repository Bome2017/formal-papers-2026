module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.Matrix.Rpow

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.InnerProductSpace.Compression
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.BlockSum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.FiniteDiagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus


/-!
# Rank-One Spectral Profile Monotonicity, Trace Invariants, and Scalar Rigidity

This module defines the rank-one spectral profile `rankOneProfilePhi`, proves its strict
monotonicity properties (Lemma 2.5), defines the intrinsic rank-one trace invariants `rankOneZ`
and `rankOneD`, and classifies surjective scalar max-phase isometries on `ℂ` (Lemma 2.7) in Lean
with standard axioms.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ComplexOrder MatrixOrder InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2610_13271
/-! ### Section 1: Rank-One Spectral Profile and Monotonicity -/

/-- The rank-one spectral profile
`\Phi_{p, D}(s) = ((s + \sqrt{s^2 - 4D})/2)^{p/2} + ((s - \sqrt{s^2 - 4D})/2)^{p/2}`. -/
def rankOneProfilePhi (p D s : ℝ) : ℝ :=
  ((s + √(s ^ 2 - 4 * D)) / 2) ^ (p / 2) + ((s - √(s ^ 2 - 4 * D)) / 2) ^ (p / 2)

/-- Definitional expansion of `rankOneProfilePhi`. -/
theorem rankOneProfilePhi_def (p D s : ℝ) :
    rankOneProfilePhi p D s =
      ((s + √(s ^ 2 - 4 * D)) / 2) ^ (p / 2) + ((s - √(s ^ 2 - 4 * D)) / 2) ^ (p / 2) := by
  rfl

private lemma strictMonoOn_add_inv : StrictMonoOn (fun x : ℝ ↦ x + x⁻¹) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hy0 : 0 < y := hx0.trans hxy
  have hident : (y + y⁻¹) - (x + x⁻¹) = (y - x) * (1 - (x * y)⁻¹) := by field_simp; ring
  have hpos : 0 < (y - x) * (1 - (x * y)⁻¹) := by
    refine mul_pos (sub_pos.mpr hxy) (sub_pos.mpr ?_)
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  linarith

/-- For fixed `D ≥ 0` and `p > 0`, `s ↦ rankOneProfilePhi p D s` is strictly increasing on
`[2 * √D, ∞)`. -/
theorem strictMonoOn_rankOneProfilePhi_right {p D : ℝ} (hp : 0 < p) (hD : 0 ≤ D) :
    StrictMonoOn (rankOneProfilePhi p D) (Set.Ici (2 * √D)) := by
  have hp2 : 0 < p / 2 := half_pos hp
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · intro s₁ hs₁ s₂ hs₂ hs
    have hs₁0 : 0 ≤ s₁ := by simpa using hs₁
    have hs₂0 : 0 ≤ s₂ := hs₁0.trans hs.le
    have hval (s : ℝ) (hs0 : 0 ≤ s) : rankOneProfilePhi p 0 s = s ^ (p / 2) := by
      rw [rankOneProfilePhi_def]
      simp [Real.sqrt_sq hs0, Real.zero_rpow hp2.ne']
    rw [hval s₁ hs₁0, hval s₂ hs₂0]
    exact Real.rpow_lt_rpow hs₁0 hs hp2
  · intro s₁ hs₁ s₂ hs₂ hs
    have hsqD : 0 < √D := Real.sqrt_pos.mpr hD_pos
    have hs₁_ge : 2 * √D ≤ s₁ := hs₁
    have hs₂_gt : 2 * √D < s₂ := hs₁_ge.trans_lt hs
    have hdisc₁ : 0 ≤ s₁ ^ 2 - 4 * D := by
      have h1 : (2 * √D) ^ 2 ≤ s₁ ^ 2 := pow_le_pow_left₀ (by positivity) hs₁_ge 2
      rw [mul_pow, Real.sq_sqrt hD] at h1
      linarith
    have hdisc₂ : 0 < s₂ ^ 2 - 4 * D := by
      have h1 : (2 * √D) ^ 2 < s₂ ^ 2 := pow_lt_pow_left₀ hs₂_gt (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt hD] at h1
      linarith
    have hrew (s : ℝ) (hs_ge : 2 * √D ≤ s) (hdisc : 0 ≤ s ^ 2 - 4 * D) :
        rankOneProfilePhi p D s =
          D ^ (p / 4) *
            ((((s + √(s ^ 2 - 4 * D)) / 2 / √D) ^ (p / 2)) +
              (((s + √(s ^ 2 - 4 * D)) / 2 / √D) ^ (p / 2))⁻¹) := by
      set u := (s + √(s ^ 2 - 4 * D)) / 2 with hu_def
      set v := (s - √(s ^ 2 - 4 * D)) / 2 with hv_def
      have hu_ge : √D ≤ u := by
        rw [hu_def]; linarith [Real.sqrt_nonneg (s ^ 2 - 4 * D)]
      have hu_pos : 0 < u := hsqD.trans_le hu_ge
      have huv : u * v = D := by
        rw [hu_def, hv_def]
        have hsq : √(s ^ 2 - 4 * D) ^ 2 = s ^ 2 - 4 * D := Real.sq_sqrt hdisc
        linarith
      have hv_eq : v = D / u := eq_div_of_mul_eq hu_pos.ne' (by linarith [huv])
      have hD_rpow : (√D) ^ (p / 2) = D ^ (p / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD]; ring_nf
      have h1 : (u / √D) ^ (p / 2) = u ^ (p / 2) / D ^ (p / 4) := by
        rw [Real.div_rpow hu_pos.le hsqD.le, hD_rpow]
      have h2 : ((u / √D) ^ (p / 2))⁻¹ = v ^ (p / 2) / D ^ (p / 4) := by
        rw [← Real.inv_rpow (div_nonneg hu_pos.le hsqD.le), inv_div,
          Real.div_rpow hsqD.le hu_pos.le, hD_rpow, hv_eq, Real.div_rpow hD hu_pos.le]
        have hD4 : D ^ (p / 2) = D ^ (p / 4) * D ^ (p / 4) := by
          rw [← Real.rpow_add hD_pos]; ring_nf
        have hDp4_ne : D ^ (p / 4) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
        field_simp [hDp4_ne, (Real.rpow_pos_of_pos hu_pos (p / 2)).ne']
        linarith [hD4]
      rw [rankOneProfilePhi_def, ← hu_def, ← hv_def]
      have hDp4_ne : D ^ (p / 4) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
      rw [h2, h1]
      field_simp [hDp4_ne]
    rw [hrew s₁ hs₁_ge hdisc₁, hrew s₂ hs₂_gt.le hdisc₂.le]
    refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hD_pos _)
    have hu₁_ge : √D ≤ (s₁ + √(s₁ ^ 2 - 4 * D)) / 2 := by
      linarith [Real.sqrt_nonneg (s₁ ^ 2 - 4 * D)]
    have hu_lt : (s₁ + √(s₁ ^ 2 - 4 * D)) / 2 < (s₂ + √(s₂ ^ 2 - 4 * D)) / 2 := by
      have hsq_lt : s₁ ^ 2 - 4 * D < s₂ ^ 2 - 4 * D := by nlinarith [hsqD]
      have hrt : √(s₁ ^ 2 - 4 * D) < √(s₂ ^ 2 - 4 * D) := Real.sqrt_lt_sqrt hdisc₁ hsq_lt
      linarith
    have hx₁ : 1 ≤ ((s₁ + √(s₁ ^ 2 - 4 * D)) / 2 / √D) ^ (p / 2) :=
      Real.one_le_rpow ((one_le_div hsqD).mpr hu₁_ge) hp2.le
    have hx_lt :
        ((s₁ + √(s₁ ^ 2 - 4 * D)) / 2 / √D) ^ (p / 2) <
          ((s₂ + √(s₂ ^ 2 - 4 * D)) / 2 / √D) ^ (p / 2) :=
      Real.rpow_lt_rpow (div_nonneg (hsqD.le.trans hu₁_ge) hsqD.le)
        ((div_lt_div_iff_of_pos_right hsqD).mpr hu_lt) hp2
    exact strictMonoOn_add_inv hx₁ (hx₁.trans hx_lt.le) hx_lt

private lemma rankOneProfilePhi_two_eq {p D : ℝ} :
    rankOneProfilePhi p D 2 = (1 + √(1 - D)) ^ (p / 2) + (1 - √(1 - D)) ^ (p / 2) := by
  rw [rankOneProfilePhi_def]
  have h4 : (2 : ℝ) ^ 2 - 4 * D = 2 ^ 2 * (1 - D) := by ring
  have hsqrt : √((2 : ℝ) ^ 2 - 4 * D) = 2 * √(1 - D) := by
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h1 : (2 + 2 * √(1 - D)) / 2 = 1 + √(1 - D) := by ring
  have h2 : (2 - 2 * √(1 - D)) / 2 = 1 - √(1 - D) := by ring
  rw [hsqrt, h1, h2]

private lemma strictAntiOn_symm_of_strictConcaveOn {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) :
    StrictAntiOn (fun t : ℝ ↦ f (1 + t) + f (1 - t)) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have ht₁_nn : 0 ≤ t₁ := ht₁.1
  have ht₂_pos : 0 < t₂ := ht₁_nn.trans_lt ht
  have ha_mem : 1 - t₂ ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr ht₂.2
  have hb_mem : 1 + t₂ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hab_ne : 1 - t₂ ≠ 1 + t₂ := by linarith
  set α := (t₂ + t₁) / (2 * t₂)
  set β := (t₂ - t₁) / (2 * t₂)
  have hα : 0 < α := div_pos (by linarith) (by positivity)
  have hβ : 0 < β := div_pos (sub_pos.mpr ht) (by positivity)
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp; ring
  have hcomb1 : α * (1 - t₂) + β * (1 + t₂) = 1 - t₁ := by
    simp only [α, β]; field_simp; ring
  have hcomb2 : β * (1 - t₂) + α * (1 + t₂) = 1 + t₁ := by
    simp only [α, β]; field_simp; ring
  have hlt1 := hf.2 ha_mem hb_mem hab_ne hα hβ hαβ
  have hlt2 := hf.2 ha_mem hb_mem hab_ne hβ hα (add_comm α β ▸ hαβ)
  simp only [smul_eq_mul, hcomb1] at hlt1
  simp only [smul_eq_mul, hcomb2] at hlt2
  have hsum := add_lt_add hlt1 hlt2
  have hlhs :
      α * f (1 - t₂) + β * f (1 + t₂) + (β * f (1 - t₂) + α * f (1 + t₂)) =
        (α + β) * (f (1 + t₂) + f (1 - t₂)) := by ring
  rw [hlhs, hαβ, one_mul] at hsum
  linarith

/-- For `0 < p < 2`, `D ↦ rankOneProfilePhi p D 2` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_rankOneProfilePhi_two_of_lt_two {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    StrictMonoOn (fun D ↦ rankOneProfilePhi p D 2) (Set.Icc 0 1) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  change rankOneProfilePhi p D₁ 2 < rankOneProfilePhi p D₂ 2
  rw [rankOneProfilePhi_two_eq, rankOneProfilePhi_two_eq]
  have ht_lt : √(1 - D₂) < √(1 - D₁) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hD₂.2) (by linarith [hlt])
  have ht₁_mem : √(1 - D₁) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith [hD₁.1])⟩
  have ht₂_mem : √(1 - D₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith [hD₂.1])⟩
  exact strictAntiOn_symm_of_strictConcaveOn
    (Real.strictConcaveOn_rpow (half_pos hp0) (by linarith)) ht₂_mem ht₁_mem ht_lt

/-- For `2 < p`, `D ↦ rankOneProfilePhi p D 2` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_rankOneProfilePhi_two_of_two_lt {p : ℝ} (hp2 : 2 < p) :
    StrictAntiOn (fun D ↦ rankOneProfilePhi p D 2) (Set.Icc 0 1) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  change rankOneProfilePhi p D₂ 2 < rankOneProfilePhi p D₁ 2
  rw [rankOneProfilePhi_two_eq, rankOneProfilePhi_two_eq]
  have ht_lt : √(1 - D₂) < √(1 - D₁) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hD₂.2) (by linarith [hlt])
  have ht₁_mem : √(1 - D₁) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith [hD₁.1])⟩
  have ht₂_mem : √(1 - D₂) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith [hD₂.1])⟩
  have hneg := strictAntiOn_symm_of_strictConcaveOn
    (strictConvexOn_rpow (p := p / 2) (by linarith)).neg ht₂_mem ht₁_mem ht_lt
  simp only [Pi.neg_apply] at hneg
  linarith

/-- For `0 < p` and `p ≠ 2`, `D ↦ rankOneProfilePhi p D 2` is strictly monotone (either strictly
increasing or strictly decreasing) on `[0, 1]`. -/
theorem strictMonoOn_or_strictAntiOn_rankOneProfilePhi_two {p : ℝ} (hp0 : 0 < p) (hp2 : p ≠ 2) :
    StrictMonoOn (fun D ↦ rankOneProfilePhi p D 2) (Set.Icc 0 1) ∨
      StrictAntiOn (fun D ↦ rankOneProfilePhi p D 2) (Set.Icc 0 1) := by
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · exact Or.inl (strictMonoOn_rankOneProfilePhi_two_of_lt_two hp0 hlt)
  · exact Or.inr (strictAntiOn_rankOneProfilePhi_two_of_two_lt hgt)

/-! ### Section 1b: Intrinsic Rank-One Trace Invariants -/

section RankOneInvariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex transition trace `z(e, v) = Tr(e† v)` of two bounded operators on `H`. -/
def rankOneZ (e v : H →L[ℂ] H) : ℂ :=
  ((ContinuousLinearMap.adjoint e) ∘L v).operatorTrace

/-- Definitional expansion of `rankOneZ`. -/
theorem rankOneZ_def (e v : H →L[ℂ] H) :
    rankOneZ e v = ((ContinuousLinearMap.adjoint e) ∘L v).operatorTrace := by
  rfl

/-- The intrinsic determinant-type invariant
`D(e, v) = (1 - Re Tr(e e† v v†)) * (1 - Re Tr(e† e v† v))` of two bounded operators on `H`. -/
def rankOneD (e v : H →L[ℂ] H) : ℝ :=
  (1 - ((e ∘L ContinuousLinearMap.adjoint e ∘L v ∘L
      ContinuousLinearMap.adjoint v).operatorTrace).re) *
    (1 - ((ContinuousLinearMap.adjoint e ∘L e ∘L
      ContinuousLinearMap.adjoint v ∘L v).operatorTrace).re)

/-- Definitional expansion of `rankOneD`. -/
theorem rankOneD_def (e v : H →L[ℂ] H) :
    rankOneD e v =
      (1 - ((e ∘L ContinuousLinearMap.adjoint e ∘L v ∘L
          ContinuousLinearMap.adjoint v).operatorTrace).re) *
        (1 - ((ContinuousLinearMap.adjoint e ∘L e ∘L
          ContinuousLinearMap.adjoint v ∘L v).operatorTrace).re) := by
  rfl

private lemma rankOne_adjoint_comp_rankOne (x₁ y₁ x₂ y₂ : H) :
    ContinuousLinearMap.adjoint (rankOne ℂ x₁ y₁) ∘L rankOne ℂ x₂ y₂ =
      ⟪x₁, x₂⟫_ℂ • rankOne ℂ y₁ y₂ := by
  rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne]

/-- Evaluation of `rankOneZ` on rank-one operators `ξ ⊗ η` and `ζ ⊗ θ`. -/
@[simp]
theorem rankOneZ_rankOne (ξ η ζ θ : H) :
    rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ) = ⟪ξ, ζ⟫_ℂ * ⟪θ, η⟫_ℂ := by
  rw [rankOneZ_def, rankOne_adjoint_comp_rankOne, ContinuousLinearMap.operatorTrace_smul,
    ContinuousLinearMap.operatorTrace_rankOne]

/-- Evaluation of `rankOneD` on unit-vector rank-one partial isometries `ξ ⊗ η` and `ζ ⊗ θ`. -/
@[simp]
theorem rankOneD_rankOne {ξ η ζ θ : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hθ : ‖θ‖ = 1) :
    rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ) =
      (1 - ‖⟪ξ, ζ⟫_ℂ‖ ^ 2) * (1 - ‖⟪η, θ⟫_ℂ‖ ^ 2) := by
  rw [rankOneD_def]
  have h1 : rankOne ℂ ξ η ∘L ContinuousLinearMap.adjoint (rankOne ℂ ξ η) = rankOne ℂ ξ ξ := by
    simp [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, hη]
  have h2 : rankOne ℂ ζ θ ∘L ContinuousLinearMap.adjoint (rankOne ℂ ζ θ) = rankOne ℂ ζ ζ := by
    simp [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, hθ]
  have h3 : ContinuousLinearMap.adjoint (rankOne ℂ ξ η) ∘L rankOne ℂ ξ η = rankOne ℂ η η := by
    simp [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, hξ]
  have h4 : ContinuousLinearMap.adjoint (rankOne ℂ ζ θ) ∘L rankOne ℂ ζ θ = rankOne ℂ θ θ := by
    simp [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, hζ]
  have hleft :
      rankOne ℂ ξ η ∘L ContinuousLinearMap.adjoint (rankOne ℂ ξ η) ∘L rankOne ℂ ζ θ ∘L
          ContinuousLinearMap.adjoint (rankOne ℂ ζ θ) =
        (rankOne ℂ ξ η ∘L ContinuousLinearMap.adjoint (rankOne ℂ ξ η)) ∘L
          (rankOne ℂ ζ θ ∘L ContinuousLinearMap.adjoint (rankOne ℂ ζ θ)) := by
    simp only [ContinuousLinearMap.comp_assoc]
  have hright :
      ContinuousLinearMap.adjoint (rankOne ℂ ξ η) ∘L rankOne ℂ ξ η ∘L
          ContinuousLinearMap.adjoint (rankOne ℂ ζ θ) ∘L rankOne ℂ ζ θ =
        (ContinuousLinearMap.adjoint (rankOne ℂ ξ η) ∘L rankOne ℂ ξ η) ∘L
          (ContinuousLinearMap.adjoint (rankOne ℂ ζ θ) ∘L rankOne ℂ ζ θ) := by
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hleft, hright, h1, h2, h3, h4, InnerProductSpace.rankOne_comp_rankOne,
    InnerProductSpace.rankOne_comp_rankOne, ContinuousLinearMap.operatorTrace_smul,
    ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
    ContinuousLinearMap.operatorTrace_rankOne]
  have hnorm_sq (a b : H) : (⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ).re = ‖⟪a, b⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm b a, Complex.mul_conj]
    norm_cast
    rw [Complex.normSq_eq_norm_sq, norm_inner_symm]
  rw [hnorm_sq ξ ζ, hnorm_sq η θ]

/-- For unit vectors `ξ, η, ζ, θ`, `rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ) ∈ [0, 1]`. -/
theorem rankOneD_mem_Icc {ξ η ζ θ : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hθ : ‖θ‖ = 1) :
    0 ≤ rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ) ∧
      rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ) ≤ 1 := by
  rw [rankOneD_rankOne hξ hη hζ hθ]
  have ha : ‖⟪ξ, ζ⟫_ℂ‖ ≤ 1 := by simpa [hξ, hζ] using norm_inner_le_norm ξ ζ
  have hb : ‖⟪η, θ⟫_ℂ‖ ≤ 1 := by simpa [hη, hθ] using norm_inner_le_norm η θ
  have ha2 : 0 ≤ 1 - ‖⟪ξ, ζ⟫_ℂ‖ ^ 2 := by nlinarith [norm_nonneg ⟪ξ, ζ⟫_ℂ]
  have hb2 : 0 ≤ 1 - ‖⟪η, θ⟫_ℂ‖ ^ 2 := by nlinarith [norm_nonneg ⟪η, θ⟫_ℂ]
  refine ⟨mul_nonneg ha2 hb2, ?_⟩
  nlinarith [sq_nonneg ‖⟪ξ, ζ⟫_ℂ‖, sq_nonneg ‖⟪η, θ⟫_ℂ‖]

/-- Cauchy–Schwarz discriminant bound:
`2 * √(rankOneD e v) ≤ 2 - 2 * |(λ * star (rankOneZ e v)).re|` for `‖λ‖ = 1`. -/
theorem two_mul_sqrt_rankOneD_le {ξ η ζ θ : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hθ : ‖θ‖ = 1) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    2 * √(rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ)) ≤
      2 - 2 * |(lam * star (rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ))).re| := by
  rw [rankOneD_rankOne hξ hη hζ hθ, rankOneZ_rankOne]
  set a := ‖⟪ξ, ζ⟫_ℂ‖
  set b := ‖⟪η, θ⟫_ℂ‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha1 : a ≤ 1 := by simpa [a, hξ, hζ] using norm_inner_le_norm ξ ζ
  have hb1 : b ≤ 1 := by simpa [b, hη, hθ] using norm_inner_le_norm η θ
  have hprod_le : (1 - a ^ 2) * (1 - b ^ 2) ≤ (1 - a * b) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have hab1 : 0 ≤ 1 - a * b := by nlinarith
  have hsq : √((1 - a ^ 2) * (1 - b ^ 2)) ≤ 1 - a * b :=
    (Real.sqrt_le_iff).mpr ⟨hab1, hprod_le⟩
  have hre : |(lam * star (⟪ξ, ζ⟫_ℂ * ⟪θ, η⟫_ℂ)).re| ≤ a * b := by
    calc |(lam * star (⟪ξ, ζ⟫_ℂ * ⟪θ, η⟫_ℂ)).re|
        ≤ ‖lam * star (⟪ξ, ζ⟫_ℂ * ⟪θ, η⟫_ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖⟪ξ, ζ⟫_ℂ‖ * ‖⟪θ, η⟫_ℂ‖ := by rw [norm_mul, hlam, one_mul, norm_star, norm_mul]
      _ = a * b := by rw [norm_inner_symm θ η]
  linarith

end RankOneInvariants

/-! ### Section 2: Scalar Max-Phase Classification (Lemma 2.7) -/

private lemma max_norm_add_sub_sq_complex (x y : ℂ) :
    max ‖x + y‖ ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * |⟪x, y⟫_ℝ| := by
  have hsq : max ‖x + y‖ ‖x - y‖ ^ 2 = max (‖x + y‖ ^ 2) (‖x - y‖ ^ 2) := by
    rcases le_total ‖x + y‖ ‖x - y‖ with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  rw [hsq, norm_add_sq_real, norm_sub_sq_real]
  rcases le_total 0 (⟪x, y⟫_ℝ) with hre | hre
  · rw [abs_of_nonneg hre, max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos hre, max_eq_right (by linarith)]
    ring

private noncomputable def orthonormalBasisOfTwoComplex {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    OrthonormalBasis (Fin 2) ℝ ℂ :=
  have hon : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hu]
    · simpa using huv
    · simpa [real_inner_comm] using huv
    · simp [hv]
  (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent
    (by simp [Complex.finrank_real_complex])).toOrthonormalBasis
    (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hon)

@[simp]
private lemma orthonormalBasisOfTwoComplex_zero {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    orthonormalBasisOfTwoComplex hu hv huv 0 = u := by
  simp [orthonormalBasisOfTwoComplex]

@[simp]
private lemma orthonormalBasisOfTwoComplex_one {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    orthonormalBasisOfTwoComplex hu hv huv 1 = v := by
  simp [orthonormalBasisOfTwoComplex]

/-- **Scalar max-phase isometry classification.** Every surjective map `φ : ℂ → ℂ` preserving
`max ‖φ z + φ w‖ ‖φ z - φ w‖ = max ‖z + w‖ ‖z - w‖` has the form `φ z = δ z • R z` for a
real-linear isometric equivalence `R : ℂ ≃ₗᵢ[ℝ] ℂ` and an even sign function `δ : ℂ → {-1, 1}`. -/
theorem exists_even_sign_mul_linearIsometryEquiv_of_complex_maxPhase {φ : ℂ → ℂ}
    (hsurj : Function.Surjective φ)
    (hmax : ∀ z w : ℂ, max ‖φ z + φ w‖ ‖φ z - φ w‖ = max ‖z + w‖ ‖z - w‖) :
    ∃ (R : ℂ ≃ₗᵢ[ℝ] ℂ) (δ : ℂ → ℝ),
      (∀ z, δ z = 1 ∨ δ z = -1) ∧ (∀ z, δ (-z) = δ z) ∧ ∀ z, φ z = δ z • R z := by
  have hzero : φ 0 = 0 := by
    have h0 := hmax 0 0
    simp only [add_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _)] at h0
    have : ‖(2 : ℝ) • φ 0‖ = 0 := by simpa [two_smul] using h0
    rw [norm_smul, Real.norm_ofNat, mul_eq_zero] at this
    exact norm_eq_zero.mp (this.resolve_left (by norm_num))
  have hnorm (z : ℂ) : ‖φ z‖ = ‖z‖ := by
    have hz := hmax z 0
    rw [hzero] at hz
    simpa using hz
  have hinner_abs (z w : ℂ) : |⟪φ z, φ w⟫_ℝ| = |⟪z, w⟫_ℝ| := by
    have hsq := congrArg (· ^ 2) (hmax z w)
    rw [max_norm_add_sub_sq_complex, max_norm_add_sub_sq_complex, hnorm z, hnorm w] at hsq
    linarith
  have hu_norm : ‖φ 1‖ = 1 := by simpa using hnorm 1
  have hv_norm : ‖φ Complex.I‖ = 1 := by simpa using hnorm Complex.I
  have huv_orth : ⟪φ 1, φ Complex.I⟫_ℝ = 0 := by
    have h := hinner_abs 1 Complex.I
    have h1I : ⟪(1 : ℂ), Complex.I⟫_ℝ = 0 := by simp [Complex.inner]
    rwa [h1I, abs_zero, abs_eq_zero] at h
  let b := orthonormalBasisOfTwoComplex hu_norm hv_norm huv_orth
  have hb0 : b 0 = φ 1 := orthonormalBasisOfTwoComplex_zero hu_norm hv_norm huv_orth
  have hb1 : b 1 = φ Complex.I := orthonormalBasisOfTwoComplex_one hu_norm hv_norm huv_orth
  set s₁ : ℝ := ⟪b 0, φ (1 + Complex.I)⟫_ℝ
  set s₂ : ℝ := ⟪b 1, φ (1 + Complex.I)⟫_ℝ
  have hs₁_abs : |s₁| = 1 := by
    have h := hinner_abs 1 (1 + Complex.I)
    have hr : ⟪(1 : ℂ), 1 + Complex.I⟫_ℝ = 1 := by simp [Complex.inner]
    simpa [s₁, hb0, hr] using h
  have hs₂_abs : |s₂| = 1 := by
    have h := hinner_abs Complex.I (1 + Complex.I)
    have hr : ⟪Complex.I, 1 + Complex.I⟫_ℝ = 1 := by simp [Complex.inner, Complex.mul_re]
    simpa [s₂, hb1, hr] using h
  have he0_norm : ‖s₁ • b 0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hs₁_abs, one_mul, b.norm_eq_one 0]
  have he1_norm : ‖s₂ • b 1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hs₂_abs, one_mul, b.norm_eq_one 1]
  have he_orth : ⟪s₁ • b 0, s₂ • b 1⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hb0, hb1, huv_orth, mul_zero, mul_zero]
  let e := orthonormalBasisOfTwoComplex he0_norm he1_norm he_orth
  have he0 : e 0 = s₁ • b 0 := orthonormalBasisOfTwoComplex_zero he0_norm he1_norm he_orth
  have he1 : e 1 = s₂ • b 1 := orthonormalBasisOfTwoComplex_one he0_norm he1_norm he_orth
  have hφ_sum : φ (1 + Complex.I) = e 0 + e 1 := by
    conv_lhs => rw [← b.sum_repr' (φ (1 + Complex.I)), Fin.sum_univ_two]
    rw [he0, he1]
  let R : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.isometryOfOrthonormal e
  have hR_apply (z : ℂ) : R z = z.re • e 0 + z.im • e 1 :=
    Complex.isometryOfOrthonormal_apply e z
  have hφ_pm (z : ℂ) : φ z = R z ∨ φ z = -R z := by
    set a := ⟪e 0, φ z⟫_ℝ
    set b_im := ⟪e 1, φ z⟫_ℝ
    have hφz_decomp : φ z = a • e 0 + b_im • e 1 := by
      conv_lhs => rw [← e.sum_repr' (φ z), Fin.sum_univ_two]
    have ha_abs : |a| = |z.re| := by
      have h1 := hinner_abs 1 z
      have hl : |a| = |⟪φ 1, φ z⟫_ℝ| := by
        simp only [a, he0, hb0, real_inner_smul_left, abs_mul, hs₁_abs, one_mul]
      have hr : ⟪(1 : ℂ), z⟫_ℝ = z.re := by simp [Complex.inner]
      rw [hl, h1, hr]
    have hb_abs : |b_im| = |z.im| := by
      have h2 := hinner_abs Complex.I z
      have hl : |b_im| = |⟪φ Complex.I, φ z⟫_ℝ| := by
        simp only [b_im, he1, hb1, real_inner_smul_left, abs_mul, hs₂_abs, one_mul]
      have hr : ⟪Complex.I, z⟫_ℝ = z.im := by simp [Complex.inner, Complex.mul_re]
      rw [hl, h2, hr]
    have hab_sum : |a + b_im| = |z.re + z.im| := by
      have h3 := hinner_abs (1 + Complex.I) z
      have hl : ⟪φ (1 + Complex.I), φ z⟫_ℝ = a + b_im := by
        rw [hφ_sum, inner_add_left]
      have hr : ⟪(1 + Complex.I : ℂ), z⟫_ℝ = z.re + z.im := by
        simp [Complex.inner, Complex.mul_re]
      rw [← hl, h3, hr]
    have hab_pm : (a = z.re ∧ b_im = z.im) ∨ (a = -z.re ∧ b_im = -z.im) := by
      have ha_sq : a ^ 2 = z.re ^ 2 := by rw [← sq_abs, ← sq_abs z.re, ha_abs]
      have hb_sq : b_im ^ 2 = z.im ^ 2 := by rw [← sq_abs, ← sq_abs z.im, hb_abs]
      have hab_sq : (a + b_im) ^ 2 = (z.re + z.im) ^ 2 := by
        rw [← sq_abs, ← sq_abs (z.re + z.im), hab_sum]
      have hprod : a * b_im = z.re * z.im := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq with ha_eq | ha_eq
      · rcases eq_or_ne z.re 0 with hz0 | hz0
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq with hb_eq | hb_eq
          · exact Or.inl ⟨ha_eq, hb_eq⟩
          · exact Or.inr ⟨by linarith [ha_eq, hz0], hb_eq⟩
        · exact Or.inl ⟨ha_eq, mul_left_cancel₀ hz0 (ha_eq ▸ hprod)⟩
      · rcases eq_or_ne z.re 0 with hz0 | hz0
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq with hb_eq | hb_eq
          · exact Or.inl ⟨by linarith [ha_eq, hz0], hb_eq⟩
          · exact Or.inr ⟨ha_eq, hb_eq⟩
        · refine Or.inr ⟨ha_eq, ?_⟩
          apply mul_left_cancel₀ (neg_ne_zero.mpr hz0)
          rw [← ha_eq, hprod, ha_eq]
          ring
    rcases hab_pm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; rw [hφz_decomp, hR_apply, ha, hb]
    · right
      rw [hφz_decomp, hR_apply, ha, hb, neg_smul, neg_smul, ← neg_add]
  classical
  let δ : ℂ → ℝ := fun z ↦ if φ z = R z then 1 else -1
  have hδ_val (z : ℂ) : δ z = 1 ∨ δ z = -1 := by
    by_cases h : φ z = R z <;> simp [δ, h]
  have hφ_eq (z : ℂ) : φ z = δ z • R z := by
    rcases hφ_pm z with h | h
    · simp [δ, h]
    · by_cases h' : φ z = R z
      · simp [δ, h']
      · rw [show δ z = -1 by simp [δ, h'], neg_one_smul, h]
  have hδ_even (z : ℂ) : δ (-z) = δ z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    by_contra hne
    have hneg_eq : -δ (-z) = δ z := by
      rcases hδ_val (-z) with h1 | h1 <;> rcases hδ_val z with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · linarith
      · linarith
      · exact (hne (h1.trans h2.symm)).elim
    have hsame_img : φ (-z) = φ z := by
      rw [hφ_eq (-z), hφ_eq z, map_neg, smul_neg, ← neg_smul, hneg_eq]
    obtain ⟨w, hw⟩ := hsurj (-φ z)
    have hw_col : R w = R z ∨ R w = -R z := by
      have hw_pm := hφ_pm w
      have hz_pm := hφ_pm z
      rw [hw] at hw_pm
      rcases hz_pm with hz1 | hz1 <;> rw [hz1] at hw_pm
      · rcases hw_pm with hw1 | hw1
        · exact Or.inr hw1.symm
        · exact Or.inl (neg_inj.mp hw1.symm)
      · rw [neg_neg] at hw_pm
        rcases hw_pm with hw1 | hw1
        · exact Or.inl hw1.symm
        · exact Or.inr (by rw [hw1]; abel)
    rcases hw_col with hw1 | hw1
    · have hwz : w = z := R.injective hw1
      rw [hwz] at hw
      have hφ0 : φ z = 0 := CharZero.eq_neg_self_iff.mp hw
      have : ‖z‖ = 0 := by rw [← hnorm z, hφ0, norm_zero]
      exact hz0 (norm_eq_zero.mp this)
    · have hwz : w = -z := R.injective (hw1.trans (map_neg R z).symm)
      rw [hwz, hsame_img] at hw
      have hφ0 : φ z = 0 := CharZero.eq_neg_self_iff.mp hw
      have : ‖z‖ = 0 := by rw [← hnorm z, hφ0, norm_zero]
      exact hz0 (norm_eq_zero.mp this)
  exact ⟨R, δ, hδ_val, hδ_even, hφ_eq⟩

/-- Normalized scalar max-phase classification (`φ 1 = 1`): `φ` is an even sign function times
either the identity or complex conjugation on `ℂ`. -/
theorem exists_even_sign_id_or_conj_of_complex_maxPhase {φ : ℂ → ℂ}
    (hsurj : Function.Surjective φ)
    (hmax : ∀ z w : ℂ, max ‖φ z + φ w‖ ‖φ z - φ w‖ = max ‖z + w‖ ‖z - w‖)
    (hone : φ 1 = 1) :
    ∃ δ' : ℂ → ℝ,
      (∀ z, δ' z = 1 ∨ δ' z = -1) ∧ (∀ z, δ' (-z) = δ' z) ∧
        ((∀ z, φ z = δ' z • z) ∨ (∀ z, φ z = δ' z • starRingEnd ℂ z)) := by
  obtain ⟨R, δ, hδ_val, hδ_even, hφ⟩ :=
    exists_even_sign_mul_linearIsometryEquiv_of_complex_maxPhase hsurj hmax
  set s := δ 1
  have hs : s = 1 ∨ s = -1 := hδ_val 1
  have hs_sq : s * s = 1 := by rcases hs with h1 | h1 <;> simp [h1]
  have hs_abs : |s| = 1 := by rcases hs with h1 | h1 <;> simp [h1]
  let R' : ℂ →ₗ[ℝ] ℂ := s • R.toLinearEquiv.toLinearMap
  have hR'1 : R' 1 = 1 := by
    change s • R 1 = 1
    have h1 : 1 = s • R 1 := by simpa [s, hone] using hφ 1
    exact h1.symm
  have hR'_norm (z : ℂ) : ‖R' z‖ = ‖z‖ := by
    change ‖s • R z‖ = ‖z‖
    rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, R.norm_map]
  have hR'I_norm : ‖R' Complex.I‖ = 1 := by simpa using hR'_norm Complex.I
  have hR'I_re : (R' Complex.I).re = 0 := by
    have hsum : ‖R' (1 + Complex.I)‖ ^ 2 = 2 := by
      rw [hR'_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    have hexp : R' (1 + Complex.I) = 1 + R' Complex.I := by rw [map_add, hR'1]
    rw [hexp, norm_add_sq_real, norm_one, hR'I_norm] at hsum
    have hinner1 : ⟪(1 : ℂ), R' Complex.I⟫_ℝ = (R' Complex.I).re := by simp [Complex.inner]
    linarith
  have hR'I_im_sq : (R' Complex.I).im ^ 2 = 1 := by
    have h1 : Complex.normSq (R' Complex.I) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hR'I_norm, one_pow]
    rw [Complex.normSq_apply, hR'I_re, mul_zero, zero_add, ← sq] at h1
    exact h1
  have hR'I_cases : R' Complex.I = Complex.I ∨ R' Complex.I = -Complex.I := by
    rcases sq_eq_one_iff.mp hR'I_im_sq with him | him
    · left; apply Complex.ext <;> simp [hR'I_re, him]
    · right; apply Complex.ext <;> simp [hR'I_re, him]
  let δ' : ℂ → ℝ := fun z ↦ s * δ z
  have hδ'_val (z : ℂ) : δ' z = 1 ∨ δ' z = -1 := by
    rcases hs with hs1 | hs1 <;> rcases hδ_val z with hd1 | hd1 <;> simp [δ', hs1, hd1]
  have hδ'_even (z : ℂ) : δ' (-z) = δ' z := by simp [δ', hδ_even z]
  have hφ_R' (z : ℂ) : φ z = δ' z • R' z := by
    change φ z = (s * δ z) • (s • R z)
    rw [smul_smul, show s * δ z * s = δ z * (s * s) by ring, hs_sq, mul_one, hφ z]
  refine ⟨δ', hδ'_val, hδ'_even, ?_⟩
  have hdecomp (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rcases hR'I_cases with hI | hI
  · left
    intro z
    have hR'z : R' z = z := by
      conv_lhs => rw [hdecomp z]
      rw [map_add, map_smul, map_smul, hR'1, hI, ← hdecomp z]
    rw [hφ_R' z, hR'z]
  · right
    intro z
    have hR'z : R' z = starRingEnd ℂ z := by
      conv_lhs => rw [hdecomp z]
      rw [map_add, map_smul, map_smul, hR'1, hI]
      apply Complex.ext <;> simp
    rw [hφ_R' z, hR'z]


end Papers.arxiv_2610_13271

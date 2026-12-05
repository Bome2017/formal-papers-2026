module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12256.AlgebraicStructure
public import Papers.arxiv_2606_12256.DiscreteSpaces
public import Papers.arxiv_2606_12256.DiscreteScheme
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Joint Non-Vacuity Witness for the Fully-Discrete NSCH Scheme

This module constructs an explicit non-degenerate intended-domain witness verifying joint
inhabitation of all hypotheses of `SolvesDiscreteScheme` and `thm_discreten_stable_lagrangeP1P2`
on the 2D unit disk `Ω = Metric.ball 0 1` with conforming `P₁/P₂` spaces, `N = 3` phases, unequal
specific densities `![1, 2, 3]`, nonzero gravity `g = 981 / 100`, nonzero zero-mean hydrostatic
pressure `λ_h = -(2 g) x₁`, and exact pointwise volume saturation `∑_α φ_{α,h} = 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_12256

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "H1(" Ω ")" => TauCeti.W1p MeasureTheory.volume Ω 2
local notation "H1V(" Ω ")" => PDE.SobolevH1Vec Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set _)

section HydrostaticWitness

private theorem integrable_val {d : ℕ} {Ω : Opens E(d)} (hfin : volume (Ω : Set E(d)) < ⊤)
    (u : H1(Ω)) : Integrable (W1p.value u : E(d) → ℝ) μ[Ω] :=
  have : IsFiniteMeasure μ[Ω] := ⟨by simpa using hfin⟩
  (Lp.memLp (W1p.value u)).integrable one_le_two

private theorem integrable_cont_mul {d : ℕ} {Ω : Opens E(d)}
    (hbdd : Bornology.IsBounded (Ω : Set E(d))) {f g : E(d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set E(d)))) (hg : Integrable g μ[Ω]) :
    Integrable (fun x ↦ f x * g x) μ[Ω] := by
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hf.norm
  refine hg.bdd_mul (c := M)
    ((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa [Real.norm_eq_abs, norm_norm] using hM x (subset_closure hx)

private theorem integrable_val_mul {d : ℕ} {Ω : Opens E(d)} (u v : H1(Ω)) :
    Integrable (fun x ↦ W1p.value u x * W1p.value v x) μ[Ω] :=
  (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))

private theorem integrable_val_grad {d : ℕ} {Ω : Opens E(d)} (u v : H1(Ω)) (i : Fin d) :
    Integrable (fun x ↦ W1p.value u x * W1p.gradient v x i) μ[Ω] :=
  (Lp.memLp (W1p.value u)).integrable_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp (W1p.gradient v))

private theorem val_smul_ae {d : ℕ} {Ω : Opens E(d)} (c : ℝ) (u : H1(Ω)) :
    (W1p.value (c • u) : E(d) → ℝ) =ᵐ[μ[Ω]] fun x ↦ c * W1p.value u x := by
  filter_upwards [W1p.value_smul_ae c u] with x hx; simpa [Pi.smul_apply, smul_eq_mul] using hx

private theorem grad_smul_ae {d : ℕ} {Ω : Opens E(d)} (c : ℝ) (u : H1(Ω)) :
    (W1p.gradient (c • u) : E(d) → E(d)) =ᵐ[μ[Ω]] fun x ↦ c • W1p.gradient u x := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  filter_upwards [Lp.coeFn_smul c (W1p.gradient u)] with x hx; simpa [Pi.smul_apply] using hx

private theorem val_dt_ae {d : ℕ} {Ω : Opens E(d)} (τ : ℝ) (u v : H1(Ω)) :
    (W1p.value (discreteDeriv τ u v) : E(d) → ℝ) =ᵐ[μ[Ω]]
      fun x ↦ τ⁻¹ * (W1p.value v x - W1p.value u x) := by
  rw [discreteDeriv_def]
  filter_upwards [val_smul_ae τ⁻¹ (v - u), W1p.value_sub_ae v u] with x h1 h2
  simp only [Pi.sub_apply] at h2; rw [h1, h2]

private abbrev wOmega : Opens E(2) := ⟨Metric.ball (0 : E(2)) 1, Metric.isOpen_ball⟩
private theorem wHOmega : PDE.IsSmoothBoundedDomain (wOmega : Set E(2)) :=
  PDE.isSmoothConnectedDomain_unitBall_fin2.isSmoothBoundedDomain
private def wRhoDom : E(2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
private abbrev wCells : Set (Set E(2)) := {Set.univ}
private def wRho : Fin 3 → ℝ := ![1, 2, 3]
private def wG : ℝ := 981 / 100
private abbrev wJ : E(2) := EuclideanSpace.single 1 1
private def wPsi0 : (Fin 3 → ℝ) → ℝ := fun φ ↦ ∑ α : Fin 3, (φ α) ^ 2
private def wCVals : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
private def wAVals : Fin 3 → ℝ := ![wG / 2, 0, -(wG / 2)]
private def wPhiElem (α : Fin 3) : H1(wOmega) :=
  PDE.constW1p wHOmega.isBounded.measure_lt_top (wCVals α) +
    wAVals α • coordW1p wOmega wHOmega.isBounded 1
private def wPhiDagger (α : Fin 3) (x : E(2)) : ℝ := wCVals α + wAVals α * x 1
private def wLamElem : H1(wOmega) := -(2 * wG) • coordW1p wOmega wHOmega.isBounded 1
private def wGElem (α : Fin 3) : H1(wOmega) :=
  PDE.constW1p wHOmega.isBounded.measure_lt_top ((wRho α)⁻¹ * (2 * wCVals α)) -
    wG • coordW1p wOmega wHOmega.isBounded 1

private theorem unitBall_definingFn_props :
    ContDiff ℝ ∞ wRhoDom ∧ (∀ x ∈ (wOmega : Set E(2)), 0 < wRhoDom x) ∧
      (∀ x ∈ frontier (wOmega : Set E(2)), wRhoDom x = 0) ∧
      (∀ x ∈ frontier (wOmega : Set E(2)), ‖gradient wRhoDom x‖ = 1) := by
  have hfr : frontier (wOmega : Set E(2)) = Metric.sphere (0 : E(2)) 1 :=
    frontier_ball 0 one_ne_zero
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show wRhoDom = fun x : E(2) ↦ (1 - inner ℝ x x) / 2 from funext fun _ ↦ by simp [wRhoDom]]
    exact (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).div_const 2
  · have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    dsimp only [wRhoDom]; linarith
  · rw [hfr, Metric.mem_sphere, dist_zero_right] at hx; simp [wRhoDom, hx]
  · rw [hfr, Metric.mem_sphere, dist_zero_right] at hx
    have hin : HasFDerivAt (fun y : E(2) ↦ inner ℝ y y) ((2 : ℝ) • innerSL ℝ x) x :=
      ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
        (by ext v; simp [real_inner_comm v x]; ring)
    have h2 := ((hasFDerivAt_const (1 : ℝ) x).sub (hin.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq y).symm))).const_smul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) • ((fun _ : E(2) ↦ (1 : ℝ)) - fun y ↦ ‖y‖ ^ 2) = wRhoDom from
      funext fun _ ↦ by simp [wRhoDom]; ring] at h2
    have hgd : HasFDerivAt wRhoDom (innerSL ℝ (-x)) x := h2.congr_fderiv (by ext v; simp)
    rw [(hasGradientAt_iff_hasFDerivAt.2 hgd).gradient, norm_neg, hx]

private theorem witness_phi_mem (α : Fin 3) : wPhiElem α ∈ lagrangeSpace wOmega wCells 1 :=
  (lagrangeSpace wOmega wCells 1).add_mem
    (constW1p_mem_lagrangeSpace wHOmega.isBounded.measure_lt_top wCells 1 (wCVals α))
    ((lagrangeSpace wOmega wCells 1).smul_mem (wAVals α)
      (coordW1p_mem_lagrangeSpace wHOmega.isBounded wCells le_rfl 1))

private theorem witness_phi_rep (α : Fin 3) (hm : wPhiElem α ∈ h1ContinuousSubmodule wOmega)
    {x : E(2)} (hx : x ∈ (wOmega : Set E(2))) :
    continuousRep hm x = wCVals α + wAVals α * x 1 := by
  have h1 := constW1p_mem_h1ContinuousSubmodule wHOmega.isBounded.measure_lt_top (wCVals α)
  have h2 := (h1ContinuousSubmodule wOmega).smul_mem (wAVals α)
    (coordW1p_mem_h1ContinuousSubmodule wOmega wHOmega.isBounded 1)
  have hrep : continuousRep hm x =
      continuousRep (Submodule.add_mem (h1ContinuousSubmodule wOmega) h1 h2) x := rfl
  rw [hrep, continuousRep_add_apply h1 h2 (Submodule.add_mem _ h1 h2) hx,
    continuousRep_constW1p_apply _ _ hx,
    continuousRep_smul_apply (wAVals α) (coordW1p_mem_h1ContinuousSubmodule wOmega _ 1) h2 hx,
    continuousRep_coordW1p_apply wHOmega.isBounded 1 hx]

private theorem witness_grad_lam :
    (W1p.gradient wLamElem : E(2) → E(2)) =ᵐ[μ[wOmega]] fun _ ↦ -(2 * wG) • wJ := by
  rw [wLamElem]
  filter_upwards [grad_smul_ae (-(2 * wG)) (coordW1p wOmega wHOmega.isBounded 1),
    gradient_coordW1p_ae wHOmega.isBounded 1] with x h1 h2; rw [h1, h2]

private theorem witness_grad_g (α : Fin 3) :
    (W1p.gradient (wGElem α) : E(2) → E(2)) =ᵐ[μ[wOmega]] fun _ ↦ (-wG) • wJ := by
  rw [wGElem, W1p.gradient_sub, PDE.gradient_constW1p, zero_sub]
  filter_upwards [Lp.coeFn_neg (W1p.gradient (wG • coordW1p wOmega wHOmega.isBounded 1)),
    grad_smul_ae wG (coordW1p wOmega wHOmega.isBounded 1),
    gradient_coordW1p_ae wHOmega.isBounded 1] with x h1 h2 h3
  simp only [Pi.neg_apply] at h1; rw [h1, h2, h3, neg_smul]

private theorem integral_const_grad_zero {d : ℕ} {Ω : Opens E(d)} {f : E(d) → ℝ}
    (h0 : f =ᵐ[μ[Ω]] 0) {g : E(d) → ℝ} : (∫ x in (Ω : Set E(d)), f x * g x) = 0 :=
  integral_eq_zero_of_ae (by
    filter_upwards [h0] with x hx; simp only [Pi.zero_apply] at hx ⊢; rw [hx, zero_mul])

private theorem witness_lam_zeroMean :
    ∃ hl : wLamElem ∈ lagrangeSpace wOmega wCells 1,
      (⟨wLamElem, hl⟩ : lagrangeSpace wOmega wCells 1) ∈
        zeroMeanScalarSubmodule wOmega (lagrangeSpace wOmega wCells 1) := by
  have hl : wLamElem ∈ lagrangeSpace wOmega wCells 1 := (lagrangeSpace wOmega wCells 1).smul_mem
    (-(2 * wG)) (coordW1p_mem_lagrangeSpace wHOmega.isBounded wCells le_rfl 1)
  refine ⟨hl, (zeroMeanScalarSubmodule_mem_iff_of_measure_lt_top
    wHOmega.isBounded.measure_lt_top _ _).mpr ?_⟩
  have hcz : ∫ x in (wOmega : Set E(2)), W1p.value (coordW1p wOmega wHOmega.isBounded 1) x = 0 := by
    rw [integral_congr_ae (value_coordW1p_ae wHOmega.isBounded 1)]
    let negL : E(2) ≃ₗᵢ[ℝ] E(2) := LinearIsometryEquiv.neg ℝ
    have hs := negL.measurePreserving.setIntegral_preimage_emb
      negL.toHomeomorph.measurableEmbedding (fun x : E(2) ↦ x 1) (wOmega : Set E(2))
    rw [show negL ⁻¹' (wOmega : Set E(2)) = (wOmega : Set E(2)) from by
      ext x; simp [negL, Metric.mem_ball, dist_zero_right]] at hs
    have hneg : (∫ x in (wOmega : Set E(2)), (-x) 1) = -(∫ x in (wOmega : Set E(2)), x 1) := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
    linarith [show (∫ x in (wOmega : Set E(2)), (-x) 1) = ∫ x in (wOmega : Set E(2)), x 1 from
      by simpa [negL] using hs, hneg]
  change ∫ x in (wOmega : Set E(2)), W1p.value wLamElem x = 0
  rw [wLamElem, integral_congr_ae (val_smul_ae (-(2 * wG))
    (coordW1p wOmega wHOmega.isBounded 1)), integral_const_mul, hcz, mul_zero]

private theorem witness_mom_eq (w : H1V(wOmega))
    (hw : w ∈ smoothDomainZeroNormalSubmodule (le_refl 2) wHOmega wRhoDom wCells) :
    DiscreteMomentumEq wOmega wRho (1 / 100) wG (-1) wJ 1 (fun _ ↦ 0) (fun _ ↦ 1)
      (fun α ↦ continuousRep (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1
        (witness_phi_mem α)))
      (fun α ↦ continuousRep (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1
        (witness_phi_mem α))) 0 0 wGElem wLamElem w := by
  obtain ⟨hρCd, hρPos, hρZero, hρNorm⟩ := unitBall_definingFn_props
  have hlp0 : ((0 : Lp ℝ 2 μ[wOmega]) : E(2) → ℝ) =ᵐ[μ[wOmega]] 0 := Lp.coeFn_zero ℝ 2 _
  let φC : Fin 3 → E(2) → ℝ := fun α ↦
    continuousRep (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1 (witness_phi_mem α))
  rw [discreteMomentumEq_iff]
  have hvz : ∀ i : Fin 2, W1p.value ((0 : H1V(wOmega)) i) =ᵐ[μ[wOmega]] 0 := fun _ ↦ by
    change W1p.value (0 : H1(wOmega)) =ᵐ[μ[wOmega]] 0; rw [← W1p.valueL_apply, map_zero]; exact hlp0
  have ht0 : (∫ x in (wOmega : Set E(2)), ∑ i : Fin 2, ((1 / 2 : ℝ) * W1p.value
        ((0 : H1V(wOmega)) i) x * discreteDeriv 1
        (regTotalDensity wRho (1 / 100) (fun α ↦ φC α x))
        (regTotalDensity wRho (1 / 100) (fun α ↦ φC α x)) + regTotalDensity wRho (1 / 100)
        (fun α ↦ φC α x) * W1p.value (discreteDeriv 1 ((0 : H1V(wOmega)) i)
        ((0 : H1V(wOmega)) i)) x) * W1p.value (w i) x) = 0 := integral_eq_zero_of_ae (by
    filter_upwards [ae_all_iff.2 hvz, ae_all_iff.2 fun i ↦ val_dt_ae 1 ((0 : H1V(wOmega)) i)
      ((0 : H1V(wOmega)) i)] with x h0 hd
    simp only [Pi.zero_apply] at h0 ⊢; rw [Fin.sum_univ_two, h0 0, h0 1, hd 0, hd 1]; ring)
  have hsk0 : discreteSkewConv wOmega (fun _ ↦ 0) 0 w = 0 := by rw [discreteSkewConv_apply]; simp
  have hvis0 : discreteViscousPairing wOmega (fun _ ↦ 1) (-1) 0 w = 0 := by
    rw [discreteViscousPairing_apply]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hlp0] with x hx; simp only [Pi.zero_apply] at hx ⊢
    rw [show sobolevJacobianMatrix (0 : H1V(wOmega)) x = 0 from by
      ext i j; rw [sobolevJacobianMatrix_apply, PiLp.zero_apply, map_zero]; exact hx]
    simp [frobeniusInner_apply, viscousStress_apply]
  have hld : -(∫ x in (wOmega : Set E(2)), W1p.value wLamElem x * PDE.sobolevDivL w x) =
      ∫ x in (wOmega : Set E(2)), ∑ i : Fin 2, W1p.gradient wLamElem x i * W1p.value (w i) x := by
    have hibp := ibp_zeroNormalFlux_smoothDomainZeroNormalSubmodule (le_refl 2) wHOmega
      hρCd hρPos hρZero hρNorm hw wLamElem
    have hp : (∫ x in (wOmega : Set E(2)), ∑ i : Fin 2, W1p.value (w i) x *
          PDE.w1pPartialDerivL i wLamElem x) =
        ∫ x in (wOmega : Set E(2)), ∑ i : Fin 2, W1p.gradient wLamElem x i * W1p.value (w i) x :=
      integral_congr_ae (by
        filter_upwards [ae_all_iff.2 fun i ↦ PDE.w1pPartialDerivL_apply_ae i wLamElem] with x hp
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hp i, EuclideanSpace.inner_single_right]; simp [mul_comm])
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]; linarith [hibp, hp]
  have hgc : ∀ α : Fin 3, (W1p.gradient (wRho α • wGElem α - wLamElem) : E(2) → E(2))
      =ᵐ[μ[wOmega]] fun _ ↦ ((2 - wRho α) * wG) • wJ := fun α ↦ by
    rw [W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (W1p.gradient (wRho α • wGElem α)) (W1p.gradient wLamElem),
      grad_smul_ae (wRho α) (wGElem α), witness_grad_g α, witness_grad_lam] with x h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1; rw [h1, h2, h3, h4, smul_smul, ← sub_smul]; congr 1; ring
  have hi_t : ∀ α : Fin 3, Integrable (fun x ↦ φC α x * ∑ i,
      W1p.gradient (wRho α • wGElem α - wLamElem) x i * W1p.value (w i) x) μ[wOmega] := fun α ↦
    integrable_cont_mul wHOmega.isBounded (continuousOn_continuousRep _)
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_val_grad (w i) (wRho α • wGElem α - wLamElem) i).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _))
  have hi1 : Integrable (fun x ↦ ∑ i, W1p.gradient wLamElem x i * W1p.value (w i) x) μ[wOmega] :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_val_grad (w i) wLamElem i).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hi2 : Integrable (fun x ↦ ∑ α : Fin 3, φC α x * ∑ i,
      W1p.gradient (wRho α • wGElem α - wLamElem) x i * W1p.value (w i) x) μ[wOmega] :=
    integrable_finsetSum Finset.univ fun α _ ↦ hi_t α
  have hi3 : Integrable (fun x ↦ totalDensity wRho (fun α ↦ φC α x) * wG *
      ∑ i, wJ i * W1p.value (w i) x) μ[wOmega] := by
    have hc : ContinuousOn (fun x ↦ totalDensity wRho (fun α ↦ φC α x))
        (closure (wOmega : Set E(2))) := by
      simp only [totalDensity_apply]
      exact continuousOn_finsetSum Finset.univ fun α _ ↦
        continuousOn_const.mul (continuousOn_continuousRep _)
    exact ((integrable_cont_mul wHOmega.isBounded hc (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_val wHOmega.isBounded.measure_lt_top (w i)).const_mul (wJ i))).const_mul
      wG).congr (Eventually.of_forall fun _ ↦ by ring)
  have hbal : (∫ x in (wOmega : Set E(2)), ∑ i, W1p.gradient wLamElem x i * W1p.value (w i) x) +
      (∑ α : Fin 3, ∫ x in (wOmega : Set E(2)), φC α x * ∑ i,
        W1p.gradient (wRho α • wGElem α - wLamElem) x i * W1p.value (w i) x) +
      (∫ x in (wOmega : Set E(2)), totalDensity wRho (fun α ↦ φC α x) * wG *
        ∑ i, wJ i * W1p.value (w i) x) = 0 := by
    let f1 := fun x ↦ ∑ i, W1p.gradient wLamElem x i * W1p.value (w i) x
    let f2 := fun x ↦ ∑ α : Fin 3, φC α x * ∑ i,
      W1p.gradient (wRho α • wGElem α - wLamElem) x i * W1p.value (w i) x
    let f3 := fun x ↦ totalDensity wRho (fun α ↦ φC α x) * wG * ∑ i, wJ i * W1p.value (w i) x
    rw [← integral_finsetSum Finset.univ (fun α _ ↦ hi_t α)]
    change (∫ x in (wOmega : Set E(2)), f1 x) + (∫ x in (wOmega : Set E(2)), f2 x) +
      (∫ x in (wOmega : Set E(2)), f3 x) = 0
    rw [show (∫ x in (wOmega : Set E(2)), f1 x) + (∫ x in (wOmega : Set E(2)), f2 x) =
        ∫ x in (wOmega : Set E(2)), f1 x + f2 x from (integral_add hi1 hi2).symm,
      show (∫ x in (wOmega : Set E(2)), f1 x + f2 x) + (∫ x in (wOmega : Set E(2)), f3 x) =
        ∫ x in (wOmega : Set E(2)), (f1 x + f2 x) + f3 x from
        (integral_add (hi1.add hi2) hi3).symm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [witness_grad_lam, ae_all_iff.2 hgc,
      ae_restrict_mem wOmega.isOpen.measurableSet] with x h1 h2 hx
    let S := ∑ i : Fin 2, wJ i * W1p.value (w i) x
    have hs1 : f1 x = -(2 * wG) * S := by
      dsimp only [f1, S]; rw [Fin.sum_univ_two, Fin.sum_univ_two, h1]
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hs2 : f2 x = ∑ α : Fin 3, φC α x * (((2 - wRho α) * wG) * S) :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [Fin.sum_univ_two, h2 α]
        simp only [PiLp.smul_apply, smul_eq_mul, S, Fin.sum_univ_two]; ring
    have hs3 : f3 x = (∑ α : Fin 3, wRho α * φC α x) * wG * S := by
      dsimp only [f3, S]; rw [totalDensity_apply]
    have hsum1 : ∑ α : Fin 3, φC α x = 1 := by
      dsimp only [φC]; rw [Fin.sum_univ_three, witness_phi_rep 0 _ hx, witness_phi_rep 1 _ hx,
        witness_phi_rep 2 _ hx]
      simp only [wCVals, wAVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [Fin.sum_univ_three] at hsum1
    dsimp only [Pi.zero_apply]; rw [hs1, hs2, hs3, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [show φC 0 x = 1 - φC 1 x - φC 2 x by linarith [hsum1]]; ring
  dsimp only [φC] at ht0 ⊢; rw [ht0, hsk0, hvis0]; linarith [hld, hbal]

private theorem witness_phase_eq (α : Fin 3) (ψ : H1(wOmega)) :
    DiscretePhaseEq wOmega wRho (fun _ _ ↦ 1) (1 / 100) 1
      (fun α ↦ continuousRep (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1
        (witness_phi_mem α)))
      wPhiDagger wPhiElem wPhiElem 0 wGElem α ψ := by
  have hlp0 : ((0 : Lp ℝ 2 μ[wOmega]) : E(2) → ℝ) =ᵐ[μ[wOmega]] 0 := Lp.coeFn_zero ℝ 2 _
  rw [discretePhaseEq_iff]
  have hi1 : (∫ x in (wOmega : Set E(2)),
        W1p.value (discreteDeriv 1 (wPhiElem α) (wPhiElem α)) x * W1p.value ψ x) = 0 := by
    rw [discreteDeriv_def, sub_self, smul_zero]
    exact integral_const_grad_zero (by rw [← W1p.valueL_apply, map_zero]; exact hlp0)
  have hi2 : (∫ x in (wOmega : Set E(2)), continuousRep (lagrangeSpace_le_h1ContinuousSubmodule
        wOmega wCells 1 (witness_phi_mem α)) x *
      ∑ i, W1p.value ((0 : H1V(wOmega)) i) x * W1p.gradient ψ x i) = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [hlp0] with x hx; simp only [Pi.zero_apply] at hx ⊢
      have hv0 : ∀ i : Fin 2, W1p.value ((0 : H1V(wOmega)) i) x = 0 := fun _ ↦ by
        rw [PiLp.zero_apply, ← W1p.valueL_apply, map_zero]; exact hx
      rw [Fin.sum_univ_two, hv0 0, hv0 1]; ring)
  have hi3 : (∫ x in (wOmega : Set E(2)), (wRho α)⁻¹ * ∑ β : Fin 3, regMobilityMatrix
        (fun _ _ ↦ 1) (1 / 100) (fun γ ↦ wPhiDagger γ x) α β *
        ⟪W1p.gradient (wGElem β) x, W1p.gradient ψ x⟫_ℝ) = 0 := integral_eq_zero_of_ae (by
    filter_upwards [ae_all_iff.2 witness_grad_g] with x hx
    rw [show (∑ β : Fin 3, regMobilityMatrix (fun _ _ ↦ 1) (1 / 100) (fun γ ↦ wPhiDagger γ x)
          α β * ⟪W1p.gradient (wGElem β) x, W1p.gradient ψ x⟫_ℝ) = (∑ β : Fin 3,
        regMobilityMatrix (fun _ _ ↦ 1) (1 / 100) (fun γ ↦ wPhiDagger γ x) α β) *
        ⟪(-wG) • wJ, W1p.gradient ψ x⟫_ℝ from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by rw [hx β],
      sum_regMobilityMatrix_row, zero_mul, mul_zero]; rfl)
  rw [hi1, hi2, hi3]; ring

private theorem witness_chem_eq (α : Fin 3) (ξ : H1(wOmega)) :
    DiscreteChemEq wOmega wRho wPsi0 1 (fun _ _ ↦ 1)
      (fun β ↦ continuousRep (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1
        (witness_phi_mem β)))
      (fun β ↦ continuousRep (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1
        (witness_phi_mem β)))
      wPhiElem wGElem wLamElem α ξ := by
  let φC : Fin 3 → E(2) → ℝ := fun β ↦
    continuousRep (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1 (witness_phi_mem β))
  have hts : ∀ (q : Fin 3 → ℝ) (γ : Fin 3), timeAvgPartialPsi0 wPsi0 q q γ = 2 * q γ :=
    fun q γ ↦ by
      let D : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        ∑ δ : Fin 3, (2 * q δ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) δ
      have hhas : HasFDerivAt wPsi0 D q := HasFDerivAt.fun_sum (u := Finset.univ) fun δ _ ↦
        ((hasFDerivAt_apply (𝕜 := ℝ) δ q).pow 2).congr_fderiv (by ext v; simp)
      rw [timeAvgPartialPsi0_def, intervalIntegral.integral_congr (g := fun _ ↦ 2 * q γ)
        fun u _ ↦ by
          rw [show (fun β ↦ q β + u * (q β - q β)) = q from funext fun _ ↦ by ring, hhas.fderiv]
          simp [D, Pi.single_apply], intervalIntegral.integral_const, sub_zero, one_smul]
  have hgp : ∀ β : Fin 3,
      (W1p.gradient (wPhiElem β) : E(2) → E(2)) =ᵐ[μ[wOmega]] fun _ ↦ wAVals β • wJ := fun β ↦ by
    rw [wPhiElem, W1p.gradient_add, PDE.gradient_constW1p, zero_add]
    filter_upwards [grad_smul_ae (wAVals β) (coordW1p wOmega wHOmega.isBounded 1),
      gradient_coordW1p_ae wHOmega.isBounded 1] with x h1 h2; rw [h1, h2]
  rw [discreteChemEq_iff]
  have hi3 : (∫ x in (wOmega : Set E(2)), 1 * ∑ β : Fin 3, (1 : ℝ) *
        ⟪W1p.gradient (wPhiElem β) x, W1p.gradient ξ x⟫_ℝ) = 0 := integral_eq_zero_of_ae (by
    filter_upwards [ae_all_iff.2 hgp] with x hx
    simp only [Pi.zero_apply, Fin.sum_univ_three, hx 0, hx 1, hx 2, real_inner_smul_left,
      one_mul, wAVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  let f1 : E(2) → ℝ := fun x ↦ wRho α * W1p.value (wGElem α) x * W1p.value ξ x
  let f2 : E(2) → ℝ := fun x ↦ timeAvgPartialPsi0 wPsi0 (fun β ↦ φC β x) (fun β ↦ φC β x) α *
    W1p.value ξ x
  let f4 : E(2) → ℝ := fun x ↦ W1p.value wLamElem x * W1p.value ξ x
  have hi1 : Integrable f1 μ[wOmega] := ((integrable_val_mul (wGElem α) ξ).const_mul
    (wRho α)).congr (Eventually.of_forall fun _ ↦ by dsimp only [f1]; ring)
  have hvg : (W1p.value (wGElem α) : E(2) → ℝ) =ᵐ[μ[wOmega]]
      fun x ↦ (wRho α)⁻¹ * (2 * wCVals α) - wG * x 1 := by
    rw [wGElem]
    filter_upwards [W1p.value_sub_ae (PDE.constW1p wHOmega.isBounded.measure_lt_top
        ((wRho α)⁻¹ * (2 * wCVals α))) (wG • coordW1p wOmega wHOmega.isBounded 1),
      PDE.value_constW1p_ae wHOmega.isBounded.measure_lt_top ((wRho α)⁻¹ * (2 * wCVals α)),
      val_smul_ae wG (coordW1p wOmega wHOmega.isBounded 1),
      value_coordW1p_ae wHOmega.isBounded 1] with x h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1; rw [h1, h2, h3, h4]
  have hvl : (W1p.value wLamElem : E(2) → ℝ) =ᵐ[μ[wOmega]] fun x ↦ -(2 * wG) * x 1 := by
    rw [wLamElem]
    filter_upwards [val_smul_ae (-(2 * wG)) (coordW1p wOmega wHOmega.isBounded 1),
      value_coordW1p_ae wHOmega.isBounded 1] with x h1 h2; rw [h1, h2]
  have hφ_ae : (fun x ↦ φC α x) =ᵐ[μ[wOmega]] (W1p.value (wPhiElem α) : E(2) → ℝ) :=
    (value_ae_eq_continuousRep (lagrangeSpace_le_h1ContinuousSubmodule
      wOmega wCells 1 (witness_phi_mem α))).symm
  have hi2 : Integrable f2 μ[wOmega] := by
    have hae : (fun x ↦ 2 * W1p.value (wPhiElem α) x * W1p.value ξ x) =ᵐ[μ[wOmega]] f2 := by
      filter_upwards [hφ_ae] with x hval; dsimp only [f2]; rw [hts, hval]
    exact (((integrable_val_mul (wPhiElem α) ξ).const_mul 2).congr
      (Eventually.of_forall fun _ ↦ by ring)).congr hae
  have hi4 : Integrable f4 μ[wOmega] := integrable_val_mul wLamElem ξ
  change (∫ x in (wOmega : Set E(2)), f1 x) - (∫ x in (wOmega : Set E(2)), f2 x) -
    (∫ x in (wOmega : Set E(2)), 1 * ∑ β : Fin 3, (1 : ℝ) *
      ⟪W1p.gradient (wPhiElem β) x, W1p.gradient ξ x⟫_ℝ) -
    (∫ x in (wOmega : Set E(2)), f4 x) = 0
  rw [hi3, sub_zero, show (∫ x in (wOmega : Set E(2)), f1 x) -
      (∫ x in (wOmega : Set E(2)), f2 x) = ∫ x in (wOmega : Set E(2)), f1 x - f2 x from
      (integral_sub hi1 hi2).symm,
    show (∫ x in (wOmega : Set E(2)), f1 x - f2 x) - (∫ x in (wOmega : Set E(2)), f4 x) =
      ∫ x in (wOmega : Set E(2)), (f1 x - f2 x) - f4 x from (integral_sub (hi1.sub hi2) hi4).symm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hvg, hvl, ae_restrict_mem wOmega.isOpen.measurableSet] with x hgx hlamx hx
  have hφC := witness_phi_rep α (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1
    (witness_phi_mem α)) hx
  have hbal : wRho α * ((wRho α)⁻¹ * (2 * wCVals α) - wG * x 1) -
      2 * (wCVals α + wAVals α * x 1) - (-(2 * wG) * x 1) = 0 := by
    fin_cases α <;> norm_num [wRho, wCVals, wAVals] <;> ring
  dsimp only [Pi.zero_apply, f1, f2, f4, φC]; rw [hts, hφC, hgx, hlamx]
  calc (wRho α * ((wRho α)⁻¹ * (2 * wCVals α) - wG * x 1) * W1p.value ξ x -
        2 * (wCVals α + wAVals α * x 1) * W1p.value ξ x) - -(2 * wG) * x 1 * W1p.value ξ x
      = (wRho α * ((wRho α)⁻¹ * (2 * wCVals α) - wG * x 1) -
          2 * (wCVals α + wAVals α * x 1) - (-(2 * wG) * x 1)) * W1p.value ξ x := by ring
    _ = 0 := by rw [hbal, zero_mul]

private theorem witness_div_eq (q : H1(wOmega)) :
    DiscreteDivEq wOmega wRho (fun _ _ ↦ 1) (1 / 100) wPhiDagger 0 wGElem q := by
  have hlp0 : ((0 : Lp ℝ 2 μ[wOmega]) : E(2) → ℝ) =ᵐ[μ[wOmega]] 0 := Lp.coeFn_zero ℝ 2 _
  rw [discreteDivEq_iff]
  have hi1 : (∫ x in (wOmega : Set E(2)), PDE.sobolevDivL (0 : H1V(wOmega)) x * W1p.value q x)
      = 0 := integral_const_grad_zero (by rw [map_zero]; exact hlp0)
  have hi2 : (∫ x in (wOmega : Set E(2)), ∑ α : Fin 3, ∑ β : Fin 3, (wRho α)⁻¹ *
        regMobilityMatrix (fun _ _ ↦ 1) (1 / 100) (fun γ ↦ wPhiDagger γ x) α β *
        ⟪W1p.gradient (wGElem β) x, W1p.gradient q x⟫_ℝ) = 0 := integral_eq_zero_of_ae (by
    filter_upwards [ae_all_iff.2 witness_grad_g] with x hx
    simp only [Pi.zero_apply]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    let c : ℝ := ⟪(-wG) • wJ, W1p.gradient q x⟫_ℝ
    have hrow : ∀ β : Fin 3, (wRho α)⁻¹ * regMobilityMatrix (fun _ _ ↦ 1) (1 / 100)
          (fun γ ↦ wPhiDagger γ x) α β * ⟪W1p.gradient (wGElem β) x, W1p.gradient q x⟫_ℝ =
        ((wRho α)⁻¹ * c) *
          regMobilityMatrix (fun _ _ ↦ 1) (1 / 100) (fun γ ↦ wPhiDagger γ x) α β := fun β ↦ by
      rw [hx β]; dsimp only [c]; ring
    rw [Finset.sum_congr rfl fun β _ ↦ hrow β, ← Finset.mul_sum, sum_regMobilityMatrix_row,
      mul_zero])
  change (∫ x in (wOmega : Set E(2)), PDE.sobolevDivL (0 : H1V(wOmega)) x * W1p.value q x) +
    (∫ x in (wOmega : Set E(2)), ∑ α : Fin 3, ∑ β : Fin 3, (wRho α)⁻¹ * regMobilityMatrix
      (fun _ _ ↦ 1) (1 / 100) (fun γ ↦ wPhiDagger γ x) α β *
      ⟪W1p.gradient (wGElem β) x, W1p.gradient q x⟫_ℝ) = 0
  rw [hi1, hi2, add_zero]

private theorem witness_solves (nT : ℕ) :
    SolvesDiscreteScheme wOmega (lagrangeSpace wOmega wCells 1)
      (lagrangeSpace_le_h1ContinuousSubmodule wOmega wCells 1)
      (smoothDomainZeroNormalSubmodule (le_refl 2) wHOmega wRhoDom wCells) wRho (fun _ _ ↦ 1)
      (1 / 100) wG (-1) wJ wPsi0 1 (fun _ _ ↦ 1) (fun _ : Fin nT ↦ (1 : ℝ)) (fun _ _ ↦ 0)
      (fun _ _ ↦ 1) (fun _ ↦ wPhiDagger) (fun _ ↦ wPhiElem) (fun _ ↦ (0 : H1V(wOmega)))
      (fun _ ↦ wGElem) (fun _ ↦ wLamElem) := by
  have hg : ∀ α, wGElem α ∈ lagrangeSpace wOmega wCells 1 := fun α ↦
    (lagrangeSpace wOmega wCells 1).sub_mem (constW1p_mem_lagrangeSpace
      wHOmega.isBounded.measure_lt_top wCells 1 ((wRho α)⁻¹ * (2 * wCVals α)))
      ((lagrangeSpace wOmega wCells 1).smul_mem wG
        (coordW1p_mem_lagrangeSpace wHOmega.isBounded wCells le_rfl 1))
  obtain ⟨hl, hzm⟩ := witness_lam_zeroMean
  exact ⟨fun _ α ↦ witness_phi_mem α, fun _ ↦ zero_mem _, fun _ α ↦ hg α, fun _ ↦ ⟨hl, hzm⟩,
    fun _ ↦ ⟨fun w hw ↦ witness_mom_eq w hw, fun α ψ _ ↦ witness_phase_eq α ψ,
      fun α ξ _ ↦ witness_chem_eq α ξ, fun q _ ↦ witness_div_eq q.1⟩⟩

/-- Concrete intended-domain joint non-vacuity witness on the 2D unit disk with `P₁/P₂` spaces,
`N = 3` phases, unequal specific densities `![1, 2, 3]`, nonzero gravity `g = 981 / 100`, clamping
`δ = 1 / 100`, positive mobilities, positive capillary parameter `ε₀ = 1` with symmetric PSD
capillarity `κ = 1`, quadratic bulk potential `ψ₀(φ) = ∑ α, (φ α)²`, linear hydrostatic volume
fractions `φ_α(x) = c_α + a_α x₁` (`c = ![1/6, 1/3, 1/2]`, `a = ![g / 2, 0, -g / 2]`, so
`∑_α φ_α(x) = 1` pointwise on `Ω` and `∑_β κ_{αβ} ∇φ_β = 0`), zero velocity `v_h = 0`, nonzero
zero-mean hydrostatic pressure `λ_h = -(2 g) x₁`, and chemical potentials
`g_α = (2 c_α / ρ_α) - g x₁` (`∑_β \tilde M_{αβ} ∇g_β = 0` via row-sum vanishing). -/
theorem intendedDomain_threePhase_hydrostatic_witness (nT : ℕ) :
    let Ω : Opens E(2) := ⟨Metric.ball (0 : E(2)) 1, Metric.isOpen_ball⟩
    let hΩ : PDE.IsSmoothBoundedDomain (Ω : Set E(2)) :=
      PDE.isSmoothConnectedDomain_unitBall_fin2.isSmoothBoundedDomain
    let ρDom : E(2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
    let cells : Set (Set E(2)) := {Set.univ}
    let Vh := lagrangeSpace Ω cells 1
    let Xh := smoothDomainZeroNormalSubmodule (le_refl 2) hΩ ρDom cells
    let ρ : Fin 3 → ℝ := ![1, 2, 3]
    let m : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let δ : ℝ := 1 / 100
    let gGrav : ℝ := 981 / 100
    let barLam : ℝ := -1
    let jVec : E(2) := EuclideanSpace.single 1 1
    let ψ₀ : (Fin 3 → ℝ) → ℝ := fun φ ↦ ∑ α : Fin 3, (φ α) ^ 2
    let ε₀ : ℝ := 1
    let κ : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let τ : Fin nT → ℝ := fun _ ↦ 1
    let uStar : Fin nT → E(2) → E(2) := fun _ _ ↦ 0
    let νh : Fin nT → E(2) → ℝ := fun _ _ ↦ 1
    let cVals : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let aVals : Fin 3 → ℝ := ![gGrav / 2, 0, -(gGrav / 2)]
    let φh : Fin (nT + 1) → Fin 3 → H1(Ω) := fun _ α ↦
      PDE.constW1p hΩ.isBounded.measure_lt_top (cVals α) + aVals α • coordW1p Ω hΩ.isBounded 1
    let φDagger2 : Fin nT → Fin 3 → E(2) → ℝ := fun _ α x ↦ cVals α + aVals α * x 1
    let vh : Fin (nT + 1) → H1V(Ω) := fun _ ↦ 0
    let lamh : Fin nT → H1(Ω) := fun _ ↦ -(2 * gGrav) • coordW1p Ω hΩ.isBounded 1
    let gh : Fin nT → Fin 3 → H1(Ω) := fun _ α ↦
      PDE.constW1p hΩ.isBounded.measure_lt_top ((ρ α)⁻¹ * (2 * cVals α)) -
        gGrav • coordW1p Ω hΩ.isBounded 1
    (ContDiff ℝ ∞ ρDom ∧ (∀ x ∈ (Ω : Set E(2)), 0 < ρDom x) ∧
      (∀ x ∈ frontier (Ω : Set E(2)), ρDom x = 0) ∧
      (∀ x ∈ frontier (Ω : Set E(2)), ‖gradient ρDom x‖ = 1)) ∧
    (∀ α, 0 < ρ α) ∧ (∀ α β, m α β = m β α) ∧ (0 < δ) ∧ ContDiff ℝ 1 ψ₀ ∧
    (0 < ε₀) ∧ (∀ α β, κ α β = κ β α) ∧
    (∀ u : Fin 3 → E(2), 0 ≤ ∑ α, ∑ β, κ α β * ⟪u α, u β⟫_ℝ) ∧ (∀ n, 0 < τ n) ∧
    (∀ n α, AEStronglyMeasurable (φDagger2 n α) μ[Ω]) ∧
    SolvesDiscreteScheme Ω Vh (lagrangeSpace_le_h1ContinuousSubmodule Ω cells 1) Xh
      ρ m δ gGrav barLam jVec ψ₀ ε₀ κ τ uStar νh φDagger2 φh vh gh lamh ∧
    (∀ (k : Fin (nT + 1)) (hφk : ∀ α, φh k α ∈ h1ContinuousSubmodule Ω) (x : E(2)),
      x ∈ (Ω : Set E(2)) → ∑ α : Fin 3, continuousRep (hφk α) x = 1) ∧
    (∀ n : Fin nT, lamh n ≠ 0) := by
  have hκ_psd : ∀ u : Fin 3 → E(2), 0 ≤ ∑ α, ∑ β, (1 : ℝ) * ⟪u α, u β⟫_ℝ := fun u ↦ by
    have hsq : ∑ α, ∑ β, (1 : ℝ) * ⟪u α, u β⟫_ℝ = ‖∑ α, u α‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [inner_sum]; simp
    rw [hsq]; positivity
  have hlam_ne : wLamElem ≠ 0 := fun hzero ↦ by
    have hg0 : (W1p.gradient wLamElem : E(2) → E(2)) =ᵐ[μ[wOmega]] 0 := by
      rw [hzero, ← W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero E(2) 2 _
    have hae0 : (fun _ : E(2) ↦ -(2 * wG) • wJ) =ᵐ[μ[wOmega]] 0 :=
      witness_grad_lam.symm.trans hg0
    have : NeZero (volume.restrict (wOmega : Set E(2))) := ⟨fun h0 ↦
      PDE.isSmoothConnectedDomain_unitBall_fin2.measure_pos.ne'
        (by simpa [wOmega] using congrArg (fun μ : Measure E(2) ↦ μ Set.univ) h0)⟩
    obtain ⟨_, h0⟩ := hae0.exists; have h1 := congrArg (fun v : E(2) ↦ v 1) h0; simp [wG] at h1
  refine ⟨unitBall_definingFn_props, fun α ↦ by fin_cases α <;> norm_num [wRho], fun _ _ ↦ rfl,
    by norm_num, ContDiff.sum fun α _ ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) α).pow 2,
    by norm_num, fun _ _ ↦ rfl, hκ_psd, fun _ ↦ by norm_num,
    fun _ α ↦ (continuous_const.add (continuous_const.mul
      (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable,
    witness_solves nT, fun _ hφk x hx ↦ ?_, fun _ ↦ hlam_ne⟩
  change ∀ α, wPhiElem α ∈ h1ContinuousSubmodule wOmega at hφk
  change x ∈ (wOmega : Set E(2)) at hx; change (∑ α : Fin 3, continuousRep (hφk α) x) = 1
  rw [Fin.sum_univ_three, witness_phi_rep 0 (hφk 0) hx, witness_phi_rep 1 (hφk 1) hx,
    witness_phi_rep 2 (hφk 2) hx]
  simp only [wCVals, wAVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

end HydrostaticWitness

end Papers.arxiv_2606_12256

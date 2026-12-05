module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.Extension


/-!
# Space-Time Test-Field Continuity, Convective Vanishing, and Integrability

Continuity of smooth space-time test-field slices in $H^1(D; \mathbb{R}^3)$, vanishing of the
pure-swirl convective pairing against divergence-free test fields, and time-integrability of
forcing, time-derivative, and gradient pairings for `swirlVelExt P α` (`prop:extension`).

## Main declarations

* `continuous_cylH1GradInner_pair`, `testFieldH1Slice`, `continuousOn_testFieldH1Slice`.
* `swirlVelExt_convective_zero_slice`: slice vanishing of the convective pairing.
* `integrable_force_inner_testField`, `integrable_swirlVelExt_inner_deriv_testField`,
  `integrable_grad_pairing_testField`.

## Source correspondence (`main.tex`)

* Section 4, Proposition `\label{prop:extension}` (`\eqref{eq:weak-form}`):
  test-field pairing estimates for `swirlVelExt_isLerayHopfSolution`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian MeasureTheory
  Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Continuity of smooth test-field slices in $H^1(D; \mathbb{R}^3)$ and
$L^2(D; \mathbb{R}^3)$ -/

theorem continuous_cylH1GradInner_pair :
    Continuous (fun p : CylH1Ambient × CylH1Ambient ↦ cylH1GradInner p.1 p.2) := by
  have hcomp (i : Fin 3) :
      Continuous (fun p : CylH1Ambient × CylH1Ambient ↦
        ⟪TauCeti.W1p.gradient (p.1.ofLp i), TauCeti.W1p.gradient (p.2.ofLp i)⟫_ℝ) := by
    let proj_i : CylH1Ambient →+ TauCeti.W1p volume cylinderDomain 2 :=
      { toFun := fun w ↦ w.ofLp i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hcont_p : Continuous proj_i := by
      refine AddMonoidHomClass.continuous_of_bound proj_i 1 fun w ↦ ?_
      rw [one_mul]
      have hsq : ‖w.ofLp i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (f := fun j : Fin 3 ↦ ‖w.ofLp j‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hcont_g : Continuous (fun w : CylH1Ambient ↦ TauCeti.W1p.gradient (w.ofLp i)) :=
      (TauCeti.W1p.gradientL.continuous.comp hcont_p).congr fun w ↦
        TauCeti.W1p.gradientL_apply (w.ofLp i)
    exact (hcont_g.comp continuous_fst).inner (hcont_g.comp continuous_snd)
  have hsum :
      (fun p : CylH1Ambient × CylH1Ambient ↦ cylH1GradInner p.1 p.2) =
      fun p ↦
        (⟪TauCeti.W1p.gradient (p.1.ofLp 0), TauCeti.W1p.gradient (p.2.ofLp 0)⟫_ℝ +
          ⟪TauCeti.W1p.gradient (p.1.ofLp 1), TauCeti.W1p.gradient (p.2.ofLp 1)⟫_ℝ) +
          ⟪TauCeti.W1p.gradient (p.1.ofLp 2), TauCeti.W1p.gradient (p.2.ofLp 2)⟫_ℝ := by
    ext p
    simp [cylH1GradInner_def, Fin.sum_univ_three, add_assoc]
  rw [hsum]
  exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)

/-- Spatial $H^1(D; \mathbb{R}^3)$ slice $x \mapsto \varphi(x, s)$ of a smooth spacetime test
field $\varphi$ on $[0, T]$ (extended by $0$ outside $[0, T]$). -/
def testFieldH1Slice {T : ℝ} (φ : Spacetime3 → Vec3) {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) {I : Set ℝ} (hIcc : Icc 0 T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I)) (s : ℝ) : CylH1Ambient :=
  if hs : s ∈ Icc 0 T then
    toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩))
  else 0

theorem testFieldH1Slice_def {T : ℝ} (φ : Spacetime3 → Vec3) {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) {I : Set ℝ} (hIcc : Icc 0 T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I)) (s : ℝ) :
    testFieldH1Slice φ hU hc hIcc hφ_cd s =
      if hs : s ∈ Icc 0 T then
        toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩))
      else 0 := rfl

theorem continuousOn_testFieldH1Slice {T : ℝ} (φ : Spacetime3 → Vec3)
    {U : Set Vec3} (hU : IsOpen U) (hc : cylinderClosure ⊆ U) {I : Set ℝ} (hI : IsOpen I)
    (hIcc : Icc 0 T ⊆ I) (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I)) :
    ContinuousOn (testFieldH1Slice φ hU hc hIcc hφ_cd) (Icc 0 T) := by
  let K : Set Spacetime3 := cylinderClosure ×ˢ Icc 0 T
  have hK_comp : IsCompact K := isCompact_cylinderClosure.prod isCompact_Icc
  have hopen_φ : IsOpen (U ×ˢ I) := hU.prod hI
  have huc_φ : UniformContinuousOn φ K :=
    hK_comp.uniformContinuousOn_of_continuous (hφ_cd.continuousOn.mono (Set.prod_mono hc hIcc))
  have hgrad_cont (i j : Fin 3) :
      ContinuousOn (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ φ (y, z.2)) z.1 i j) K := by
    have hfd := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top))).continuousOn_fderiv_of_isOpen
      hopen_φ le_rfl).clm_apply (continuousOn_const (c := (single j (1 : ℝ), (0 : ℝ))))
    refine (hfd.mono (Set.prod_mono hc hIcc)).congr fun z hz ↦ ?_
    rw [velGradOfField_def, gradient]
    have hproj_j : ((toDual ℝ Vec3).symm (fderiv ℝ (fun y ↦ φ (y, z.2) i) z.1)) j =
        fderiv ℝ (fun y ↦ φ (y, z.2) i) z.1 (single j (1 : ℝ)) := by
      have h1 : ⟪(toDual ℝ Vec3).symm (fderiv ℝ (fun y ↦ φ (y, z.2) i) z.1),
          single j (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ φ (y, z.2) i) z.1 (single j (1 : ℝ)) := by
        rw [toDual_symm_apply]
      rw [← h1, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    rw [hproj_j]
    have hdiff_q : DifferentiableAt ℝ (fun q : Spacetime3 ↦ φ q i) (z.1, z.2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top))).differentiableOn
        one_ne_zero).differentiableAt (hopen_φ.mem_nhds ⟨hc hz.1, hIcc hz.2⟩)
    have hslice : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
        (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j (1 : ℝ)))
      (hdiff_q.hasFDerivAt.comp z.1 hslice).fderiv
  have huc_g (p : Fin 3 × Fin 3) :
      UniformContinuousOn
        (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ φ (y, z.2)) z.1 p.1 p.2) K :=
    hK_comp.uniformContinuousOn_of_continuous (hgrad_cont p.1 p.2)
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  let V_meas : ℝ := (cylDomainMeas univ).toReal
  have hV_nonneg : 0 ≤ V_meas := ENNReal.toReal_nonneg
  let η : ℝ := ε / (4 * Real.sqrt (V_meas + 1))
  have hη_pos : 0 < η := div_pos hε (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc_φ η hη_pos
  have hδg_ex : ∀ p : Fin 3 × Fin 3, ∃ δ > 0, ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      dist z₁ z₂ < δ →
      dist (velGradOfField (fun y ↦ φ (y, z₁.2)) z₁.1 p.1 p.2)
        (velGradOfField (fun y ↦ φ (y, z₂.2)) z₂.1 p.1 p.2) < η :=
    fun p ↦ Metric.uniformContinuousOn_iff.mp (huc_g p) η hη_pos
  choose δg hδg_pos hδg using hδg_ex
  let δ : ℝ := min δ₀ (Finset.univ.inf' Finset.univ_nonempty δg)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hδg_pos p)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hgrad_slice_cont (i j : Fin 3) (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      ContinuousOn (fun x ↦ velGradOfField (fun y ↦ φ (y, τ)) x i j) U :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
      (velGradOfField_contDiffOn_zero hU
        ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ hx ↦ ⟨hx, hIcc hτ⟩))).continuousOn)
  have hgr_cont (i : Fin 3) :
      ContinuousOn (fun x ↦ ∑ j : Fin 3,
        (velGradOfField (fun y ↦ φ (y, s)) x i j -
          velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2) U :=
    continuousOn_sum_fin3 fun j ↦
      ((hgrad_slice_cont i j s hs).sub (hgrad_slice_cont i j s₀ hs₀)).pow 2
  have hnorm_sq :
      ‖testFieldH1Slice φ hU hc hIcc hφ_cd s - testFieldH1Slice φ hU hc hIcc hφ_cd s₀‖ ^ 2 =
      ∫ x in cylinderSet,
        (‖φ (x, s) - φ (x, s₀)‖ ^ 2 +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (velGradOfField (fun y ↦ φ (y, s)) x i j -
              velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2) := by
    let w : CylH1Ambient :=
      testFieldH1Slice φ hU hc hIcc hφ_cd s - testFieldH1Slice φ hU hc hIcc hφ_cd s₀
    have hws : testFieldH1Slice φ hU hc hIcc hφ_cd s =
        toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩)) := by
      simp [testFieldH1Slice, hs]
    have hws₀ : testFieldH1Slice φ hU hc hIcc hφ_cd s₀ =
        toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs₀⟩)) := by
      simp [testFieldH1Slice, hs₀]
    change ‖w‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    have hcomp (i : Fin 3) :
        ‖w.ofLp i‖ ^ 2 =
          (∫ x in cylinderSet, (φ (x, s) i - φ (x, s₀) i) ^ 2) +
          (∫ x in cylinderSet, ∑ j : Fin 3,
            (velGradOfField (fun y ↦ φ (y, s)) x i j -
              velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2) := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      congr 1
      · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        have hwi : w.ofLp i =
            (toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
              (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩))).ofLp i -
            (toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
              (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs₀⟩))).ofLp i :=
          by simp [w, hws, hws₀, PiLp.sub_apply]
        have hvsub := TauCeti.W1p.value_sub_ae
          ((toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩))).ofLp i)
          ((toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs₀⟩))).ofLp i)
        rw [← hwi] at hvsub
        filter_upwards [hvsub,
          toCylH1OfContDiff_value_ae hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩)) i,
          toCylH1OfContDiff_value_ae hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs₀⟩)) i]
          with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
        simp [sq]
      · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        have hwi : w.ofLp i =
            (toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
              (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩))).ofLp i -
            (toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
              (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs₀⟩))).ofLp i :=
          by simp [w, hws, hws₀, PiLp.sub_apply]
        have hgsub : TauCeti.W1p.gradient (w.ofLp i) =ᵐ[cylDomainMeas]
            TauCeti.W1p.gradient
              ((toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
                (contDiff_id.prodMk contDiff_const).contDiffOn
                (fun _ hx ↦ ⟨hx, hIcc hs⟩))).ofLp i) -
            TauCeti.W1p.gradient
              ((toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
                (contDiff_id.prodMk contDiff_const).contDiffOn
                (fun _ hx ↦ ⟨hx, hIcc hs₀⟩))).ofLp i) := by
          rw [hwi, TauCeti.W1p.gradient_sub]
          exact Lp.coeFn_sub _ _
        filter_upwards [hgsub,
          toCylH1OfContDiff_gradient_ae hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs⟩)) i,
          toCylH1OfContDiff_gradient_ae hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, hIcc hs₀⟩)) i]
          with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, PiLp.inner_apply, Fin.sum_univ_three]
        simp [velGradOfField_def, sq, Fin.sum_univ_three]
    simp_rw [hcomp, Finset.sum_add_distrib]
    have hint_val (i : Fin 3) :
        IntegrableOn (fun x ↦ (φ (x, s) i - φ (x, s₀) i) ^ 2) cylinderSet volume :=
      integrableOn_cyl_of_continuousOn hc
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun _ hx ↦ ⟨hx, hIcc hs⟩))).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              (fun _ hx ↦ ⟨hx, hIcc hs₀⟩)))).pow 2)
    have hint_gr (i : Fin 3) :
        IntegrableOn (fun x ↦ ∑ j : Fin 3,
          (velGradOfField (fun y ↦ φ (y, s)) x i j -
            velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2) cylinderSet volume :=
      integrableOn_cyl_of_continuousOn hc (hgr_cont i)
    have hint_val_sum :
        IntegrableOn (fun x ↦ ∑ i : Fin 3, (φ (x, s) i - φ (x, s₀) i) ^ 2) cylinderSet volume := by
      have heq : (fun x ↦ ∑ i : Fin 3, (φ (x, s) i - φ (x, s₀) i) ^ 2) =
          fun x ↦ ((φ (x, s) 0 - φ (x, s₀) 0) ^ 2 + (φ (x, s) 1 - φ (x, s₀) 1) ^ 2) +
            (φ (x, s) 2 - φ (x, s₀) 2) ^ 2 := by
        ext x; simp [Fin.sum_univ_three, add_assoc]
      rw [heq]
      exact ((hint_val 0).add (hint_val 1)).add (hint_val 2)
    have hint_gr_sum :
        IntegrableOn (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          (velGradOfField (fun y ↦ φ (y, s)) x i j -
            velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2) cylinderSet volume := by
      have heq : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          (velGradOfField (fun y ↦ φ (y, s)) x i j -
            velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2) =
          fun x ↦
            ((∑ j : Fin 3,
                (velGradOfField (fun y ↦ φ (y, s)) x 0 j -
                  velGradOfField (fun y ↦ φ (y, s₀)) x 0 j) ^ 2) +
              (∑ j : Fin 3,
                (velGradOfField (fun y ↦ φ (y, s)) x 1 j -
                  velGradOfField (fun y ↦ φ (y, s₀)) x 1 j) ^ 2)) +
              (∑ j : Fin 3,
                (velGradOfField (fun y ↦ φ (y, s)) x 2 j -
                  velGradOfField (fun y ↦ φ (y, s₀)) x 2 j) ^ 2) := by
        ext x; simp [Fin.sum_univ_three, add_assoc]
      rw [heq]
      exact ((hint_gr 0).add (hint_gr 1)).add (hint_gr 2)
    rw [← integrable_sum_fin3 hint_val, ← integrable_sum_fin3 hint_gr,
      ← integral_add hint_val_sum hint_gr_sum]
    refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
    have hnorm_v : ‖φ (x, s) - φ (x, s₀)‖ ^ 2 = ∑ i : Fin 3, (φ (x, s) i - φ (x, s₀) i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_v]
  have hpt_bound : ∀ x ∈ cylinderSet,
      ‖φ (x, s) - φ (x, s₀)‖ ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (velGradOfField (fun y ↦ φ (y, s)) x i j -
            velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2 ≤
      10 * η ^ 2 := by
    intro x hx
    have hxs : (x, s) ∈ K := ⟨cylinderSet_subset_cylinderClosure hx, hs⟩
    have hxs₀ : (x, s₀) ∈ K := ⟨cylinderSet_subset_cylinderClosure hx, hs₀⟩
    have hdist_z : dist (x, s) (x, s₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hdist
    have hφ_lt : ‖φ (x, s) - φ (x, s₀)‖ < η := by
      rw [← dist_eq_norm]
      exact hδ₀ (x, s) hxs (x, s₀) hxs₀ (lt_of_lt_of_le hdist_z (min_le_left _ _))
    have hg_lt (i j : Fin 3) :
        |velGradOfField (fun y ↦ φ (y, s)) x i j -
          velGradOfField (fun y ↦ φ (y, s₀)) x i j| < η := by
      rw [← Real.dist_eq]
      have hle_p : δ ≤ δg (i, j) :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (i, j)))
      exact hδg (i, j) (x, s) hxs (x, s₀) hxs₀ (lt_of_lt_of_le hdist_z hle_p)
    have h1 : ‖φ (x, s) - φ (x, s₀)‖ ^ 2 ≤ η ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hφ_lt.le 2
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3,
        (velGradOfField (fun y ↦ φ (y, s)) x i j -
          velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2 ≤ 9 * η ^ 2 := by
      have hterm (i j : Fin 3) :
          (velGradOfField (fun y ↦ φ (y, s)) x i j -
            velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_lt i j).le 2
      calc ∑ i : Fin 3, ∑ j : Fin 3,
            (velGradOfField (fun y ↦ φ (y, s)) x i j -
              velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, η ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = 9 * η ^ 2 := by simp; ring
    linarith
  have hint_lhs : IntegrableOn (fun x ↦
      ‖φ (x, s) - φ (x, s₀)‖ ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (velGradOfField (fun y ↦ φ (y, s)) x i j -
            velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2) cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc
      ((((hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx ↦ ⟨hx, hIcc hs⟩)).sub
        (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hx ↦ ⟨hx, hIcc hs₀⟩))).norm.pow 2).add
        (continuousOn_sum_fin3 fun i ↦ hgr_cont i))
  have hint_rhs : IntegrableOn (fun _ : Vec3 ↦ 10 * η ^ 2) cylinderSet volume :=
    integrableOn_const (hs := by
      simpa [cylDomainMeas_def] using measure_ne_top cylDomainMeas univ)
  have hle_int :
      ‖testFieldH1Slice φ hU hc hIcc hφ_cd s - testFieldH1Slice φ hU hc hIcc hφ_cd s₀‖ ^ 2 ≤
      10 * η ^ 2 * V_meas := by
    rw [hnorm_sq]
    calc ∫ x in cylinderSet,
          (‖φ (x, s) - φ (x, s₀)‖ ^ 2 +
            ∑ i : Fin 3, ∑ j : Fin 3,
              (velGradOfField (fun y ↦ φ (y, s)) x i j -
                velGradOfField (fun y ↦ φ (y, s₀)) x i j) ^ 2)
        ≤ ∫ _ in cylinderSet, (10 * η ^ 2) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_cylinderSet hpt_bound
      _ = 10 * η ^ 2 * V_meas := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          dsimp [Measure.real, V_meas]
          rw [cylDomainMeas_def, Measure.restrict_apply_univ]
  have hlt_eps_sq :
      ‖testFieldH1Slice φ hU hc hIcc hφ_cd s - testFieldH1Slice φ hU hc hIcc hφ_cd s₀‖ ^ 2 <
        ε ^ 2 := by
    have hη_sq : 10 * η ^ 2 * V_meas = (10 / 16 : ℝ) * (V_meas / (V_meas + 1)) * ε ^ 2 := by
      dsimp [η]
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
      field_simp
      ring
    have hfrac : V_meas / (V_meas + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcoeff : (10 / 16 : ℝ) * (V_meas / (V_meas + 1)) < 1 := by nlinarith
    have hlt : 10 * η ^ 2 * V_meas < ε ^ 2 := by
      rw [hη_sq]
      nlinarith [sq_pos_of_pos hε]
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt_eps_sq

/-! ### 2. Slice vanishing of the convective term and integrability helpers -/

theorem swirlVelExt_convective_zero_slice (P : AnnularBump) (α : ℝ)
    {φ : Spacetime3 → Vec3} (hφ_V : ∀ t ∈ Icc 0 P.T, (fun x ↦ φ (x, t)) ∈ scriptV)
    {s : ℝ} (hs : s ∈ Ioo 0 P.T) :
    ∫ x in cylinderSet,
      convPairing (swirlVelExt P α (x, s)) (velGradOfField (fun y ↦ φ (y, s)) x) = 0 := by
  simp_rw [swirlVelExt_of_lt hs.2]
  let vs : scriptV := ⟨fun x ↦ swirlVel P α (x, s), swirlVel_mem_scriptV P α hs.1.le hs.2⟩
  let ψs : scriptV := ⟨fun x ↦ φ (x, s), hφ_V s ⟨hs.1.le, hs.2.le⟩⟩
  obtain ⟨U₁, hU₁, hc₁, hφs_cd⟩ := ψs.2.1
  have h_ibp_i (i : Fin 3) :
      ∫ x in cylinderSet,
        ⟪(vs : Vec3 → Vec3) x,
          ∇ (fun y ↦ (vs : Vec3 → Vec3) y i * (ψs : Vec3 → Vec3) y i) x⟫_ℝ = 0 := by
    have hqi_cd : ContDiffOn ℝ 1
        (fun y ↦ (vs : Vec3 → Vec3) y i * (ψs : Vec3 → Vec3) y i) U₁ := by
      have hv_i : ContDiffOn ℝ 1 (fun y ↦ (vs : Vec3 → Vec3) y i) U₁ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
          ((contDiff_swirlVel_space α hs.2).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))).mono
          (subset_univ _)
      have hψ_i : ContDiffOn ℝ 1 (fun y ↦ (ψs : Vec3 → Vec3) y i) U₁ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
          (hφs_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      exact hv_i.mul hψ_i
    exact setIntegral_inner_gradient_eq_zero_of_scriptV vs hU₁ hc₁ hqi_cd
  have hsum_pt : ∀ x ∈ cylinderSet,
      (∑ i : Fin 3,
        ⟪(vs : Vec3 → Vec3) x,
          ∇ (fun y ↦ (vs : Vec3 → Vec3) y i * (ψs : Vec3 → Vec3) y i) x⟫_ℝ) =
      ⟪TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x, (ψs : Vec3 → Vec3) x⟫_ℝ +
        convPairing ((vs : Vec3 → Vec3) x) (velGradOfField (ψs : Vec3 → Vec3) x) := by
    intro x hx
    have hvx : DifferentiableAt ℝ (vs : Vec3 → Vec3) x :=
      ((contDiff_swirlVel_space α hs.2).differentiable (by simp)).differentiableAt
    have hψx : DifferentiableAt ℝ (ψs : Vec3 → Vec3) x :=
      (hφs_cd.differentiableOn (by simp)).differentiableAt
        (hU₁.mem_nhds (hc₁ (cylinderSet_subset_cylinderClosure hx)))
    have hterm (i : Fin 3) :
        ⟪(vs : Vec3 → Vec3) x,
          ∇ (fun y ↦ (vs : Vec3 → Vec3) y i * (ψs : Vec3 → Vec3) y i) x⟫_ℝ =
          (∑ j : Fin 3, ∇ (fun y ↦ (vs : Vec3 → Vec3) y i) x j *
            (vs : Vec3 → Vec3) x j * (ψs : Vec3 → Vec3) x i) +
          (∑ j : Fin 3, (vs : Vec3 → Vec3) x i * (vs : Vec3 → Vec3) x j *
            velGradOfField (ψs : Vec3 → Vec3) x i j) := by
      have hvi : DifferentiableAt ℝ (fun y ↦ (vs : Vec3 → Vec3) y i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hvx
      have hψi : DifferentiableAt ℝ (fun y ↦ (ψs : Vec3 → Vec3) y i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hψx
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      have hgrad_prod : ∇ (fun y ↦ (vs : Vec3 → Vec3) y i * (ψs : Vec3 → Vec3) y i) x j =
          ∇ (fun y ↦ (vs : Vec3 → Vec3) y i) x j * (ψs : Vec3 → Vec3) x i +
            (vs : Vec3 → Vec3) x i * ∇ (fun y ↦ (ψs : Vec3 → Vec3) y i) x j := by
        rw [gradient, gradient, gradient]
        have hmul := hvi.hasFDerivAt.mul hψi.hasFDerivAt
        change ((toDual ℝ Vec3).symm
          (fderiv ℝ ((fun y ↦ (vs : Vec3 → Vec3) y i) * fun y ↦ (ψs : Vec3 → Vec3) y i) x)) j =
          _
        rw [hmul.fderiv]
        have hlin (L₁ L₂ : Vec3 →L[ℝ] ℝ) : ((toDual ℝ Vec3).symm (L₁ + L₂)) j =
            ((toDual ℝ Vec3).symm L₁) j + ((toDual ℝ Vec3).symm L₂) j := by
          rw [map_add]; rfl
        have hsm (c : ℝ) (L : Vec3 →L[ℝ] ℝ) : ((toDual ℝ Vec3).symm (c • L)) j =
            c * ((toDual ℝ Vec3).symm L) j := by
          rw [map_smul]; rfl
        rw [hlin, hsm, hsm]
        ring
      rw [hgrad_prod, velGradOfField_def]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [TauCeti.PDE.directionalConvection_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    have hf_i : fderiv ℝ (vs : Vec3 → Vec3) x ((vs : Vec3 → Vec3) x) i =
        ∑ j : Fin 3, ∇ (fun y ↦ (vs : Vec3 → Vec3) y i) x j * (vs : Vec3 → Vec3) x j := by
      have h1 : fderiv ℝ (vs : Vec3 → Vec3) x ((vs : Vec3 → Vec3) x) i =
          ⟪∇ (fun y ↦ (vs : Vec3 → Vec3) y i) x, (vs : Vec3 → Vec3) x⟫_ℝ := by
        rw [inner_gradient_left]
        have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hvx.hasFDerivAt
        exact (congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L ((vs : Vec3 → Vec3) x)) hcomp.fderiv).symm
      rw [h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hf_i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨hNS, hStokes⟩ := swirl_isClassicalNS_and_Stokes (P := P) (α := α)
  obtain ⟨hEqNS0, _⟩ := hNS
  obtain ⟨hSt, _⟩ := hStokes
  obtain ⟨_, _, _, hEqNS⟩ := hEqNS0 s ⟨hs.1.le, hs.2⟩
  obtain ⟨_, _, _, hEqSt⟩ := hSt s ⟨hs.1.le, hs.2⟩
  have hconv_grad : ∀ x ∈ cylinderSet,
      TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x +
        ∇ (fun y ↦ swirlPress P α (y, s)) x = 0 := by
    intro x hx
    have h1 := (hEqNS x hx).2
    have h2 := (hEqSt x hx).2
    have hgrad0 : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
    rw [hgrad0, add_zero] at h2
    dsimp only at h1
    rw [one_smul] at h1
    have hsub : (deriv (fun τ ↦ swirlVel P α (x, τ)) s +
        TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
          (fun y ↦ swirlVel P α (y, s)) x -
        laplacian (fun y ↦ swirlVel P α (y, s)) x +
        ∇ (fun y ↦ swirlPress P α (y, s)) x) -
        (deriv (fun τ ↦ swirlVel P α (x, τ)) s -
          laplacian (fun y ↦ swirlVel P α (y, s)) x) = 0 := by
      rw [h1, h2, sub_self]
    dsimp only [vs]
    abel_nf at hsub ⊢
    exact hsub
  have hconv_int :
      ∫ x in cylinderSet,
        ⟪TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x,
          (ψs : Vec3 → Vec3) x⟫_ℝ = 0 := by
    have hpt_neg : ∀ x ∈ cylinderSet,
        ⟪TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x, (ψs : Vec3 → Vec3) x⟫_ℝ =
          -⟪(ψs : Vec3 → Vec3) x, ∇ (fun y ↦ swirlPress P α (y, s)) x⟫_ℝ := by
      intro x hx
      have hcg := hconv_grad x hx
      have heq_dc : TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x =
          -∇ (fun y ↦ swirlPress P α (y, s)) x := eq_neg_of_add_eq_zero_left hcg
      rw [heq_dc, inner_neg_left, real_inner_comm]
    rw [setIntegral_congr_fun measurableSet_cylinderSet hpt_neg, integral_neg,
      setIntegral_inner_gradient_eq_zero_of_scriptV ψs isOpen_univ (subset_univ _)
        ((contDiff_swirlPress_space α hs.2).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)),
      neg_zero]
  have hint_i (i : Fin 3) :
      IntegrableOn (fun x ↦
        ⟪(vs : Vec3 → Vec3) x,
          ∇ (fun y ↦ (vs : Vec3 → Vec3) y i * (ψs : Vec3 → Vec3) y i) x⟫_ℝ)
        cylinderSet volume := by
    have hqi_cd : ContDiffOn ℝ 1
        (fun y ↦ (vs : Vec3 → Vec3) y i * (ψs : Vec3 → Vec3) y i) U₁ := by
      have hv_i : ContDiffOn ℝ 1 (fun y ↦ (vs : Vec3 → Vec3) y i) U₁ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
          ((contDiff_swirlVel_space α hs.2).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))).mono
          (subset_univ _)
      have hψ_i : ContDiffOn ℝ 1 (fun y ↦ (ψs : Vec3 → Vec3) y i) U₁ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
          (hφs_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      exact hv_i.mul hψ_i
    exact integrableOn_cyl_of_continuousOn hc₁
      (((contDiff_swirlVel_space α hs.2).continuous.continuousOn.mono (subset_univ _)).inner
        ((toDual ℝ Vec3).symm.continuous.comp_continuousOn
          (hqi_cd.continuousOn_fderiv_of_isOpen hU₁ le_rfl)))
  have htot_zero :
      ∫ x in cylinderSet,
        (⟪TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x, (ψs : Vec3 → Vec3) x⟫_ℝ +
          convPairing ((vs : Vec3 → Vec3) x) (velGradOfField (ψs : Vec3 → Vec3) x)) = 0 := by
    rw [← setIntegral_congr_fun measurableSet_cylinderSet hsum_pt, integrable_sum_fin3 hint_i]
    simp_rw [h_ibp_i, Finset.sum_const_zero]
  have hint_dc : IntegrableOn
      (fun x ↦ ⟪TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x,
        (ψs : Vec3 → Vec3) x⟫_ℝ) cylinderSet volume := by
    have hdc_cont : ContinuousOn
        (fun x ↦ TauCeti.PDE.directionalConvection (vs : Vec3 → Vec3) vs x) U₁ := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp_continuousOn
        ?_
      rw [continuousOn_pi]
      intro i
      have hfd := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        ((contDiff_swirlVel_space α hs.2).contDiffOn.of_le
          (WithTop.coe_le_coe.mpr le_top))).continuousOn_fderiv_of_isOpen
        isOpen_univ le_rfl).clm_apply
        ((contDiff_swirlVel_space α hs.2).continuous.continuousOn)
      refine (hfd.mono (subset_univ _)).congr fun x _ ↦ ?_
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (((contDiff_swirlVel_space α hs.2).differentiable (by simp)).differentiableAt.hasFDerivAt))
      exact (congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L ((vs : Vec3 → Vec3) x)) hcomp.fderiv).symm
    exact integrableOn_cyl_of_continuousOn hc₁ (hdc_cont.inner hφs_cd.continuousOn)
  have hint_cp : IntegrableOn
      (fun x ↦ convPairing ((vs : Vec3 → Vec3) x) (velGradOfField (ψs : Vec3 → Vec3) x))
      cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc₁ (by
      refine continuousOn_sum_fin3 fun i ↦ continuousOn_sum_fin3 fun j ↦ ?_
      have hvi : ContinuousOn (fun x ↦ (vs : Vec3 → Vec3) x i) U₁ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (contDiff_swirlVel_space α hs.2).continuous).continuousOn
      have hvj : ContinuousOn (fun x ↦ (vs : Vec3 → Vec3) x j) U₁ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (contDiff_swirlVel_space α hs.2).continuous).continuousOn
      have hgij : ContinuousOn (fun x ↦ velGradOfField (ψs : Vec3 → Vec3) x i j) U₁ :=
        (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
          (velGradOfField_contDiffOn_zero hU₁
            (hφs_cd.of_le (WithTop.coe_le_coe.mpr le_top))).continuousOn)
      exact (hvi.mul hvj).mul hgij)
  rw [integral_add hint_dc hint_cp, hconv_int, zero_add] at htot_zero
  exact htot_zero

theorem integrable_force_inner_testField (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {φ : Spacetime3 → Vec3} {U : Set Vec3} {I : Set ℝ}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hI : IsOpen I) (hIcc : Icc 0 P.T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I)) :
    Integrable (fun z ↦ ⟪swirlForce P α z, φ z⟫_ℝ)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
  have hf_unpack := memMixedLp_cyl_mp
    (by simp [ENNReal.ofReal_one]) (by simp [ENNReal.ofReal_one])
    (force_memMixedLp_one_two P hα0 hα1)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_cylinderClosure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hφ_cd.continuousOn.mono (Set.prod_mono hc hIcc))
  have haes_f : AEStronglyMeasurable (swirlForce P α)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
    hf_unpack.1
  have hle_m : cylDomainMeas.prod (timeIntervalMeas P.T) ≤ volume.restrict (U ×ˢ I) := by
    rw [cylDomainMeas_def, timeIntervalMeas_def, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_mono
      (Set.prod_mono (cylinderSet_subset_cylinderClosure.trans hc)
        (Ioo_subset_Icc_self.trans hIcc)) le_rfl
  have haes_φ : AEStronglyMeasurable φ (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
    (hφ_cd.continuousOn.aestronglyMeasurable (hU.measurableSet.prod hI.measurableSet)).mono_measure
      hle_m
  have haes_swap : AEStronglyMeasurable
      (fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), φ (p.2, p.1)⟫_ℝ)
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    (haes_f.inner haes_φ).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving
  have hint_swap : Integrable
      (fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), φ (p.2, p.1)⟫_ℝ)
      ((timeIntervalMeas P.T).prod cylDomainMeas) := by
    rw [integrable_prod_iff haes_swap]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_unpack.2.1]
        with t ht hft_slice
      have hft_2 : MemLp (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas := by
        simpa [ENNReal.ofReal_ofNat] using hft_slice
      refine ((hft_2.integrable_norm_pow two_ne_zero).add
        (integrable_const (max 0 Mφ ^ 2))).mono'
        (hft_2.aestronglyMeasurable.inner ((hφ_cd.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx ↦ ⟨hc (cylinderSet_subset_cylinderClosure hx), hIcc ⟨ht.1.le, ht.2.le⟩⟩)
          ).aestronglyMeasurable measurableSet_cylinderSet))
        (ae_restrict_mem measurableSet_cylinderSet |>.mono fun x hx ↦ ?_)
      change ‖⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ‖ ≤
        ‖swirlForce P α (x, t)‖ ^ 2 + max 0 Mφ ^ 2
      rw [Real.norm_eq_abs]
      have hφx : ‖φ (x, t)‖ ≤ max 0 Mφ :=
        (hMφ (x, t) ⟨cylinderSet_subset_cylinderClosure hx, ⟨ht.1.le, ht.2.le⟩⟩).trans
          (le_max_right 0 Mφ)
      calc |⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ|
          ≤ ‖swirlForce P α (x, t)‖ * ‖φ (x, t)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖swirlForce P α (x, t)‖ ^ 2 + max 0 Mφ ^ 2 := by
            nlinarith [sq_nonneg (‖swirlForce P α (x, t)‖ - max 0 Mφ),
              norm_nonneg (swirlForce P α (x, t))]
    · have hf_t : Integrable
          (fun t ↦ (eLpNorm (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas).toReal)
          (timeIntervalMeas P.T) := by
        rw [← memLp_one_iff_integrable]
        simpa [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using hf_unpack.2.2
      let Cφ : ℝ := max 0 Mφ * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2)
      refine (hf_t.mul_const Cφ).mono' haes_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_unpack.2.1]
        with t ht hft_slice
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hft_2 : MemLp (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas := by
        simpa [ENNReal.ofReal_ofNat] using hft_slice
      have hφ_memLp : MemLp (fun x ↦ φ (x, t)) 2 cylDomainMeas :=
        memLp_of_contDiffOn_open_cylinderClosure hU hc
          ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn
            (fun _ hx ↦ ⟨hx, hIcc ⟨ht.1.le, ht.2.le⟩⟩))
      have hle1 : ∫ x in cylinderSet, ‖⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ‖ ≤
          ∫ x in cylinderSet, ‖swirlForce P α (x, t)‖ * ‖φ (x, t)‖ := by
        refine integral_mono_ae
          (((hft_2.integrable_norm_pow two_ne_zero).add
            (hφ_memLp.integrable_norm_pow two_ne_zero)).mono'
            (hft_2.aestronglyMeasurable.inner hφ_memLp.aestronglyMeasurable).norm
            (Filter.Eventually.of_forall fun x ↦ by
              change ‖‖⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ‖‖ ≤
                ‖swirlForce P α (x, t)‖ ^ 2 + ‖φ (x, t)‖ ^ 2
              rw [norm_norm]
              calc ‖⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ‖
                  ≤ ‖swirlForce P α (x, t)‖ * ‖φ (x, t)‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖swirlForce P α (x, t)‖ ^ 2 + ‖φ (x, t)‖ ^ 2 := by
                    nlinarith [sq_nonneg (‖swirlForce P α (x, t)‖ - ‖φ (x, t)‖)]))
          (((hft_2.integrable_norm_pow two_ne_zero).add
            (hφ_memLp.integrable_norm_pow two_ne_zero)).mono'
            (hft_2.aestronglyMeasurable.norm.mul hφ_memLp.aestronglyMeasurable.norm)
            (Filter.Eventually.of_forall fun x ↦ by
              change ‖‖swirlForce P α (x, t)‖ * ‖φ (x, t)‖‖ ≤
                ‖swirlForce P α (x, t)‖ ^ 2 + ‖φ (x, t)‖ ^ 2
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              nlinarith [sq_nonneg (‖swirlForce P α (x, t)‖ - ‖φ (x, t)‖)]))
          (Filter.Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)
      have hφ_eLp : (eLpNorm (fun x ↦ φ (x, t)) 2 cylDomainMeas).toReal ≤ Cφ := by
        have h0 := eLpNorm_le_of_ae_bound hφ_memLp.aestronglyMeasurable
          (p := 2) (C := max 0 Mφ) ?_
        · have hfin : cylDomainMeas univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal (max 0 Mφ) ≠
              (∞ : ℝ≥0∞) :=
            ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
              ENNReal.ofReal_ne_top
          calc (eLpNorm (fun x ↦ φ (x, t)) 2 cylDomainMeas).toReal
              ≤ (cylDomainMeas univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
                  ENNReal.ofReal (max 0 Mφ)).toReal :=
                ENNReal.toReal_mono hfin h0
            _ = Cφ := by
                dsimp [Cφ]
                rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
                  ENNReal.toReal_ofReal (le_max_left 0 Mφ), mul_comm]
                norm_num
        · filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
          exact (hMφ (x, t) ⟨cylinderSet_subset_cylinderClosure hx, ⟨ht.1.le, ht.2.le⟩⟩).trans
            (le_max_right 0 Mφ)
      calc ∫ x in cylinderSet, ‖⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ‖
          ≤ ∫ x in cylinderSet, ‖swirlForce P α (x, t)‖ * ‖φ (x, t)‖ := hle1
        _ ≤ (eLpNorm (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas).toReal *
              (eLpNorm (fun x ↦ φ (x, t)) 2 cylDomainMeas).toReal :=
            integral_norm_mul_norm_le_eLpNorm_two hft_2 hφ_memLp
        _ ≤ (eLpNorm (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas).toReal * Cφ :=
            mul_le_mul_of_nonneg_left hφ_eLp ENNReal.toReal_nonneg
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    Measure.measurePreserving_swap
  exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_swap

theorem integrable_swirlVelExt_inner_deriv_testField (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {φ : Spacetime3 → Vec3} {U : Set Vec3} {I : Set ℝ}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hI : IsOpen I) (hIcc : Icc 0 P.T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I)) :
    Integrable
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
      (timeIntervalMeas P.T) := by
  obtain ⟨C₁, hC₁, hL2⟩ := velocity_eLpNorm_two_uniform P hα0 hα1
  have hopen_φ : IsOpen (U ×ˢ I) := hU.prod hI
  have hdt_φ_cont : ContinuousOn
      (fun z : Spacetime3 ↦ deriv (fun τ ↦ φ (z.1, τ)) z.2) (U ×ˢ I) := by
    have hfd := ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderiv_of_isOpen
      hopen_φ le_rfl).clm_apply (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    have hdiff_q : DifferentiableAt ℝ φ (z.1, z.2) :=
      (hφ_cd.differentiableOn (by simp)).differentiableAt (hopen_φ.mem_nhds hz)
    have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hdiff_q.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  obtain ⟨Mdtφ, hMdtφ⟩ :=
    (isCompact_cylinderClosure.prod isCompact_Icc).exists_bound_of_continuousOn
      (hdt_φ_cont.mono (Set.prod_mono hc hIcc))
  have haes_v : AEStronglyMeasurable (swirlVelExt P α)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    refine (aestronglyMeasurable_swirlVel P α).congr ?_
    have hae_prod : ∀ᵐ z ∂(cylDomainMeas.prod (timeIntervalMeas P.T)), z.2 < P.T :=
      (Measure.quasiMeasurePreserving_snd (μ := cylDomainMeas)
        (ν := timeIntervalMeas P.T)).ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ht.2)
    filter_upwards [hae_prod] with z hz
    exact (swirlVelExt_of_lt hz).symm
  have hle_m : cylDomainMeas.prod (timeIntervalMeas P.T) ≤ volume.restrict (U ×ˢ I) := by
    rw [cylDomainMeas_def, timeIntervalMeas_def, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_mono
      (Set.prod_mono (cylinderSet_subset_cylinderClosure.trans hc)
        (Ioo_subset_Icc_self.trans hIcc)) le_rfl
  have haes_dtφ : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ deriv (fun τ ↦ φ (z.1, τ)) z.2)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
    (hdt_φ_cont.aestronglyMeasurable (hU.measurableSet.prod hI.measurableSet)).mono_measure hle_m
  have haes_swap : AEStronglyMeasurable
      (fun p : ℝ × Vec3 ↦ ⟪swirlVelExt P α (p.2, p.1), deriv (fun τ ↦ φ (p.2, τ)) p.1⟫_ℝ)
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    (haes_v.inner haes_dtφ).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving
  let B : ℝ := max 0 Mdtφ * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2) * C₁
  refine (integrable_const B).mono' haes_swap.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs]
  have hvs_memLp : MemLp (fun x ↦ swirlVelExt P α (x, s)) 2 cylDomainMeas :=
    swirlVelExt_memLp_slice P hα0 hα1 hs.2.le
  have hdt_memLp : MemLp (fun x ↦ deriv (fun τ ↦ φ (x, τ)) s) 2 cylDomainMeas := by
    have haes_s : AEStronglyMeasurable (fun x ↦ deriv (fun τ ↦ φ (x, τ)) s) cylDomainMeas :=
      ((hdt_φ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨hc (cylinderSet_subset_cylinderClosure hx), hIcc ⟨hs.1.le, hs.2.le⟩⟩)
        ).aestronglyMeasurable measurableSet_cylinderSet)
    refine MemLp.of_bound haes_s (max 0 Mdtφ) ?_
    filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
    exact (hMdtφ (x, s) ⟨cylinderSet_subset_cylinderClosure hx, ⟨hs.1.le, hs.2.le⟩⟩).trans
      (le_max_right 0 Mdtφ)
  have hle_abs : |∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ| ≤
      ∫ x in cylinderSet, ‖swirlVelExt P α (x, s)‖ * ‖deriv (fun τ ↦ φ (x, τ)) s‖ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((hvs_memLp.integrable_norm_pow two_ne_zero).add
        (hdt_memLp.integrable_norm_pow two_ne_zero)).mono'
        (hvs_memLp.aestronglyMeasurable.norm.mul hdt_memLp.aestronglyMeasurable.norm)
        (Filter.Eventually.of_forall fun x ↦ by
          change ‖‖swirlVelExt P α (x, s)‖ * ‖deriv (fun τ ↦ φ (x, τ)) s‖‖ ≤
            ‖swirlVelExt P α (x, s)‖ ^ 2 + ‖deriv (fun τ ↦ φ (x, τ)) s‖ ^ 2
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          nlinarith [sq_nonneg (‖swirlVelExt P α (x, s)‖ - ‖deriv (fun τ ↦ φ (x, τ)) s‖)]))
      (Filter.Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)
  have hdt_eLp : (eLpNorm (fun x ↦ deriv (fun τ ↦ φ (x, τ)) s) 2 cylDomainMeas).toReal ≤
      max 0 Mdtφ * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2) := by
    have h0 := eLpNorm_le_of_ae_bound hdt_memLp.aestronglyMeasurable
      (p := 2) (C := max 0 Mdtφ) ?_
    · have hfin : cylDomainMeas univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
          ENNReal.ofReal (max 0 Mdtφ) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
          ENNReal.ofReal_ne_top
      calc (eLpNorm (fun x ↦ deriv (fun τ ↦ φ (x, τ)) s) 2 cylDomainMeas).toReal
          ≤ (cylDomainMeas univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
              ENNReal.ofReal (max 0 Mdtφ)).toReal := ENNReal.toReal_mono hfin h0
        _ = max 0 Mdtφ * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2) := by
            rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
              ENNReal.toReal_ofReal (le_max_left 0 Mdtφ), mul_comm]
            norm_num
    · filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      exact (hMdtφ (x, s) ⟨cylinderSet_subset_cylinderClosure hx, ⟨hs.1.le, hs.2.le⟩⟩).trans
        (le_max_right 0 Mdtφ)
  have hv_bdd : (eLpNorm (fun x ↦ swirlVelExt P α (x, s)) 2 cylDomainMeas).toReal ≤ C₁ := by
    have heq_v : (fun x ↦ swirlVelExt P α (x, s)) = fun x ↦ swirlVel P α (x, s) :=
      funext fun _ ↦ swirlVelExt_of_lt hs.2
    rw [heq_v]
    simpa using hL2 s ⟨hs.1.le, hs.2⟩
  calc |∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ|
      ≤ ∫ x in cylinderSet, ‖swirlVelExt P α (x, s)‖ * ‖deriv (fun τ ↦ φ (x, τ)) s‖ := hle_abs
    _ ≤ (eLpNorm (fun x ↦ swirlVelExt P α (x, s)) 2 cylDomainMeas).toReal *
          (eLpNorm (fun x ↦ deriv (fun τ ↦ φ (x, τ)) s) 2 cylDomainMeas).toReal :=
        integral_norm_mul_norm_le_eLpNorm_two hvs_memLp hdt_memLp
    _ ≤ C₁ * (max 0 Mdtφ * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2)) :=
        mul_le_mul hv_bdd hdt_eLp ENNReal.toReal_nonneg hC₁.le
    _ = B := by dsimp [B]; ring

private lemma cylH1GradInner_swirlVelExtV_testField (P : AnnularBump) (α : ℝ)
    {φ : Spacetime3 → Vec3} {U : Set Vec3} {I : Set ℝ}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hIcc : Icc 0 P.T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I)) {s : ℝ} (hs : s ∈ Ioo 0 P.T) :
    (∫ x in cylinderSet,
      velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
        (velGradOfField (fun y ↦ φ (y, s)) x)) =
    cylH1GradInner (swirlVelExtV P α s).1 (testFieldH1Slice φ hU hc hIcc hφ_cd s) := by
  rw [cylH1GradInner_eq_integral]
  refine setIntegral_congr_ae measurableSet_cylinderSet ?_
  have hφs_eq : testFieldH1Slice φ hU hc hIcc hφ_cd s =
      toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1.le, hs.2.le⟩⟩)) := by
    simp [testFieldH1Slice, hs.1.le, hs.2.le]
  rw [hφs_eq]
  filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp
    (weakGrad_toCylH1OfContDiff_ae hU hc
      ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1.le, hs.2.le⟩⟩)))] with x hx hx_mem
  rw [hx hx_mem]
  rfl

private noncomputable def dyadicGrid (T : ℝ) (n k : ℕ) : ℝ :=
  T * ((k : ℝ) / (2 : ℝ) ^ n)

private noncomputable def dyadicBin (T : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min (2 ^ n - 1) ⌊(2 : ℝ) ^ n * (s / T)⌋₊

private lemma measurable_dyadicBin (T : ℝ) (n : ℕ) : Measurable (dyadicBin T n) :=
  measurable_const.min (Nat.floor_mono.measurable.comp
    (measurable_const.mul (measurable_id.div_const T)))

private lemma dyadicGrid_dyadicBin_mem_Icc {T s : ℝ} (hT : 0 < T) (n : ℕ) :
    dyadicGrid T n (dyadicBin T n s) ∈ Icc 0 T := by
  dsimp [dyadicGrid, dyadicBin]
  refine ⟨mul_nonneg hT.le (div_nonneg (Nat.cast_nonneg _) (by positivity)), ?_⟩
  have hk_le : ((min (2 ^ n - 1) ⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (min_le_left (2 ^ n - 1) ⌊(2 : ℝ) ^ n * (s / T)⌋₊).trans (Nat.sub_le (2 ^ n) 1)
  calc T * (((min (2 ^ n - 1) ⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n)
      ≤ T * ((2 : ℝ) ^ n / (2 : ℝ) ^ n) := by gcongr
    _ = T := by field_simp

private lemma dist_dyadicGrid_dyadicBin_le {T s : ℝ} (hT : 0 < T) (hs0 : 0 ≤ s) (hsT : s < T)
    (n : ℕ) :
    dist (dyadicGrid T n (dyadicBin T n s)) s ≤ T / (2 : ℝ) ^ n := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hscaled_nonneg : 0 ≤ (2 : ℝ) ^ n * (s / T) := by positivity
  have hbin_eq : dyadicBin T n s = ⌊(2 : ℝ) ^ n * (s / T)⌋₊ := by
    dsimp [dyadicBin]
    refine min_eq_right ?_
    have hlt_pow : (2 : ℝ) ^ n * (s / T) < ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact mul_lt_of_lt_one_right hpow_pos ((div_lt_one hT).mpr hsT)
    exact Nat.le_sub_one_of_lt ((Nat.floor_lt hscaled_nonneg).mpr hlt_pow)
  have hfl_le : (⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (s / T) :=
    Nat.floor_le hscaled_nonneg
  have hlt_fl : (2 : ℝ) ^ n * (s / T) < (⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hgrid_le : dyadicGrid T n (dyadicBin T n s) ≤ s := by
    rw [hbin_eq, dyadicGrid]
    calc T * ((⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℝ) / (2 : ℝ) ^ n)
        ≤ T * (((2 : ℝ) ^ n * (s / T)) / (2 : ℝ) ^ n) := by gcongr
      _ = s := by field_simp
  have hs_le_grid : s ≤ dyadicGrid T n (dyadicBin T n s) + T / (2 : ℝ) ^ n := by
    rw [hbin_eq, dyadicGrid]
    have h1 : s = T * (((2 : ℝ) ^ n * (s / T)) / (2 : ℝ) ^ n) := by field_simp
    have h2 : T * (((2 : ℝ) ^ n * (s / T)) / (2 : ℝ) ^ n) ≤
        T * (((⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n) := by gcongr
    have h3 : T * (((⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n) =
        T * ((⌊(2 : ℝ) ^ n * (s / T)⌋₊ : ℝ) / (2 : ℝ) ^ n) + T / (2 : ℝ) ^ n := by ring
    linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

private lemma tendsto_dyadicGrid_dyadicBin {T s : ℝ} (hT : 0 < T) (hs0 : 0 ≤ s) (hsT : s < T) :
    Tendsto (fun n ↦ dyadicGrid T n (dyadicBin T n s)) atTop (𝓝 s) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (dist_dyadicGrid_dyadicBin_le hT hs0 hsT) ?_
  have h_half : Tendsto (fun n : ℕ ↦ T * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (T * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at h_half
  refine h_half.congr fun n ↦ ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

theorem integrable_cylH1GradInner_of_continuousOn (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {φH1 : ℝ → CylH1Ambient}
    (hφH1_cont : ContinuousOn φH1 (Icc 0 P.T)) :
    Integrable
      (fun s ↦ cylH1GradInner (swirlVelExtV P α s).1 (φH1 s))
      (timeIntervalMeas P.T) := by
  obtain ⟨MH1, hMH1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hφH1_cont)
  have haes_fixed (ψ : CylH1Ambient) :
      AEStronglyMeasurable (fun s ↦ cylH1GradInner (swirlVelExtV P α s).1 ψ)
        (timeIntervalMeas P.T) :=
    ((continuous_cylH1GradInner_pair.comp
      (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable
      (continuous_subtype_val.comp_aestronglyMeasurable (swirlVelExtV_aestronglyMeasurable P α)))
  have haes_step (n : ℕ) :
      AEStronglyMeasurable
        (fun s ↦ cylH1GradInner (swirlVelExtV P α s).1
          (φH1 (dyadicGrid P.T n (dyadicBin P.T n s))))
        (timeIntervalMeas P.T) := by
    have heq : (fun s ↦ cylH1GradInner (swirlVelExtV P α s).1
          (φH1 (dyadicGrid P.T n (dyadicBin P.T n s)))) =
        fun s ↦ ∑ k ∈ Finset.range (2 ^ n),
          (if dyadicBin P.T n s = k then (1 : ℝ) else 0) *
            cylH1GradInner (swirlVelExtV P α s).1 (φH1 (dyadicGrid P.T n k)) := by
      ext s
      have hmem : dyadicBin P.T n s ∈ Finset.range (2 ^ n) := by
        rw [Finset.mem_range]
        exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by positivity) zero_lt_one)
      rw [Finset.sum_eq_single (dyadicBin P.T n s)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range (2 ^ n)) fun k _ ↦ ?_
    have hind : Measurable (fun s ↦ if dyadicBin P.T n s = k then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_singleton k |>.preimage (measurable_dyadicBin P.T n))
        measurable_const measurable_const
    exact hind.aestronglyMeasurable.mul (haes_fixed _)
  have haes_ip : AEStronglyMeasurable
      (fun s ↦ cylH1GradInner (swirlVelExtV P α s).1 (φH1 s)) (timeIntervalMeas P.T) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop haes_step ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Mv : ℝ := ‖(swirlVelExtV P α s).1‖ + 1
    have hMv_pos : 0 < Mv := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hφH1_cont s ⟨hs.1.le, hs.2.le⟩
      (ε / Mv) (div_pos hε hMv_pos)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_dyadicGrid_dyadicBin P.T_pos hs.1.le hs.2)) δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsub_ip :
        cylH1GradInner (swirlVelExtV P α s).1 (φH1 (dyadicGrid P.T n (dyadicBin P.T n s))) -
          cylH1GradInner (swirlVelExtV P α s).1 (φH1 s) =
        cylH1GradInner (swirlVelExtV P α s).1
          (φH1 (dyadicGrid P.T n (dyadicBin P.T n s)) - φH1 s) := by
      simp only [cylH1GradInner_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_sub_right, ← TauCeti.W1p.gradient_sub]
      rfl
    rw [Real.dist_eq, hsub_ip]
    have hnorm_φ : ‖φH1 (dyadicGrid P.T n (dyadicBin P.T n s)) - φH1 s‖ < ε / Mv := by
      rw [← dist_eq_norm]
      exact hδ _ (dyadicGrid_dyadicBin_mem_Icc P.T_pos n) (hN n hn)
    calc |cylH1GradInner (swirlVelExtV P α s).1
            (φH1 (dyadicGrid P.T n (dyadicBin P.T n s)) - φH1 s)|
        ≤ ‖(swirlVelExtV P α s).1‖ *
            ‖φH1 (dyadicGrid P.T n (dyadicBin P.T n s)) - φH1 s‖ := abs_cylH1GradInner_le _ _
      _ ≤ Mv * ‖φH1 (dyadicGrid P.T n (dyadicBin P.T n s)) - φH1 s‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [Mv]; linarith) (norm_nonneg _)
      _ < Mv * (ε / Mv) := mul_lt_mul_of_pos_left hnorm_φ hMv_pos
      _ = ε := by field_simp
  refine (((swirlVelExtV_integrable_norm_sq P hα0 hα1).add
    (integrable_const (1 : ℝ))).const_mul (max 0 MH1)).mono' haes_ip ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs]
  have hφ_b : ‖φH1 s‖ ≤ max 0 MH1 := by
    have h1 := hMH1 s ⟨hs.1.le, hs.2.le⟩
    rw [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right 0 MH1)
  calc |cylH1GradInner (swirlVelExtV P α s).1 (φH1 s)|
      ≤ ‖(swirlVelExtV P α s).1‖ * ‖φH1 s‖ := abs_cylH1GradInner_le _ _
    _ ≤ ‖(swirlVelExtV P α s).1‖ * max 0 MH1 :=
        mul_le_mul_of_nonneg_left hφ_b (norm_nonneg _)
    _ ≤ max 0 MH1 * (‖(swirlVelExtV P α s).1‖ ^ 2 + 1) := by
        nlinarith [sq_nonneg (‖(swirlVelExtV P α s).1‖ - 1), le_max_left 0 MH1]

theorem integrable_grad_pairing_testField (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {φ : Spacetime3 → Vec3} {U : Set Vec3} {I : Set ℝ}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hI : IsOpen I) (hIcc : Icc 0 P.T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I)) :
    Integrable
      (fun s ↦ ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x))
      (timeIntervalMeas P.T) := by
  refine (integrable_cylH1GradInner_of_continuousOn P hα0 hα1
    (continuousOn_testFieldH1Slice φ hU hc hI hIcc hφ_cd)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (cylH1GradInner_swirlVelExtV_testField P α hU hc hIcc hφ_cd hs).symm


end Papers.arxiv_2608_11553

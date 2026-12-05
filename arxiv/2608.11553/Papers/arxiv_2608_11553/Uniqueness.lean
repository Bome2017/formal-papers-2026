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

public import Papers.arxiv_2608_11553.WeakStrongIdentity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weak--Strong Energy Estimate and Leray--Hopf Uniqueness

Weak--strong difference inequality `\eqref{eq:weak-strong}` on $[0, T']$ for every $0 \le T' < T$,
iterated-integral Gronwall decay on $[0, T']$, and weak continuity in $H$ up to $t = T$ yielding
uniqueness of `swirlVelExt P α` in the Leray--Hopf class (`prop:extension`).

## Main declarations

* `swirlVelExt_weak_strong_estimate`: weak--strong difference inequality `\eqref{eq:weak-strong}`
  on $[0, T']$ for every $0 \le T' < T$.
* `swirlVelExt_unique_lerayHopf`: uniqueness of `swirlVelExt P α` among all Leray--Hopf
  solutions on $[0, T]$ with initial datum `swirlVel0 P α` and force `swirlForce P α`
  (`prop:extension`).

## Source correspondence (`main.tex`)

* Section 4, Proposition `\label{prop:extension}` (`\eqref{eq:weak-strong}`):
  `swirlVelExt_weak_strong_estimate`, `swirlVelExt_unique_lerayHopf`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian MeasureTheory
  Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

private lemma cylH1GradSq_sub (w₁ w₂ : CylH1Ambient) :
    cylH1GradSq (w₁ - w₂) =
      cylH1GradSq w₁ + cylH1GradSq w₂ - 2 * cylH1GradInner w₁ w₂ := by
  simp only [cylH1GradSq_def, cylH1GradInner_def, PiLp.sub_apply]
  have hcomp (i : Fin 3) :
      ‖TauCeti.W1p.gradient (w₁.ofLp i - w₂.ofLp i)‖ ^ 2 =
        ‖TauCeti.W1p.gradient (w₁.ofLp i)‖ ^ 2 + ‖TauCeti.W1p.gradient (w₂.ofLp i)‖ ^ 2 -
          2 * ⟪TauCeti.W1p.gradient (w₁.ofLp i), TauCeti.W1p.gradient (w₂.ofLp i)⟫_ℝ := by
    rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply, norm_sub_sq_real]
    ring
  simp_rw [hcomp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

private lemma integrableOn_l2_diff_swirlVelExt (P : AnnularBump) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α) u) :
    IntegrableOn (fun s ↦ ∫ x in cylinderSet, ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2)
      (Ioo 0 P.T) volume := by
  obtain ⟨_, _, _, hu_aes, ⟨Cu, hCu⟩, _⟩ := hu
  obtain ⟨_, _, _, hv_aes, ⟨Cv, hCv⟩, _⟩ := swirlVelExt_isLerayHopfSolution P hα0 hα1
  let C₀ : ℝ := 2 * (max 0 Cu ^ 2 + max 0 Cv ^ 2)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hdiff_aes : AEStronglyMeasurable (fun z : Spacetime3 ↦ u z - swirlVelExt P α z)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := hu_aes.sub hv_aes
  have h_enorm (v : Vec3) : ‖‖v‖ ^ 2‖ₑ = ‖v‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have hfin : HasFiniteIntegral (fun z : Spacetime3 ↦ ‖u z - swirlVelExt P α z‖ ^ 2)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    dsimp only [HasFiniteIntegral]
    simp_rw [h_enorm]
    rw [lintegral_prod_symm _ (hdiff_aes.eNorm.pow_const 2)]
    have hslice : ∀ s ∈ Ioo 0 P.T,
        ∫⁻ x, ‖u (x, s) - swirlVelExt P α (x, s)‖ₑ ^ (2 : ℝ) ∂cylDomainMeas ≤
          ENNReal.ofReal C₀ := by
      intro s hs
      obtain ⟨hs_u, hae_u, hCu_s⟩ := hCu s ⟨hs.1.le, hs.2.le⟩
      obtain ⟨hs_v, hae_v, hCv_s⟩ := hCv s ⟨hs.1.le, hs.2.le⟩
      have hu_mem : MemLp (fun x ↦ u (x, s)) 2 cylDomainMeas := (Lp.memLp hs_u.1).ae_eq hae_u
      have hv_mem : MemLp (fun x ↦ swirlVelExt P α (x, s)) 2 cylDomainMeas :=
        (Lp.memLp hs_v.1).ae_eq hae_v
      have hdiff_mem : MemLp (fun x ↦ u (x, s) - swirlVelExt P α (x, s)) 2 cylDomainMeas :=
        hu_mem.sub hv_mem
      have hlint_eq :
          ∫⁻ x, ‖u (x, s) - swirlVelExt P α (x, s)‖ₑ ^ (2 : ℝ) ∂cylDomainMeas =
            ENNReal.ofReal (∫ x in cylinderSet, ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2) := by
        simp_rw [← h_enorm]
        rw [← ofReal_integral_norm_eq_lintegral_eNorm
          (hdiff_mem.integrable_norm_pow two_ne_zero)]
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        rfl
      rw [hlint_eq, ENNReal.ofReal_le_ofReal_iff hC₀_nonneg]
      have hu_norm : ∫ x in cylinderSet, ‖u (x, s)‖ ^ 2 = ‖hs_u.1‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hae_u] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      have hv_norm : ∫ x in cylinderSet, ‖swirlVelExt P α (x, s)‖ ^ 2 = ‖hs_v.1‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hae_v] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      have hu2_int : Integrable (fun x ↦ ‖u (x, s)‖ ^ 2) cylDomainMeas :=
        hu_mem.integrable_norm_pow two_ne_zero
      have hv2_int : Integrable (fun x ↦ ‖swirlVelExt P α (x, s)‖ ^ 2) cylDomainMeas :=
        hv_mem.integrable_norm_pow two_ne_zero
      have hdiff2_int : Integrable (fun x ↦ ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2)
          cylDomainMeas :=
        hdiff_mem.integrable_norm_pow two_ne_zero
      have hpt_le : ∀ x,
          ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2 ≤
            2 * (‖u (x, s)‖ ^ 2 + ‖swirlVelExt P α (x, s)‖ ^ 2) := fun x ↦ by
        have h1 : ‖u (x, s) - swirlVelExt P α (x, s)‖ ≤ ‖u (x, s)‖ + ‖swirlVelExt P α (x, s)‖ :=
          norm_sub_le _ _
        nlinarith [norm_nonneg (u (x, s) - swirlVelExt P α (x, s)),
          sq_nonneg (‖u (x, s)‖ - ‖swirlVelExt P α (x, s)‖)]
      calc ∫ x in cylinderSet, ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2
          ≤ ∫ x in cylinderSet, 2 * (‖u (x, s)‖ ^ 2 + ‖swirlVelExt P α (x, s)‖ ^ 2) :=
            integral_mono hdiff2_int ((hu2_int.add hv2_int).const_mul 2) hpt_le
        _ = 2 * ((∫ x in cylinderSet, ‖u (x, s)‖ ^ 2) +
              (∫ x in cylinderSet, ‖swirlVelExt P α (x, s)‖ ^ 2)) := by
            rw [integral_const_mul, integral_add (μ := volume.restrict cylinderSet)
              (f := fun x ↦ ‖u (x, s)‖ ^ 2)
              (g := fun x ↦ ‖swirlVelExt P α (x, s)‖ ^ 2) hu2_int hv2_int]
        _ = 2 * (‖hs_u.1‖ ^ 2 + ‖hs_v.1‖ ^ 2) := by rw [hu_norm, hv_norm]
        _ ≤ C₀ := by
            have hu_b : ‖hs_u.1‖ ^ 2 ≤ max 0 Cu ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hCu_s.trans (le_max_right 0 Cu)) 2
            have hv_b : ‖hs_v.1‖ ^ 2 ≤ max 0 Cv ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hCv_s.trans (le_max_right 0 Cv)) 2
            dsimp only [C₀]
            linarith
    calc ∫⁻ s,
          ∫⁻ x, ‖u (x, s) - swirlVelExt P α (x, s)‖ₑ ^ (2 : ℝ) ∂cylDomainMeas
          ∂timeIntervalMeas P.T
        ≤ ∫⁻ _, ENNReal.ofReal C₀ ∂timeIntervalMeas P.T :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hslice)
      _ = ENNReal.ofReal C₀ * timeIntervalMeas P.T univ := lintegral_const _
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          simp [timeIntervalMeas_def]
  have hint_prod : Integrable (fun z : Spacetime3 ↦ ‖u z - swirlVelExt P α z‖ ^ 2)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
    ⟨hdiff_aes.norm.pow 2, hfin⟩
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    Measure.measurePreserving_swap
  have hint_prod' : Integrable
      ((fun p : ℝ × Vec3 ↦ ‖u (p.2, p.1) - swirlVelExt P α (p.2, p.1)‖ ^ 2) ∘
        ⇑MeasurableEquiv.prodComm)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := hint_prod
  exact ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp hint_prod'
    ).integral_prod_left

private lemma continuousOn_velGradNorm_swirlVel (P : AnnularBump) (α : ℝ)
    {T' : ℝ} (hT'_lt : T' < P.T) :
    ContinuousOn
      (fun z : Spacetime3 ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1))
      (cylinderClosure ×ˢ Icc 0 T') := by
  let T'' : ℝ := (T' + P.T) / 2
  have hT''_lt : T'' < P.T := by dsimp [T'']; linarith
  have hv_cd : ContDiffOn ℝ ∞ (swirlVel P α) (univ ×ˢ Iio T'') :=
    contDiffOn_swirlVel_spacetime α hT''_lt
  have hopen : IsOpen (univ ×ˢ Iio T'') :=
    (isOpen_univ : IsOpen (univ : Set Vec3)).prod isOpen_Iio
  have hsub : cylinderClosure ×ˢ Icc 0 T' ⊆ univ ×ˢ Iio T'' := fun z hz ↦
    ⟨mem_univ _, lt_of_le_of_lt hz.2.2 (by dsimp [T'']; linarith)⟩
  have hij (i j : Fin 3) : ContinuousOn
      (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 i j)
      (univ ×ˢ Iio T'') := by
    have hfd := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top))).continuousOn_fderiv_of_isOpen
      hopen le_rfl).clm_apply (continuousOn_const (c := (single j (1 : ℝ), (0 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    have hdiff_z : DifferentiableAt ℝ (swirlVel P α) (z.1, z.2) :=
      (hv_cd.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hz)
    have hcoord (w : Vec3) : w j = ⟪w, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [velGradOfField_def, hcoord, inner_gradient_left]
    have hproj_z := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (z.1, z.2)
      hdiff_z.hasFDerivAt
    have hline : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
        (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp := hproj_z.comp z.1 hline
    change (fderiv ℝ (((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ swirlVel P α) ∘ fun y ↦ (y, z.2)) z.1)
      (single j 1) = _
    dsimp only
    rw [hcomp.fderiv, hproj_z.fderiv]
    rfl
  exact (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_sum_fin3 fun i ↦
      continuousOn_sum_fin3 fun j ↦ (hij i j).pow 2)).mono hsub

private lemma continuousOn_eLpNorm_velGradNorm_swirlVelExt (P : AnnularBump) (α : ℝ)
    {T' : ℝ} (hT'_lt : T' < P.T) :
    ContinuousOn
      (fun s ↦
        (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
          (∞ : ℝ≥0∞) cylDomainMeas).toReal)
      (Icc 0 T') := by
  let gNorm : Spacetime3 → ℝ := fun z ↦
    velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1)
  have huc : UniformContinuousOn gNorm (cylinderClosure ×ˢ Icc 0 T') :=
    (isCompact_cylinderClosure.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_velGradNorm_swirlVel P α hT'_lt)
  have hbound_top : ∀ s ∈ Icc 0 T',
      eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
        (∞ : ℝ≥0∞) cylDomainMeas < (∞ : ℝ≥0∞) := by
    intro s hs
    have hsT : s < P.T := lt_of_le_of_lt hs.2 hT'_lt
    have hcd : ContDiffOn ℝ 1 (fun y ↦ swirlVelExt P α (y, s)) univ := by
      have heq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
        funext fun y ↦ swirlVelExt_of_lt hsT
      rw [heq]
      exact (contDiff_swirlVel_space α hsT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
    have hgn_cont := continuousOn_velGradNorm_of_contDiffOn isOpen_univ hcd
    have haes : AEStronglyMeasurable
        (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x)) cylDomainMeas :=
      (continuousOn_univ.mp hgn_cont).aestronglyMeasurable.restrict
    obtain ⟨M, hM⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn
      (hgn_cont.mono (subset_univ _))
    rw [eLpNorm_exponent_top haes]
    refine (eLpNormEssSup_le_of_ae_bound (C := max 0 M) ?_).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
    exact (hM x (cylinderSet_subset_cylinderClosure hx)).trans (le_max_right 0 M)
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hstep : ∀ (a b : ℝ) (ha : a ∈ Icc 0 T') (hb : b ∈ Icc 0 T'), dist a b < δ →
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, a)) x))
        (∞ : ℝ≥0∞) cylDomainMeas).toReal ≤
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x))
        (∞ : ℝ≥0∞) cylDomainMeas).toReal + ε / 2 := by
    intro a b ha hb hab
    have haT : a < P.T := lt_of_le_of_lt ha.2 hT'_lt
    have hbT : b < P.T := lt_of_le_of_lt hb.2 hT'_lt
    have hcd_b : ContDiffOn ℝ 1 (fun y ↦ swirlVelExt P α (y, b)) univ := by
      have heq : (fun y ↦ swirlVelExt P α (y, b)) = fun y ↦ swirlVel P α (y, b) :=
        funext fun y ↦ swirlVelExt_of_lt hbT
      rw [heq]
      exact (contDiff_swirlVel_space α hbT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
    have hcd_a : ContDiffOn ℝ 1 (fun y ↦ swirlVelExt P α (y, a)) univ := by
      have heq : (fun y ↦ swirlVelExt P α (y, a)) = fun y ↦ swirlVel P α (y, a) :=
        funext fun y ↦ swirlVelExt_of_lt haT
      rw [heq]
      exact (contDiff_swirlVel_space α haT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
    have haes_a : AEStronglyMeasurable
        (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, a)) x)) cylDomainMeas :=
      (continuousOn_univ.mp (continuousOn_velGradNorm_of_contDiffOn isOpen_univ hcd_a)
        ).aestronglyMeasurable.restrict
    have haes_b : AEStronglyMeasurable
        (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x)) cylDomainMeas :=
      (continuousOn_univ.mp (continuousOn_velGradNorm_of_contDiffOn isOpen_univ hcd_b)
        ).aestronglyMeasurable.restrict
    let Nb : ℝ := (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x))
      (∞ : ℝ≥0∞) cylDomainMeas).toReal
    have hae_b : ∀ᵐ x ∂cylDomainMeas,
        velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x) ≤ Nb := by
      filter_upwards [ae_le_eLpNormEssSup
        (f := fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x))
        (μ := cylDomainMeas)] with x hx
      rw [← eLpNorm_exponent_top haes_b] at hx
      have h1 : ENNReal.ofReal (velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x)) ≤
          eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x))
            (∞ : ℝ≥0∞) cylDomainMeas := by
        simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (velGradNorm_nonneg _)] using hx
      rwa [← ENNReal.ofReal_toReal (hbound_top b hb).ne,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    have h_ess : eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, a)) x))
        (∞ : ℝ≥0∞) cylDomainMeas ≤ ENNReal.ofReal (Nb + ε / 2) := by
      rw [eLpNorm_exponent_top haes_a]
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet, hae_b] with x hx hxb
      rw [Real.norm_of_nonneg (velGradNorm_nonneg _)]
      have hdist_pt : dist (x, a) (x, b) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hab
      have hdiff := hδ_unif (x, a) ⟨cylinderSet_subset_cylinderClosure hx, ha⟩
        (x, b) ⟨cylinderSet_subset_cylinderClosure hx, hb⟩ hdist_pt
      rw [Real.dist_eq, abs_lt] at hdiff
      have hga : velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, a)) x) =
          gNorm (x, a) := by
        have heq : (fun y ↦ swirlVelExt P α (y, a)) = fun y ↦ swirlVel P α (y, a) :=
          funext fun y ↦ swirlVelExt_of_lt haT
        dsimp only [gNorm]; rw [heq]
      have hgb : velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, b)) x) =
          gNorm (x, b) := by
        have heq : (fun y ↦ swirlVelExt P α (y, b)) = fun y ↦ swirlVel P α (y, b) :=
          funext fun y ↦ swirlVelExt_of_lt hbT
        dsimp only [gNorm]; rw [heq]
      linarith
    have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ess
    rwa [ENNReal.toReal_ofReal (by positivity)] at h_toReal
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hstep s₀ s hs₀ hs (by rwa [dist_comm])]
  · linarith [hstep s s₀ hs hs₀ hdist]

private lemma h1_gradSq_diff_integral (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {wu : ℝ → CylV} (hwu_aes : AEStronglyMeasurable wu (timeIntervalMeas P.T))
    (hwu_int : Integrable (fun t ↦ ‖wu t‖ ^ 2) (timeIntervalMeas P.T))
    {t : ℝ} (htT : t ≤ P.T) :
    ∫ s in Ioo 0 t, cylH1GradSq ((wu s).1 - (swirlVelExtV P α s).1) =
      (∫ s in Ioo 0 t, cylH1GradSq (wu s).1) +
        (∫ s in Ioo 0 t, cylH1GradSq (swirlVelExtV P α s).1) -
        2 * ∫ s in Ioo 0 t, cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 := by
  have haes_wu : AEStronglyMeasurable (fun s ↦ (wu s).1) (volume.restrict (Ioo 0 t)) :=
    (continuous_subtype_val.comp_aestronglyMeasurable hwu_aes).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl)
  have hgrad_cont (i : Fin 3) : Continuous (fun w : CylH1Ambient ↦ TauCeti.W1p.gradient (w i)) := by
    simp_rw [← TauCeti.W1p.gradientL_apply]
    exact TauCeti.W1p.gradientL.continuous.comp (PiLp.continuous_apply 2 _ i)
  have hwu_grad_int : IntegrableOn (fun s ↦ cylH1GradSq (wu s).1) (Ioo 0 t) volume := by
    have hwu_int' : IntegrableOn (fun s ↦ ‖wu s‖ ^ 2) (Ioo 0 t) volume :=
      IntegrableOn.mono_set (f := fun s ↦ ‖wu s‖ ^ 2) hwu_int (Ioo_subset_Ioo_right htT)
    have haes_sq : AEStronglyMeasurable (fun s ↦ cylH1GradSq (wu s).1)
        (volume.restrict (Ioo 0 t)) := by
      change AEStronglyMeasurable
        (fun s ↦ ∑ i : Fin 3, ‖TauCeti.W1p.gradient ((wu s).1 i)‖ ^ 2)
        (volume.restrict (Ioo 0 t))
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact (continuous_norm.comp (hgrad_cont i)).comp_aestronglyMeasurable haes_wu |>.pow 2
    refine hwu_int'.mono' haes_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    rw [Real.norm_of_nonneg (cylH1GradSq_nonneg _)]
    calc cylH1GradSq (wu s).1
        ≤ ‖cylH1Value (wu s).1‖ ^ 2 + cylH1GradSq (wu s).1 :=
          le_add_of_nonneg_left (sq_nonneg _)
      _ = ‖(wu s).1‖ ^ 2 :=
          (norm_sq_eq_norm_cylH1Value_sq_add_cylH1GradSq (wu s).1).symm
      _ = ‖wu s‖ ^ 2 := rfl
  have hwv_grad_int : IntegrableOn (fun s ↦ cylH1GradSq (swirlVelExtV P α s).1)
      (Ioo 0 t) volume :=
    IntegrableOn.mono_set (f := fun s ↦ cylH1GradSq (swirlVelExtV P α s).1)
      (swirlVelExtV_integrable_gradSq P hα0 hα1) (Ioo_subset_Ioo_right htT)
  have hip_grad_int : IntegrableOn
      (fun s ↦ cylH1GradInner (wu s).1 (swirlVelExtV P α s).1) (Ioo 0 t) volume := by
    refine ((hwu_grad_int.add hwv_grad_int).mono' ?_ ?_)
    · have haes_wv : AEStronglyMeasurable (fun s ↦ (swirlVelExtV P α s).1)
          (volume.restrict (Ioo 0 t)) :=
        (continuous_subtype_val.comp_aestronglyMeasurable
          (swirlVelExtV_aestronglyMeasurable P α)).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl)
      change AEStronglyMeasurable
        (fun s ↦ ∑ i : Fin 3,
          ⟪TauCeti.W1p.gradient ((wu s).1 i),
            TauCeti.W1p.gradient ((swirlVelExtV P α s).1 i)⟫_ℝ)
        (volume.restrict (Ioo 0 t))
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact ((hgrad_cont i).comp_aestronglyMeasurable haes_wu).inner
        ((hgrad_cont i).comp_aestronglyMeasurable haes_wv)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      have hcs : |cylH1GradInner (wu s).1 (swirlVelExtV P α s).1| ^ 2 ≤
          cylH1GradSq (wu s).1 * cylH1GradSq (swirlVelExtV P α s).1 := by
        simp only [cylH1GradInner_def, cylH1GradSq_def]
        calc |∑ i : Fin 3, ⟪TauCeti.W1p.gradient ((wu s).1.ofLp i),
                TauCeti.W1p.gradient ((swirlVelExtV P α s).1.ofLp i)⟫_ℝ| ^ 2
            ≤ (∑ i : Fin 3, ‖TauCeti.W1p.gradient ((wu s).1.ofLp i)‖ *
                ‖TauCeti.W1p.gradient ((swirlVelExtV P α s).1.ofLp i)‖) ^ 2 := by
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
          _ ≤ (∑ i : Fin 3, ‖TauCeti.W1p.gradient ((wu s).1.ofLp i)‖ ^ 2) *
                (∑ i : Fin 3, ‖TauCeti.W1p.gradient ((swirlVelExtV P α s).1.ofLp i)‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      nlinarith [sq_nonneg (|cylH1GradInner (wu s).1 (swirlVelExtV P α s).1| -
        (cylH1GradSq (wu s).1 + cylH1GradSq (swirlVelExtV P α s).1)),
        cylH1GradSq_nonneg (wu s).1, cylH1GradSq_nonneg (swirlVelExtV P α s).1,
        abs_nonneg (cylH1GradInner (wu s).1 (swirlVelExtV P α s).1)]
  simp_rw [cylH1GradSq_sub]
  rw [integral_sub (f := fun s ↦ cylH1GradSq (wu s).1 + cylH1GradSq (swirlVelExtV P α s).1)
      (g := fun s ↦ 2 * cylH1GradInner (wu s).1 (swirlVelExtV P α s).1)
      (hwu_grad_int.add hwv_grad_int) (hip_grad_int.const_mul 2),
    integral_add (f := fun s ↦ cylH1GradSq (wu s).1)
      (g := fun s ↦ cylH1GradSq (swirlVelExtV P α s).1) hwu_grad_int hwv_grad_int,
    integral_const_mul]

private lemma integrableOn_neg_convPairing_diff (P : AnnularBump) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {u : Spacetime3 → Vec3}
    (hu_aes : AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas P.T)))
    {Cu : ℝ} (hCu : ∀ t ∈ Icc 0 P.T, ∃ ht : CylH,
      (ht.1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] (fun x ↦ u (x, t)) ∧ ‖ht‖ ≤ Cu)
    (hint_diff_l2 : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet, ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2)
      (Ioo 0 P.T) volume)
    {M₀ t : ℝ}
    (hM₀_bound : ∀ s ∈ Ioo 0 t,
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
        (∞ : ℝ≥0∞) cylDomainMeas).toReal ≤ M₀)
    (htT : t < P.T) :
    IntegrableOn
      (fun s ↦ -(∫ x in cylinderSet,
        convPairing (u (x, s) - swirlVelExt P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)))
      (Ioo 0 t) volume := by
  obtain ⟨_, _, _, hv_aes, _⟩ := swirlVelExt_isLerayHopfSolution P hα0 hα1
  have hdiff_aes : AEStronglyMeasurable (fun z : Spacetime3 ↦ u z - swirlVelExt P α z)
      (cylDomainMeas.prod (volume.restrict (Ioo 0 t))) :=
    (hu_aes.sub hv_aes).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right htT.le) le_rfl))
  have hcd_sp : ContDiffOn ℝ ∞ (swirlVel P α) (univ ×ˢ Iio ((t + P.T) / 2)) :=
    contDiffOn_swirlVel_spacetime α (show (t + P.T) / 2 < P.T by linarith)
  have hopen_sp : IsOpen (univ ×ˢ Iio ((t + P.T) / 2)) :=
    (isOpen_univ : IsOpen (univ : Set Vec3)).prod isOpen_Iio
  have haes_pair : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ convPairing (u z - swirlVelExt P α z)
        (velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1))
      (cylDomainMeas.prod (volume.restrict (Ioo 0 t))) := by
    change AEStronglyMeasurable
      (fun z : Spacetime3 ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (u z - swirlVelExt P α z) i * (u z - swirlVelExt P α z) j *
          velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 i j)
      (cylDomainMeas.prod (volume.restrict (Ioo 0 t)))
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hdi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hdiff_aes
    have hdj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hdiff_aes
    have hgij_cont : ContinuousOn
        (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 i j)
        (univ ×ˢ Iio ((t + P.T) / 2)) := by
      have hfd := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (hcd_sp.of_le (WithTop.coe_le_coe.mpr le_top))).continuousOn_fderiv_of_isOpen
        hopen_sp le_rfl).clm_apply (continuousOn_const (c := (single j (1 : ℝ), (0 : ℝ))))
      refine hfd.congr fun z hz ↦ ?_
      have hdz : DifferentiableAt ℝ (swirlVel P α) (z.1, z.2) :=
        (hcd_sp.differentiableOn (by simp)).differentiableAt (hopen_sp.mem_nhds hz)
      have hcoord (w : Vec3) : w j = ⟪w, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [velGradOfField_def, hcoord, inner_gradient_left]
      have hpz := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (z.1, z.2) hdz.hasFDerivAt
      have hln : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
          (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      change (fderiv ℝ (((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ swirlVel P α) ∘ fun y ↦ (y, z.2)) z.1)
        (single j 1) = _
      dsimp only
      rw [(hpz.comp z.1 hln).fderiv, hpz.fderiv]
      rfl
    have hsub_sp : cylinderSet ×ˢ Ioo 0 t ⊆ univ ×ˢ Iio ((t + P.T) / 2) := fun z hz ↦
      ⟨mem_univ _, show z.2 < (t + P.T) / 2 by linarith [hz.2.2]⟩
    have hgij : AEStronglyMeasurable
        (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 i j)
        (cylDomainMeas.prod (volume.restrict (Ioo 0 t))) := by
      have h1 := (hgij_cont.aestronglyMeasurable (μ := volume) hopen_sp.measurableSet).mono_measure
        (Measure.restrict_mono hsub_sp le_rfl)
      have hprod_eq : cylDomainMeas.prod (volume.restrict (Ioo 0 t)) =
          volume.restrict (cylinderSet ×ˢ Ioo 0 t) := by
        rw [cylDomainMeas_def, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rwa [← hprod_eq] at h1
    exact (hdi.mul hdj).mul hgij
  have haes_pair_swap : AEStronglyMeasurable
      (fun p : ℝ × Vec3 ↦ convPairing (u (p.2, p.1) - swirlVelExt P α (p.2, p.1))
        (velGradOfField (fun y ↦ swirlVel P α (y, p.1)) p.2))
      ((volume.restrict (Ioo 0 t)).prod cylDomainMeas) :=
    haes_pair.comp_measurePreserving Measure.measurePreserving_swap
  have haes_s : AEStronglyMeasurable
      (fun s ↦ -(∫ x in cylinderSet,
        convPairing (u (x, s) - swirlVelExt P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)))
      (volume.restrict (Ioo 0 t)) :=
    haes_pair_swap.integral_prod_right'.neg
  refine ((hint_diff_l2.mono_set (Ioo_subset_Ioo_right htT.le)).const_mul M₀).mono' haes_s ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_neg]
  obtain ⟨hs_H, hae_s, _⟩ := hCu s ⟨hs.1.le, (hs.2.trans htT).le⟩
  have hdiff_mem : MemLp (fun x ↦ u (x, s) - swirlVelExt P α (x, s)) 2 cylDomainMeas :=
    ((Lp.memLp hs_H.1).ae_eq hae_s).sub (swirlVelExt_memLp_slice P hα0 hα1 (hs.2.trans htT).le)
  have hcd_v : ContDiffOn ℝ 1 (fun y ↦ swirlVel P α (y, s)) univ :=
    (contDiff_swirlVel_space α (hs.2.trans htT)).contDiffOn.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hb1 := abs_setIntegral_convPairing_le_eLpNorm_top isOpen_univ (subset_univ _)
    hcd_v hdiff_mem
  have heq_vel :
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))
        (∞ : ℝ≥0∞) cylDomainMeas).toReal =
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
        (∞ : ℝ≥0∞) cylDomainMeas).toReal := by
    refine congrArg ENNReal.toReal (congrArg (fun f ↦ eLpNorm f (∞ : ℝ≥0∞) cylDomainMeas)
      (funext fun x ↦ ?_))
    have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
      funext fun y ↦ swirlVelExt_of_lt (hs.2.trans htT)
    rw [hv_eq]
  rw [heq_vel] at hb1
  exact hb1.trans (mul_le_mul_of_nonneg_right (hM₀_bound s hs)
    (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Weak--strong difference inequality `\eqref{eq:weak-strong}` on $[0, T']$ for $0 \le T' < T$. -/
theorem swirlVelExt_weak_strong_estimate (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α) u) :
    ∃ w : ℝ → CylV,
      (∀ᵐ t ∂timeIntervalMeas P.T,
        ((h1ToL2 (w t)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, t)) ∧
      ∀ {T' : ℝ}, 0 ≤ T' → T' < P.T →
        ∀ᵐ t ∂volume.restrict (Icc 0 T'),
          (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖u (x, t) - swirlVelExt P α (x, t)‖ ^ 2) +
            (∫ s in Ioo 0 t, cylH1GradSq ((w s).1 - (swirlVelExtV P α s).1)) ≤
          ∫ s in Ioo 0 t,
            (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
              (∞ : ℝ≥0∞) cylDomainMeas).toReal *
              (∫ x in cylinderSet, ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2) := by
  obtain ⟨_, _, _, hu_aes, ⟨Cu, hCu⟩, _, _, wu, hwu_aes, hwu_int, hwu_ae, hu_weak, _, hu_en⟩ :=
    id hu
  refine ⟨wu, hwu_ae, fun {T'} hT'0 hT'T ↦ ?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hae_en : ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖u (x, t)‖ ^ 2) +
        (∫ s in Ioo 0 t, cylH1GradSq (wu s).1) ≤
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
        (∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hT'T.le))
      hu_en
  have hint_diff_l2 := integrableOn_l2_diff_swirlVelExt P hα0 hα1 hu
  obtain ⟨Mg, hMg⟩ := (isCompact_cylinderClosure.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_velGradNorm_swirlVel P α hT'T)
  let M₀ : ℝ := max 0 Mg
  have hcont_gnorm := continuousOn_eLpNorm_velGradNorm_swirlVelExt P α hT'T
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_en] with t ht hu_en_t
  have htT : t < P.T := ht.2.trans hT'T
  have hv_en_t := swirlVelExt_energy_equality P hα0 hα1 ht.1.le htT.le
  have hid_t := swirlVelExt_weak_strong_identity P hα0 hα1 hu hwu_aes hwu_int hwu_ae hu_weak
    ht.1 htT
  obtain ⟨ht_H, hae_t, _⟩ := hCu t ⟨ht.1.le, htT.le⟩
  have hu_t_mem : MemLp (fun x ↦ u (x, t)) 2 cylDomainMeas := (Lp.memLp ht_H.1).ae_eq hae_t
  have hv_t_mem : MemLp (fun x ↦ swirlVelExt P α (x, t)) 2 cylDomainMeas :=
    swirlVelExt_memLp_slice P hα0 hα1 htT.le
  have h_l2_sub :
      ∫ x in cylinderSet, ‖u (x, t) - swirlVelExt P α (x, t)‖ ^ 2 =
        (∫ x in cylinderSet, ‖u (x, t)‖ ^ 2) +
          (∫ x in cylinderSet, ‖swirlVelExt P α (x, t)‖ ^ 2) -
          2 * ∫ x in cylinderSet, ⟪u (x, t), swirlVelExt P α (x, t)⟫_ℝ := by
    have hpt : ∀ x ∈ cylinderSet,
        ‖u (x, t) - swirlVelExt P α (x, t)‖ ^ 2 =
          ‖u (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2 -
            2 * ⟪u (x, t), swirlVelExt P α (x, t)⟫_ℝ := fun x _ ↦ by
      rw [norm_sub_sq_real]; ring
    have hip_int : IntegrableOn (fun x ↦ ⟪u (x, t), swirlVelExt P α (x, t)⟫_ℝ)
        cylinderSet volume := by
      refine ((hu_t_mem.integrable_norm_pow two_ne_zero).add
        (hv_t_mem.integrable_norm_pow two_ne_zero)).mono'
        (hu_t_mem.aestronglyMeasurable.inner hv_t_mem.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x _
      rw [Real.norm_eq_abs]
      calc |⟪u (x, t), swirlVelExt P α (x, t)⟫_ℝ|
          ≤ ‖u (x, t)‖ * ‖swirlVelExt P α (x, t)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖u (x, t)‖ - ‖swirlVelExt P α (x, t)‖)]
    have hu2_int : IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2) cylinderSet volume :=
      hu_t_mem.integrable_norm_pow two_ne_zero
    have hv2_int : IntegrableOn (fun x ↦ ‖swirlVelExt P α (x, t)‖ ^ 2) cylinderSet volume :=
      hv_t_mem.integrable_norm_pow two_ne_zero
    have hu2v2_int : IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2)
        cylinderSet volume := hu2_int.add hv2_int
    rw [setIntegral_congr_fun measurableSet_cylinderSet hpt,
      integral_sub (f := fun x ↦ ‖u (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2)
        (g := fun x ↦ 2 * ⟪u (x, t), swirlVelExt P α (x, t)⟫_ℝ)
        hu2v2_int (hip_int.const_mul 2),
      integral_add (f := fun x ↦ ‖u (x, t)‖ ^ 2) (g := fun x ↦ ‖swirlVelExt P α (x, t)‖ ^ 2)
        hu2_int hv2_int,
      integral_const_mul]
  have h_h1_sub :
      ∫ s in Ioo 0 t, cylH1GradSq ((wu s).1 - (swirlVelExtV P α s).1) =
        (∫ s in Ioo 0 t, cylH1GradSq (wu s).1) +
          (∫ s in Ioo 0 t, cylH1GradSq (swirlVelExtV P α s).1) -
          2 * ∫ s in Ioo 0 t, cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 :=
    h1_gradSq_diff_integral P hα0 hα1 hwu_aes hwu_int htT.le
  have hmp_f : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    Measure.measurePreserving_swap
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfu_int, _⟩ := id hu
  have hint_fu : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) (Ioo 0 t) volume := by
    have hfu_int' : Integrable
        ((fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), u (p.2, p.1)⟫_ℝ) ∘
          ⇑MeasurableEquiv.prodComm)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) := hfu_int
    exact IntegrableOn.mono_set
      ((hmp_f.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
        hfu_int').integral_prod_left
      (Ioo_subset_Ioo_right htT.le)
  have hint_fv : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ)
      (Ioo 0 t) volume := by
    have hfv_int' : Integrable
        ((fun p : ℝ × Vec3 ↦
            ⟪swirlForce P α (p.2, p.1), swirlVelExt P α (p.2, p.1)⟫_ℝ) ∘
          ⇑MeasurableEquiv.prodComm)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
      integrable_force_inner_swirlVelExt P hα0 hα1
    exact IntegrableOn.mono_set
      ((hmp_f.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
        hfv_int').integral_prod_left
      (Ioo_subset_Ioo_right htT.le)
  have h_force_slice (s : ℝ) (hs : s ∈ Ioo 0 t) (g : Vec3 → Vec3) (hg : MemLp g 2 cylDomainMeas) :
      IntegrableOn (fun x ↦ ⟪swirlForce P α (x, s), g x⟫_ℝ) cylinderSet volume := by
    have hfc : ContinuousOn (fun x ↦ swirlForce P α (x, s)) cylinderClosure :=
      (contDiffOn_swirlForce_spacetime α
        (show (s + P.T) / 2 < P.T by linarith [hs.2, htT])).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ ↦ ⟨mem_univ _, show s < (s + P.T) / 2 by linarith [hs.2, htT]⟩)
    obtain ⟨Mf, hMf⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn hfc
    have hf_mem : MemLp (fun x ↦ swirlForce P α (x, s)) 2 cylDomainMeas := by
      refine MemLp.of_bound
        (hfc.aestronglyMeasurable isClosed_cylinderClosure.measurableSet |>.mono_measure
          (Measure.restrict_mono cylinderSet_subset_cylinderClosure le_rfl))
        (max 0 Mf) ?_
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      exact (hMf x (cylinderSet_subset_cylinderClosure hx)).trans (le_max_right 0 Mf)
    refine ((hf_mem.integrable_norm_pow two_ne_zero).add
      (hg.integrable_norm_pow two_ne_zero)).mono'
      (hf_mem.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x _
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (by nlinarith [sq_nonneg (‖swirlForce P α (x, s)‖ - ‖g x‖)])
  have hf_sum :
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        ⟪swirlForce P α (x, s), u (x, s) + swirlVelExt P α (x, s)⟫_ℝ) =
      (∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) +
        (∫ s in Ioo 0 t, ∫ x in cylinderSet,
          ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ) := by
    rw [← integral_add hint_fu hint_fv]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    obtain ⟨hs_H, hae_s, _⟩ := hCu s ⟨hs.1.le, (hs.2.trans htT).le⟩
    rw [setIntegral_congr_fun measurableSet_cylinderSet (fun x _ ↦ inner_add_right _ _ _),
      integral_add (h_force_slice s hs _ ((Lp.memLp hs_H.1).ae_eq hae_s))
        (h_force_slice s hs _ (swirlVelExt_memLp_slice P hα0 hα1 (hs.2.trans htT).le))]
  have h_diff_le :
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖u (x, t) - swirlVelExt P α (x, t)‖ ^ 2) +
        (∫ s in Ioo 0 t, cylH1GradSq ((wu s).1 - (swirlVelExtV P α s).1)) ≤
      -(∫ s in Ioo 0 t, ∫ x in cylinderSet,
        convPairing (u (x, s) - swirlVelExt P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) := by
    linarith [h_l2_sub, h_h1_sub, hu_en_t, hv_en_t, hid_t, hf_sum]
  refine h_diff_le.trans ?_
  rw [← integral_neg]
  have hpt_conv : ∀ s ∈ Ioo 0 t,
      -(∫ x in cylinderSet,
        convPairing (u (x, s) - swirlVelExt P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) ≤
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
        (∞ : ℝ≥0∞) cylDomainMeas).toReal *
        (∫ x in cylinderSet, ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2) := by
    intro s hs
    obtain ⟨hs_H, hae_s, _⟩ := hCu s ⟨hs.1.le, (hs.2.trans htT).le⟩
    have hdiff_mem : MemLp (fun x ↦ u (x, s) - swirlVelExt P α (x, s)) 2 cylDomainMeas :=
      ((Lp.memLp hs_H.1).ae_eq hae_s).sub (swirlVelExt_memLp_slice P hα0 hα1 (hs.2.trans htT).le)
    have hcd_v : ContDiffOn ℝ 1 (fun y ↦ swirlVel P α (y, s)) univ :=
      (contDiff_swirlVel_space α (hs.2.trans htT)).contDiffOn.of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hbound := (neg_le_abs _).trans
      (abs_setIntegral_convPairing_le_eLpNorm_top isOpen_univ (subset_univ _) hcd_v hdiff_mem)
    have heq_vel :
        (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) =
        fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x) := by
      ext x
      have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
        funext fun y ↦ swirlVelExt_of_lt (hs.2.trans htT)
      rw [hv_eq]
    rwa [heq_vel] at hbound
  have hM₀_bound : ∀ s ∈ Ioo 0 t,
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
        (∞ : ℝ≥0∞) cylDomainMeas).toReal ≤ M₀ := by
    intro s hs
    have hsT : s < P.T := hs.2.trans htT
    have hcd_v : ContDiffOn ℝ 1 (fun y ↦ swirlVelExt P α (y, s)) univ := by
      have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
        funext fun y ↦ swirlVelExt_of_lt hsT
      rw [hv_eq]
      exact (contDiff_swirlVel_space α hsT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
    have haes_gn : AEStronglyMeasurable
        (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x)) cylDomainMeas :=
      (continuousOn_univ.mp (continuousOn_velGradNorm_of_contDiffOn isOpen_univ hcd_v)
        ).aestronglyMeasurable.restrict
    have h_ess : eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
        (∞ : ℝ≥0∞) cylDomainMeas ≤ ENNReal.ofReal M₀ := by
      rw [eLpNorm_exponent_top haes_gn]
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      rw [Real.norm_of_nonneg (velGradNorm_nonneg _)]
      have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
        funext fun y ↦ swirlVelExt_of_lt hsT
      rw [hv_eq]
      have h1 := hMg (x, s) ⟨cylinderSet_subset_cylinderClosure hx, hs.1.le, hs.2.le.trans ht.2.le⟩
      rw [Real.norm_of_nonneg (velGradNorm_nonneg _)] at h1
      exact h1.trans (le_max_right 0 Mg)
    have h_tr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ess
    rwa [ENNReal.toReal_ofReal (by positivity)] at h_tr
  have hint_rhs : IntegrableOn
      (fun s ↦
        (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
          (∞ : ℝ≥0∞) cylDomainMeas).toReal *
          (∫ x in cylinderSet, ‖u (x, s) - swirlVelExt P α (x, s)‖ ^ 2))
      (Ioo 0 t) volume := by
    have haes_gn_t : AEStronglyMeasurable
        (fun s ↦
          (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
            (∞ : ℝ≥0∞) cylDomainMeas).toReal)
        (volume.restrict (Ioo 0 t)) :=
      (hcont_gnorm.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)) le_rfl)
    refine ((hint_diff_l2.mono_set (Ioo_subset_Ioo_right htT.le)).const_mul M₀).mono'
      (haes_gn_t.mul
        ((hint_diff_l2.mono_set (Ioo_subset_Ioo_right htT.le)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM₀_bound s hs) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact setIntegral_mono_on
    (integrableOn_neg_convPairing_diff P hα0 hα1 hu_aes hCu hint_diff_l2 hM₀_bound htT)
    hint_rhs measurableSet_Ioo hpt_conv

/-- Iterated-integral Gronwall lemma on $[0, T']$: if $0 \le E(t) \le C$ and
$E(t) \le K \int_0^t E(s)\,ds$ for almost every $t \in [0, T']$, then $E(t) = 0$ a.e. -/
private lemma gronwall_ae_zero_Icc {T' K C : ℝ} (_hT' : 0 ≤ T') (hK : 0 ≤ K) (_hC : 0 ≤ C)
    {E : ℝ → ℝ} (hE_int : IntegrableOn E (Icc 0 T') volume)
    (hE_nonneg : ∀ t ∈ Icc 0 T', 0 ≤ E t) (hE_le : ∀ t ∈ Icc 0 T', E t ≤ C)
    (hGron : ∀ᵐ t ∂volume.restrict (Icc 0 T'), E t ≤ K * ∫ s in Ioo 0 t, E s) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T'), E t = 0 := by
  have hiter : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 T'),
      E t ≤ C * (K * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa using hE_le t ht
    | succ n ih =>
      have ih_ioo : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
          E s ≤ C * (K * s) ^ n / (n.factorial : ℝ) :=
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self ih
      filter_upwards [ae_restrict_mem measurableSet_Icc, hGron] with t ht hGt
      have hsub_ioo : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2
      have ih_t : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
          E s ≤ C * (K * s) ^ n / (n.factorial : ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hsub_ioo ih_ioo
      have hint_rhs : IntegrableOn (fun s ↦ C * (K * s) ^ n / (n.factorial : ℝ))
          (Ioo 0 t) volume := by
        have hcont : Continuous (fun s : ℝ ↦ C * (K * s) ^ n / (n.factorial : ℝ)) :=
          by continuity
        exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hmono : ∫ s in Ioo 0 t, E s ≤
          ∫ s in Ioo 0 t, C * (K * s) ^ n / (n.factorial : ℝ) :=
        setIntegral_mono_ae_restrict (hE_int.mono_set (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc_right ht.2))) hint_rhs ih_t
      have heval : (∫ s in Ioo 0 t, C * (K * s) ^ n / (n.factorial : ℝ)) =
          C * K ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        have hrew : (fun s : ℝ ↦ C * (K * s) ^ n / (n.factorial : ℝ)) =
            fun s ↦ (C * K ^ n / (n.factorial : ℝ)) * s ^ n := by
          ext s; rw [mul_pow]; ring
        have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (s ^ n) s := fun s _ ↦ by
          convert ((hasDerivAt_pow (n + 1) s).div_const ((n + 1 : ℕ) : ℝ)) using 1
          push_cast; field_simp
        rw [hrew, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht.1,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((continuous_pow n).intervalIntegrable 0 t),
          zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
      calc E t ≤ K * ∫ s in Ioo 0 t, E s := hGt
        _ ≤ K * ∫ s in Ioo 0 t, C * (K * s) ^ n / (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hmono hK
        _ = C * (K * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [heval, Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ, pow_succ]
            field_simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_all_iff.mpr hiter] with t ht hall
  have htend : Tendsto (fun n : ℕ ↦ C * (K * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h1 := ((Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero).const_mul C
    simpa [mul_div_assoc] using h1
  have hle0 : E t ≤ 0 := ge_of_tendsto' htend fun n ↦ hall n
  exact le_antisymm hle0 (hE_nonneg t ht)

/-- Uniqueness in the Leray--Hopf class (`prop:extension`): every Leray--Hopf solution $u$ on
$[0, T]$ with the same initial datum `swirlVel0 P α` and force `swirlForce P α` coincides with
`swirlVelExt P α` in $L^2(D)$ at every $t \in [0, T]$ and almost everywhere on $D \times (0, T)$. -/
theorem swirlVelExt_unique_lerayHopf (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α) u) :
    (∀ t ∈ Icc 0 P.T, (fun x ↦ u (x, t)) =ᵐ[cylDomainMeas] fun x ↦ swirlVelExt P α (x, t)) ∧
    (u =ᵐ[cylDomainMeas.prod (timeIntervalMeas P.T)] swirlVelExt P α) := by
  obtain ⟨_, _, _, hu_aes, ⟨Cu, hCu⟩, hu_wcont, _⟩ := id hu
  obtain ⟨_, _, _, hv_aes, ⟨Cv, hCv⟩, hv_wcont, _⟩ := swirlVelExt_isLerayHopfSolution P hα0 hα1
  obtain ⟨wu, _, hws_est⟩ := swirlVelExt_weak_strong_estimate (u := u) P hα0 hα1 hu
  let E : ℝ → ℝ := fun t ↦ ∫ x in cylinderSet, ‖u (x, t) - swirlVelExt P α (x, t)‖ ^ 2
  have hE_int_all : IntegrableOn E (Ioo 0 P.T) volume :=
    integrableOn_l2_diff_swirlVelExt P hα0 hα1 hu
  let C₀ : ℝ := 2 * (max 0 Cu ^ 2 + max 0 Cv ^ 2)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hE_nonneg : ∀ t : ℝ, 0 ≤ E t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hE_le : ∀ t ∈ Icc 0 P.T, E t ≤ C₀ := by
    intro t ht
    obtain ⟨ht_u, hae_u, hCu_t⟩ := hCu t ht
    obtain ⟨ht_v, hae_v, hCv_t⟩ := hCv t ht
    have hu_mem : MemLp (fun x ↦ u (x, t)) 2 cylDomainMeas := (Lp.memLp ht_u.1).ae_eq hae_u
    have hv_mem : MemLp (fun x ↦ swirlVelExt P α (x, t)) 2 cylDomainMeas :=
      (Lp.memLp ht_v.1).ae_eq hae_v
    have hdiff_mem := hu_mem.sub hv_mem
    have hu_norm : ∫ x in cylinderSet, ‖u (x, t)‖ ^ 2 = ‖ht_u.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_u] with x hx; rw [hx, real_inner_self_eq_norm_sq]
    have hv_norm : ∫ x in cylinderSet, ‖swirlVelExt P α (x, t)‖ ^ 2 = ‖ht_v.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_v] with x hx; rw [hx, real_inner_self_eq_norm_sq]
    have hpt_le : ∀ x ∈ cylinderSet,
        ‖u (x, t) - swirlVelExt P α (x, t)‖ ^ 2 ≤
          2 * (‖u (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2) := fun x _ ↦ by
      have h1 : ‖u (x, t) - swirlVelExt P α (x, t)‖ ≤ ‖u (x, t)‖ + ‖swirlVelExt P α (x, t)‖ :=
        norm_sub_le _ _
      nlinarith [norm_nonneg (u (x, t) - swirlVelExt P α (x, t)),
        sq_nonneg (‖u (x, t)‖ - ‖swirlVelExt P α (x, t)‖)]
    have hint_diff : IntegrableOn (fun x ↦ ‖u (x, t) - swirlVelExt P α (x, t)‖ ^ 2)
        cylinderSet volume := hdiff_mem.integrable_norm_pow two_ne_zero
    have hint_u2 : IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2) cylinderSet volume :=
      hu_mem.integrable_norm_pow two_ne_zero
    have hint_v2 : IntegrableOn (fun x ↦ ‖swirlVelExt P α (x, t)‖ ^ 2) cylinderSet volume :=
      hv_mem.integrable_norm_pow two_ne_zero
    have hint_rhs2 : IntegrableOn (fun x ↦ 2 * (‖u (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2))
        cylinderSet volume := (hint_u2.add hint_v2).const_mul 2
    calc E t ≤ ∫ x in cylinderSet, 2 * (‖u (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2) :=
          setIntegral_mono_on hint_diff hint_rhs2 measurableSet_cylinderSet hpt_le
      _ = 2 * (‖ht_u.1‖ ^ 2 + ‖ht_v.1‖ ^ 2) := by
          rw [integral_const_mul, integral_add hint_u2 hint_v2, hu_norm, hv_norm]
      _ ≤ C₀ := by
          have hu_b : ‖ht_u.1‖ ^ 2 ≤ max 0 Cu ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hCu_t.trans (le_max_right 0 Cu)) 2
          have hv_b : ‖ht_v.1‖ ^ 2 ≤ max 0 Cv ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hCv_t.trans (le_max_right 0 Cv)) 2
          dsimp only [C₀]; linarith
  have hE_zero_sub : ∀ {T' : ℝ}, 0 < T' → T' < P.T →
      ∀ᵐ t ∂volume.restrict (Icc 0 T'), E t = 0 := by
    intro T' hT'0 hT'T
    obtain ⟨Mg, hMg⟩ := (isCompact_cylinderClosure.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuousOn_velGradNorm_swirlVel P α hT'T)
    let M₀ : ℝ := max 0 Mg
    have hM₀_nonneg : 0 ≤ M₀ := le_max_left 0 Mg
    have hGron : ∀ᵐ t ∂volume.restrict (Icc 0 T'), E t ≤ (2 * M₀) * ∫ s in Ioo 0 t, E s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hws_est hT'0.le hT'T] with t ht hws_t
      have hgn : 0 ≤ ∫ s in Ioo 0 t, cylH1GradSq ((wu s).1 - (swirlVelExtV P α s).1) :=
        integral_nonneg fun _ ↦ cylH1GradSq_nonneg _
      have h_le1 : (1 / 2 : ℝ) * E t ≤
          ∫ s in Ioo 0 t,
            (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
              (∞ : ℝ≥0∞) cylDomainMeas).toReal * E s := by
        dsimp only [E]; linarith [hws_t, hgn]
      have h_le2 :
          (∫ s in Ioo 0 t,
            (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
              (∞ : ℝ≥0∞) cylDomainMeas).toReal * E s) ≤
          ∫ s in Ioo 0 t, M₀ * E s := by
        have hcont_gn := continuousOn_eLpNorm_velGradNorm_swirlVelExt P α hT'T
        have hint_l : IntegrableOn
            (fun s ↦
              (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
                (∞ : ℝ≥0∞) cylDomainMeas).toReal * E s)
            (Ioo 0 t) volume := by
          have haes_gn : AEStronglyMeasurable
              (fun s ↦
                (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
                  (∞ : ℝ≥0∞) cylDomainMeas).toReal)
              (volume.restrict (Ioo 0 t)) :=
            (hcont_gn.aestronglyMeasurable measurableSet_Icc).mono_measure
              (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl)
          have hE_sub := hE_int_all.mono_set (Ioo_subset_Ioo_right (lt_of_le_of_lt ht.2 hT'T).le)
          refine (hE_sub.const_mul M₀).mono' (haes_gn.mul hE_sub.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hE_nonneg s))]
          refine mul_le_mul_of_nonneg_right ?_ (hE_nonneg s)
          have hsT : s < P.T := lt_of_lt_of_le hs.2 (lt_of_le_of_lt ht.2 hT'T).le
          have hcd_v : ContDiffOn ℝ 1 (fun y ↦ swirlVelExt P α (y, s)) univ := by
            have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
              funext fun y ↦ swirlVelExt_of_lt hsT
            rw [hv_eq]
            exact (contDiff_swirlVel_space α hsT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
          have haes_s : AEStronglyMeasurable
              (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
              cylDomainMeas :=
            (continuousOn_univ.mp (continuousOn_velGradNorm_of_contDiffOn isOpen_univ hcd_v)
              ).aestronglyMeasurable.restrict
          have h_ess :
              eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
                (∞ : ℝ≥0∞) cylDomainMeas ≤ ENNReal.ofReal M₀ := by
            rw [eLpNorm_exponent_top haes_s]
            refine eLpNormEssSup_le_of_ae_bound ?_
            filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
            rw [Real.norm_of_nonneg (velGradNorm_nonneg _)]
            have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
              funext fun y ↦ swirlVelExt_of_lt hsT
            rw [hv_eq]
            have h1 := hMg (x, s)
              ⟨cylinderSet_subset_cylinderClosure hx, hs.1.le, hs.2.le.trans ht.2⟩
            rw [Real.norm_of_nonneg (velGradNorm_nonneg _)] at h1
            exact h1.trans (le_max_right 0 Mg)
          have h_tr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ess
          rwa [ENNReal.toReal_ofReal hM₀_nonneg] at h_tr
        refine setIntegral_mono_on hint_l
          ((hE_int_all.mono_set (Ioo_subset_Ioo_right (lt_of_le_of_lt ht.2 hT'T).le)).const_mul M₀)
          measurableSet_Ioo fun s hs ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (hE_nonneg s)
        have hsT : s < P.T := lt_of_lt_of_le hs.2 (lt_of_le_of_lt ht.2 hT'T).le
        have hcd_v : ContDiffOn ℝ 1 (fun y ↦ swirlVelExt P α (y, s)) univ := by
          have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
            funext fun y ↦ swirlVelExt_of_lt hsT
          rw [hv_eq]
          exact (contDiff_swirlVel_space α hsT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
        have haes_s : AEStronglyMeasurable
            (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
            cylDomainMeas :=
          (continuousOn_univ.mp (continuousOn_velGradNorm_of_contDiffOn isOpen_univ hcd_v)
            ).aestronglyMeasurable.restrict
        have h_ess :
            eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVelExt P α (y, s)) x))
              (∞ : ℝ≥0∞) cylDomainMeas ≤ ENNReal.ofReal M₀ := by
          rw [eLpNorm_exponent_top haes_s]
          refine eLpNormEssSup_le_of_ae_bound ?_
          filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
          rw [Real.norm_of_nonneg (velGradNorm_nonneg _)]
          have hv_eq : (fun y ↦ swirlVelExt P α (y, s)) = fun y ↦ swirlVel P α (y, s) :=
            funext fun y ↦ swirlVelExt_of_lt hsT
          rw [hv_eq]
          have h1 := hMg (x, s)
            ⟨cylinderSet_subset_cylinderClosure hx, hs.1.le, hs.2.le.trans ht.2⟩
          rw [Real.norm_of_nonneg (velGradNorm_nonneg _)] at h1
          exact h1.trans (le_max_right 0 Mg)
        have h_tr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ess
        rwa [ENNReal.toReal_ofReal hM₀_nonneg] at h_tr
      rw [integral_const_mul] at h_le2
      linarith
    exact gronwall_ae_zero_Icc hT'0.le (by positivity) hC₀_nonneg
      ((hE_int_all.mono_set (Ioo_subset_Ioo_right hT'T.le)).congr_set_ae Ioo_ae_eq_Icc.symm)
      (fun t _ ↦ hE_nonneg t)
      (fun t ht ↦ hE_le t ⟨ht.1, ht.2.trans hT'T.le⟩)
      hGron
  have hE_zero_ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), E t = 0 := by
    let Tn : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * P.T
    have hTn_pos : ∀ n : ℕ, 0 < Tn n := fun n ↦ by
      dsimp [Tn]
      refine mul_pos ?_ P.T_pos
      have h1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hTn_lt : ∀ n : ℕ, Tn n < P.T := fun n ↦ by
      dsimp [Tn]
      nlinarith [P.T_pos, show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hcov : Ioo 0 P.T ⊆ ⋃ n : ℕ, Icc 0 (Tn n) := by
      intro t ht
      obtain ⟨n, hn⟩ := exists_nat_gt (P.T / (P.T - t))
      refine mem_iUnion.mpr ⟨n, ht.1.le, ?_⟩
      dsimp [Tn]
      have hpos1 : 0 < P.T - t := sub_pos.mpr ht.2
      have hpos2 : 0 < (n : ℝ) + 2 := by positivity
      have hmul : P.T < (n : ℝ) * (P.T - t) := (div_lt_iff₀ hpos1).mp hn
      have h1 : P.T ≤ ((n : ℝ) + 2) * (P.T - t) := by nlinarith
      rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, add_comm,
        ← le_sub_iff_add_le, div_le_iff₀ hpos2]
      linarith
    have hall_n : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 (Tn n)), E t = 0 := fun n ↦
      hE_zero_sub (hTn_pos n) (hTn_lt n)
    have h_union : ∀ᵐ t ∂volume.restrict (⋃ n : ℕ, Icc 0 (Tn n)), E t = 0 :=
      (ae_restrict_iUnion_iff _ _).mpr hall_n
    exact ae_restrict_of_ae_restrict_of_subset hcov h_union
  have hslice_eq : ∀ t ∈ Icc 0 P.T,
      (fun x ↦ u (x, t)) =ᵐ[cylDomainMeas] fun x ↦ swirlVelExt P α (x, t) := by
    intro t ht
    obtain ⟨ht_u, hae_u, _⟩ := hCu t ht
    obtain ⟨ht_v, hae_v, _⟩ := hCv t ht
    let ψ : CylH := ht_u - ht_v
    let Φ : ℝ → ℝ := fun s ↦
      (∫ x in cylinderSet, ⟪u (x, s), (ψ.1 : Vec3 → Vec3) x⟫_ℝ) -
        (∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), (ψ.1 : Vec3 → Vec3) x⟫_ℝ)
    have hΦ_cont : ContinuousOn Φ (Icc 0 P.T) :=
      (hu_wcont ψ).sub (hv_wcont ψ)
    have hΦ_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 P.T), Φ s = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hE_zero_ioo] with s hs hEs
      obtain ⟨hs_u, hae_su, _⟩ := hCu s ⟨hs.1.le, hs.2.le⟩
      obtain ⟨hs_v, hae_sv, _⟩ := hCv s ⟨hs.1.le, hs.2.le⟩
      have hdiff_mem : MemLp (fun x ↦ u (x, s) - swirlVelExt P α (x, s)) 2 cylDomainMeas :=
        ((Lp.memLp hs_u.1).ae_eq hae_su).sub ((Lp.memLp hs_v.1).ae_eq hae_sv)
      have hae_zero : (fun x ↦ u (x, s) - swirlVelExt P α (x, s)) =ᵐ[cylDomainMeas] 0 := by
        have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (hdiff_mem.integrable_norm_pow two_ne_zero)).mp hEs
        filter_upwards [h0] with x hx
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
      dsimp only [Φ]
      have hcongr : ∫ x in cylinderSet, ⟪u (x, s), (ψ.1 : Vec3 → Vec3) x⟫_ℝ =
          ∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), (ψ.1 : Vec3 → Vec3) x⟫_ℝ := by
        refine setIntegral_congr_ae measurableSet_cylinderSet ?_
        filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp hae_zero] with x hx hx_mem
        dsimp only [Pi.zero_apply] at hx
        rw [sub_eq_zero.mp (hx hx_mem)]
      linarith
    have hΦ_t : Φ t = 0 := by
      let Z : Set ℝ := {s ∈ Icc 0 P.T | Φ s = 0}
      have hZ_closed : IsClosed Z := by
        have hset : Z = Icc 0 P.T ∩ (Icc 0 P.T ∩ Φ ⁻¹' {0}) := by
          ext s; simp [Z]
        rw [hset]
        exact isClosed_Icc.inter
          (hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      have hIoo_sub : Ioo 0 P.T ⊆ closure Z := by
        intro s hs
        rw [Metric.mem_closure_iff]
        intro r hr
        have hpos : 0 < volume (Ioo 0 P.T ∩ Metric.ball s r) := by
          refine (IsOpen.measure_pos volume (isOpen_Ioo.inter Metric.isOpen_ball) ⟨s, hs, ?_⟩)
          exact Metric.mem_ball_self hr
        have hnot_sub : ¬ (Ioo 0 P.T ∩ Metric.ball s r ⊆ {y ∈ Ioo 0 P.T | Φ y ≠ 0}) := by
          intro hsub
          have hnull : volume {y ∈ Ioo 0 P.T | Φ y ≠ 0} = 0 := by
            have hset2 : {y ∈ Ioo 0 P.T | Φ y ≠ 0} = {a | ¬Φ a = 0} ∩ Ioo 0 P.T := by
              ext y; simp [and_comm]
            rw [hset2]
            rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hΦ_ae
          exact hpos.ne' (measure_mono_null hsub hnull)
        obtain ⟨y, ⟨hy_ioo, hy_ball⟩, hy_not⟩ := Set.not_subset.mp hnot_sub
        have hΦy : Φ y = 0 := by
          by_contra hne
          exact hy_not ⟨hy_ioo, hne⟩
        exact ⟨y, ⟨Ioo_subset_Icc_self hy_ioo, hΦy⟩, by rwa [dist_comm]⟩
      have ht_cl : t ∈ closure Z := by
        rw [← closure_Ioo P.T_pos.ne] at ht
        exact closure_minimal hIoo_sub isClosed_closure ht
      exact (closure_minimal (fun _ hz ↦ hz) hZ_closed ht_cl).2
    have hnorm_ψ : ‖ψ‖ ^ 2 = 0 := by
      have hψ_coe : (ψ.1 : Vec3 → Vec3) =ᵐ[cylDomainMeas]
          fun x ↦ u (x, t) - swirlVelExt P α (x, t) := by
        filter_upwards [Lp.coeFn_sub ht_u.1 ht_v.1, hae_u, hae_v] with x hsub hu_x hv_x
        change ((ht_u.1 - ht_v.1 : CylL2) : Vec3 → Vec3) x = _
        rw [hsub, Pi.sub_apply, hu_x, hv_x]
      have h1 : ‖ψ‖ ^ 2 = ∫ x in cylinderSet, ⟪u (x, t) - swirlVelExt P α (x, t),
          (ψ.1 : Vec3 → Vec3) x⟫_ℝ := by
        change ‖ψ.1‖ ^ 2 = _
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_coe] with x hx
        rw [hx, real_inner_comm]
      have h_int_u : IntegrableOn (fun x ↦ ⟪u (x, t), (ψ.1 : Vec3 → Vec3) x⟫_ℝ)
          cylinderSet volume := by
        refine (L2.integrable_inner ht_u.1 ψ.1).congr ?_
        filter_upwards [hae_u] with x hx; rw [hx]
      have h_int_v : IntegrableOn (fun x ↦ ⟪swirlVelExt P α (x, t), (ψ.1 : Vec3 → Vec3) x⟫_ℝ)
          cylinderSet volume := by
        refine (L2.integrable_inner ht_v.1 ψ.1).congr ?_
        filter_upwards [hae_v] with x hx; rw [hx]
      have hpt_sub : ∀ x ∈ cylinderSet,
          ⟪u (x, t) - swirlVelExt P α (x, t), (ψ.1 : Vec3 → Vec3) x⟫_ℝ =
            ⟪u (x, t), (ψ.1 : Vec3 → Vec3) x⟫_ℝ -
              ⟪swirlVelExt P α (x, t), (ψ.1 : Vec3 → Vec3) x⟫_ℝ :=
        fun x _ ↦ inner_sub_left _ _ _
      rw [h1, setIntegral_congr_fun measurableSet_cylinderSet hpt_sub,
        integral_sub h_int_u h_int_v]
      exact hΦ_t
    have hψ_zero : ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_ψ)
    have huv_eq : ht_u = ht_v := sub_eq_zero.mp hψ_zero
    filter_upwards [hae_u, hae_v] with x hux hvx
    rw [← hux, huv_eq, hvx]
  refine ⟨hslice_eq, ?_⟩
  have hdiff_aes : AEStronglyMeasurable (fun z : Spacetime3 ↦ u z - swirlVelExt P α z)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := hu_aes.sub hv_aes
  have h_enorm (v : Vec3) : ‖‖v‖ ^ 2‖ₑ = ‖v‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have hfin : HasFiniteIntegral (fun z : Spacetime3 ↦ ‖u z - swirlVelExt P α z‖ ^ 2)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    dsimp only [HasFiniteIntegral]
    simp_rw [h_enorm]
    rw [lintegral_prod_symm _ (hdiff_aes.eNorm.pow_const 2)]
    have hzero_slice : ∀ s ∈ Ioo 0 P.T,
        ∫⁻ x, ‖u (x, s) - swirlVelExt P α (x, s)‖ₑ ^ (2 : ℝ) ∂cylDomainMeas = 0 := by
      intro s hs
      have hae0 : (fun x ↦ ‖u (x, s) - swirlVelExt P α (x, s)‖ₑ ^ (2 : ℝ)) =ᵐ[cylDomainMeas] 0 := by
        filter_upwards [hslice_eq s (Ioo_subset_Icc_self hs)] with x hx
        simp [hx]
      rw [lintegral_congr_ae hae0]
      simp
    have hlint0 : ∫⁻ s,
        ∫⁻ x, ‖u (x, s) - swirlVelExt P α (x, s)‖ₑ ^ (2 : ℝ) ∂cylDomainMeas
        ∂timeIntervalMeas P.T = 0 := by
      have hae_s :
          (fun s ↦ ∫⁻ x, ‖u (x, s) - swirlVelExt P α (x, s)‖ₑ ^ (2 : ℝ) ∂cylDomainMeas)
            =ᵐ[timeIntervalMeas P.T] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hzero_slice s hs
      rw [lintegral_congr_ae hae_s]
      simp
    rw [hlint0]
    exact ENNReal.zero_lt_top
  have hprod_int : Integrable (fun z : Spacetime3 ↦ ‖u z - swirlVelExt P α z‖ ^ 2)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
    ⟨hdiff_aes.norm.pow 2, hfin⟩
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    Measure.measurePreserving_swap
  have hprod_int' : Integrable
      ((fun p : ℝ × Vec3 ↦ ‖u (p.2, p.1) - swirlVelExt P α (p.2, p.1)‖ ^ 2) ∘
        ⇑MeasurableEquiv.prodComm)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := hprod_int
  have hprod_zero : ∫ z : Spacetime3, ‖u z - swirlVelExt P α z‖ ^ 2
      ∂(cylDomainMeas.prod (timeIntervalMeas P.T)) = 0 := by
    change ∫ z : Spacetime3,
      (fun p : ℝ × Vec3 ↦ ‖u (p.2, p.1) - swirlVelExt P α (p.2, p.1)‖ ^ 2)
        (MeasurableEquiv.prodComm z)
      ∂(cylDomainMeas.prod (timeIntervalMeas P.T)) = 0
    rw [hmp.integral_comp' (fun p : ℝ × Vec3 ↦ ‖u (p.2, p.1) - swirlVelExt P α (p.2, p.1)‖ ^ 2),
      MeasureTheory.integral_prod _
        ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp hprod_int')]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hae_s := hslice_eq t (Ioo_subset_Icc_self ht)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_s] with x hx
    simp [hx]
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hprod_int).mp hprod_zero
  filter_upwards [hae_sq] with z hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

end Papers.arxiv_2608_11553

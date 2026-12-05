/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18355.CylindricalWave
public import Papers.arxiv_2601_18355.MovingDomainLimit

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Non-Cylindrical Wave Existence via the Penalty Method

Existence of weak solutions and pointwise non-cylindrical energy inequalities for the fractional
semilinear wave equation $\ddot{u} + (-\Delta)^s u + \nabla W(u) = f$ on expanding domains
$\mathcal{O} = \bigcup_{t \in (0, T)} \{t\} \times \Omega_t$ via the penalty limit
$\gamma_k = k + 1 \to \infty$ (`arXiv:2601.18355v3`, Section 5, Step 7; Proof 2 of Theorem 5),
proved under standard Lean axioms.

## Main declarations

* `exists_nonCylWeakSolution_penalty_of_nonneg`: existence of a non-cylindrical weak solution via
  the penalty limit for any `C¹` nonnegative potential `W` with Lipschitz gradient, together with
  the moving-domain energy inequality whenever `W 0 = 0`.
* `exists_nonCylWeakSolution_penalty`: Theorem 5 via the penalty method under `W 0 = 0`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{property of W}`, `\label{thm main result}`, `\label{compactness for u}`,
  `\label{eq: en ineq for u}`: `exists_nonCylWeakSolution_penalty_of_nonneg`,
  `exists_nonCylWeakSolution_penalty`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Bochner Penalty Operators, Geometry, and Uniform Dual Bounds -/

section PrivateHelpers

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h.symm⟩

private lemma lp_norm_sq_eq_integral_penalty {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (g : Lp F 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (g x))

private lemma ae_norm_le_toReal_eLpNorm_top_penalty {F : Type*} [NormedAddCommGroup F]
    {μ : Measure ℝ} {g : ℝ → F} (hg : MemLp g ⊤ μ) :
    ∀ᵐ t ∂μ, ‖g t‖ ≤ (eLpNorm g ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with t ht
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (ht.trans eLpNormEssSup_le_eLpNorm_top)

private lemma continuous_nemytskiiGradLp_penalty {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) :
    Continuous (nemytskiiGradLp W hK hLip_W hΩ_bdd) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
    exact norm_nemytskiiGradLp_sub_le W hK hLip_W hΩ_bdd x y).continuous

private lemma norm_nemytskiiGradLp_zero_le_penalty {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) :
    ‖nemytskiiGradLp W hK hLip_W hΩ_bdd 0‖ ≤ ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [lp_norm_sq_eq_integral_penalty, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hae : (fun x ↦ ‖(nemytskiiGradLp W hK hLip_W hΩ_bdd 0 : _ → _) x‖ ^ 2)
      =ᵐ[volume.restrict Ω] fun _ ↦ ‖gradient W 0‖ ^ 2 := by
    filter_upwards [nemytskiiGradLp_ae W hK hLip_W hΩ_bdd 0,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)] with x hx h0
    rw [hx, h0, Pi.zero_apply]
  rw [integral_congr_ae hae, setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]

private lemma norm_nemytskiiGradLp_toL2Domain_le_penalty {d m : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω)
    (w : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    ‖nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω w)‖ ≤
      K * ‖w‖ + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal := by
  set y := nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω w)
  set z := nemytskiiGradLp W hK hLip_W hΩ_bdd 0
  have h1 : ‖y - z‖ ≤ K * ‖w‖ := by
    refine (norm_nemytskiiGradLp_sub_le W hK hLip_W hΩ_bdd _ 0).trans ?_
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left
      ((VecFracSobolev.norm_toL2DomainCLM_le w).trans (VecFracSobolev.norm_toLp_le w.1)) hK
  calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ K * ‖w‖ + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal :=
        add_le_add h1 (norm_nemytskiiGradLp_zero_le_penalty W hK hLip_W hΩ_bdd)

private lemma integral_inner_gradient_eq_nemytskii_penalty {d m : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω)
    (u ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    (∫ x in Ω, ⟪gradient W (u.1.toLp x), ψ.1.toLp x⟫_ℝ) =
      ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
        VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [nemytskiiGradLp_ae W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
    VecFracSobolev.toL2DomainCLM_ae u, VecFracSobolev.toL2DomainCLM_ae ψ] with x hnem hu hψ
  rw [hnem, hu, hψ]

private lemma integrable_smul_const_Ioo_penalty {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a b : ℝ) {c : ℝ → ℝ} (hc : Continuous c) (w : Y) :
    Integrable (fun t ↦ c t • w) (volume.restrict (Ioo a b)) :=
  ((hc.smul (continuous_const (y := w))).integrableOn_Icc (a := a) (b := b)
    (μ := volume)).mono_set Ioo_subset_Icc_self

private lemma hasWeakLineDerivOn_toL2Domain_smul_penalty {d m : ℕ} {a b s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (η t • ψ))
      (fun t ↦ deriv η t • VecFracSobolev.toL2DomainCLM _ m s Ω ψ) 1 := by
  let w := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω ψ
  have hc1 : Continuous (fun t ↦ η t • w) := hη.continuous.smul continuous_const
  have hc2 : Continuous (fun t ↦ deriv η t • w) :=
    (hη.continuous_deriv (by simp)).smul continuous_const
  have hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ η t • w)
      (fun t ↦ deriv η t • w) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt (hc1.locallyIntegrable.locallyIntegrableOn _)
      (hc2.locallyIntegrable.locallyIntegrableOn _) fun t _ ↦ ?_
    simpa using ((hη.differentiable (by simp) t).hasDerivAt.smul_const w).hasFDerivAt.hasLineDerivAt
      (v := (1 : ℝ))
  simpa only [map_smul] using hw

private lemma integrable_inner_of_bdd_ae_penalty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure ℝ} {w g : ℝ → H} {C : ℝ}
    (hw_meas : AEStronglyMeasurable w μ) (hw_bdd : ∀ᵐ t ∂μ, ‖w t‖ ≤ C) (hg : Integrable g μ) :
    Integrable (fun t ↦ ⟪w t, g t⟫_ℝ) μ := by
  refine (hg.norm.const_mul C).mono' (hw_meas.inner hg.aestronglyMeasurable) ?_
  filter_upwards [hw_bdd] with t ht; rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

private lemma abs_integral_inner_le_of_bdd_ae_penalty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b C c : ℝ} (hC : 0 ≤ C) {η : ℝ → ℝ} {w g : ℝ → H}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)))
    (hw_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖w t‖ ≤ C)
    (hg_int : Integrable g (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ t ∈ Ioo a b, ‖g t‖ ≤ |η t| * c)
    (hη_int : IntegrableOn (fun t ↦ |η t|) (Ioo a b)) :
    |∫ t in Ioo a b, ⟪w t, g t⟫_ℝ| ≤ C * c * ∫ t in Ioo a b, |η t| := by
  have hint := integrable_inner_of_bdd_ae_penalty hw_meas hw_bdd hg_int
  refine abs_integral_le_integral_abs.trans <|
    (integral_mono_ae hint.abs (hη_int.const_mul (C * c)) ?_).trans_eq (integral_const_mul _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_bdd] with t ht hwt
  calc |⟪w t, g t⟫_ℝ| ≤ ‖w t‖ * ‖g t‖ := abs_real_inner_le_norm _ _
    _ ≤ C * (|η t| * c) := mul_le_mul hwt (hg_bdd t ht) (norm_nonneg _) hC
    _ = C * c * |η t| := by ring

private lemma integrable_dirichlet_of_bdd_ae_penalty {d m : ℕ} {a b s C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ C)
    {ψ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hψ_int : Integrable ψ (volume.restrict (Ioo a b))) :
    Integrable (fun t ↦ (u t).1.fracDirichletForm (ψ t).1) (volume.restrict (Ioo a b)) := by
  have hD := (VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω
    ).continuous.comp_aestronglyMeasurable hu_meas
  refine (hψ_int.norm.const_mul C).mono'
    (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hD.prodMk hψ_int.aestronglyMeasurable)).congr (.of_forall fun _ ↦
        VecFracSobolev.zeroOutsideDirichletFormCLM_apply _ _)) ?_
  filter_upwards [hu_bdd] with t ht
  rw [Real.norm_eq_abs, ← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
  exact (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

private lemma abs_integral_common_terms_le_penalty {d m : ℕ} {a b s K C_u : ℝ} (hK : 0 ≤ K)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ C_u)
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {cψ : ℝ} (hcψ : 0 ≤ cψ) (hφ_bound : ∀ t ∈ Ioo a b, ‖φ t‖ ≤ |η t| * cψ)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b))) :
    |-(∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) -
        (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
        ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ| ≤
      penalizedDualLipschitzBound a b Ω W K C_u f * cψ * ∫ t in Ioo a b, |η t| := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hη_abs_int : IntegrableOn (fun t ↦ |η t|) (Ioo a b) :=
    (hη.continuous.abs.integrableOn_Icc (a := a) (b := b) (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hφ_int : Integrable φ (volume.restrict (Ioo a b)) := by
    obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hη.continuous.continuousOn (s := Icc a b))
    exact (memLp_top_of_bound hφ_meas (max Bη 0 * cψ) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hφ_bound t ht).trans (mul_le_mul_of_nonneg_right
        ((hBη t (Ioo_subset_Icc_self ht)).trans (le_max_left Bη 0)) hcψ)).integrable le_top
  have hJφ_int := (VecFracSobolev.toL2DomainCLM _ m s Ω).integrable_comp hφ_int
  have hJφ_bdd : ∀ t ∈ Ioo a b,
      ‖VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)‖ ≤ |η t| * cψ := fun t ht ↦
    ((VecFracSobolev.norm_toL2DomainCLM_le _).trans (VecFracSobolev.norm_toLp_le _)).trans
      (hφ_bound t ht)
  have hu_bdd' : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ max C_u 0 :=
    hu_bdd.mono fun _ ht ↦ ht.trans (le_max_left C_u 0)
  have h_dir : |∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1| ≤
      max C_u 0 * cψ * ∫ t in Ioo a b, |η t| := by
    have hint_dir := integrable_dirichlet_of_bdd_ae_penalty hu_meas hu_bdd' hφ_int
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono_ae hint_dir.abs (hη_abs_int.const_mul (max C_u 0 * cψ)) ?_).trans_eq
        (integral_const_mul _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_bdd'] with t ht hut
    rw [← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
    refine (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _).trans ?_
    calc ‖u t‖ * ‖φ t‖ ≤ max C_u 0 * (|η t| * cψ) :=
          mul_le_mul hut (hφ_bound t ht) (norm_nonneg _) (le_max_right C_u 0)
      _ = max C_u 0 * cψ * |η t| := by ring
  have h_nem : |∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ| ≤
      (max K 0 * max C_u 0 + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal) * cψ *
        ∫ t in Ioo a b, |η t| := by
    simp_rw [integral_inner_gradient_eq_nemytskii_penalty hK hLip_W hΩ_bdd]
    have hnem_meas := ((continuous_nemytskiiGradLp_penalty W hK hLip_W hΩ_bdd).comp
      (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous).comp_aestronglyMeasurable hu_meas
    refine abs_integral_inner_le_of_bdd_ae_penalty (by positivity) hnem_meas ?_ hJφ_int hJφ_bdd
      hη_abs_int
    filter_upwards [hu_bdd'] with t hut
    refine (norm_nemytskiiGradLp_toL2Domain_le_penalty W hK hLip_W hΩ_bdd _).trans ?_
    exact add_le_add (mul_le_mul (le_max_left K 0) hut (norm_nonneg _) (le_max_right K 0)) le_rfl
  have h_f : |∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ| ≤
      (eLpNorm f ⊤ (volume.restrict (Ioo a b))).toReal * cψ * ∫ t in Ioo a b, |η t| :=
    abs_integral_inner_le_of_bdd_ae_penalty ENNReal.toReal_nonneg hf.aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top_penalty hf) hJφ_int hJφ_bdd hη_abs_int
  set I₁ := ∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1
  set I₂ := ∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ
  set I₃ := ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ
  have htri : |-I₁ - I₂ + I₃| ≤ |I₁| + |I₂| + |I₃| :=
    (abs_add_le _ _).trans (by gcongr; exact (abs_sub _ _).trans_eq (by rw [abs_neg]))
  rw [penalizedDualLipschitzBound_def]; linarith [htri, h_dir, h_nem, h_f]

private lemma inner_restrictL2CLM_toL2DomainCLM_eq_penalty {d m : ℕ} {s : ℝ}
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Ω₀ ⊆ Ω)
    (v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω₀) :
    ⟪FractionalSobolev.restrictL2CLM _ m hsub v, VecFracSobolev.toL2DomainCLM _ m s Ω₀ ψ⟫_ℝ =
      ⟪v, VecFracSobolev.toL2DomainCLM _ m s Ω
        (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun x ↦ ⟪FractionalSobolev.restrictL2CLM _ m hsub v x,
        VecFracSobolev.toL2DomainCLM _ m s Ω₀ ψ x⟫_ℝ) =ᵐ[volume.restrict Ω₀]
      fun x ↦ ⟪v x, ψ.1.toLp x⟫_ℝ := by
    filter_upwards [FractionalSobolev.restrictL2CLM_ae hsub v, VecFracSobolev.toL2DomainCLM_ae ψ]
      with x hv hψ; rw [hv, hψ]
  have h2 : (fun x ↦ ⟪v x, VecFracSobolev.toL2DomainCLM _ m s Ω
        (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ) x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪v x, ψ.1.toLp x⟫_ℝ := by
    filter_upwards [VecFracSobolev.toL2DomainCLM_ae
      (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ)] with x hψ
    rw [hψ, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]
  rw [integral_congr_ae h1, integral_congr_ae h2, ← Measure.restrict_restrict_of_subset hsub]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp ψ.2)]
    with x hx hnot; rw [hx hnot, inner_zero_right]

private lemma memLp_bochnerSlicePenalty {d m : ℕ} {s a b : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (w : Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
      (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (w t)) 2 (volume.restrict (Ioo a b)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  (Lp.memLp w).norm.mono'
    (integrable_slicePenaltyCLM_comp eb hS_pen ((Lp.memLp w).integrable one_le_two)
      ).aestronglyMeasurable
    (.of_forall fun t ↦ norm_slicePenaltyCLM_apply_le hS_pen Ω t (w t))

private def slicePenaltyBochnerCLM_penalty {d m : ℕ} {s a b : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen) :
    Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b)) :=
  let F (w : Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2
      (volume.restrict (Ioo a b))) :=
    (memLp_bochnerSlicePenalty eb hS_pen w).toLp
      (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (w t))
  LinearMap.mkContinuous
    { toFun := F
      map_add' := fun w₁ w₂ ↦ by
        have hm₁ := memLp_bochnerSlicePenalty eb hS_pen w₁
        have hm₂ := memLp_bochnerSlicePenalty eb hS_pen w₂
        refine (MemLp.toLp_congr (memLp_bochnerSlicePenalty eb hS_pen (w₁ + w₂))
          (hm₁.add hm₂) ?_).trans (MemLp.toLp_add hm₁ hm₂)
        filter_upwards [Lp.coeFn_add w₁ w₂] with t ht
        dsimp only [Pi.add_apply]; rw [ht, Pi.add_apply, map_add]
      map_smul' := fun c w ↦ by
        have hm := memLp_bochnerSlicePenalty eb hS_pen w
        refine (MemLp.toLp_congr (memLp_bochnerSlicePenalty eb hS_pen (c • w))
          (hm.const_smul c) ?_).trans (MemLp.toLp_const_smul c hm)
        filter_upwards [Lp.coeFn_smul c w] with t ht
        dsimp only [Pi.smul_apply]; rw [ht, Pi.smul_apply, map_smul] }
    1 fun w ↦ by
      change ‖F w‖ ≤ 1 * ‖w‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_bochnerSlicePenalty eb hS_pen w).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top w).ne
        (eLpNorm_mono (memLp_bochnerSlicePenalty eb hS_pen w).aestronglyMeasurable
          fun t ↦ norm_slicePenaltyCLM_apply_le hS_pen Ω t (w t))

private lemma slicePenaltyBochnerCLM_penalty_ae {d m : ℕ} {s a b : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
    (slicePenaltyBochnerCLM_penalty eb hS_pen (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)]
      fun τ ↦ slicePenaltyCLM m S_pen hS_pen Ω τ (w τ) := by
  have happ : slicePenaltyBochnerCLM_penalty eb hS_pen (hw.toLp w) =
      (memLp_bochnerSlicePenalty eb hS_pen (hw.toLp w)).toLp
        (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (hw.toLp w t)) := by
    dsimp only [slicePenaltyBochnerCLM_penalty]; rw [LinearMap.mkContinuous_apply]; rfl
  filter_upwards [(memLp_bochnerSlicePenalty eb hS_pen (hw.toLp w)).coeFn_toLp,
    hw.coeFn_toLp] with τ h1 h2
  rw [happ, h1, h2]

private lemma disjoint_slice_penaltySlice_extend {d : ℕ} {T : ℝ}
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    {r : ℝ} (hr : r ∈ Icc 0 T) {t : ℝ} (ht : t ∈ Ioo r (2 * T)) :
    Disjoint (Ω r) (penaltySlice (nonCylindricalDomain (2 * T) (nonCylExtendSlice T Ω))ᶜ t) :=
  Set.disjoint_left.mpr fun x hxr hxpen ↦ by
    rw [mem_penaltySlice_iff, mem_compl_iff] at hxpen
    apply hxpen
    rw [mem_nonCylindricalDomain_iff]
    change t ∈ Ioo 0 (2 * T) ∧ x ∈ nonCylExtendSlice T Ω t
    refine ⟨⟨hr.1.trans_lt ht.1, ht.2⟩, ?_⟩
    have hr_eq : Ω r = nonCylExtendSlice T Ω r := (nonCylExtendSlice_of_le Ω hr.2).symm
    exact nonCylExtendSlice_mono hmono hr.1 ht.1.le ht.2.le (hr_eq ▸ hxr)

end PrivateHelpers

/-! ### Section 2: Extended Test Functions, Exterior Vanishing, and Weak-Limit Passage -/

section WeakExtensionHelpers

private lemma ae_eq_extendByZero_Ioo_Icc {Y : Type*} [Zero Y] {T : ℝ} {f g : ℝ → Y}
    (h_ae : f =ᵐ[volume.restrict (Ioo 0 T)] g) :
    (fun t ↦ if t < T then f t else 0) =ᵐ[volume.restrict (Ioo 0 (2 * T))]
      fun t ↦ if t ≤ T then g t else 0 := by
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  let S := {t : ℝ | ¬ (if t < T then f t else (0 : Y)) = if t ≤ T then g t else 0}
  have hsub : S ∩ Ioo 0 (2 * T) ⊆ (S ∩ Ioo 0 T) ∪ ({T} ∪ (S ∩ Ioo T (2 * T))) := by
    rintro t ⟨htS, ht0, ht2T⟩
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · exact Or.inl ⟨htS, ht0, hlt⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨htS, hgt, ht2T⟩)
  refine measure_mono_null hsub
    (measure_union_null ?_ (measure_union_null Real.volume_singleton ?_))
  · rw [← Measure.restrict_apply' measurableSet_Ioo]; refine ae_iff.mp ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T)), h_ae]
      with t ht hteq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h, hteq]
  · rw [← Measure.restrict_apply' measurableSet_Ioo]; refine ae_iff.mp ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := T) (b := 2 * T))] with t ht
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt ht.1),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht.1)]

private lemma ae_eq_zero_extendByZero_Ioo {Y : Type*} [Zero Y] {T : ℝ} {P : ℝ → Y → Prop}
    {f : ℝ → Y} (h_zero : ∀ t, P t 0) (h_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t (f t)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)), P t (if t < T then f t else 0) := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  let S := {t : ℝ | ¬ P t (if t < T then f t else 0)}
  have hsub : S ∩ Ioo 0 (2 * T) ⊆ (S ∩ Ioo 0 T) ∪ ({T} ∪ (S ∩ Ioo T (2 * T))) := by
    rintro t ⟨htS, ht0, ht2T⟩
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · exact Or.inl ⟨htS, ht0, hlt⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨htS, hgt, ht2T⟩)
  refine measure_mono_null hsub
    (measure_union_null ?_ (measure_union_null Real.volume_singleton ?_))
  · rw [← Measure.restrict_apply' measurableSet_Ioo]; refine ae_iff.mp ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T)), h_ae]
      with t ht hP
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]; exact hP
  · rw [← Measure.restrict_apply' measurableSet_Ioo]; refine ae_iff.mp ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := T) (b := 2 * T))] with t ht
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt ht.1)]; exact h_zero t

private lemma continuousOn_extendByZero_Icc {H : Type*} [NormedAddCommGroup H]
    {T : ℝ} (hT : 0 < T) {φ_cont : ℝ → H} (hcont : ContinuousOn φ_cont (Icc 0 T))
    (hT_eq : φ_cont T = 0) :
    ContinuousOn (fun t ↦ if t ≤ T then φ_cont t else 0) (Icc 0 (2 * T)) := by
  have h1 : ContinuousOn (fun t ↦ if t ≤ T then φ_cont t else 0) (Icc 0 T) :=
    hcont.congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have h2 : ContinuousOn (fun t ↦ if t ≤ T then φ_cont t else 0) (Icc T (2 * T)) :=
    (continuousOn_const (c := (0 : H))).congr fun t ht ↦ by
      by_cases hle : t ≤ T
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, le_antisymm hle ht.1, hT_eq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
  have huni : Icc 0 (2 * T) = Icc 0 T ∪ Icc T (2 * T) :=
    Subset.antisymm (fun t ht ↦ by
      rcases le_total t T with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩)
      (union_subset (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left hT.le))
  rw [huni]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private lemma integrableOn_extendByZero_Ioo {Y : Type*} [NormedAddCommGroup Y]
    {T : ℝ} {g : ℝ → Y} (hg : Integrable g (volume.restrict (Ioo 0 T))) :
    Integrable (fun t ↦ if t < T then g t else 0) (volume.restrict (Ioo 0 (2 * T))) := by
  have hind : Integrable ((Ioo 0 T).indicator g) (volume.restrict (Ioo 0 (2 * T))) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hg).integrableOn
  refine hind.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * T))] with t ht
  by_cases hlt : t < T
  · rw [indicator_of_mem (mem_Ioo.mpr ⟨ht.1, hlt⟩), ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · rw [indicator_of_notMem fun h ↦ hlt (mem_Ioo.mp h).2,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt]

private lemma hasWeakLineDerivOn_extendByZero_Ioo {d m : ℕ} {s T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hφ'_int : Integrable φ' (volume.restrict (Ioo 0 T)))
    (hφ_deriv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1)
    (hcont : ContinuousOn φ_cont (Icc 0 T))
    (hae : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
      =ᵐ[volume.restrict (Ioo 0 T)] φ_cont)
    (h0 : φ_cont 0 = 0) (hT_eq : φ_cont T = 0) :
    HasWeakLineDerivOn volume ⟨Ioo 0 (2 * T), isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (if t < T then φ t else 0))
      (fun t ↦ if t < T then φ' t else 0) 1 := by
  let φ_ext := fun t ↦ if t < T then φ t else 0
  let φ'_ext := fun t ↦ if t < T then φ' t else 0
  let φ_cont_ext := fun t ↦ if t ≤ T then φ_cont t else 0
  have hφ'_ext_int : IntegrableOn φ'_ext (Ioo 0 (2 * T)) := integrableOn_extendByZero_Ioo hφ'_int
  have hint_eq : ∀ t ∈ Icc 0 (2 * T), ∫ τ in (0 : ℝ)..t, φ'_ext τ = φ_cont_ext t := by
    intro t ht
    by_cases hle : t ≤ T
    · have h1 : ∫ τ in (0 : ℝ)..t, φ'_ext τ = ∫ τ in (0 : ℝ)..t, φ' τ := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        dsimp only [φ'_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hτ.2.trans_le hle) h]
      have h2 := hφ_deriv.integral_eq_sub hφ'_int hcont hae ⟨le_rfl, hT.le⟩ ⟨ht.1, hle⟩
      rw [h0, sub_zero] at h2
      dsimp only [φ_cont_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, h1, h2]
    · have hTlt : T < t := lt_of_not_ge hle
      have hsubT : Ioo 0 T ⊆ Ioo 0 (2 * T) := Ioo_subset_Ioo_right (by linarith)
      have hsubTt : Ioo T t ⊆ Ioo 0 (2 * T) := Ioo_subset_Ioo hT.le ht.2
      have hi1 : IntervalIntegrable φ'_ext volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hφ'_ext_int.mono_set hsubT)
      have hi2 : IntervalIntegrable φ'_ext volume T t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hTlt.le).mpr (hφ'_ext_int.mono_set hsubTt)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have h0T : ∫ τ in (0 : ℝ)..T, φ'_ext τ = 0 := by
        rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
        have heq0 : ∫ τ in Ioo 0 T, φ'_ext τ = ∫ τ in Ioo 0 T, φ' τ :=
          setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
            dsimp only [φ'_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h]
        rw [heq0, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
          hφ_deriv.integral_eq_sub hφ'_int hcont hae ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩, h0, hT_eq,
          sub_self]
      have hTt : ∫ τ in T..t, φ'_ext τ = 0 := by
        rw [intervalIntegral.integral_of_le hTlt.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        dsimp only [φ'_ext]; exact ite_eq_right_iff.mpr fun h ↦ absurd hτ.1 h.not_gt
      dsimp only [φ_cont_ext]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, h0T, hTt, add_zero]
  have hae_ext : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ_ext t))
      =ᵐ[volume.restrict (Ioo 0 (2 * T))] φ_cont_ext := by
    have hfun : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ_ext t)) =
        fun t ↦ if t < T then VecFracSobolev.toL2DomainCLM _ m s Ω (φ t) else 0 :=
      funext fun t ↦ (apply_ite (VecFracSobolev.toL2DomainCLM _ m s Ω) (t < T) (φ t) 0).trans
        (by split_ifs <;> simp [map_zero])
    rw [hfun]; exact ae_eq_extendByZero_Ioo_Icc hae
  refine (hasWeakLineDerivOn_intervalIntegral_left hφ'_ext_int).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ext] with t ht hteq
  rw [hint_eq t (Ioo_subset_Icc_self ht), hteq]

private lemma limit_weakIdentity_of_penalty_zero {d m : ℕ} {s T K C_u : ℝ} (hK : 0 ≤ K)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {f_T : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u₀_T : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v₀_T : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v_raw : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {σ : ℕ → ℕ}
    (hpen : ∀ k : ℕ, IsPenalizedWeakSolutionOn 0 (2 * T) s ((k : ℝ) + 1) S_pen hS_pen Ω W f_T
      u₀_T v₀_T (u_seq k) (v_seq k))
    (hu_L2_cont_seq : ∀ k, ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t))
      (Icc 0 (2 * T)))
    (hu_bound : ∀ k, ∀ t ∈ Icc 0 (2 * T), ‖u_seq k t‖ ≤ C_u)
    (hu_L2_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq (σ k) t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) atTop (Icc 0 (2 * T)))
    (hu_dir : ∀ φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω,
      Integrable φ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), (u_seq (σ k) t).1.fracDirichletForm (φ t).1) atTop
        (𝓝 (∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ t).1)))
    (hv_ws : ∀ ψ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω),
      Integrable ψ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), ⟪v_seq (σ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 (2 * T), ⟪v_raw t, ψ t⟫_ℝ)))
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hφ_int : Integrable φ (volume.restrict (Ioo 0 (2 * T))))
    (hφ'_int : Integrable φ' (volume.restrict (Ioo 0 (2 * T))))
    (hφ_deriv : HasWeakLineDerivOn volume ⟨Ioo 0 (2 * T), isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1)
    (hφ_cont : ContinuousOn φ_cont (Icc 0 (2 * T)))
    (hφ_ae : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
      =ᵐ[volume.restrict (Ioo 0 (2 * T))] φ_cont)
    (hφ_zero : φ_cont 0 = 0 ∧ φ_cont (2 * T) = 0)
    (hφ_pen : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
      slicePenaltyCLM m S_pen hS_pen Ω t (VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) = 0) :
    -(∫ t in Ioo 0 (2 * T), ⟪v_raw t, φ' t⟫_ℝ) +
      (∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ t).1) +
      (∫ t in Ioo 0 (2 * T), ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
    ∫ t in Ioo 0 (2 * T), ⟪f_T t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ := by
  let J := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
  have hJφ_int : Integrable (fun t ↦ J (φ t)) (volume.restrict (Ioo 0 (2 * T))) :=
    J.integrable_comp hφ_int
  have hlim_1 : Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), ⟪v_seq (σ k) t, φ' t⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 (2 * T), ⟪v_raw t, φ' t⟫_ℝ)) := hv_ws φ' hφ'_int
  have hlim_2 : Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T),
        (u_seq (σ k) t).1.fracDirichletForm (φ t).1) atTop
      (𝓝 (∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ t).1)) := hu_dir φ hφ_int
  have hlim_3 : Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), ∫ x in Ω,
        ⟪gradient W ((u_seq (σ k) t).1.toLp x), (φ t).1.toLp x⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 (2 * T), ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ)) := by
    simp_rw [integral_inner_gradient_eq_nemytskii_penalty hK hLip hΩ_bdd]
    set C_G : ℝ := K * max C_u 0 + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal
    have hnem_cont := continuous_nemytskiiGradLp_penalty W hK hLip hΩ_bdd
    refine tendsto_integral_of_dominated_convergence (fun t ↦ C_G * ‖J (φ t)‖)
      (fun k ↦ (((hnem_cont.comp_continuousOn (hu_L2_cont_seq (σ k))).aestronglyMeasurable
        measurableSet_Icc).mono_set Ioo_subset_Icc_self).inner hJφ_int.aestronglyMeasurable)
      (hJφ_int.norm.const_mul C_G) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      have hG_bdd : ‖nemytskiiGradLp W hK hLip hΩ_bdd (J (u_seq (σ k) t))‖ ≤ C_G :=
        (norm_nemytskiiGradLp_toL2Domain_le_penalty W hK hLip hΩ_bdd _).trans <| by
          dsimp only [C_G]; gcongr
          exact (hu_bound (σ k) t (Ioo_subset_Icc_self ht)).trans (le_max_left C_u 0)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hG_bdd (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ((hnem_cont.continuousAt.tendsto).comp
        (hu_L2_unif.tendsto_at (Ioo_subset_Icc_self ht))).inner tendsto_const_nhds
  have hlhs_lim := (hlim_1.neg.add hlim_2).add hlim_3
  have hconst : ∀ k, -(∫ t in Ioo 0 (2 * T), ⟪v_seq (σ k) t, φ' t⟫_ℝ) +
      (∫ t in Ioo 0 (2 * T), (u_seq (σ k) t).1.fracDirichletForm (φ t).1) +
      (∫ t in Ioo 0 (2 * T), ∫ x in Ω,
        ⟪gradient W ((u_seq (σ k) t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
      ∫ t in Ioo 0 (2 * T), ⟪f_T t, J (φ t)⟫_ℝ := fun k ↦ by
    have hid := (isPenalizedWeakSolutionOn_iff.mp (hpen (σ k))).2.2.2.2.2.2.2.2.2
      φ φ_cont φ' hφ_int hφ'_int hφ_deriv hφ_cont hφ_ae
    have hpen0 : ∫ t in Ioo 0 (2 * T),
        ⟪slicePenaltyCLM m S_pen hS_pen Ω t (v_seq (σ k) t), J (φ t)⟫_ℝ = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hφ_pen] with t ht hmem
      rw [inner_slicePenaltyCLM_symm, ht hmem, inner_zero_right]
    rw [hφ_zero.1, hφ_zero.2, inner_zero_right, inner_zero_right, sub_zero, zero_add, hpen0,
      mul_zero, add_zero] at hid
    exact hid
  exact tendsto_nhds_unique hlhs_lim (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)

private lemma ae_zero_outside_of_penalty_limit {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {s T E₀_T C_v : ℝ} (hs : 0 < s) (hT : 0 < T) {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩT_open : IsOpen (Ω T)) (hΩT_ne : (Ω T).Nonempty) (hΩT_bdd : IsBounded (Ω T))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW_nonneg : ∀ y, 0 ≤ W y)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (hS_pen_eq : S_pen = (nonCylindricalDomain (2 * T) (nonCylExtendSlice T Ω))ᶜ)
    {f_T : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hf_T : MemLp f_T ⊤ (volume.restrict (Ioo 0 (2 * T))))
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {v_raw : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {σ : ℕ → ℕ} (hσ_mono : StrictMono σ)
    (hv_bound : ∀ k, ∀ t ∈ Icc 0 (2 * T), ‖v_seq k t‖ ≤ C_v)
    (hv_seq_2 : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Ioo 0 (2 * T))))
    (hv_2 : MemLp v_raw 2 (volume.restrict (Ioo 0 (2 * T))))
    (hv_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))) 2
          (volume.restrict (Ioo 0 (2 * T)))) ((hv_seq_2 (σ k)).toLp (v_seq (σ k)))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))) 2
          (volume.restrict (Ioo 0 (2 * T)))) (hv_2.toLp v_raw))))
    (henergy : ∀ k : ℕ, ∀ t ∈ Icc 0 (2 * T),
      cylEnergy (Ω T) W (u_seq k t) (v_seq k t) +
        ((k : ℝ) + 1) * (∫ τ in Ioo 0 t, ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_seq k τ)‖ ^ 2) ≤
      E₀_T + ∫ τ in Ioo 0 t, ⟪f_T τ, v_seq k τ⟫_ℝ) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω τ → v_raw τ x = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (2 * T))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let ebT := VecFracSobolev.dirichletEigenbasis hm hs hΩT_open hΩT_ne hΩT_bdd
  let P_boch := slicePenaltyBochnerCLM_penalty (a := 0) (b := 2 * T) ebT hS_pen
  let F_top : ℝ := (eLpNorm f_T ⊤ (volume.restrict (Ioo 0 (2 * T)))).toReal
  let C_damp : ℝ := E₀_T + 2 * T * (F_top * C_v)
  have hf_T_2 : MemLp f_T 2 (volume.restrict (Ioo 0 (2 * T))) :=
    hf_T.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hdamp_le (k : ℕ) :
      ∫ τ in Ioo 0 (2 * T), ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_seq k τ)‖ ^ 2 ≤
        C_damp / ((k : ℝ) + 1) := by
    have he := henergy k (2 * T) ⟨by linarith, le_rfl⟩
    have hcy_nn : 0 ≤ cylEnergy (Ω T) W (u_seq k (2 * T)) (v_seq k (2 * T)) := by
      rw [cylEnergy_of_nonneg (Ω T) hW_nonneg]
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (by positivity) (VecFracSobolev.fracSeminormSq_nonneg _)))
        (setIntegral_nonneg hΩT_open.measurableSet fun _ _ ↦ hW_nonneg _)
    have hfv_int : IntegrableOn (fun τ ↦ ⟪f_T τ, v_seq k τ⟫_ℝ) (Ioo 0 (2 * T)) :=
      (hf_T_2.norm.integrable_mul (hv_seq_2 k).norm).mono'
        (hf_T_2.aestronglyMeasurable.inner (hv_seq_2 k).aestronglyMeasurable)
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have hfv_le : ∫ τ in Ioo 0 (2 * T), ⟪f_T τ, v_seq k τ⟫_ℝ ≤ 2 * T * (F_top * C_v) := by
      refine (integral_mono_ae hfv_int (integrable_const (F_top * C_v)) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_norm_le_toReal_eLpNorm_top_penalty hf_T] with τ hτ hft
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul hft (hv_bound k τ (Ioo_subset_Icc_self hτ)) (norm_nonneg _)
            ENNReal.toReal_nonneg)
      · rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_comm]
    dsimp only [C_damp]; linarith
  have hlim_damp : Tendsto (fun k ↦ ∫ τ in Ioo 0 (2 * T),
      ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_seq (σ k) τ)‖ ^ 2) atTop (𝓝 0) := by
    have hsub_pos (k : ℕ) : 0 ≤ ∫ τ in Ioo 0 (2 * T),
        ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_seq (σ k) τ)‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hdiv_lim : Tendsto (fun k ↦ C_damp / ((σ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hσ_mono.tendsto_atTop
    exact squeeze_zero hsub_pos (fun k ↦ hdamp_le (σ k)) hdiv_lim
  have hP_norm_sq (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)))
      (hw : MemLp w 2 (volume.restrict (Ioo 0 (2 * T)))) :
      ‖P_boch (hw.toLp w)‖ ^ 2 =
        ∫ τ in Ioo 0 (2 * T), ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (w τ)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_penalty]
    refine integral_congr_ae ((slicePenaltyBochnerCLM_penalty_ae ebT hS_pen w hw).mono
      fun τ hτ ↦ by dsimp only; rw [hτ])
  have hP_int_zero :
      ∫ τ in Ioo 0 (2 * T), ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_raw τ)‖ ^ 2 = 0 := by
    have hl := norm_sq_clm_le_liminf_of_tendsto_toWeakSpace P_boch hv_wL2
    simp_rw [hP_norm_sq] at hl
    rw [hlim_damp.liminf_eq] at hl
    exact le_antisymm hl (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have hP_int : IntegrableOn (fun τ ↦
      ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_raw τ)‖ ^ 2) (Ioo 0 (2 * T)) :=
    Integrable.congr ((Lp.memLp (P_boch (hv_2.toLp v_raw))).norm.integrable_sq)
      ((slicePenaltyBochnerCLM_penalty_ae ebT hS_pen v_raw hv_2).mono fun τ hτ ↦ by
        dsimp only; rw [hτ])
  have hae_sq_zero := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hP_int).mp hP_int_zero
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (by linarith : T ≤ 2 * T)) hae_sq_zero,
    ae_restrict_mem measurableSet_Ioo] with τ hτ_sq hτ_mem
  have hτ_zero : slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_raw τ) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hτ_sq)
  filter_upwards [slicePenaltyCLM_ae hS_pen (Ω T) τ (v_raw τ),
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))] with x hx_ind hx0 hxnot
  have hx_pen : x ∈ penaltySlice S_pen τ := by
    rw [mem_penaltySlice_iff, hS_pen_eq, mem_compl_iff]
    intro hmem
    rw [mem_nonCylindricalDomain_iff] at hmem
    change τ ∈ Ioo 0 (2 * T) ∧ x ∈ nonCylExtendSlice T Ω τ at hmem
    exact hxnot (by simpa only [nonCylExtendSlice_of_le Ω hτ_mem.2.le] using hmem.2)
  rw [← indicator_of_mem hx_pen (v_raw τ), ← hx_ind, hτ_zero, hx0, Pi.zero_apply]

private lemma exists_dual_continuousOn_subslice {d m : ℕ} {s T K C_u D : ℝ} (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hT : 0 < T) {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩT_bdd : IsBounded (Ω T))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (hS_pen_eq : S_pen = (nonCylindricalDomain (2 * T) (nonCylExtendSlice T Ω))ᶜ)
    {f_T : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hf_T : MemLp f_T ⊤ (volume.restrict (Ioo 0 (2 * T))))
    {u₀_T : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v₀_T : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v_raw : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {σ : ℕ → ℕ}
    (hpen : ∀ k : ℕ, IsPenalizedWeakSolutionOn 0 (2 * T) s ((k : ℝ) + 1) S_pen hS_pen (Ω T) W f_T
      u₀_T v₀_T (u_seq k) (v_seq k))
    (hu_L2_cont_seq : ∀ k, ContinuousOn
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u_seq k t)) (Icc 0 (2 * T)))
    (hu_bound : ∀ k, ∀ t ∈ Icc 0 (2 * T), ‖u_seq k t‖ ≤ C_u)
    (hu_mem : MemLp u ⊤ (volume.restrict (Ioo 0 (2 * T))))
    (hu_Icc_bdd : ∀ t ∈ Icc 0 (2 * T), ‖u t‖ ≤ C_u)
    (hu_L2_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u_seq (σ k) t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t)) atTop (Icc 0 (2 * T)))
    (hu_dir : ∀ φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T),
      Integrable φ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), (u_seq (σ k) t).1.fracDirichletForm (φ t).1) atTop
        (𝓝 (∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ t).1)))
    (hv_mem : MemLp v_raw ⊤ (volume.restrict (Ioo 0 (2 * T))))
    (hv_ws : ∀ ψ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)),
      Integrable ψ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), ⟪v_seq (σ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 (2 * T), ⟪v_raw t, ψ t⟫_ℝ)))
    (hD_eq : D = penalizedDualLipschitzBound 0 (2 * T) (Ω T) W K C_u f_T)
    {r : ℝ} (hr : r ∈ Ioc 0 T) :
    ∃ y_r : ℝ → StrongDual ℝ
        (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω r)),
      ContinuousOn y_r (Icc r (2 * T)) ∧
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω r)
          (restrictL2CLM _ m (hmono hr.1.le hr.2 le_rfl) (v_raw t)))
        =ᵐ[volume.restrict (Ioo r (2 * T))] y_r := by
  have hsub_rT : Ω r ⊆ Ω T := hmono hr.1.le hr.2 le_rfl
  have hr2T : r < 2 * T := hr.2.trans_lt (by linarith)
  have hsub_Ioo : Ioo r (2 * T) ⊆ Ioo 0 (2 * T) := Ioo_subset_Ioo_left hr.1.le
  let W_dual : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule
      (EuclideanSpace ℝ (Fin d)) m s (Ω r)) :=
    fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω r) (restrictL2CLM _ m hsub_rT (v_raw t))
  have hW_int : IntegrableOn W_dual (Ioo r (2 * T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo r (2 * T))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    let L := (VecFracSobolev.l2ToDualCLM (EuclideanSpace ℝ (Fin d)) m s (Ω r)).comp
      (restrictL2CLM (EuclideanSpace ℝ (Fin d)) m hsub_rT)
    exact L.integrable_comp
      ((hv_mem.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)).integrable le_top)
  obtain ⟨y_r, hy_lip, hy_ae⟩ := exists_lipschitzOnWith_of_deriv_test_bound hr2T hD hW_int
    fun η hη _ hη_sub ψ ↦ by
      let ψ_T := VecFracSobolev.zeroOutsideInclusionCLM hsub_rT ψ
      let w_T := VecFracSobolev.toL2DomainCLM _ m s (Ω T) ψ_T
      let φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T) :=
        fun t ↦ η t • ψ_T
      let φ_cont : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) :=
        fun t ↦ η t • w_T
      let φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) :=
        fun t ↦ deriv η t • w_T
      have hη_zero : ∀ t, t ∉ Ioo r (2 * T) → η t = 0 := fun t ht ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_sub hm)
      have hdη_zero : ∀ t, t ∉ Ioo r (2 * T) → deriv η t = 0 := fun t ht ↦
        notMem_support.mp fun hm ↦ ht (hη_sub (support_deriv_subset hm))
      have hφ_int := integrable_smul_const_Ioo_penalty 0 (2 * T) hη.continuous ψ_T
      have heq_w : ∀ t, VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t) = φ_cont t := fun t ↦ by
        dsimp only [φ, φ_cont, w_T]; rw [map_smul]
      have hpen_zero : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
          slicePenaltyCLM m S_pen hS_pen (Ω T) t
            (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases htr : t ∈ Ioo r (2 * T)
        · have hw_out : ∀ᵐ x ∂volume.restrict (Ω T), x ∉ Ω r → w_T x = 0 := by
            filter_upwards [VecFracSobolev.toL2DomainCLM_ae ψ_T,
              ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp ψ.2)]
              with x hx1 hx2 hnot
            rw [hx1, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]; exact hx2 hnot
          have hdisj_t : Disjoint (Ω r) (penaltySlice S_pen t) := by
            rw [hS_pen_eq]; exact disjoint_slice_penaltySlice_extend hmono ⟨hr.1.le, hr.2⟩ htr
          rw [heq_w t]; dsimp only [φ_cont]
          rw [map_smul, slicePenaltyCLM_eq_zero_of_disjoint hS_pen hdisj_t hw_out, smul_zero]
        · dsimp only [φ]; rw [hη_zero t htr, zero_smul, map_zero, map_zero]
      have hid := limit_weakIdentity_of_penalty_zero hK hΩT_bdd hLip hS_pen hpen hu_L2_cont_seq
        hu_bound hu_L2_unif hu_dir hv_ws hφ_int
        (integrable_smul_const_Ioo_penalty 0 (2 * T) (hη.continuous_deriv (by simp)) w_T)
        (hasWeakLineDerivOn_toL2Domain_smul_penalty hη ψ_T)
        (show ContinuousOn φ_cont (Icc 0 (2 * T)) from
          hη.continuous.continuousOn.smul continuousOn_const)
        (.of_forall heq_w)
        ⟨by dsimp only [φ_cont]; rw [hη_zero 0 (fun h ↦ lt_asymm h.1 hr.1), zero_smul],
         by dsimp only [φ_cont]; rw [hη_zero (2 * T) (fun h ↦ lt_irrefl _ h.2), zero_smul]⟩
        hpen_zero
      have hlhs_eq : ∫ t in Ioo r (2 * T), deriv η t * (W_dual t ψ) =
          ∫ t in Ioo 0 (2 * T), ⟪v_raw t, φ' t⟫_ℝ := by
        have hfn : (fun t ↦ deriv η t * (W_dual t ψ)) = fun t ↦ ⟪v_raw t, φ' t⟫_ℝ :=
          funext fun t ↦ by
            dsimp only [W_dual, φ', w_T, ψ_T]
            rw [VecFracSobolev.l2ToDualCLM_apply, inner_restrictL2CLM_toL2DomainCLM_eq_penalty,
              inner_smul_right, mul_comm]
        rw [hfn]
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_Ioo
          fun t ht ↦ ?_).symm
        dsimp only [φ']; rw [hdη_zero t ht.2, zero_smul, inner_zero_right]
      have hneg : -(∫ t in Ioo r (2 * T), deriv η t * (W_dual t ψ)) =
          -(∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ t).1) -
            (∫ t in Ioo 0 (2 * T), ∫ x in Ω T,
              ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
            ∫ t in Ioo 0 (2 * T), ⟪f_T t, VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ := by
        rw [hlhs_eq]; linarith
      have hη_int_eq : ∫ t in Ioo 0 (2 * T), |η t| = ∫ t in Ioo r (2 * T), |η t| :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_Ioo fun t ht ↦ by
          rw [hη_zero t ht.2, abs_zero]
      rw [← abs_neg (∫ t in Ioo r (2 * T), deriv η t * (W_dual t ψ)), hneg, ← hη_int_eq, hD_eq]
      exact abs_integral_common_terms_le_penalty hK hΩT_bdd hLip hf_T
        hu_mem.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦
          hu_Icc_bdd t (Ioo_subset_Icc_self ht)))
        hη (norm_nonneg ψ) (fun t _ ↦ by
          dsimp only [φ]
          rw [norm_smul, Real.norm_eq_abs, VecFracSobolev.norm_zeroOutsideInclusionCLM_apply])
        hφ_int.aestronglyMeasurable
  exact ⟨y_r, hy_lip.continuousOn, hy_ae⟩

private lemma nonCylWeakPDE_of_extended_limit {d m : ℕ} {s T K C_u : ℝ} (hK : 0 ≤ K) (hT : 0 < T)
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))} (hΩT_bdd : IsBounded (Ω T))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (hS_pen_eq : S_pen = (nonCylindricalDomain (2 * T) (nonCylExtendSlice T Ω))ᶜ)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {f_T : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hf_T_eq : ∀ τ < T, f_T τ = LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f τ))
    {u₀_T : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v₀_T : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {v_raw : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    {σ : ℕ → ℕ}
    (hpen : ∀ k : ℕ, IsPenalizedWeakSolutionOn 0 (2 * T) s ((k : ℝ) + 1) S_pen hS_pen (Ω T) W f_T
      u₀_T v₀_T (u_seq k) (v_seq k))
    (hu_L2_cont_seq : ∀ k, ContinuousOn
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u_seq k t)) (Icc 0 (2 * T)))
    (hu_bound : ∀ k, ∀ t ∈ Icc 0 (2 * T), ‖u_seq k t‖ ≤ C_u)
    (hu_L2_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u_seq (σ k) t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (u t)) atTop (Icc 0 (2 * T)))
    (hu_dir : ∀ φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T),
      Integrable φ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), (u_seq (σ k) t).1.fracDirichletForm (φ t).1) atTop
        (𝓝 (∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ t).1)))
    (hv_ws : ∀ ψ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)),
      Integrable ψ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), ⟪v_seq (σ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 (2 * T), ⟪v_raw t, ψ t⟫_ℝ)))
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T)}
    {φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))}
    (hφ : IsNonCylTestFunction d m s T Ω φ φ') :
    -(∫ t in Ioo 0 T, ⟪v_raw t, φ' t⟫_ℝ) +
      (∫ t in Ioo 0 T, (u t).1.fracDirichletForm (φ t).1) +
      (∫ t in Ioo 0 T, ∫ x in Ω T, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
    ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f t),
      VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ := by
  obtain ⟨φ_cont, hcont, hae, h0, hT_eq⟩ :=
    hφ.exists_continuousOn_Icc_eq_zero_endpoints hT hmono hΩT_bdd
  obtain ⟨hφ_int, hφ'_int, hφ_deriv, K_t, -, hK_sub, hK_zero⟩ := isNonCylTestFunction_iff.mp hφ
  let φ_ext : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω T) :=
    fun t ↦ if t < T then φ t else 0
  let φ'_ext : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) :=
    fun t ↦ if t < T then φ' t else 0
  let φ_cont_ext : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) :=
    fun t ↦ if t ≤ T then φ_cont t else 0
  have hae_ext : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ_ext t))
      =ᵐ[volume.restrict (Ioo 0 (2 * T))] φ_cont_ext := by
    have hfun : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ_ext t)) =
        fun t ↦ if t < T then VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t) else 0 :=
      funext fun t ↦ (apply_ite (VecFracSobolev.toL2DomainCLM _ m s (Ω T)) (t < T) (φ t) 0).trans
        (by split_ifs <;> simp [map_zero])
    rw [hfun]; exact ae_eq_extendByZero_Ioo_Icc hae
  have hpen_zero : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
      slicePenaltyCLM m S_pen hS_pen (Ω T) t
        (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ_ext t)) = 0 := by
    have hpt (t : ℝ) : slicePenaltyCLM m S_pen hS_pen (Ω T) t
          (VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ_ext t)) =
        slicePenaltyCLM m S_pen hS_pen (Ω T) t
          (if t < T then VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t) else 0) := by
      dsimp only [φ_ext]; split_ifs <;> simp [map_zero]
    have hae_if : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
        slicePenaltyCLM m S_pen hS_pen (Ω T) t
          (if t < T then VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t) else 0) = 0 := by
      refine ae_eq_zero_extendByZero_Ioo
        (P := fun t g ↦ slicePenaltyCLM m S_pen hS_pen (Ω T) t g = 0) (fun t ↦ map_zero _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hK_zero] with t _ htx
      refine slicePenaltyCLM_eq_zero_of_ae_zero hS_pen ?_
      filter_upwards [VecFracSobolev.toL2DomainCLM_ae (φ t), ae_restrict_of_ae htx]
        with x hx1 hx2 hxpen
      rw [hx1]; apply hx2; intro hmemK
      rw [mem_penaltySlice_iff, hS_pen_eq, mem_compl_iff] at hxpen
      apply hxpen
      have hmem := hK_sub hmemK
      rw [mem_nonCylindricalDomain_iff] at hmem ⊢
      change t ∈ Ioo 0 T ∧ x ∈ Ω t at hmem
      change t ∈ Ioo 0 (2 * T) ∧ x ∈ nonCylExtendSlice T Ω t
      exact ⟨⟨hmem.1.1, by linarith [hmem.1.2]⟩,
        by rw [nonCylExtendSlice_of_le Ω hmem.1.2.le]; exact hmem.2⟩
    exact hae_if.mono fun t ht ↦ (hpt t).trans ht
  have hid := limit_weakIdentity_of_penalty_zero hK hΩT_bdd hLip hS_pen hpen hu_L2_cont_seq
    hu_bound hu_L2_unif hu_dir hv_ws (integrableOn_extendByZero_Ioo hφ_int)
    (integrableOn_extendByZero_Ioo hφ'_int)
    (hasWeakLineDerivOn_extendByZero_Ioo hT hφ'_int hφ_deriv hcont hae h0 hT_eq)
    (continuousOn_extendByZero_Icc hT hcont hT_eq) hae_ext
    ⟨by rw [ite_eq_left_iff.mpr fun h ↦ absurd hT.le h, h0],
     by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (by linarith : T < 2 * T))]⟩
    hpen_zero
  have hsub_0T : Ioo 0 T ⊆ Ioo 0 (2 * T) := Ioo_subset_Ioo_right (by linarith)
  have h1 : ∫ t in Ioo 0 (2 * T), ⟪v_raw t, φ'_ext t⟫_ℝ = ∫ t in Ioo 0 T, ⟪v_raw t, φ' t⟫_ℝ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_0T fun t ht ↦ by
      have hnt : ¬ t < T := fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩
      dsimp only [φ'_ext]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnt, inner_zero_right]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [φ'_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  have h2 : ∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ_ext t).1 =
      ∫ t in Ioo 0 T, (u t).1.fracDirichletForm (φ t).1 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_0T fun t ht ↦ by
      have hnt : ¬ t < T := fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩
      dsimp only [φ_ext]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnt, ZeroMemClass.coe_zero,
        VecFracSobolev.fracDirichletForm_zero_right]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [φ_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  have h3 : ∫ t in Ioo 0 (2 * T), ∫ x in Ω T, ⟪gradient W ((u t).1.toLp x), (φ_ext t).1.toLp x⟫_ℝ =
      ∫ t in Ioo 0 T, ∫ x in Ω T, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_0T fun t ht ↦ by
      have hnt : ¬ t < T := fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩
      dsimp only [φ_ext]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnt]
      simp_rw [integral_inner_gradient_eq_nemytskii_penalty hK hLip hΩT_bdd, map_zero,
        inner_zero_right]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [φ_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  have h4 : ∫ t in Ioo 0 (2 * T),
        ⟪f_T t, VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ_ext t)⟫_ℝ =
      ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f t),
        VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_0T fun t ht ↦ by
      have hnt : ¬ t < T := fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩
      dsimp only [φ_ext]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnt, map_zero,
        inner_zero_right]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [φ_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, hf_T_eq t ht.2]
  rw [h1, h2, h3, h4] at hid; exact hid

end WeakExtensionHelpers

/-! ### Section 3: Main Existence Theorems via the Penalty Method (Section 5, Step 7) -/

section PenaltyMain

/-- **Existence of non-cylindrical weak solutions via the penalty method (`W ≥ 0`, Remark 2)**:
for `0 < s, T`, expanding open domains `Ω` with bounded nonempty `Ω T` and open space-time domain,
`C¹` nonnegative potential `W` with Lipschitz gradient, forcing `f ∈ L^∞(0, T; L²(ℝ^d))`, and
initial data `(u₀, v₀) ∈ H̃^s(Ω₀) × L²(Ω₀)`, passing to the limit `γ_k = k + 1 → ∞` in the
penalized cylindrical problems on `(0, 2T) × Ω_T` yields a non-cylindrical weak solution `(u, u')`
satisfying the moving-domain energy inequality whenever `W 0 = 0`. -/
theorem exists_nonCylWeakSolution_penalty_of_nonneg {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {s T : ℝ} (hs : 0 < s) (hT : 0 < T) {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t)) (hΩT_ne : (Ω T).Nonempty)
    (hΩT_bdd : IsBounded (Ω T))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0))
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))) :
    ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' ∧
      (W 0 = 0 → ∀ t ∈ Icc 0 T,
        nonCylEnergy Ω W u u' t ≤
          nonCylInitialEnergy (Ω 0) W u₀ v₀ +
          ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (u' τ)⟫_ℝ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hΩT_open : IsOpen (Ω T) := hΩ_open T ⟨hT.le, le_rfl⟩
  have hΩ0_open : IsOpen (Ω 0) := hΩ_open 0 ⟨le_rfl, hT.le⟩
  have hsub0T : Ω 0 ⊆ Ω T := hmono le_rfl hT.le le_rfl
  obtain ⟨K, hK_pos, hLip⟩ := hLip_W
  let S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    (nonCylindricalDomain (2 * T) (nonCylExtendSlice T Ω))ᶜ
  have hS_pen : MeasurableSet S_pen :=
    (measurableSet_nonCylindricalDomain_extend hCylOpen hΩT_open).compl
  let f_T : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T)) := fun τ ↦
    LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (nonCylExtendForcing T f τ)
  have hf_T : MemLp f_T ⊤ (volume.restrict (Ioo 0 (2 * T))) :=
    (LpToLpRestrictCLM (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) ℝ
      (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 (Ω T)).comp_memLp'
      (memLp_nonCylExtendForcing_top hf)
  let u₀_T := VecFracSobolev.zeroOutsideInclusionCLM hsub0T u₀
  let v₀_T := FractionalSobolev.extendZeroL2CLM (EuclideanSpace ℝ (Fin d)) m
    hΩ0_open.measurableSet hsub0T v₀
  have hsol_ex : ∀ k : ℕ, ∃ u_k v_k,
      IsPenalizedWeakSolutionOn 0 (2 * T) s ((k : ℝ) + 1) S_pen hS_pen (Ω T) W f_T u₀_T v₀_T
        u_k v_k ∧
      (∀ t ∈ Icc 0 (2 * T), ‖v_k t‖ ^ 2 + (u_k t).1.fracSeminormSq ≤
        waveGronwallBound 0 (2 * T) (cylEnergy (Ω T) W u₀_T v₀_T) f_T) ∧
      ∀ t ∈ Icc 0 (2 * T),
        cylEnergy (Ω T) W (u_k t) (v_k t) +
          ((k : ℝ) + 1) * (∫ τ in Ioo 0 t,
            ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_k τ)‖ ^ 2) ≤
        cylEnergy (Ω T) W u₀_T v₀_T + ∫ τ in Ioo 0 t, ⟪f_T τ, v_k τ⟫_ℝ := fun k ↦
    exists_penalizedWeakSolutionOn hd hm hs (by linarith : (0 : ℝ) < 2 * T)
      (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hΩT_open hΩT_ne hΩT_bdd hW hW_nonneg ⟨K, hK_pos, hLip⟩
      hS_pen hf_T u₀_T v₀_T
  choose u_seq v_seq hpen hgron henergy using hsol_ex
  set E₀_T : ℝ := cylEnergy (Ω T) W u₀_T v₀_T
  have hE₀_T_nn : 0 ≤ E₀_T := by
    rw [show E₀_T = cylEnergy (Ω T) W u₀_T v₀_T from rfl, cylEnergy_of_nonneg (Ω T) hW_nonneg]
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (by positivity) (VecFracSobolev.fracSeminormSq_nonneg _)))
      (setIntegral_nonneg hΩT_open.measurableSet fun _ _ ↦ hW_nonneg _)
  set B_gron : ℝ := waveGronwallBound 0 (2 * T) E₀_T f_T
  obtain ⟨C_P, hC_P_pos, hPoincare⟩ :=
    VecFracSobolev.exists_norm_sq_le_fracSeminormSq_on_zeroOutside
      (E := EuclideanSpace ℝ (Fin d)) hs hΩT_bdd m
  set C_v : ℝ := Real.sqrt B_gron
  set C_u : ℝ := Real.sqrt (C_P * B_gron)
  have hv_bound : ∀ k, ∀ t ∈ Icc 0 (2 * T), ‖v_seq k t‖ ≤ C_v := fun k t ht ↦
    Real.le_sqrt_of_sq_le ((hgron k t ht).trans' (le_add_of_nonneg_right
      (VecFracSobolev.fracSeminormSq_nonneg _)))
  have hu_bound : ∀ k, ∀ t ∈ Icc 0 (2 * T), ‖u_seq k t‖ ≤ C_u := fun k t ht ↦
    Real.le_sqrt_of_sq_le <| (hPoincare (u_seq k t).1 (u_seq k t).2).trans <|
      mul_le_mul_of_nonneg_left ((hgron k t ht).trans' (le_add_of_nonneg_left (sq_nonneg _)))
        hC_P_pos.le
  set D : ℝ := penalizedDualLipschitzBound 0 (2 * T) (Ω T) W K C_u f_T
  have hD_nn : 0 ≤ D := penalizedDualLipschitzBound_nonneg 0 (2 * T) (Ω T) W K C_u f_T
  have hdisj₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)), Disjoint (Ω 0) (penaltySlice S_pen t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact disjoint_slice_penaltySlice_extend hmono ⟨le_rfl, hT.le⟩ ht
  have hv_lip (k : ℕ) : LipschitzOnWith (Real.toNNReal D)
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
        (FractionalSobolev.restrictL2CLM _ m hsub0T (v_seq k t))) (Icc 0 (2 * T)) :=
    penalizedWeakSolutionOn_sub_dual_lipschitz (by linarith : (0 : ℝ) < 2 * T) Subset.rfl hS_pen
      hΩT_bdd hsub0T hK_pos.le hLip hf_T (hpen k) (hu_bound k) hdisj₀
  have hpen_unp (k : ℕ) := isPenalizedWeakSolutionOn_iff.mp (hpen k)
  obtain ⟨σ, u, v_raw, hσ_mono, ⟨hu_mem, hu_Icc_bdd⟩, ⟨hv_mem, hv_raw_bdd, _⟩,
      ⟨hu_sc, _⟩, ⟨hu_L2_cont, hu_L2_unif⟩, ⟨hv₀_dual_cont, hv₀_dual_unif⟩, hu_wderiv,
      ⟨hu_seq_2, hu_2, hu_wL2⟩, _, hu_dir, ⟨hv_seq_2, hv_2, hv_wL2⟩, hv_ws⟩ :=
    exists_subseq_bochner_wave_limit hs (by linarith : (0 : ℝ) < 2 * T) hsub0T hΩ0_open hΩT_open
      hΩT_bdd (fun k ↦ (hpen_unp k).1.aestronglyMeasurable) hu_bound
      (fun k ↦ (hpen_unp k).2.1.aestronglyMeasurable) hv_bound
      (fun k ↦ (hpen_unp k).2.2.2.2.2.1) (fun k ↦ (hpen_unp k).2.2.1) hv_lip
  have hu_zero_init : u 0 = u₀_T := VecFracSobolev.injective_toL2DomainCLM hΩT_open.measurableSet <|
    tendsto_nhds_unique (hu_L2_unif.tendsto_at (left_mem_Icc.mpr (by linarith : (0 : ℝ) ≤ 2 * T)))
      (tendsto_const_nhds.congr fun k ↦
        congrArg (VecFracSobolev.toL2DomainCLM _ m s (Ω T))
          (hpen_unp (σ k)).2.2.2.2.2.2.2.1.symm)
  let y₀ : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule
      (EuclideanSpace ℝ (Fin d)) m s (Ω 0)) :=
    fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω 0)
      (FractionalSobolev.restrictL2CLM _ m hsub0T (v_raw t))
  have hy₀_zero : y₀ 0 = VecFracSobolev.l2ToDualCLM _ m s (Ω 0) v₀ := by
    refine tendsto_nhds_unique
      (hv₀_dual_unif.tendsto_at (left_mem_Icc.mpr (by linarith : (0 : ℝ) ≤ 2 * T)))
      (tendsto_const_nhds.congr fun k ↦ ?_)
    rw [(hpen_unp (σ k)).2.2.2.2.2.2.2.2.1, FractionalSobolev.restrictL2CLM_extendZeroL2CLM
      hΩ0_open.measurableSet hsub0T v₀]
  have hv_zero := ae_zero_outside_of_penalty_limit hd hm hs hT hΩT_open hΩT_ne hΩT_bdd hW_nonneg
    hS_pen rfl hf_T hσ_mono hv_bound hv_seq_2 hv_2 hv_wL2 henergy
  have hy_cont : ∀ r (hr : r ∈ Ioc 0 T), ∃ y_r : ℝ → StrongDual ℝ
      (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω r)),
      ContinuousOn y_r (Icc r (2 * T)) ∧
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (Ω r)
          (restrictL2CLM _ m (hmono hr.1.le hr.2 le_rfl) (v_raw t)))
        =ᵐ[volume.restrict (Ioo r (2 * T))] y_r := fun r hr ↦
    exists_dual_continuousOn_subslice hK_pos.le hD_nn hT hΩT_bdd hmono hLip hS_pen rfl hf_T hpen
      (fun k ↦ (hpen_unp k).2.2.2.2.2.1) hu_bound hu_mem hu_Icc_bdd hu_L2_unif hu_dir hv_mem hv_ws
      rfl hr
  have hpde : ∀ φ φ', IsNonCylTestFunction d m s T Ω φ φ' →
      -(∫ t in Ioo 0 T, ⟪v_raw t, φ' t⟫_ℝ) +
        (∫ t in Ioo 0 T, (u t).1.fracDirichletForm (φ t).1) +
        (∫ t in Ioo 0 T, ∫ x in Ω T, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
      ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω T) (f t),
        VecFracSobolev.toL2DomainCLM _ m s (Ω T) (φ t)⟫_ℝ := fun φ φ' hφ ↦
    nonCylWeakPDE_of_extended_limit hK_pos.le hT hΩT_bdd hmono hLip hS_pen rfl
      (fun τ hτ ↦ by dsimp only [f_T]; rw [nonCylExtendForcing_of_lt f hτ])
      hpen (fun k ↦ (hpen_unp k).2.2.2.2.2.1) hu_bound hu_L2_unif hu_dir hv_ws hφ
  have henergy_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
      cylEnergy (Ω T) W (u t) (v_raw t) ≤ E₀_T + ∫ τ in Ioo 0 t, ⟪f_T τ, v_raw τ⟫_ℝ := by
    have hae := ae_cylindrical_energy_ineq (a := 0) (b := 2 * T) (γ := 0) (P_bochner := 0)
      (P_op := fun _ _ ↦ 0) (E₀_seq := fun _ ↦ E₀_T) (by linarith) le_rfl hΩT_bdd hW
      ⟨K, hK_pos, hLip⟩ (fun k ↦ hu_seq_2 (σ k)) hu_2 hu_wL2 (fun k ↦ hv_seq_2 (σ k)) hv_2
      hv_wL2 hv_ws (fun k ↦ hu_bound (σ k)) (fun k ↦ hv_bound (σ k)) hu_L2_cont hu_L2_unif
      (fun _ _ ↦ (Lp.coeFn_zero (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω T))) 2
        (volume.restrict (Ioo 0 (2 * T)))).mono fun _ hx ↦ hx)
      tendsto_const_nhds hf_T fun k t ht ↦ by
        have hpen_nn : 0 ≤ ((σ k : ℝ) + 1) * ∫ τ in Ioo 0 t,
            ‖slicePenaltyCLM m S_pen hS_pen (Ω T) τ (v_seq (σ k) τ)‖ ^ 2 :=
          mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
        simpa using (henergy (σ k) t ht).trans' (le_add_of_nonneg_right hpen_nn)
    filter_upwards [hae] with t ht; simpa using ht
  exact exists_nonCylWeakSolution_of_extended_limit hT hΩ_open hΩT_bdd hmono hCylOpen hW
    ⟨K, hK_pos, hLip⟩ hf hu_mem hu_sc hu_L2_cont hu_zero_init hv_mem hv_raw_bdd hv_zero hu_wderiv
    hv₀_dual_cont EventuallyEq.rfl hy₀_zero hy_cont hpde henergy_ae

/-- **Theorem 5 (Non-cylindrical wave existence via the penalty method)**: for `0 < s, T`,
expanding open domains `Ω` with bounded nonempty `Ω T` and open space-time domain, `C¹`
nonnegative potential `W` with `W 0 = 0` and Lipschitz gradient, forcing `f ∈ L^∞(0, T; L²(ℝ^d))`,
and initial data `(u₀, v₀) ∈ H̃^s(Ω₀) × L²(Ω₀)`, there exists a non-cylindrical weak solution
`(u, u')` satisfying the moving-domain energy inequality for every `t ∈ [0, T]`. -/
theorem exists_nonCylWeakSolution_penalty {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s T : ℝ}
    (hs : 0 < s) (hT : 0 < T) {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t)) (hΩT_ne : (Ω T).Nonempty)
    (hΩT_bdd : IsBounded (Ω T))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hW_zero : W 0 = 0)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0))
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))) :
    ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' ∧
      ∀ t ∈ Icc 0 T,
        nonCylEnergy Ω W u u' t ≤
          nonCylInitialEnergy (Ω 0) W u₀ v₀ +
          ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (u' τ)⟫_ℝ := by
  obtain ⟨u, u', hsol, hE⟩ := exists_nonCylWeakSolution_penalty_of_nonneg hd hm hs hT hΩ_open
    hΩT_ne hΩT_bdd hmono hCylOpen hW hW_nonneg hLip_W hf u₀ v₀
  exact ⟨u, u', hsol, hE hW_zero⟩

end PenaltyMain

end Papers.arxiv_2601_18355

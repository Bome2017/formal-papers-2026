/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.CosineResidual

/-!
# Main Spectral Inclusion Theorem and Global Zero-Extension Failure

This module completes the formalization of `arXiv:2607.08433`:

1. **Global failure of zero-extended local wave eigenmodes**
   (`zeroExtLocalWaveMode_not_weak_eigenfunction`): extending the first local Dirichlet wave mode
   `\phi_1 \in W^{1,2}_0(\Sigma_l)` by zero to `v \in W^{1,2}_0(\Omega)` fails to solve
   `\mathcal{A} v = \lambda \mathcal{L} v` globally on `\Omega` because of the non-vanishing
   boundary flux along `\partial\Sigma_l`.
2. **Weak convergence to zero of the shrinking Weyl sequence** (`tendsto_inner_weylSeqH10`):
   as `n \to \infty`, `u_n \rightharpoonup 0` weakly in `W^{1,2}_0(\Omega)` while maintaining
   `|u_n|_{H^1(\Omega)} \ge \beta > 0`.
3. **Open and closed spectral interval inclusion** (`Ioo_subset_spectrum_preconditionedOp`,
   `Icc_subset_spectrum_preconditionedOp`): for any `\lambda \in (\overline{k}_1, \overline{k}_2)`,
   the Weyl singular sequence criterion places `\lambda` in
   `\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`, and closedness of the spectrum (`spectrum.isClosed`)
   yields `[\overline{k}_1, \overline{k}_2] \subseteq \mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`.
4. **Main Lemma (`lemma_constant` and `lemma_constant_swap`)**: when `\kappa_1, \kappa_2` are
   bounded Lebesgue measurable functions on a bounded open planar domain `\Omega` that are constant
   on a nonempty open subdomain `S \subseteq \Omega` and satisfy
   `\sup_\Omega \kappa_1 < \inf_\Omega \kappa_2` (respectively
   `\sup_\Omega \kappa_2 < \inf_\Omega \kappa_1`), the closed interval
   `[\sup_\Omega \kappa_1, \inf_\Omega \kappa_2]` (respectively
   `[\sup_\Omega \kappa_2, \inf_\Omega \kappa_1]`) lies in
   `\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`.
5. **Intended-domain non-vacuity witness** (`nonvacuity_unitSquare_witness`): concrete
   non-degenerate diagonal tensor on `(0, 2)^2` with constant subdomain `(0, 1)^2` satisfying all
   hypotheses of `lemma_constant`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Section 2 (`\eqref{eq:weak_eigen}`, lines 157--196) and Section 3 (`\label{lemma:constant}`,
  `\eqref{B6.1}`, `\eqref{eq:constant}`, `\eqref{eq:con:proof}`, lines 251--338).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Real Topology

attribute [local irreducible] laplacianOp

private lemma inner_w1p_extendByZeroL_eq_setIntegral
    {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : U ≤ Ω)
    (v : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p0 volume U 2) :
    ⟪v, (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ∫ p in U,
        (TauCeti.W1p.value v p *
            TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2) p +
          ⟪TauCeti.W1p.gradient v p,
            TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub w :
              TauCeti.W1p volume Ω 2) p⟫_ℝ) := by
  have hval_ext := TauCeti.W1p0.value_extendByZeroL hsub w
  have hval_coe := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (TauCeti.W1p.value (w : TauCeti.W1p volume U 2))
  have hgrad_ext := TauCeti.W1p0.gradient_extendByZeroL hsub w
  have hgrad_coe := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2))
  generalize hu_w1p : (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2) = u_w1p
  rw [hu_w1p] at hval_ext hgrad_ext
  have hsub2 : ⟪v, u_w1p⟫_ℝ =
      ⟪(v : TauCeti.Sobolev1JetLp volume Ω 2), (u_w1p : TauCeti.Sobolev1JetLp volume Ω 2)⟫_ℝ :=
    (Submodule.coe_inner (TauCeti.w1pSubmodule volume Ω 2).toSubmodule _ _).symm
  rw [hsub2, L2.inner_def]
  have hae_jet : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ⟪(v : TauCeti.Sobolev1JetLp volume Ω 2) p,
        (u_w1p : TauCeti.Sobolev1JetLp volume Ω 2) p⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (U : Set (EuclideanSpace ℝ (Fin 2))).indicator fun p ↦
        TauCeti.W1p.value v p * TauCeti.W1p.value u_w1p p +
        ⟪TauCeti.W1p.gradient v p, TauCeti.W1p.gradient u_w1p p⟫_ℝ := by
    filter_upwards [TauCeti.W1p.value_apply_ae v,
      TauCeti.W1p.gradient_apply_ae v,
      TauCeti.W1p.value_apply_ae u_w1p,
      TauCeti.W1p.gradient_apply_ae u_w1p,
      hval_coe, hgrad_coe] with p hv1 hv2 hu1 hu2 hvc hgc
    have hprod := WithLp.prod_inner_apply (𝕜 := ℝ)
      ((v : TauCeti.Sobolev1JetLp volume Ω 2) p)
      ((u_w1p : TauCeti.Sobolev1JetLp volume Ω 2) p)
    by_cases hmem : p ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))
    · rw [indicator_of_mem hmem, hprod, hv1, hv2, hu1, hu2, RCLike.inner_apply]
      simp only [starRingEnd_apply, star_trivial, WithLp.fst, WithLp.snd]
      ring
    · have hv0 : TauCeti.W1p.value u_w1p p = 0 := by
        rw [hval_ext, hvc, indicator_of_notMem hmem]
      have hg0 : TauCeti.W1p.gradient u_w1p p = 0 := by
        rw [hgrad_ext, hgc, indicator_of_notMem hmem]
      dsimp only [WithLp.fst, WithLp.snd] at hu1 hu2
      rw [indicator_of_notMem hmem, hprod, ← hu1, ← hu2, hv0, hg0,
        inner_zero_right, inner_zero_right, add_zero]
  rw [integral_congr_ae hae_jet,
    setIntegral_indicator U.isOpen.measurableSet,
    inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hsub)]

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace in
private lemma inner_extendByZeroL_eq_setIntegral
    {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : U ≤ Ω)
    (v : TauCeti.W1p0 volume Ω 2) (w : TauCeti.W1p0 volume U 2) :
    ⟪v, TauCeti.W1p0.extendByZeroL hsub w⟫_ℝ =
      ∫ p in U,
        (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p *
            TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2) p +
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p,
            TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub w :
              TauCeti.W1p volume Ω 2) p⟫_ℝ) :=
  (Submodule.coe_inner (TauCeti.w1p0Submodule volume Ω 2).toSubmodule v _).symm.trans
    (inner_w1p_extendByZeroL_eq_setIntegral hsub (v : TauCeti.W1p volume Ω 2) w)

private lemma integrableOn_h1Energy
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : TauCeti.W1p volume Ω 2) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.W1p.value u p ^ 2 + ‖TauCeti.W1p.gradient u p‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have hu_sq : IntegrableOn (fun p ↦ TauCeti.W1p.value u p ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    simpa [IntegrableOn, ← memLp_two_iff_integrable_sq
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u))] using Lp.memLp (TauCeti.W1p.value u)
  exact hu_sq.add (integrableOn_norm_gradient_sq u)

private lemma setIntegral_h1Energy_le_norm_sq
    {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : U ≤ Ω)
    (u : TauCeti.W1p volume Ω 2) :
    ∫ p in U, (TauCeti.W1p.value u p ^ 2 + ‖TauCeti.W1p.gradient u p‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  have hv_sq : IntegrableOn (fun p ↦ TauCeti.W1p.value u p ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    simpa [IntegrableOn, ← memLp_two_iff_integrable_sq
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u))] using Lp.memLp (TauCeti.W1p.value u)
  calc ∫ p in U, (TauCeti.W1p.value u p ^ 2 + ‖TauCeti.W1p.gradient u p‖ ^ 2)
      ≤ ∫ p in Ω, (TauCeti.W1p.value u p ^ 2 + ‖TauCeti.W1p.gradient u p‖ ^ 2) :=
        setIntegral_mono_set (integrableOn_h1Energy u)
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ hp ↦ SetLike.coe_subset_coe.mpr hsub hp)
    _ = ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 := by
        rw [integral_add hv_sq (integrableOn_norm_gradient_sq u),
          TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
          TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    _ = ‖u‖ ^ 2 := (TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u).symm

private lemma abs_setIntegral_h1Inner_le
    {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : U ≤ Ω)
    (v u : TauCeti.W1p volume Ω 2) :
    |∫ p in U,
        (TauCeti.W1p.value v p * TauCeti.W1p.value u p +
          ⟪TauCeti.W1p.gradient v p, TauCeti.W1p.gradient u p⟫_ℝ)| ≤
      Real.sqrt (∫ p in U, (TauCeti.W1p.value v p ^ 2 + ‖TauCeti.W1p.gradient v p‖ ^ 2)) *
        Real.sqrt (∫ p in U, (TauCeti.W1p.value u p ^ 2 + ‖TauCeti.W1p.gradient u p‖ ^ 2)) := by
  let μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    TauCeti.W1p.value v p ^ 2 + ‖TauCeti.W1p.gradient v p‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    TauCeti.W1p.value u p ^ 2 + ‖TauCeti.W1p.gradient u p‖ ^ 2
  let prod_fg : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    TauCeti.W1p.value v p * TauCeti.W1p.value u p +
      ⟪TauCeti.W1p.gradient v p, TauCeti.W1p.gradient u p⟫_ℝ
  have hf_μ : Integrable f μ := (integrableOn_h1Energy v).mono_set (SetLike.coe_subset_coe.mpr hsub)
  have hg_μ : Integrable g μ := (integrableOn_h1Energy u).mono_set (SetLike.coe_subset_coe.mpr hsub)
  have hprod_aesm : AEStronglyMeasurable prod_fg μ :=
    (((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).add
      ((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _))).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub) le_rfl)
  have hprod_dom : ∀ p : EuclideanSpace ℝ (Fin 2), ‖prod_fg p‖ ≤ (f p + g p) / 2 := by
    intro p
    rw [Real.norm_eq_abs]
    have h1 : |TauCeti.W1p.value v p * TauCeti.W1p.value u p| ≤
        (TauCeti.W1p.value v p ^ 2 + TauCeti.W1p.value u p ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|TauCeti.W1p.value v p| - |TauCeti.W1p.value u p|),
        sq_abs (TauCeti.W1p.value v p), sq_abs (TauCeti.W1p.value u p)]
    have h2 : |⟪TauCeti.W1p.gradient v p, TauCeti.W1p.gradient u p⟫_ℝ| ≤
        (‖TauCeti.W1p.gradient v p‖ ^ 2 + ‖TauCeti.W1p.gradient u p‖ ^ 2) / 2 := by
      have hcs := abs_real_inner_le_norm (TauCeti.W1p.gradient v p) (TauCeti.W1p.gradient u p)
      nlinarith [sq_nonneg (‖TauCeti.W1p.gradient v p‖ - ‖TauCeti.W1p.gradient u p‖)]
    have habs := abs_add_le (TauCeti.W1p.value v p * TauCeti.W1p.value u p)
      ⟪TauCeti.W1p.gradient v p, TauCeti.W1p.gradient u p⟫_ℝ
    dsimp only [prod_fg, f, g]
    linarith
  have hprod_int : Integrable prod_fg μ :=
    ((hf_μ.add hg_μ).div_const 2).mono' hprod_aesm (Eventually.of_forall hprod_dom)
  set IA := ∫ p, f p ∂μ
  set IB := ∫ p, g p ∂μ
  set IAB := ∫ p, prod_fg p ∂μ
  have hIA_nn : 0 ≤ IA := integral_nonneg fun p ↦ by dsimp [f]; positivity
  have hIB_nn : 0 ≤ IB := integral_nonneg fun p ↦ by dsimp [g]; positivity
  have hquad : ∀ α β : ℝ, 0 ≤ α ^ 2 * IA - 2 * α * β * IAB + β ^ 2 * IB := by
    intro α β
    have hpt : ∀ p, 0 ≤ α ^ 2 * f p - 2 * α * β * prod_fg p + β ^ 2 * g p := by
      intro p
      have h1 : 0 ≤ (α * TauCeti.W1p.value v p - β * TauCeti.W1p.value u p) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖α • TauCeti.W1p.gradient v p - β • TauCeti.W1p.gradient u p‖ ^ 2 :=
        sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right,
        mul_pow, mul_pow, sq_abs, sq_abs] at h2
      simp only [starRingEnd_apply, star_trivial] at h2
      dsimp only [f, g, prod_fg]
      linarith [show (α * TauCeti.W1p.value v p - β * TauCeti.W1p.value u p) ^ 2 =
        α ^ 2 * TauCeti.W1p.value v p ^ 2 -
          2 * α * β * (TauCeti.W1p.value v p * TauCeti.W1p.value u p) +
          β ^ 2 * TauCeti.W1p.value u p ^ 2 by ring]
    have hint_q : 0 ≤ ∫ p, (α ^ 2 * f p - 2 * α * β * prod_fg p + β ^ 2 * g p) ∂μ :=
      integral_nonneg hpt
    have h_add : ∫ p, (α ^ 2 * f p - 2 * α * β * prod_fg p + β ^ 2 * g p) ∂μ =
        (∫ p, (α ^ 2 * f p - 2 * α * β * prod_fg p) ∂μ) + ∫ p, β ^ 2 * g p ∂μ :=
      integral_add ((hf_μ.const_mul (α ^ 2)).sub (hprod_int.const_mul (2 * α * β)))
        (hg_μ.const_mul (β ^ 2))
    have h_sub : ∫ p, (α ^ 2 * f p - 2 * α * β * prod_fg p) ∂μ =
        (∫ p, α ^ 2 * f p ∂μ) - ∫ p, 2 * α * β * prod_fg p ∂μ :=
      integral_sub (hf_μ.const_mul (α ^ 2)) (hprod_int.const_mul (2 * α * β))
    rw [h_add, h_sub, integral_const_mul, integral_const_mul, integral_const_mul] at hint_q
    exact hint_q
  change |IAB| ≤ Real.sqrt IA * Real.sqrt IB
  by_cases hIA0 : IA = 0
  · have hIAB0 : IAB = 0 := by
      by_contra hne
      have h1 := hquad ((IB + 1) / (2 * IAB)) 1
      rw [hIA0] at h1
      have hcalc : ((IB + 1) / (2 * IAB)) ^ 2 * 0 -
          2 * ((IB + 1) / (2 * IAB)) * 1 * IAB + 1 ^ 2 * IB = -1 := by
        field_simp; ring
      linarith
    simp [hIA0, hIAB0]
  · by_cases hIB0 : IB = 0
    · have hIAB0 : IAB = 0 := by
        by_contra hne
        have h1 := hquad 1 ((IA + 1) / (2 * IAB))
        rw [hIB0] at h1
        have hcalc : 1 ^ 2 * IA - 2 * 1 * ((IA + 1) / (2 * IAB)) * IAB +
            ((IA + 1) / (2 * IAB)) ^ 2 * 0 = -1 := by
          field_simp; ring
        linarith
      simp [hIB0, hIAB0]
    · have hIA_pos : 0 < IA := lt_of_le_of_ne hIA_nn (Ne.symm hIA0)
      have hIB_pos : 0 < IB := lt_of_le_of_ne hIB_nn (Ne.symm hIB0)
      have h1 := hquad (Real.sqrt IB) (Real.sqrt IA)
      have h2 := hquad (Real.sqrt IB) (-Real.sqrt IA)
      rw [Real.sq_sqrt hIA_nn, Real.sq_sqrt hIB_nn, mul_comm IB IA] at h1
      have hsq_neg : (-Real.sqrt IA) ^ 2 = IA := by rw [neg_sq, Real.sq_sqrt hIA_nn]
      rw [Real.sq_sqrt hIB_nn, hsq_neg, mul_comm IB IA] at h2
      have hprod_comm : Real.sqrt IB * Real.sqrt IA = Real.sqrt IA * Real.sqrt IB :=
        mul_comm _ _
      have h2a : 2 * Real.sqrt IB * Real.sqrt IA * IAB =
          2 * (Real.sqrt IA * Real.sqrt IB) * IAB := by
        calc 2 * Real.sqrt IB * Real.sqrt IA * IAB
            = 2 * (Real.sqrt IB * Real.sqrt IA) * IAB := by ring
          _ = 2 * (Real.sqrt IA * Real.sqrt IB) * IAB := by rw [hprod_comm]
      have h2b : 2 * Real.sqrt IB * -Real.sqrt IA * IAB =
          -(2 * (Real.sqrt IA * Real.sqrt IB) * IAB) := by
        calc 2 * Real.sqrt IB * -Real.sqrt IA * IAB
            = -(2 * (Real.sqrt IB * Real.sqrt IA) * IAB) := by ring
          _ = -(2 * (Real.sqrt IA * Real.sqrt IB) * IAB) := by rw [hprod_comm]
      rw [h2a] at h1
      rw [h2b] at h2
      have hlower : -(2 * (Real.sqrt IA * Real.sqrt IB) * IAB) ≤ 2 * (IA * IB) := by linarith
      have hupper : 2 * (Real.sqrt IA * Real.sqrt IB) * IAB ≤ 2 * (IA * IB) := by linarith
      have hsq_eq : (Real.sqrt IA * Real.sqrt IB) * (Real.sqrt IA * Real.sqrt IB) = IA * IB := by
        calc (Real.sqrt IA * Real.sqrt IB) * (Real.sqrt IA * Real.sqrt IB)
            = Real.sqrt IA ^ 2 * Real.sqrt IB ^ 2 := by ring
          _ = IA * IB := by rw [Real.sq_sqrt hIA_nn, Real.sq_sqrt hIB_nn]
      have hpos_s : 0 < Real.sqrt IA * Real.sqrt IB := by positivity
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace in
private lemma norm_inner_weylSeqH10_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c M : ℝ} {n : ℕ} (hM_nonneg : 0 ≤ M)
    (hsub : weylRect x₀ y₀ c n ≤ Ω)
    (v u_n : TauCeti.W1p0 volume Ω 2)
    (hu_eq : u_n = TauCeti.W1p0.extendByZeroL hsub (weylSeqLocalH10 x₀ y₀ c n))
    (hnorm_n : ‖u_n‖ ≤ M) :
    ‖⟪v, u_n⟫_ℝ‖ ≤
      Real.sqrt (∫ p in weylRect x₀ y₀ c n,
        (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p ^ 2 +
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p‖ ^ 2)) * M := by
  have heq : ⟪v, u_n⟫_ℝ =
      ∫ p in weylRect x₀ y₀ c n,
        (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p *
            TauCeti.W1p.value (u_n : TauCeti.W1p volume Ω 2) p +
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p,
            TauCeti.W1p.gradient (u_n : TauCeti.W1p volume Ω 2) p⟫_ℝ) := by
    rw [hu_eq]
    exact inner_extendByZeroL_eq_setIntegral hsub v (weylSeqLocalH10 x₀ y₀ c n)
  have hgu_le : ∫ p in weylRect x₀ y₀ c n,
      (TauCeti.W1p.value (u_n : TauCeti.W1p volume Ω 2) p ^ 2 +
        ‖TauCeti.W1p.gradient (u_n : TauCeti.W1p volume Ω 2) p‖ ^ 2) ≤ M ^ 2 := by
    calc ∫ p in weylRect x₀ y₀ c n,
        (TauCeti.W1p.value (u_n : TauCeti.W1p volume Ω 2) p ^ 2 +
          ‖TauCeti.W1p.gradient (u_n : TauCeti.W1p volume Ω 2) p‖ ^ 2)
        ≤ ‖(u_n : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
          setIntegral_h1Energy_le_norm_sq hsub (u_n : TauCeti.W1p volume Ω 2)
      _ = ‖u_n‖ ^ 2 := rfl
      _ ≤ M ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nonneg]; exact hnorm_n)
  rw [Real.norm_eq_abs, heq]
  calc |∫ p in weylRect x₀ y₀ c n,
          (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p *
              TauCeti.W1p.value (u_n : TauCeti.W1p volume Ω 2) p +
            ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p,
              TauCeti.W1p.gradient (u_n : TauCeti.W1p volume Ω 2) p⟫_ℝ)|
      ≤ Real.sqrt (∫ p in weylRect x₀ y₀ c n,
          (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p ^ 2 +
            ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p‖ ^ 2)) *
        Real.sqrt (∫ p in weylRect x₀ y₀ c n,
          (TauCeti.W1p.value (u_n : TauCeti.W1p volume Ω 2) p ^ 2 +
            ‖TauCeti.W1p.gradient (u_n : TauCeti.W1p volume Ω 2) p‖ ^ 2)) :=
        abs_setIntegral_h1Inner_le hsub
          (v : TauCeti.W1p volume Ω 2) (u_n : TauCeti.W1p volume Ω 2)
    _ ≤ Real.sqrt (∫ p in weylRect x₀ y₀ c n,
          (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p ^ 2 +
            ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p‖ ^ 2)) * Real.sqrt (M ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgu_le) (Real.sqrt_nonneg _)
    _ = Real.sqrt (∫ p in weylRect x₀ y₀ c n,
          (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p ^ 2 +
            ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p‖ ^ 2)) * M := by
        rw [Real.sqrt_sq hM_nonneg]

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace in
/-- **Weak convergence to zero (`sec:proof` and Concluding remarks)**:
the shrinking-support Weyl sequence `u_n` converges weakly to `0` in `W^{1,2}_0(\Omega)`
for every `c > 0` and `(x_0, y_0) \in \Omega`. -/
theorem tendsto_inner_weylSeqH10
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {x₀ y₀ c : ℝ} (hc : 0 < c)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (v : TauCeti.W1p0 volume Ω 2) :
    Tendsto (fun n : ℕ ↦ ⟪v, weylSeqH10 Ω x₀ y₀ c n⟫_ℝ) atTop (𝓝 0) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Fintype.card (Fin 2) :=
    finrank_euclideanSpace
  set ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ w : TauCeti.W1p0 volume Ω 2,
      eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) 2 ν ≤
        P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hΩ.measure_lt_top.ne),
      fun w ↦
        TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
          (mu := volume) (q := 2)
          ENNReal.ofNat_ne_top hΩ.measure_lt_top.ne le_rfl (δ := 0) (by simp)
          (by rw [hfin]; positivity) w.2⟩
  let Cp : ℝ := P.toReal + 1
  have hCp_pos : 0 < Cp := by positivity
  have hCp : ∀ w : TauCeti.W1p0 volume Ω 2,
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
        Cp * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ := fun w ↦ by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP w)
    rw [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hlim_sq := tendsto_h1SemiNorm_sq_weylSeqH10 (Ω := Ω) (x₀ := x₀) (y₀ := y₀) hc hp₀
  let L := (1 / c + c) * (64 / 225)
  have hL_pos : 0 < L := by positivity
  let M : ℝ := Real.sqrt ((Cp ^ 2 + 1) * (L + 1))
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hnorm_ev : ∀ᶠ n : ℕ in atTop, ‖weylSeqH10 Ω x₀ y₀ c n‖ ≤ M := by
    filter_upwards [hlim_sq.eventually (gt_mem_nhds (by linarith : L < L + 1))] with n hn
    have hval_le : ‖TauCeti.W1p.value (weylSeqH10 Ω x₀ y₀ c n : TauCeti.W1p volume Ω 2)‖ ≤
        Cp * h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) := by
      simpa [h1SemiNorm_def] using hCp (weylSeqH10 Ω x₀ y₀ c n)
    have hsq_le : ‖weylSeqH10 Ω x₀ y₀ c n‖ ^ 2 ≤ M ^ 2 := by
      change ‖(weylSeqH10 Ω x₀ y₀ c n : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ M ^ 2
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      have hv_sq : ‖TauCeti.W1p.value (weylSeqH10 Ω x₀ y₀ c n : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
          Cp ^ 2 * h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2 := by
        calc ‖TauCeti.W1p.value (weylSeqH10 Ω x₀ y₀ c n : TauCeti.W1p volume Ω 2)‖ ^ 2
            ≤ (Cp * h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n)) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _)]
                exact hval_le.trans (le_abs_self _))
          _ = Cp ^ 2 * h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2 := by ring
      have hg_sq :
          ‖TauCeti.W1p.gradient (weylSeqH10 Ω x₀ y₀ c n : TauCeti.W1p volume Ω 2)‖ ^ 2 =
          h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2 := by
        rw [h1SemiNorm_def]
      rw [hg_sq]
      have hcoeff_nn : 0 ≤ Cp ^ 2 + 1 := by positivity
      calc ‖TauCeti.W1p.value (weylSeqH10 Ω x₀ y₀ c n : TauCeti.W1p volume Ω 2)‖ ^ 2 +
              h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2
          ≤ (Cp ^ 2 + 1) * h1SemiNorm (weylSeqH10 Ω x₀ y₀ c n) ^ 2 := by linarith
        _ ≤ (Cp ^ 2 + 1) * (L + 1) :=
            mul_le_mul_of_nonneg_left hn.le hcoeff_nn
        _ = M ^ 2 := (Real.sq_sqrt (by positivity)).symm
    calc ‖weylSeqH10 Ω x₀ y₀ c n‖
        ≤ Real.sqrt (‖weylSeqH10 Ω x₀ y₀ c n‖ ^ 2) :=
          le_of_eq (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = M := Real.sqrt_sq hM_nonneg
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p ^ 2 +
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p‖ ^ 2
  have hf_int : IntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have hv_sq : IntegrableOn (fun p ↦ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) p ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
      simpa [IntegrableOn, ← memLp_two_iff_integrable_sq
        (Lp.aestronglyMeasurable (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)))] using
        Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2))
    exact hv_sq.add (integrableOn_norm_gradient_sq (v : TauCeti.W1p volume Ω 2))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_weylRect_le_of_mem hc hp₀)
  let N₁ : ℕ := N₀ + 1
  have hN₁ : ∀ b : ℕ, N₁ ≤ b → weylRect x₀ y₀ c b ≤ Ω := fun b hb ↦
    hN₀ b (Nat.le_of_succ_le hb)
  let Sn : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    (weylRect x₀ y₀ c (k + N₁) : Set (EuclideanSpace ℝ (Fin 2)))
  have hS_anti : Antitone Sn := by
    intro a b hab p hp
    have ha_pos : (0 : ℝ) < (a : ℝ) + (N₁ : ℝ) := by
      exact_mod_cast (by omega : 0 < a + N₁)
    have hsqrt_le : Real.sqrt ((a : ℝ) + (N₁ : ℝ)) ≤ Real.sqrt ((b : ℝ) + (N₁ : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hab N₁)
    have hinv_x : 1 / Real.sqrt ((b : ℝ) + (N₁ : ℝ)) ≤ 1 / Real.sqrt ((a : ℝ) + (N₁ : ℝ)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr ha_pos) hsqrt_le
    have hinv_y : 1 / (c * Real.sqrt ((b : ℝ) + (N₁ : ℝ))) ≤
        1 / (c * Real.sqrt ((a : ℝ) + (N₁ : ℝ))) :=
      one_div_le_one_div_of_le (mul_pos hc (Real.sqrt_pos.mpr ha_pos))
        (mul_le_mul_of_nonneg_left hsqrt_le hc.le)
    simp only [Sn, SetLike.mem_coe, mem_weylRect_iff, mem_Ioo, Nat.cast_add] at hp ⊢
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hS_inter : (⋂ k : ℕ, Sn k) ⊆ {!₂[x₀, y₀]} := by
    intro p hp
    rw [mem_iInter] at hp
    rw [mem_singleton_iff]
    have hx0 : p 0 = x₀ := by
      by_contra hne
      have hpos : 0 < |p 0 - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlim_x : Tendsto (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + (N₁ : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_atTop_add_const_right atTop (N₁ : ℝ) tendsto_natCast_atTop_atTop))
      obtain ⟨k, hk⟩ := (hlim_x.eventually (gt_mem_nhds hpos)).exists
      have hpk := (hp k).1
      simp only [mem_Ioo, Nat.cast_add] at hpk
      have habs : |p 0 - x₀| < 1 / Real.sqrt ((k : ℝ) + (N₁ : ℝ)) :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hy0 : p 1 = y₀ := by
      by_contra hne
      have hpos : 0 < |p 1 - y₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlim_y : Tendsto (fun k : ℕ ↦ 1 / (c * Real.sqrt ((k : ℝ) + (N₁ : ℝ)))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop hc
            (Real.tendsto_sqrt_atTop.comp
              (tendsto_atTop_add_const_right atTop (N₁ : ℝ) tendsto_natCast_atTop_atTop)))
      obtain ⟨k, hk⟩ := (hlim_y.eventually (gt_mem_nhds hpos)).exists
      have hpk := (hp k).2
      simp only [mem_Ioo, Nat.cast_add] at hpk
      have habs : |p 1 - y₀| < 1 / (c * Real.sqrt ((k : ℝ) + (N₁ : ℝ))) :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    ext i; fin_cases i <;> simp [hx0, hy0]
  have hint_shift : Tendsto (fun k : ℕ ↦ ∫ p in Sn k, f p) atTop (𝓝 0) := by
    have hlim1 := MeasureTheory.tendsto_setIntegral_of_antitone
      (fun k ↦ (weylRect x₀ y₀ c (k + N₁)).isOpen.measurableSet) hS_anti
      ⟨0, hf_int.mono_set (SetLike.coe_subset_coe.mpr (hN₁ (0 + N₁) (Nat.le_add_left N₁ 0)))⟩
    have hzero : ∫ p in (⋂ k : ℕ, Sn k), f p = 0 := by
      have hmeas0 : volume (⋂ k : ℕ, Sn k) = 0 :=
        measure_mono_null hS_inter (measure_singleton _)
      exact setIntegral_measure_zero f hmeas0
    rwa [hzero] at hlim1
  have hint_zero : Tendsto (fun n : ℕ ↦ ∫ p in weylRect x₀ y₀ c n, f p) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N₁).mp hint_shift
  have hinner_bound : ∀ᶠ n : ℕ in atTop,
      ‖⟪v, weylSeqH10 Ω x₀ y₀ c n⟫_ℝ‖ ≤
        Real.sqrt (∫ p in weylRect x₀ y₀ c n, f p) * M := by
    filter_upwards [eventually_ge_atTop N₀, hnorm_ev] with n hn hnorm_n
    have hsub : weylRect x₀ y₀ c n ≤ Ω := hN₀ n hn
    exact norm_inner_weylSeqH10_le hM_nonneg hsub v (weylSeqH10 Ω x₀ y₀ c n)
      (weylSeqH10_eq_extendByZeroL hsub) hnorm_n
  have hrhs_zero : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ p in weylRect x₀ y₀ c n, f p) * M)
      atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hint_zero
    rw [Real.sqrt_zero] at hsq
    simpa using hsq.mul_const M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hinner_bound hrhs_zero

/-- **Open interval spectral inclusion (`\eqref{eq:con:proof}`)**:
if `K = \mathrm{diag}(k_1, k_2)` a.e. on an open neighborhood `S \le \Omega` of `(x_0, y_0)` and
`k_1 < k_2`, then every `\lambda \in (k_1, k_2)` belongs to
`\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`. -/
theorem Ioo_subset_spectrum_preconditionedOp
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ x₀ y₀ : ℝ}
    (hS : S ≤ Ω)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hκ₁ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂) :
    Ioo k₁ k₂ ⊆ spectrum ℝ (preconditionedOp hΩ hcoeff) :=
  mem_spectrum_preconditionedOp_of_weylSeqH10 hΩ hcoeff hS hp₀ hκ₁ hκ₂

/-- **Closed interval spectral inclusion (`\eqref{eq:con:proof}`)**:
by closedness of the spectrum (`spectrum.isClosed`), the closed interval `[k_1, k_2]` belongs to
`\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})` whenever `k_1 < k_2` and `K = \mathrm{diag}(k_1, k_2)`
a.e. on an open neighborhood `S \le \Omega` of `(x_0, y_0)`. -/
theorem Icc_subset_spectrum_preconditionedOp
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ x₀ y₀ : ℝ} (hk : k₁ < k₂)
    (hS : S ≤ Ω)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hκ₁ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂) :
    Icc k₁ k₂ ⊆ spectrum ℝ (preconditionedOp hΩ hcoeff) := by
  have hcl : IsClosed (spectrum ℝ (preconditionedOp hΩ hcoeff)) :=
    spectrum.isClosed (preconditionedOp hΩ hcoeff)
  have hcl' : closure (Ioo k₁ k₂) ⊆ spectrum ℝ (preconditionedOp hΩ hcoeff) :=
    hcl.closure_subset_iff.mpr (Ioo_subset_spectrum_preconditionedOp hΩ hcoeff hS hp₀ hκ₁ hκ₂)
  exact (closure_Ioo hk.ne).symm.subset.trans hcl'

/-- **Main Lemma (`\label{lemma:constant}`, `\eqref{B6.1}`, `\eqref{eq:constant}`)**:
consider a bounded open domain `\Omega \subset \mathbb{R}^2` and a diagonal permeability tensor
`K(x,y) = \mathrm{diag}(\kappa_1(x,y), \kappa_2(x,y))` with bounded Lebesgue measurable entries
that are constant on a nonempty open subdomain `S \le \Omega`. If
`\sup_{(x,y)\in\Omega} \kappa_1(x,y) < \inf_{(x,y)\in\Omega} \kappa_2(x,y)`, then
`[\sup_{(x,y)\in\Omega} \kappa_1(x,y), \inf_{(x,y)\in\Omega} \kappa_2(x,y)] \subseteq`
`\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`. -/
theorem lemma_constant
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hκ₁_meas : AEStronglyMeasurable κ₁ (volume.restrict Ω))
    (hκ₂_meas : AEStronglyMeasurable κ₂ (volume.restrict Ω))
    (hκ₁_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₁ x| ≤ M)
    (hκ₂_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₂ x| ≤ M)
    {k₁ k₂ x₀ y₀ : ℝ}
    (hS : S ≤ Ω)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hκ₁_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    (hgap : sSup (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) <
      sInf (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    Icc (sSup (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (sInf (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ⊆
      spectrum ℝ (preconditionedOp hΩ
        (memLp_energyIntegrand_diagTensor hM hκ₁_meas hκ₂_meas hκ₁_bound hκ₂_bound)) := by
  have hp₀_Ω : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    SetLike.coe_subset_coe.mpr hS hp₀
  have hbdd1 : BddAbove (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (abs_le.mp (hκ₁_bound p hp)).2
  have hbdd2 : BddBelow (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (abs_le.mp (hκ₂_bound p hp)).1
  have hk₁_le : k₁ ≤ sSup (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← hκ₁_const !₂[x₀, y₀] hp₀]
    exact le_csSup hbdd1 ⟨!₂[x₀, y₀], hp₀_Ω, rfl⟩
  have hk₂_ge : sInf (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ k₂ := by
    rw [← hκ₂_const !₂[x₀, y₀] hp₀]
    exact csInf_le hbdd2 ⟨!₂[x₀, y₀], hp₀_Ω, rfl⟩
  have hk : k₁ < k₂ := lt_of_le_of_lt hk₁_le (lt_of_lt_of_le hgap hk₂_ge)
  have hκ₁_ae : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁ :=
    ae_restrict_of_forall_mem S.isOpen.measurableSet hκ₁_const
  have hκ₂_ae : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂ :=
    ae_restrict_of_forall_mem S.isOpen.measurableSet hκ₂_const
  exact (Icc_subset_Icc hk₁_le hk₂_ge).trans
    (Icc_subset_spectrum_preconditionedOp hΩ _ hk hS hp₀ hκ₁_ae hκ₂_ae)

/-! ### Concrete Non-Vacuity Witness (`\Omega = (-1/2, 3/2)^2`, Heterogeneous Tensor) -/

private structure NonvacuityWitnessData where
  Ω : Opens (EuclideanSpace ℝ (Fin 2))
  S : Opens (EuclideanSpace ℝ (Fin 2))
  hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  κ₁ : EuclideanSpace ℝ (Fin 2) → ℝ
  κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ
  hκ₁_meas : AEStronglyMeasurable κ₁ (volume.restrict Ω)
  hκ₂_meas : AEStronglyMeasurable κ₂ (volume.restrict Ω)
  hκ₁_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₁ x| ≤ (4 : ℝ)
  hκ₂_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₂ x| ≤ (4 : ℝ)
  hS : S ≤ Ω
  hp₀ : (!₂[1 / 4, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2)))
  hκ₁_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = 1
  hκ₂_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = 3
  hsup1 : sSup (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 1
  hinf2 : sInf (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 3

private def nonvacuity_unitSquare_data : NonvacuityWitnessData := by
  set Ω : Opens (EuclideanSpace ℝ (Fin 2)) := weylRect (1 / 2) (1 / 2) 1 1 with hΩ_eq
  set S : Opens (EuclideanSpace ℝ (Fin 2)) := weylRect (1 / 4) (1 / 2) 1 16 with hS_eq
  let κ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ if p 0 < 1 / 2 then 3 else 4
  have hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    hΩ_eq ▸ isBounded_weylRect (1 / 2) (1 / 2) 1 1
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS : S ≤ Ω := by
    intro p hp
    rw [hS_eq, mem_weylRect_iff] at hp
    rw [hΩ_eq, mem_weylRect_iff]
    norm_num [h16] at hp ⊢
    constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hp₀ :
      (!₂[1 / 4, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hS_eq, SetLike.mem_coe, mem_weylRect_iff]
    norm_num [h16]
  have hp₀_Ω :
      (!₂[1 / 4, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    SetLike.coe_subset_coe.mpr hS hp₀
  have hκ₁_meas : AEStronglyMeasurable κ₁ (volume.restrict Ω) := aestronglyMeasurable_const
  have hκ₂_meas : AEStronglyMeasurable κ₂ (volume.restrict Ω) := by
    have hm : Measurable κ₂ := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
        measurable_const
    exact hm.aestronglyMeasurable
  have hκ₁_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₁ x| ≤ (4 : ℝ) := by
    intro x _; norm_num [κ₁]
  have hκ₂_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₂ x| ≤ (4 : ℝ) := by
    intro x _
    dsimp only [κ₂]
    split_ifs <;> norm_num
  have hκ₁_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = 1 := fun _ _ ↦ rfl
  have hκ₂_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = 3 := by
    intro p hp
    rw [hS_eq, SetLike.mem_coe, mem_weylRect_iff] at hp
    norm_num [h16] at hp
    dsimp only [κ₂]
    exact ite_eq_left_iff.mpr fun hge ↦ absurd (by linarith [hp.1.2]) hge
  have hsup1 : sSup (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
    apply le_antisymm
    · refine csSup_le ⟨1, ⟨!₂[1 / 4, 1 / 2], hp₀_Ω, rfl⟩⟩ ?_
      rintro _ ⟨_, _, rfl⟩; exact le_rfl
    · refine le_csSup ⟨4, ?_⟩ ⟨!₂[1 / 4, 1 / 2], hp₀_Ω, rfl⟩
      rintro _ ⟨p, hp, rfl⟩; exact (abs_le.mp (hκ₁_bound p hp)).2
  have hinf2 : sInf (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 3 := by
    apply le_antisymm
    · refine csInf_le ⟨-4, ?_⟩ ⟨!₂[1 / 4, 1 / 2], hp₀_Ω, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩; exact (abs_le.mp (hκ₂_bound p hp)).1
      · dsimp only [κ₂, Matrix.cons_val_zero]; norm_num
    · refine le_csInf ⟨3, ⟨!₂[1 / 4, 1 / 2], hp₀_Ω,
        by dsimp only [κ₂, Matrix.cons_val_zero]; norm_num⟩⟩ ?_
      rintro _ ⟨p, _, rfl⟩
      dsimp only [κ₂]
      split_ifs <;> norm_num
  exact NonvacuityWitnessData.mk Ω S hΩ κ₁ κ₂ hκ₁_meas hκ₂_meas hκ₁_bound hκ₂_bound
    hS hp₀ hκ₁_const hκ₂_const hsup1 hinf2

/-- Explicit non-vacuity instantiation of `lemma_constant` on the square
`\Omega = (-1/2, 3/2)^2` with subdomain `S = (0, 1/2) \times (1/4, 3/4)` and heterogeneous
diagonal permeability `K(x,y) = \mathrm{diag}(1,\, 3 + \mathbf{1}_{\{x \ge 1/2\}})`. -/
theorem nonvacuity_unitSquare_witness :
    ∃ (Ω S : Opens (EuclideanSpace ℝ (Fin 2)))
      (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
        (volume.restrict Ω)),
      S ≤ Ω ∧
      (S : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      (∃ k₁, ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁) ∧
      (∃ k₂, ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂) ∧
      sSup (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) <
        sInf (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      Icc (1 : ℝ) 3 ⊆ spectrum ℝ (preconditionedOp hΩ hcoeff) := by
  let d := nonvacuity_unitSquare_data
  have hM : (0 : ℝ) ≤ 4 := by norm_num
  have hgap : sSup (d.κ₁ '' (d.Ω : Set (EuclideanSpace ℝ (Fin 2)))) <
      sInf (d.κ₂ '' (d.Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [d.hsup1, d.hinf2]; norm_num
  have hmain := lemma_constant d.hΩ hM d.hκ₁_meas d.hκ₂_meas d.hκ₁_bound d.hκ₂_bound
    d.hS d.hp₀ d.hκ₁_const d.hκ₂_const hgap
  have hsub_icc : Icc (1 : ℝ) 3 ⊆
      Icc (sSup (d.κ₁ '' (d.Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (sInf (d.κ₂ '' (d.Ω : Set (EuclideanSpace ℝ (Fin 2))))) := by
    rw [d.hsup1, d.hinf2]
  exact ⟨d.Ω, d.S, d.hΩ, d.κ₁, d.κ₂,
    memLp_energyIntegrand_diagTensor hM d.hκ₁_meas d.hκ₂_meas d.hκ₁_bound d.hκ₂_bound,
    d.hS, ⟨!₂[1 / 4, 1 / 2], d.hp₀⟩, ⟨1, d.hκ₁_const⟩, ⟨3, d.hκ₂_const⟩, hgap,
    hsub_icc.trans hmain⟩

end Papers.arxiv_2607_08433

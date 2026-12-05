module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33033.BoundedDomainHorizon
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite-Horizon Space--Time Limit Theorems on Bounded Open Domains

This module formalizes in Lean with standard Lean axioms the $L^2([0, N]; L^4(Q))$ Ladyzhenskaya
interpolation convergence and weak-limit passage lemmas for the convection, diffusion, and
time-derivative pairings on bounded open planar domains $\Omega \subset Q^\circ$.

## Main declarations

- `Papers.arxiv_2609_33033.convection_limit_on_Icc`: convergence of the trilinear convection
  integrals $\int_0^N b_\Omega(v_k(t), v_k(t), \varphi_k) \eta(t)\,dt$ via strong
  $L^2([0, N]; H_\Omega)$ convergence, Ladyzhenskaya interpolation in $L^2([0, N]; L^4(Q))$, and
  skew-symmetry.
- `Papers.arxiv_2609_33033.grad_test_limit_on_Icc`: weak $L^2([0, N]; V_\Omega)$ passage to the
  limit in the gradient diffusion pairing.
- `Papers.arxiv_2609_33033.vel_test_limit_on_Icc`: dominated convergence passage to the limit in
  the time-derivative velocity pairing against $\eta'$.
- `Papers.arxiv_2609_33033.norm_openDomainGradProj_compLp_le`: $L^2([0, N]; L^2(Q))$ bound for
  $G_\Omega(E_{\Omega, m} U_m^N)$.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 8 lines 1914--1925):
  finite-horizon weak-limit passage lemmas for Theorem 2.1 (`thm:open-domain-global`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_33033

local instance instFactOneLeFourBoundedLimits : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### 1. Ladyzhenskaya Interpolation and Weak-Limit Passage on $[0, N]$ -/

private noncomputable def openDomainL4Map
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b →L[ℝ] BoxL4Vec a b :=
  (boxL4Map a b).comp (openDomainToBoxEnergy Ω a b)

private lemma norm_boxVelocityProj_compLp_openDomainToBoxEnergy
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (μ : Measure ℝ)
    (w : Lp (openDomainEnergySpace Ω a b) 2 μ) :
    ‖(boxVelocityProj a b).compLp ((openDomainToBoxEnergy Ω a b).compLp w)‖ =
      ‖(openDomainVelocityProj Ω a b).compLp w‖ := by
  let incl := openDomainToBoxEnergy Ω a b
  have hae :
      ∀ᵐ t ∂μ,
        ‖((boxVelocityProj a b).compLp (incl.compLp w)) t‖ =
        ‖((openDomainVelocityProj Ω a b).compLp w) t‖ := by
    filter_upwards [(boxVelocityProj a b).coeFn_compLp (incl.compLp w),
      incl.coeFn_compLp w,
      (openDomainVelocityProj Ω a b).coeFn_compLp w] with t h1 h2 h3
    rw [h1, h2, h3]
    have hval :
        ((boxVelocityProj a b (incl (w t)) : boxVelocitySpace a b) : BoxL2Vec a b) =
        (((openDomainVelocityProj Ω a b (w t)) : openDomainVelocitySpace Ω a b) :
          BoxL2Vec a b) := by
      simp only [coe_boxVelocityProj_apply, coe_openDomainVelocityProj_apply]
      rw [coe_openDomainToBoxEnergy]
    have hn1 : ‖boxVelocityProj a b (incl (w t))‖ =
        ‖(boxVelocityProj a b (incl (w t)) : BoxL2Vec a b)‖ := by rfl
    have hn2 : ‖openDomainVelocityProj Ω a b (w t)‖ =
        ‖((openDomainVelocityProj Ω a b (w t) : openDomainVelocitySpace Ω a b) :
          BoxL2Vec a b)‖ := by rfl
    rw [hn1, hn2, hval]
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae)

private lemma norm_openDomainToBoxEnergy_compLp_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (μ : Measure ℝ)
    (w : Lp (openDomainEnergySpace Ω a b) 2 μ) :
    ‖(openDomainToBoxEnergy Ω a b).compLp w‖ ≤ ‖w‖ :=
  (ContinuousLinearMap.norm_compLp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg w) (norm_openDomainToBoxEnergy_le Ω a b))

private lemma norm_openDomainGradProj_apply_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (v : openDomainEnergySpace Ω a b) :
    ‖openDomainGradProj Ω a b v‖ ≤ ‖v‖ := by
  have h1 : ‖openDomainGradProj Ω a b v‖ =
      ‖boxGradProj a b (openDomainToBoxEnergy Ω a b v)‖ := by
    rw [boxGradProj_apply, coe_openDomainToBoxEnergy, openDomainGradProj_apply]
  have h2 : ‖openDomainToBoxEnergy Ω a b v‖ = ‖v‖ := by
    change ‖(openDomainToBoxEnergy Ω a b v : BoxL2Graph a b)‖ = ‖(v : BoxL2Graph a b)‖
    rw [coe_openDomainToBoxEnergy]
  rw [h1, ← h2]
  exact norm_boxGradProj_apply_le a b (openDomainToBoxEnergy Ω a b v)

private lemma norm_openDomainL4Map_compLp_sq_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (μ : Measure ℝ)
    (w : Lp (openDomainEnergySpace Ω a b) 2 μ) :
    ‖(openDomainL4Map Ω a b).compLp w‖ ^ 2 ≤
      boxLadyzhenskayaConst * ‖(openDomainVelocityProj Ω a b).compLp w‖ * ‖w‖ := by
  let incl := openDomainToBoxEnergy Ω a b
  have hcomp_eq : (openDomainL4Map Ω a b).compLp w = (boxL4Map a b).compLp (incl.compLp w) := by
    apply Lp.ext
    filter_upwards [(openDomainL4Map Ω a b).coeFn_compLp w,
      (boxL4Map a b).coeFn_compLp (incl.compLp w), incl.coeFn_compLp w] with t h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [hcomp_eq]
  have hbox := norm_compLp_boxL4Map_sq_le μ a b (incl.compLp w)
  rw [norm_boxVelocityProj_compLp_openDomainToBoxEnergy Ω a b μ w] at hbox
  exact hbox.trans (mul_le_mul_of_nonneg_left (norm_openDomainToBoxEnergy_compLp_le Ω a b μ w)
    (mul_nonneg boxLadyzhenskayaConst_nonneg (norm_nonneg _)))

private lemma tendsto_openDomainL4Map_compLp_sub
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (μ : Measure ℝ)
    {v_k : ℕ → Lp (openDomainEnergySpace Ω a b) 2 μ}
    {u_V : Lp (openDomainEnergySpace Ω a b) 2 μ}
    {B_V : ℝ} (hv_k_norm : ∀ k, ‖v_k k‖ ≤ B_V)
    (hJ_tendsto :
      Tendsto (fun k ↦ (openDomainVelocityProj Ω a b).compLp (v_k k))
        atTop (𝓝 ((openDomainVelocityProj Ω a b).compLp u_V))) :
    Tendsto (fun k ↦ ‖(openDomainL4Map Ω a b).compLp (v_k k - u_V)‖) atTop (𝓝 0) := by
  have hJ0 : Tendsto
      (fun k ↦ ‖(openDomainVelocityProj Ω a b).compLp (v_k k - u_V)‖) atTop (𝓝 0) := by
    have hsub : ∀ k : ℕ, (openDomainVelocityProj Ω a b).compLp (v_k k - u_V) =
        (openDomainVelocityProj Ω a b).compLp (v_k k) -
          (openDomainVelocityProj Ω a b).compLp u_V := fun k ↦
      ((openDomainVelocityProj Ω a b).compLpL 2 μ).map_sub (v_k k) u_V
    simp_rw [hsub]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hJ_tendsto
  have hsq_lim : Tendsto (fun k ↦ ‖(openDomainL4Map Ω a b).compLp (v_k k - u_V)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun k ↦ boxLadyzhenskayaConst *
        ‖(openDomainVelocityProj Ω a b).compLp (v_k k - u_V)‖ * (B_V + ‖u_V‖))
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_const_nhds.mul hJ0).mul tendsto_const_nhds)
    have hV_le : ‖v_k k - u_V‖ ≤ B_V + ‖u_V‖ := by
      have h1 := norm_sub_le (v_k k) u_V
      have h2 := hv_k_norm k
      linarith
    exact (norm_openDomainL4Map_compLp_sq_le Ω a b μ (v_k k - u_V)).trans
      (mul_le_mul_of_nonneg_left hV_le
        (mul_nonneg boxLadyzhenskayaConst_nonneg (norm_nonneg _)))
  rw [Metric.tendsto_nhds] at hsq_lim ⊢
  intro ε hε
  refine (hsq_lim (ε ^ 2) (sq_pos_of_pos hε)).mono fun k hk ↦ ?_
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _)] at hk
  nlinarith [norm_nonneg ((openDomainL4Map Ω a b).compLp (v_k k - u_V))]

private lemma integral_norm_mul_le_norm_mul_norm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F₁ : Lp E₁ 2 μ) (F₂ : Lp E₂ 2 μ) :
    Integrable (fun t ↦ ‖F₁ t‖ * ‖F₂ t‖) μ ∧
      ∫ t, ‖F₁ t‖ * ‖F₂ t‖ ∂μ ≤ ‖F₁‖ * ‖F₂‖ := by
  have h₁ : MemLp (fun t ↦ ‖F₁ t‖) 2 μ := (Lp.memLp F₁).norm
  have h₂ : MemLp (fun t ↦ ‖F₂ t‖) 2 μ := (Lp.memLp F₂).norm
  have hn₁ : ‖h₁.toLp (fun t ↦ ‖F₁ t‖)‖ = ‖F₁‖ := by
    rw [Lp.norm_toLp _ h₁, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable F₁)]
  have hn₂ : ‖h₂.toLp (fun t ↦ ‖F₂ t‖)‖ = ‖F₂‖ := by
    rw [Lp.norm_toLp _ h₂, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable F₂)]
  have hae : (fun t ↦ ‖F₁ t‖ * ‖F₂ t‖) =ᵐ[μ]
      fun t ↦ ⟪(h₁.toLp (fun s ↦ ‖F₁ s‖)) t, (h₂.toLp (fun s ↦ ‖F₂ s‖)) t⟫_ℝ := by
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  refine ⟨(L2.integrable_inner _ _).congr hae.symm, ?_⟩
  calc
    (∫ t, ‖F₁ t‖ * ‖F₂ t‖ ∂μ)
        = ∫ t, ⟪(h₁.toLp (fun s ↦ ‖F₁ s‖)) t, (h₂.toLp (fun s ↦ ‖F₂ s‖)) t⟫_ℝ ∂μ :=
          integral_congr_ae hae
    _ = ⟪h₁.toLp (fun s ↦ ‖F₁ s‖), h₂.toLp (fun s ↦ ‖F₂ s‖)⟫_ℝ := (L2.inner_def _ _).symm
    _ ≤ |⟪h₁.toLp (fun s ↦ ‖F₁ s‖), h₂.toLp (fun s ↦ ‖F₂ s‖)⟫_ℝ| := le_abs_self _
    _ ≤ ‖h₁.toLp (fun s ↦ ‖F₁ s‖)‖ * ‖h₂.toLp (fun s ↦ ‖F₂ s‖)‖ := abs_real_inner_le_norm _ _
    _ = ‖F₁‖ * ‖F₂‖ := by rw [hn₁, hn₂]

private lemma integrable_and_abs_integral_openDomainGradProj_inner_mul_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (N : ℕ)
    (G : Lp (BoxL2Mat a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
    (ψ : openDomainEnergySpace Ω a b) {η : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Icc (0 : ℝ) (N : ℝ)))
    (hη_mem : MemLp η 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))) :
    Integrable (fun t ↦ ⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ * η t)
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))) ∧
      |∫ t in Icc (0 : ℝ) (N : ℝ), ⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ * η t| ≤
        ‖ψ‖ * (‖G‖ * ‖hη_mem.toLp η‖) := by
  obtain ⟨hprod_int, hprod_le⟩ := integral_norm_mul_le_norm_mul_norm G (hη_mem.toLp η)
  have hmeas :
      AEStronglyMeasurable (fun t ↦ ⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ * η t)
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
    ((Lp.aestronglyMeasurable G).inner aestronglyMeasurable_const).mul
      (hη_cont.aestronglyMeasurable measurableSet_Icc)
  have hae_le :
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        ‖⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ * η t‖ ≤
          ‖ψ‖ * (‖G t‖ * ‖(hη_mem.toLp η) t‖) := by
    filter_upwards [hη_mem.coeFn_toLp] with t ht
    rw [Real.norm_eq_abs, abs_mul, ht, Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (G t) (openDomainGradProj Ω a b ψ)
    have h2 := norm_openDomainGradProj_apply_le Ω a b ψ
    calc
      |⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ| * |η t|
          ≤ (‖G t‖ * ‖ψ‖) * |η t| :=
            mul_le_mul_of_nonneg_right
              (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (abs_nonneg _)
      _ = ‖ψ‖ * (‖G t‖ * |η t|) := by ring
  have hint : Integrable (fun t ↦ ⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ * η t)
      (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
    (hprod_int.const_mul ‖ψ‖).mono' hmeas hae_le
  refine ⟨hint, ?_⟩
  calc
    |∫ t in Icc (0 : ℝ) (N : ℝ), ⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ * η t|
        ≤ ∫ t in Icc (0 : ℝ) (N : ℝ), ‖⟪G t, openDomainGradProj Ω a b ψ⟫_ℝ * η t‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Icc (0 : ℝ) (N : ℝ), ‖ψ‖ * (‖G t‖ * ‖(hη_mem.toLp η) t‖) :=
          integral_mono_ae hint.norm (hprod_int.const_mul _) hae_le
    _ = ‖ψ‖ * ∫ t in Icc (0 : ℝ) (N : ℝ), ‖G t‖ * ‖(hη_mem.toLp η) t‖ :=
          integral_const_mul _ _
    _ ≤ ‖ψ‖ * (‖G‖ * ‖hη_mem.toLp η‖) := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)

private lemma abs_integral_openDomainConvectionForm_mul_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) {N : ℕ} {M_η : ℝ}
    (w₁ w₂ : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
    (ψ : openDomainEnergySpace Ω a b) {η : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Icc (0 : ℝ) (N : ℝ)))
    (hM_η : 0 ≤ M_η) (hη_bound : ∀ t ∈ Icc (0 : ℝ) (N : ℝ), |η t| ≤ M_η) :
    Integrable (fun t ↦ openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t) * η t)
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))) ∧
      |∫ t in Icc (0 : ℝ) (N : ℝ), openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t) * η t| ≤
        boxConvectionConst * M_η * ‖ψ‖ *
          ‖(openDomainL4Map Ω a b).compLp w₁‖ * ‖(openDomainL4Map Ω a b).compLp w₂‖ := by
  have hC_nn : 0 ≤ boxConvectionConst * M_η * ‖ψ‖ :=
    mul_nonneg (mul_nonneg boxConvectionConst_pos.le hM_η) (norm_nonneg ψ)
  obtain ⟨hprod_int, hprod_le⟩ :=
    integral_norm_mul_le_norm_mul_norm
      ((openDomainL4Map Ω a b).compLp w₁) ((openDomainL4Map Ω a b).compLp w₂)
  have hBψ_cont :
      Continuous (fun p : openDomainEnergySpace Ω a b × openDomainEnergySpace Ω a b ↦
        openDomainConvectionForm Ω a b p.1 ψ p.2) :=
    (((openDomainConvectionForm Ω a b).flip ψ).continuous.comp continuous_fst).clm_apply
      continuous_snd
  have hmeas :
      AEStronglyMeasurable (fun t ↦ openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t) * η t)
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
    (hBψ_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable w₁).prodMk (Lp.aestronglyMeasurable w₂))).mul
      (hη_cont.aestronglyMeasurable measurableSet_Icc)
  have hae_bound :
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        ‖openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t) * η t‖ ≤
          (boxConvectionConst * M_η * ‖ψ‖) *
            (‖((openDomainL4Map Ω a b).compLp w₁) t‖ *
              ‖((openDomainL4Map Ω a b).compLp w₂) t‖) := by
    have hae1 := (openDomainL4Map Ω a b).coeFn_compLp w₁
    have hae2 := (openDomainL4Map Ω a b).coeFn_compLp w₂
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae1, hae2] with t ht hR1 hR2
    rw [Real.norm_eq_abs, abs_mul]
    have hb := abs_openDomainConvectionForm_le Ω a b (w₁ t) ψ (w₂ t)
    have hG := norm_openDomainGradProj_apply_le Ω a b ψ
    have h1 : boxConvectionConst * ‖openDomainL4Map Ω a b (w₁ t)‖ *
        ‖openDomainGradProj Ω a b ψ‖ * ‖openDomainL4Map Ω a b (w₂ t)‖ ≤
        boxConvectionConst * ‖openDomainL4Map Ω a b (w₁ t)‖ * ‖ψ‖ *
          ‖openDomainL4Map Ω a b (w₂ t)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG (mul_nonneg boxConvectionConst_pos.le (norm_nonneg _)))
        (norm_nonneg _)
    have hcalc :
        |openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t)| * |η t| ≤
          (boxConvectionConst * M_η * ‖ψ‖) *
            (‖openDomainL4Map Ω a b (w₁ t)‖ * ‖openDomainL4Map Ω a b (w₂ t)‖) := by
      calc
        |openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t)| * |η t|
            ≤ (boxConvectionConst * ‖openDomainL4Map Ω a b (w₁ t)‖ * ‖ψ‖ *
                ‖openDomainL4Map Ω a b (w₂ t)‖) * M_η :=
              mul_le_mul (hb.trans h1) (hη_bound t ht) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg boxConvectionConst_pos.le (norm_nonneg _))
                  (norm_nonneg _)) (norm_nonneg _))
        _ = (boxConvectionConst * M_η * ‖ψ‖) *
              (‖openDomainL4Map Ω a b (w₁ t)‖ * ‖openDomainL4Map Ω a b (w₂ t)‖) := by ring
    have hrhs :
        (boxConvectionConst * M_η * ‖ψ‖) *
            (‖openDomainL4Map Ω a b (w₁ t)‖ * ‖openDomainL4Map Ω a b (w₂ t)‖) =
          (boxConvectionConst * M_η * ‖ψ‖) *
            (‖((openDomainL4Map Ω a b).compLp w₁) t‖ *
              ‖((openDomainL4Map Ω a b).compLp w₂) t‖) :=
      congrArg ((boxConvectionConst * M_η * ‖ψ‖) * ·)
        (congrArg₂ (· * ·) (congrArg norm hR1.symm) (congrArg norm hR2.symm))
    exact hcalc.trans_eq hrhs
  have hint :
      Integrable (fun t ↦ openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t) * η t)
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
    (hprod_int.const_mul (boxConvectionConst * M_η * ‖ψ‖)).mono' hmeas hae_bound
  refine ⟨hint, ?_⟩
  calc
    |∫ t in Icc (0 : ℝ) (N : ℝ), openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t) * η t|
        ≤ ∫ t in Icc (0 : ℝ) (N : ℝ),
            ‖openDomainConvectionForm Ω a b (w₁ t) ψ (w₂ t) * η t‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Icc (0 : ℝ) (N : ℝ), (boxConvectionConst * M_η * ‖ψ‖) *
          (‖((openDomainL4Map Ω a b).compLp w₁) t‖ *
            ‖((openDomainL4Map Ω a b).compLp w₂) t‖) :=
          integral_mono_ae hint.norm (hprod_int.const_mul _) hae_bound
    _ = (boxConvectionConst * M_η * ‖ψ‖) *
          ∫ t in Icc (0 : ℝ) (N : ℝ),
            ‖((openDomainL4Map Ω a b).compLp w₁) t‖ *
              ‖((openDomainL4Map Ω a b).compLp w₂) t‖ :=
          integral_const_mul _ _
    _ ≤ boxConvectionConst * M_η * ‖ψ‖ *
          ‖(openDomainL4Map Ω a b).compLp w₁‖ * ‖(openDomainL4Map Ω a b).compLp w₂‖ := by
          linarith [mul_le_mul_of_nonneg_left hprod_le hC_nn]

private lemma trilinear_diag_sub_mul_eq
    {V : Type*} [Sub V] (B : V → V → V → ℝ)
    (hB_skew : ∀ x y z : V, B x y z = -B x z y)
    (hsub₁ : ∀ a₁ a₂ y z : V, B (a₁ - a₂) y z = B a₁ y z - B a₂ y z)
    (hsub₂ : ∀ x b₁ b₂ z : V, B x (b₁ - b₂) z = B x b₁ z - B x b₂ z)
    (hsub₃ : ∀ x y c₁ c₂ : V, B x y (c₁ - c₂) = B x y c₁ - B x y c₂)
    (v u d φ' φ : V) (hd : d = v - u) (η : ℝ) :
    B v v φ' * η - B u u φ * η =
      -(B d φ' v * η + B u (φ' - φ) v * η + B u φ d * η) := by
  rw [hB_skew v v φ', hB_skew u u φ, hd, hsub₁, hsub₂, hsub₃]
  ring

private lemma abs_sub_integral_three_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ f₁ f₂ f₃ : α → ℝ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (hf₃ : Integrable f₃ μ)
    (hdiff : (fun t ↦ g₁ t - g₂ t) =ᵐ[μ] fun t ↦ -(f₁ t + f₂ t + f₃ t))
    {b₁ b₂ b₃ : ℝ}
    (hb₁ : |∫ t, f₁ t ∂μ| ≤ b₁) (hb₂ : |∫ t, f₂ t ∂μ| ≤ b₂) (hb₃ : |∫ t, f₃ t ∂μ| ≤ b₃) :
    |(∫ t, g₁ t ∂μ) - (∫ t, g₂ t ∂μ)| ≤ b₁ + b₂ + b₃ := by
  have h_eq : (∫ t, g₁ t ∂μ) - (∫ t, g₂ t ∂μ) =
      -((∫ t, f₁ t ∂μ) + (∫ t, f₂ t ∂μ) + (∫ t, f₃ t ∂μ)) := by
    rw [← integral_sub hg₁ hg₂, integral_congr_ae hdiff, integral_neg]
    have h12 : (∫ t, f₁ t + f₂ t + f₃ t ∂μ) = (∫ t, f₁ t + f₂ t ∂μ) + ∫ t, f₃ t ∂μ :=
      integral_add (hf₁.add hf₂) hf₃
    rw [h12, integral_add hf₁ hf₂]
  rw [h_eq, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb₁ hb₂)) hb₃)

private lemma convection_step_abs_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (N : ℕ) {M_η : ℝ}
    (hM_η : 0 ≤ M_η) {η : ℝ → ℝ} (hη_cont : ContinuousOn η (Icc (0 : ℝ) (N : ℝ)))
    (hη_bound : ∀ t ∈ Icc (0 : ℝ) (N : ℝ), |η t| ≤ M_η)
    (v u : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
    (φ' φ : openDomainEnergySpace Ω a b) :
    |(∫ t in Icc (0 : ℝ) (N : ℝ), openDomainConvectionForm Ω a b (v t) (v t) φ' * η t) -
      (∫ t in Icc (0 : ℝ) (N : ℝ), openDomainConvectionForm Ω a b (u t) (u t) φ * η t)| ≤
      boxConvectionConst * M_η * ‖φ'‖ * ‖(openDomainL4Map Ω a b).compLp (v - u)‖ *
          ‖(openDomainL4Map Ω a b).compLp v‖ +
        boxConvectionConst * M_η * ‖φ' - φ‖ * ‖(openDomainL4Map Ω a b).compLp u‖ *
          ‖(openDomainL4Map Ω a b).compLp v‖ +
        boxConvectionConst * M_η * ‖φ‖ * ‖(openDomainL4Map Ω a b).compLp u‖ *
          ‖(openDomainL4Map Ω a b).compLp (v - u)‖ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  let d : Lp (openDomainEnergySpace Ω a b) 2 μ := v - u
  have h1 := abs_integral_openDomainConvectionForm_mul_le Ω a b d v φ' hη_cont hM_η hη_bound
  have h2 := abs_integral_openDomainConvectionForm_mul_le Ω a b u v (φ' - φ) hη_cont hM_η hη_bound
  have h3 := abs_integral_openDomainConvectionForm_mul_le Ω a b u d φ hη_cont hM_η hη_bound
  have hv := abs_integral_openDomainConvectionForm_mul_le Ω a b v v φ' hη_cont hM_η hη_bound
  have hu := abs_integral_openDomainConvectionForm_mul_le Ω a b u u φ hη_cont hM_η hη_bound
  have hg₁ : Integrable (fun t ↦ openDomainConvectionForm Ω a b (v t) (v t) φ' * η t) μ :=
    hv.1.neg.congr (Filter.Eventually.of_forall fun t ↦
      (neg_mul (openDomainConvectionForm Ω a b (v t) φ' (v t)) (η t)).symm.trans
        (congrArg (· * η t) (openDomainConvectionForm_skew Ω a b (v t) (v t) φ').symm))
  have hg₂ : Integrable (fun t ↦ openDomainConvectionForm Ω a b (u t) (u t) φ * η t) μ :=
    hu.1.neg.congr (Filter.Eventually.of_forall fun t ↦
      (neg_mul (openDomainConvectionForm Ω a b (u t) φ (u t)) (η t)).symm.trans
        (congrArg (· * η t) (openDomainConvectionForm_skew Ω a b (u t) (u t) φ).symm))
  have hae_diff :
      (fun t ↦ openDomainConvectionForm Ω a b (v t) (v t) φ' * η t -
        openDomainConvectionForm Ω a b (u t) (u t) φ * η t) =ᵐ[μ]
      fun t ↦
        -(openDomainConvectionForm Ω a b (d t) φ' (v t) * η t +
          openDomainConvectionForm Ω a b (u t) (φ' - φ) (v t) * η t +
          openDomainConvectionForm Ω a b (u t) φ (d t) * η t) := by
    let B := openDomainConvectionForm Ω a b
    filter_upwards [Lp.coeFn_sub v u] with t hsub
    exact trilinear_diag_sub_mul_eq (fun x y z ↦ B x y z) (openDomainConvectionForm_skew Ω a b)
      (fun a₁ a₂ y z ↦ (congrArg (fun f ↦ f y z) (B.map_sub a₁ a₂)).trans
        ((congrArg (· z) (sub_apply (B a₁) (B a₂) y)).trans
          (sub_apply (B a₁ y) (B a₂ y) z)))
      (fun x b₁ b₂ z ↦ (congrArg (fun f ↦ f z) ((B x).map_sub b₁ b₂)).trans
        (sub_apply (B x b₁) (B x b₂) z))
      (fun x y c₁ c₂ ↦ (B x y).map_sub c₁ c₂)
      (v t) (u t) (d t) φ' φ hsub (η t)
  exact abs_sub_integral_three_le hg₁ hg₂ h1.1 h2.1 h3.1 hae_diff h1.2 h2.2 h3.2

/-- Passage to the limit in the trilinear convection integral $\int_0^N b_\Omega(v_k, v_k,
\varphi_k)\eta\,dt$ on $[0, N]$. -/
theorem convection_limit_on_Icc
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (N : ℕ)
    {v_k : ℕ → ℝ → openDomainEnergySpace Ω a b}
    {hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    {u_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (hv_bdd : ∃ R_V : ℝ, ∀ k, ‖(hv_memLp k).toLp (v_k k)‖ ≤ R_V)
    (hJ_lim : Tendsto
      (fun k ↦ (openDomainVelocityProj Ω a b).compLp ((hv_memLp k).toLp (v_k k)))
      atTop (𝓝 ((openDomainVelocityProj Ω a b).compLp u_V)))
    {φ_k : ℕ → openDomainEnergySpace Ω a b} {φ : openDomainEnergySpace Ω a b}
    (hφ_lim : Tendsto φ_k atTop (𝓝 φ))
    {η : ℝ → ℝ} (hη_cont : ContinuousOn η (Icc (0 : ℝ) (N : ℝ))) :
    Tendsto
      (fun k ↦ ∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainConvectionForm Ω a b
          (((hv_memLp k).toLp (v_k k)) t) (((hv_memLp k).toLp (v_k k)) t) (φ_k k) * η t)
      atTop
      (𝓝 (∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainConvectionForm Ω a b (u_V t) (u_V t) φ * η t)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  obtain ⟨R_V, hR_V⟩ := hv_bdd
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cont
  let M_η : ℝ := max M₀ 0
  have hM_η : 0 ≤ M_η := le_max_right M₀ 0
  have hη_bound : ∀ t ∈ Icc (0 : ℝ) (N : ℝ), |η t| ≤ M_η := fun t ht ↦
    (Real.norm_eq_abs (η t) ▸ hM₀ t ht).trans (le_max_left M₀ 0)
  let vL : ℕ → Lp (openDomainEnergySpace Ω a b) 2 μ := fun k ↦ (hv_memLp k).toLp (v_k k)
  let eL4 : ℕ → ℝ := fun k ↦ ‖(openDomainL4Map Ω a b).compLp (vL k - u_V)‖
  have hL4_diff_lim : Tendsto eL4 atTop (𝓝 0) :=
    tendsto_openDomainL4Map_compLp_sub Ω a b μ hR_V hJ_lim
  let B_L4 : ℝ := ‖(openDomainL4Map Ω a b).compLp u_V‖ + 1
  have hL4_Vk_ev : ∀ᶠ k in atTop, ‖(openDomainL4Map Ω a b).compLp (vL k)‖ ≤ B_L4 := by
    refine (Metric.tendsto_nhds.mp hL4_diff_lim 1 zero_lt_one).mono fun k hk ↦ ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hk
    have hsplit : (openDomainL4Map Ω a b).compLp (vL k) =
        (openDomainL4Map Ω a b).compLp (vL k - u_V) + (openDomainL4Map Ω a b).compLp u_V :=
      (congrArg ((openDomainL4Map Ω a b).compLp) (sub_add_cancel (vL k) u_V)).symm.trans
        (((openDomainL4Map Ω a b).compLpL 2 μ).map_add (vL k - u_V) u_V)
    calc ‖(openDomainL4Map Ω a b).compLp (vL k)‖
        ≤ eL4 k + ‖(openDomainL4Map Ω a b).compLp u_V‖ :=
          (congrArg norm hsplit).trans_le (norm_add_le _ _)
      _ ≤ B_L4 := by dsimp only [B_L4, eL4] at hk ⊢; linarith
  let B_φ : ℝ := ‖φ‖ + 1
  have hφ_norm_ev : ∀ᶠ k in atTop, ‖φ_k k‖ ≤ B_φ := by
    refine (Metric.tendsto_nhds.mp hφ_lim 1 zero_lt_one).mono fun k hk ↦ ?_
    rw [dist_eq_norm] at hk
    calc ‖φ_k k‖ ≤ ‖φ_k k - φ‖ + ‖φ‖ := by simpa using norm_add_le (φ_k k - φ) φ
      _ ≤ B_φ := by dsimp only [B_φ]; linarith
  let eφ : ℕ → ℝ := fun k ↦ ‖φ_k k - φ‖
  have hφ_diff_lim : Tendsto eφ atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
  let L4u : ℝ := ‖(openDomainL4Map Ω a b).compLp u_V‖
  let a₁ : ℝ := boxConvectionConst * M_η * B_φ * B_L4
  let a₂ : ℝ := boxConvectionConst * M_η * L4u * B_L4
  let a₃ : ℝ := boxConvectionConst * M_η * ‖φ‖ * L4u
  have h_err_lim : Tendsto (fun k ↦ a₁ * eL4 k + a₂ * eφ k + a₃ * eL4 k) atTop (𝓝 0) := by
    simpa using ((hL4_diff_lim.const_mul a₁).add (hφ_diff_lim.const_mul a₂)).add
      (hL4_diff_lim.const_mul a₃)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ h_err_lim
  filter_upwards [hL4_Vk_ev, hφ_norm_ev] with k hL4_Vk hφ_k_le
  rw [norm_norm, Real.norm_eq_abs]
  have hstep := convection_step_abs_le Ω a b N hM_η hη_cont hη_bound (vL k) u_V (φ_k k) φ
  have hnn1 : 0 ≤ boxConvectionConst * M_η := mul_nonneg boxConvectionConst_pos.le hM_η
  have h1_bd :
      boxConvectionConst * M_η * ‖φ_k k‖ * eL4 k *
          ‖(openDomainL4Map Ω a b).compLp (vL k)‖ ≤ a₁ * eL4 k := by
    have hstep1 : boxConvectionConst * M_η * ‖φ_k k‖ * eL4 k ≤
        boxConvectionConst * M_η * B_φ * eL4 k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_k_le hnn1) (norm_nonneg _)
    have hstep2 := mul_le_mul hstep1 hL4_Vk (norm_nonneg _)
      (mul_nonneg (mul_nonneg hnn1 (le_trans (norm_nonneg _) hφ_k_le)) (norm_nonneg _))
    exact hstep2.trans_eq (by dsimp only [a₁, eL4]; ring)
  have h2_bd :
      boxConvectionConst * M_η * eφ k * L4u *
          ‖(openDomainL4Map Ω a b).compLp (vL k)‖ ≤ a₂ * eφ k :=
    (mul_le_mul_of_nonneg_left hL4_Vk
      (mul_nonneg (mul_nonneg hnn1 (norm_nonneg _)) (norm_nonneg _))).trans_eq
      (by dsimp only [a₂, eφ, L4u]; ring)
  have h3_bd : boxConvectionConst * M_η * ‖φ‖ * L4u * eL4 k = a₃ * eL4 k := rfl
  exact hstep.trans (add_le_add (add_le_add h1_bd h2_bd) h3_bd.le)

/-- Passage to the limit in the gradient diffusion pairing $\int_0^N \langle G_\Omega v_k(t),
G_\Omega \varphi_k \rangle_{L^2} \eta(t)\,dt$ on $[0, N]$. -/
theorem grad_test_limit_on_Icc
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (N : ℕ) {R_g : ℝ}
    {v_k : ℕ → ℝ → openDomainEnergySpace Ω a b}
    (hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
    {u_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (huV_weak : ∀ ψ_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))),
      Tendsto (fun k ↦ ⟪(hv_memLp k).toLp (v_k k), ψ_V⟫_ℝ) atTop (𝓝 ⟪u_V, ψ_V⟫_ℝ))
    (hg_bnd : ∀ k : ℕ, ‖(openDomainGradProj Ω a b).compLp ((hv_memLp k).toLp (v_k k))‖ ≤ R_g)
    {φ_k : ℕ → openDomainEnergySpace Ω a b} {φ : openDomainEnergySpace Ω a b}
    (hφ_lim : Tendsto φ_k atTop (𝓝 φ))
    {η : ℝ → ℝ} (hη_cont : ContinuousOn η (Icc (0 : ℝ) (N : ℝ))) :
    Tendsto
      (fun k ↦ ∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainGradProj Ω a b (v_k k t), openDomainGradProj Ω a b (φ_k k)⟫_ℝ * η t)
      atTop
      (𝓝 (∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪((openDomainGradProj Ω a b).compLp u_V) t,
          openDomainGradProj Ω a b φ⟫_ℝ * η t)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  let ψ_mem : MemLp (fun t ↦ η t • openDomainGradProj Ω a b φ) 2 μ :=
    memLp_Icc_of_continuousOn (hη_cont.smul continuousOn_const) 2
  let η_mem : MemLp η 2 μ := memLp_Icc_of_continuousOn hη_cont 2
  let ψ := ψ_mem.toLp (fun t ↦ η t • openDomainGradProj Ω a b φ)
  let g_k : ℕ → Lp (BoxL2Mat a b) 2 μ := fun k ↦
    (openDomainGradProj Ω a b).compLp ((hv_memLp k).toLp (v_k k))
  let g : Lp (BoxL2Mat a b) 2 μ := (openDomainGradProj Ω a b).compLp u_V
  have hinner_eq : ∀ w : Lp (BoxL2Mat a b) 2 μ,
      ⟪w, ψ⟫_ℝ = ∫ t in Icc (0 : ℝ) (N : ℝ), ⟪w t, openDomainGradProj Ω a b φ⟫_ℝ * η t :=
    fun w ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ψ_mem.coeFn_toLp] with t ht
      rw [ht, inner_smul_right, mul_comm]
  have hmain_lim : Tendsto
      (fun k ↦ ∫ t in Icc (0 : ℝ) (N : ℝ), ⟪g_k k t, openDomainGradProj Ω a b φ⟫_ℝ * η t)
      atTop
      (𝓝 (∫ t in Icc (0 : ℝ) (N : ℝ), ⟪g t, openDomainGradProj Ω a b φ⟫_ℝ * η t)) := by
    simp_rw [← hinner_eq]
    exact weak_inner_tendsto_comp ((openDomainGradProj Ω a b).compLpL 2 μ) huV_weak ψ
  have herr_lim : Tendsto
      (fun k ↦ ∫ t in Icc (0 : ℝ) (N : ℝ), ⟪g_k k t, openDomainGradProj Ω a b (φ_k k - φ)⟫_ℝ * η t)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun k ↦ (R_g * ‖η_mem.toLp η‖) * ‖φ_k k - φ‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim)
    refine squeeze_zero_norm (fun k ↦ ?_) hdom
    rw [norm_norm, Real.norm_eq_abs, sub_zero]
    obtain ⟨_, hb⟩ := integrable_and_abs_integral_openDomainGradProj_inner_mul_le Ω a b N
      (g_k k) (φ_k k - φ) hη_cont η_mem
    have h1 : ‖φ_k k - φ‖ * (‖g_k k‖ * ‖η_mem.toLp η‖) ≤
        (R_g * ‖η_mem.toLp η‖) * ‖φ_k k - φ‖ := by
      rw [mul_comm (R_g * ‖η_mem.toLp η‖)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hg_bnd k) (norm_nonneg _)) (norm_nonneg _)
    exact hb.trans h1
  have hsplit_eq :
      (fun k ↦ ∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainGradProj Ω a b (v_k k t), openDomainGradProj Ω a b (φ_k k)⟫_ℝ * η t) =
      fun k ↦
        (∫ t in Icc (0 : ℝ) (N : ℝ), ⟪g_k k t, openDomainGradProj Ω a b (φ_k k - φ)⟫_ℝ * η t) +
        (∫ t in Icc (0 : ℝ) (N : ℝ), ⟪g_k k t, openDomainGradProj Ω a b φ⟫_ℝ * η t) := by
    funext k
    obtain ⟨hint1, _⟩ := integrable_and_abs_integral_openDomainGradProj_inner_mul_le Ω a b N
      (g_k k) (φ_k k - φ) hη_cont η_mem
    obtain ⟨hint2, _⟩ := integrable_and_abs_integral_openDomainGradProj_inner_mul_le Ω a b N
      (g_k k) φ hη_cont η_mem
    have hae_sum :
        (fun t ↦ ⟪openDomainGradProj Ω a b (v_k k t), openDomainGradProj Ω a b (φ_k k)⟫_ℝ * η t) =ᵐ[
          μ]
        fun t ↦
          ⟪g_k k t, openDomainGradProj Ω a b (φ_k k - φ)⟫_ℝ * η t +
            ⟪g_k k t, openDomainGradProj Ω a b φ⟫_ℝ * η t := by
      filter_upwards [(openDomainGradProj Ω a b).coeFn_compLp ((hv_memLp k).toLp (v_k k)),
        (hv_memLp k).coeFn_toLp] with t hG hv
      have hG' : g_k k t = openDomainGradProj Ω a b (((hv_memLp k).toLp (v_k k)) t) := hG
      rw [hG', hv, ← add_mul, ← inner_add_right, ← map_add, sub_add_cancel]
    rw [integral_congr_ae hae_sum, integral_add hint1 hint2]
  rw [hsplit_eq]
  simpa using herr_lim.add hmain_lim

/-- Dominated convergence passage to the limit in the time-derivative velocity pairing
$\int_0^N \langle u_k(t), y \rangle_{H_\Omega} \eta'(t)\,dt$ on $[0, N]$. -/
theorem vel_test_limit_on_Icc
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (N : ℕ) {C_u : ℝ}
    {u_k : ℕ → ℝ → openDomainVelocitySpace Ω a b}
    (hu_cont : ∀ k, ContinuousOn (u_k k) (Icc (0 : ℝ) (N : ℝ)))
    (hu_bnd : ∀ k, ∀ t ∈ Icc (0 : ℝ) (N : ℝ), ‖u_k k t‖ ≤ C_u)
    {u_cN : ℝ → openDomainVelocitySpace Ω a b}
    (huc_weak : ∀ t ∈ Icc (0 : ℝ) (N : ℝ), ∀ y : openDomainVelocitySpace Ω a b,
      Tendsto (fun k ↦ ⟪u_k k t, y⟫_ℝ) atTop (𝓝 ⟪u_cN t, y⟫_ℝ))
    (y : openDomainVelocitySpace Ω a b)
    {η' : ℝ → ℝ} (hη'_cont : ContinuousOn η' (Icc (0 : ℝ) (N : ℝ))) :
    Tendsto
      (fun k ↦ ∫ t in Icc (0 : ℝ) (N : ℝ), ⟪u_k k t, y⟫_ℝ * η' t)
      atTop
      (𝓝 (∫ t in Icc (0 : ℝ) (N : ℝ), ⟪u_cN t, y⟫_ℝ * η' t)) := by
  refine tendsto_integral_of_dominated_convergence
    (bound := fun t ↦ C_u * ‖y‖ * ‖η' t‖)
    (fun k ↦ (((hu_cont k).inner continuousOn_const).mul hη'_cont).aestronglyMeasurable
      measurableSet_Icc)
    ((hη'_cont.norm.integrableOn_Icc).const_mul (C_u * ‖y‖))
    (fun k ↦ ?_)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      (huc_weak t ht y).mul tendsto_const_nhds)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (η' t)]
  exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hu_bnd k t ht) (norm_nonneg _))) (norm_nonneg _)

/-- Uniform $L^2([0, N]; L^2(Q))$ bound $\|G_\Omega(E_{\Omega, m} U_m^N)\|_{L^2([0, N]; L^2)} \le
\|u_0\|_{H_\Omega}$. -/
theorem norm_openDomainGradProj_compLp_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    ‖(openDomainGradProj Ω a b).compLp
      ((memLp_openDomainLiftTraj Ω a b u₀ m N).toLp (openDomainLiftTraj Ω a b u₀ m N))‖ ≤
      ‖u₀‖ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  let gLp : Lp (BoxL2Mat a b) 2 μ :=
    (openDomainGradProj Ω a b).compLp
      ((memLp_openDomainLiftTraj Ω a b u₀ m N).toLp (openDomainLiftTraj Ω a b u₀ m N))
  have hnorm_gLp : ‖gLp‖ ^ 2 = ∫ t, ⟪gLp t, gLp t⟫_ℝ ∂μ := by
    rw [← real_inner_self_eq_norm_sq gLp, L2.inner_def]
  have hae : (fun t ↦ ⟪gLp t, gLp t⟫_ℝ) =ᵐ[μ]
      fun t ↦ ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖ ^ 2 := by
    filter_upwards [(openDomainGradProj Ω a b).coeFn_compLp _,
      (memLp_openDomainLiftTraj Ω a b u₀ m N).coeFn_toLp] with t hG hv
    rw [hG, hv, real_inner_self_eq_norm_sq]
  have hsq : ‖gLp‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    rw [hnorm_gLp, integral_congr_ae hae]
    simpa only [openDomainLiftTraj_apply] using
      integral_norm_grad_openDomainGalerkinSol_le Ω a b u₀ m N
  exact le_of_sq_le_sq hsq (norm_nonneg u₀)

end Papers.arxiv_2609_33033

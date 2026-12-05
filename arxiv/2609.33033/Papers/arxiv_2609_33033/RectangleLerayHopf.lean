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

public import Papers.arxiv_2609_33033.RectangleGalerkin

/-!
# Forced and Unforced Leray--Hopf Weak Solutions on Rectangular Domains

This module establishes the finite-horizon existence theorems for forced and unforced Leray--Hopf
weak solutions of the two-dimensional incompressible Navier--Stokes equations on axis-aligned
rectangles $Q = [a_1, b_1] \times [a_2, b_2] \subset \mathbb{R}^2$, proved in Lean with
standard Lean axioms.

Starting from the forced and unforced spectral Galerkin families constructed in
`RectangleGalerkin.lean` (Theorem 9.1 and Proposition 6.3), we pass to the limit along the
compactness subsequence to obtain:
- Strong $L^2(I; L^4(Q))$ convergence via Ladyzhenskaya interpolation and passage to the limit in
  the skew-symmetric convection integral, diffusion integral, forcing pairing, and time-derivative
  pairing;
- Weak lower semicontinuity of the coupled kinetic-energy and dissipation functional yielding the
  pointwise-in-time forced energy inequality;
- Finite-horizon forced Leray--Hopf weak solutions (`exists_forced_box_leray_hopf`, Theorem 2.3),
  the unforced specialization (`exists_unforced_box_leray_hopf`, Theorem 2.2), and a concrete
  non-vacuity witness on $Q = [0, 1]^2$, $I = [0, 1]$
  (`exists_nonzero_unitSquare_forced_box_leray_hopf`).

## Main declarations

- `Papers.arxiv_2609_33033.exists_forced_box_leray_hopf`: Theorem 2.3 (`thm:forced-leray-hopf`).
- `Papers.arxiv_2609_33033.exists_unforced_box_leray_hopf`: Theorem 2.2
  (`thm:box-energy-weak-limit`).
- `Papers.arxiv_2609_33033.exists_nonzero_unitSquare_forced_box_leray_hopf`: concrete
  intended-domain non-vacuity on $Q = [0, 1]^2$, $I = [0, 1]$ with nonzero initial velocity and
  nonzero admissible forcing.

## Source correspondence

- Theorem 2.3 (`thm:forced-leray-hopf`, `eq:forced-energy-inequality`, `eq:forced-weak-equation`,
  `main.tex` lines 335--391 and 2019--2090): `exists_forced_box_leray_hopf`.
- Theorem 2.2 (`thm:box-energy-weak-limit`, `main.tex` lines 268--315 and 1775--1881):
  `exists_unforced_box_leray_hopf`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_33033

/-! ### 1. Passage to the Limit Helpers for Forced Leray--Hopf Solutions -/

section LerayHopfPassage

local instance instFactOneLeFourRectangleLH : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private noncomputable def boxLiftTraj
    (a b : Fin 2 → ℝ) (m : ℕ) (U : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    boxEnergySpace a b :=
  boxGalerkinLift a b m (U t)

private noncomputable def boxVelTraj
    (a b : Fin 2 → ℝ) (m : ℕ) (U : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    boxVelocitySpace a b :=
  boxVelocityProj a b (boxLiftTraj a b m U t)

private theorem norm_boxVelTraj_eq
    (a b : Fin 2 → ℝ) (m : ℕ) (U : ℝ → boxGalerkinSpace a b m) (t : ℝ) :
    ‖boxVelTraj a b m U t‖ = ‖U t‖ :=
  norm_boxVelocityProj_boxGalerkinLift a b m (U t)

private theorem integral_norm_mul_le_norm_mul_norm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F₁ : Lp E₁ 2 μ) (F₂ : Lp E₂ 2 μ) :
    Integrable (fun t ↦ ‖F₁ t‖ * ‖F₂ t‖) μ ∧
      ∫ t, ‖F₁ t‖ * ‖F₂ t‖ ∂μ ≤ ‖F₁‖ * ‖F₂‖ := by
  have h₁ : MemLp (fun t ↦ ‖F₁ t‖) 2 μ := (Lp.memLp F₁).norm
  have h₂ : MemLp (fun t ↦ ‖F₂ t‖) 2 μ := (Lp.memLp F₂).norm
  have hn₁_norm : ‖h₁.toLp (fun t ↦ ‖F₁ t‖)‖ = ‖F₁‖ := by
    rw [Lp.norm_toLp (fun t ↦ ‖F₁ t‖) h₁, Lp.norm_def, eLpNorm_norm]
    exact Lp.aestronglyMeasurable F₁
  have hn₂_norm : ‖h₂.toLp (fun t ↦ ‖F₂ t‖)‖ = ‖F₂‖ := by
    rw [Lp.norm_toLp (fun t ↦ ‖F₂ t‖) h₂, Lp.norm_def, eLpNorm_norm]
    exact Lp.aestronglyMeasurable F₂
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
    _ = ‖F₁‖ * ‖F₂‖ := by rw [hn₁_norm, hn₂_norm]

private theorem abs_integral_boxConvectionForm_mul_le
    (a b : Fin 2 → ℝ) {tmin tmax M_η : ℝ}
    (w₁ w₂ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
    (ψ : boxEnergySpace a b) {η : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Set.Icc tmin tmax))
    (hM_η : 0 ≤ M_η)
    (hη_bound : ∀ t ∈ Set.Icc tmin tmax, |η t| ≤ M_η) :
    Integrable (fun t ↦ boxConvectionForm a b (w₁ t) ψ (w₂ t) * η t)
        (volume.restrict (Set.Icc tmin tmax)) ∧
      |∫ t in Set.Icc tmin tmax, boxConvectionForm a b (w₁ t) ψ (w₂ t) * η t| ≤
        boxConvectionConst * M_η * ‖ψ‖ *
          ‖(boxL4Map a b).compLp w₁‖ * ‖(boxL4Map a b).compLp w₂‖ := by
  have hC_nn : 0 ≤ boxConvectionConst * M_η * ‖ψ‖ :=
    mul_nonneg (mul_nonneg boxConvectionConst_pos.le hM_η) (norm_nonneg ψ)
  obtain ⟨hprod_int, hprod_le⟩ :=
    integral_norm_mul_le_norm_mul_norm ((boxL4Map a b).compLp w₁) ((boxL4Map a b).compLp w₂)
  have hBψ_cont :
      Continuous (fun p : boxEnergySpace a b × boxEnergySpace a b ↦
        boxConvectionForm a b p.1 ψ p.2) :=
    (((boxConvectionForm a b).flip ψ).continuous.comp continuous_fst).clm_apply continuous_snd
  have hmeas :
      AEStronglyMeasurable (fun t ↦ boxConvectionForm a b (w₁ t) ψ (w₂ t) * η t)
        (volume.restrict (Set.Icc tmin tmax)) :=
    (hBψ_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable w₁).prodMk (Lp.aestronglyMeasurable w₂))).mul
      (hη_cont.aestronglyMeasurable measurableSet_Icc)
  have hae_bound :
      ∀ᵐ t ∂volume.restrict (Set.Icc tmin tmax),
        ‖boxConvectionForm a b (w₁ t) ψ (w₂ t) * η t‖ ≤
          (boxConvectionConst * M_η * ‖ψ‖) *
            (‖((boxL4Map a b).compLp w₁) t‖ * ‖((boxL4Map a b).compLp w₂) t‖) := by
    have hae1 :
        ((boxL4Map a b).compLp w₁ : ℝ → BoxL4Vec a b) =ᵐ[volume.restrict (Set.Icc tmin tmax)]
          fun t ↦ boxL4Map a b (w₁ t) :=
      (boxL4Map a b).coeFn_compLp w₁
    have hae2 :
        ((boxL4Map a b).compLp w₂ : ℝ → BoxL4Vec a b) =ᵐ[volume.restrict (Set.Icc tmin tmax)]
          fun t ↦ boxL4Map a b (w₂ t) :=
      (boxL4Map a b).coeFn_compLp w₂
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae1, hae2] with t ht hR1 hR2
    rw [Real.norm_eq_abs, abs_mul]
    have hb := abs_boxConvectionForm_le a b (w₁ t) ψ (w₂ t)
    have hG := norm_boxGradProj_apply_le a b ψ
    have h1 : boxConvectionConst * ‖boxL4Map a b (w₁ t)‖ * ‖boxGradProj a b ψ‖ *
        ‖boxL4Map a b (w₂ t)‖ ≤
        boxConvectionConst * ‖boxL4Map a b (w₁ t)‖ * ‖ψ‖ * ‖boxL4Map a b (w₂ t)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG (mul_nonneg boxConvectionConst_pos.le (norm_nonneg _)))
        (norm_nonneg _)
    have hcalc :
        |boxConvectionForm a b (w₁ t) ψ (w₂ t)| * |η t| ≤
          (boxConvectionConst * M_η * ‖ψ‖) *
            (‖boxL4Map a b (w₁ t)‖ * ‖boxL4Map a b (w₂ t)‖) := by
      calc
        |boxConvectionForm a b (w₁ t) ψ (w₂ t)| * |η t|
            ≤ (boxConvectionConst * ‖boxL4Map a b (w₁ t)‖ * ‖ψ‖ * ‖boxL4Map a b (w₂ t)‖) *
                M_η :=
              mul_le_mul (hb.trans h1) (hη_bound t ht) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg boxConvectionConst_pos.le (norm_nonneg _))
                  (norm_nonneg _)) (norm_nonneg _))
        _ = (boxConvectionConst * M_η * ‖ψ‖) *
              (‖boxL4Map a b (w₁ t)‖ * ‖boxL4Map a b (w₂ t)‖) := by ring
    have hrhs :
        (boxConvectionConst * M_η * ‖ψ‖) *
            (‖boxL4Map a b (w₁ t)‖ * ‖boxL4Map a b (w₂ t)‖) =
          (boxConvectionConst * M_η * ‖ψ‖) *
            (‖((boxL4Map a b).compLp w₁) t‖ * ‖((boxL4Map a b).compLp w₂) t‖) :=
      congrArg ((boxConvectionConst * M_η * ‖ψ‖) * ·)
        (congrArg₂ (· * ·) (congrArg norm hR1.symm) (congrArg norm hR2.symm))
    exact hcalc.trans_eq hrhs
  have hint :
      Integrable (fun t ↦ boxConvectionForm a b (w₁ t) ψ (w₂ t) * η t)
        (volume.restrict (Set.Icc tmin tmax)) :=
    (hprod_int.const_mul (boxConvectionConst * M_η * ‖ψ‖)).mono' hmeas hae_bound
  refine ⟨hint, ?_⟩
  calc
    |∫ t in Set.Icc tmin tmax, boxConvectionForm a b (w₁ t) ψ (w₂ t) * η t|
        ≤ ∫ t in Set.Icc tmin tmax, ‖boxConvectionForm a b (w₁ t) ψ (w₂ t) * η t‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Icc tmin tmax, (boxConvectionConst * M_η * ‖ψ‖) *
          (‖((boxL4Map a b).compLp w₁) t‖ * ‖((boxL4Map a b).compLp w₂) t‖) :=
          integral_mono_ae hint.norm (hprod_int.const_mul _) hae_bound
    _ = (boxConvectionConst * M_η * ‖ψ‖) *
          ∫ t in Set.Icc tmin tmax,
            ‖((boxL4Map a b).compLp w₁) t‖ * ‖((boxL4Map a b).compLp w₂) t‖ :=
          integral_const_mul _ _
    _ ≤ boxConvectionConst * M_η * ‖ψ‖ *
          ‖(boxL4Map a b).compLp w₁‖ * ‖(boxL4Map a b).compLp w₂‖ := by
          linarith [mul_le_mul_of_nonneg_left hprod_le hC_nn]

private theorem norm_compLp_boxL4Map_sub_tendsto_zero
    (a b : Fin 2 → ℝ) {tmin tmax C_V : ℝ}
    {v_k : ℕ → ℝ → boxEnergySpace a b}
    (hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hv_bdd : ∀ k, ‖(hv_memLp k).toLp (v_k k)‖ ≤ C_V)
    {u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    {u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    (hJuV : (boxVelocityProj a b).compLp u_V = u_H)
    (huH_lim : Tendsto
      (fun k ↦ (boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k))) atTop (𝓝 u_H)) :
    Tendsto (fun k ↦ ‖(boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k) - u_V)‖)
      atTop (𝓝 0) := by
  have hdiff_V_bdd : ∀ k, ‖(hv_memLp k).toLp (v_k k) - u_V‖ ≤ C_V + ‖u_V‖ := fun k ↦ by
    have h1 := norm_sub_le ((hv_memLp k).toLp (v_k k)) u_V
    have h2 : ‖(hv_memLp k).toLp (v_k k)‖ ≤ C_V := hv_bdd k
    linarith
  have hJ_diff :
      Tendsto
        (fun k ↦ ‖(boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k) - u_V)‖)
        atTop (𝓝 0) := by
    have hsub_Lp : ∀ k : ℕ,
        (boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k) - u_V) =
          (boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k)) - u_H := fun k ↦ by
      have hsub := ((boxVelocityProj a b).compLpL 2 (volume.restrict (Set.Icc tmin tmax))).map_sub
        ((hv_memLp k).toLp (v_k k)) u_V
      change (boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k) - u_V) =
        (boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k)) -
          (boxVelocityProj a b).compLp u_V at hsub
      exact hsub.trans
        (congrArg (fun x ↦ (boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k)) - x) hJuV)
    simp_rw [hsub_Lp]
    exact tendsto_iff_norm_sub_tendsto_zero.mp huH_lim
  have hsq_lim :
      Tendsto (fun k ↦ ‖(boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k) - u_V)‖ ^ 2)
        atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun k ↦ boxLadyzhenskayaConst *
        ‖(boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k) - u_V)‖ * (C_V + ‖u_V‖))
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ?_
    · exact (norm_compLp_boxL4Map_restrict_sq_le (Set.Icc tmin tmax) a b
          ((hv_memLp k).toLp (v_k k) - u_V)).trans
        (mul_le_mul_of_nonneg_left (hdiff_V_bdd k)
          (mul_nonneg boxLadyzhenskayaConst_nonneg (norm_nonneg _)))
    · simpa using (tendsto_const_nhds.mul hJ_diff).mul tendsto_const_nhds
  rw [Metric.tendsto_nhds] at hsq_lim ⊢
  intro ε hε
  refine (hsq_lim (ε ^ 2) (sq_pos_of_pos hε)).mono fun k hk ↦ ?_
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _)] at hk
  nlinarith [norm_nonneg ((boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k) - u_V))]

private theorem trilinear_diag_sub_split
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (v u φ' φ : V) :
    B v φ' v - B u φ u =
      B (v - u) φ' v + B u (φ' - φ) v + B u φ (v - u) := by
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
  ring

private theorem trilinear_diag_skew_sub_mul_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (hB_skew : ∀ x y z : V, B x y z = -B x z y)
    (v u d φ' φ : V) (hd : d = v - u) (η : ℝ) :
    B v v φ' * η - B u u φ * η =
      -(B d φ' v * η + B u (φ' - φ) v * η + B u φ d * η) := by
  rw [hB_skew v v φ', hB_skew u u φ, hd]
  have h3 := trilinear_diag_sub_split B v u φ' φ
  calc
    -(B v φ' v) * η - -(B u φ u) * η = -(B v φ' v - B u φ u) * η := by ring
    _ = -(B (v - u) φ' v + B u (φ' - φ) v + B u φ (v - u)) * η := by rw [h3]
    _ = -(B (v - u) φ' v * η + B u (φ' - φ) v * η + B u φ (v - u) * η) := by ring

private theorem abs_sub_integral_three_le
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

private theorem abs_sub_integral_trilinear_skew_diag_mul_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (hB_skew : ∀ x y z : V, B x y z = -B x z y)
    {μ : Measure ℝ}
    (vL u_V : Lp V 2 μ) (φ_n φ : V) (η : ℝ → ℝ)
    {b₁ b₂ b₃ : ℝ}
    (h1_int : Integrable (fun t ↦ B ((vL - u_V) t) φ_n (vL t) * η t) μ)
    (h1_bd : |∫ t, B ((vL - u_V) t) φ_n (vL t) * η t ∂μ| ≤ b₁)
    (h2_int : Integrable (fun t ↦ B (u_V t) (φ_n - φ) (vL t) * η t) μ)
    (h2_bd : |∫ t, B (u_V t) (φ_n - φ) (vL t) * η t ∂μ| ≤ b₂)
    (h3_int : Integrable (fun t ↦ B (u_V t) φ ((vL - u_V) t) * η t) μ)
    (h3_bd : |∫ t, B (u_V t) φ ((vL - u_V) t) * η t ∂μ| ≤ b₃)
    (hVk_int : Integrable (fun t ↦ B (vL t) φ_n (vL t) * η t) μ)
    (huV_int : Integrable (fun t ↦ B (u_V t) φ (u_V t) * η t) μ) :
    |(∫ t, B (vL t) (vL t) φ_n * η t ∂μ) - (∫ t, B (u_V t) (u_V t) φ * η t ∂μ)| ≤
      b₁ + b₂ + b₃ := by
  have hg₁ : Integrable (fun t ↦ B (vL t) (vL t) φ_n * η t) μ :=
    hVk_int.neg.congr (Filter.Eventually.of_forall fun t ↦ by
      rw [Pi.neg_apply, ← neg_mul, ← hB_skew (vL t) (vL t) φ_n])
  have hg₂ : Integrable (fun t ↦ B (u_V t) (u_V t) φ * η t) μ :=
    huV_int.neg.congr (Filter.Eventually.of_forall fun t ↦ by
      rw [Pi.neg_apply, ← neg_mul, ← hB_skew (u_V t) (u_V t) φ])
  have hae_diff :
      (fun t ↦ B (vL t) (vL t) φ_n * η t - B (u_V t) (u_V t) φ * η t) =ᵐ[μ]
      fun t ↦
        -(B ((vL - u_V) t) φ_n (vL t) * η t +
          B (u_V t) (φ_n - φ) (vL t) * η t +
          B (u_V t) φ ((vL - u_V) t) * η t) := by
    filter_upwards [Lp.coeFn_sub vL u_V] with t hsub
    exact trilinear_diag_skew_sub_mul_eq B hB_skew (vL t) (u_V t) ((vL - u_V) t)
      φ_n φ hsub (η t)
  exact abs_sub_integral_three_le hg₁ hg₂ h1_int h2_int h3_int hae_diff h1_bd h2_bd h3_bd

private theorem abs_sub_integral_boxConvectionForm_diag_mul_le
    (a b : Fin 2 → ℝ) {tmin tmax M_η B_L4 B_φ : ℝ}
    {v : ℝ → boxEnergySpace a b}
    (hv_memLp : MemLp v 2 (volume.restrict (Set.Icc tmin tmax)))
    (u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
    (φ_n φ : boxEnergySpace a b)
    {η : ℝ → ℝ} (hη_cont : ContinuousOn η (Set.Icc tmin tmax))
    (hM_η : 0 ≤ M_η) (hη_bound : ∀ t ∈ Set.Icc tmin tmax, |η t| ≤ M_η)
    (hL4_Vk : ‖(boxL4Map a b).compLp (hv_memLp.toLp v)‖ ≤ B_L4)
    (hφ_le : ‖φ_n‖ ≤ B_φ) :
    |(∫ t in Set.Icc tmin tmax, boxConvectionForm a b (v t) (v t) φ_n * η t) -
      (∫ t in Set.Icc tmin tmax, boxConvectionForm a b (u_V t) (u_V t) φ * η t)| ≤
      boxConvectionConst * M_η * B_φ *
        ‖(boxL4Map a b).compLp (hv_memLp.toLp v - u_V)‖ * B_L4 +
      boxConvectionConst * M_η * ‖φ_n - φ‖ * ‖(boxL4Map a b).compLp u_V‖ * B_L4 +
      boxConvectionConst * M_η * ‖φ‖ * ‖(boxL4Map a b).compLp u_V‖ *
        ‖(boxL4Map a b).compLp (hv_memLp.toLp v - u_V)‖ := by
  let vL : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)) := hv_memLp.toLp v
  let dL : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)) := vL - u_V
  have hcongr :
      (∫ t in Set.Icc tmin tmax, boxConvectionForm a b (v t) (v t) φ_n * η t) =
        ∫ t in Set.Icc tmin tmax, boxConvectionForm a b (vL t) (vL t) φ_n * η t := by
    refine integral_congr_ae ?_
    filter_upwards [hv_memLp.coeFn_toLp] with t ht
    rw [ht]
  have h1 := abs_integral_boxConvectionForm_mul_le a b dL vL φ_n hη_cont hM_η hη_bound
  have h2 := abs_integral_boxConvectionForm_mul_le a b u_V vL (φ_n - φ) hη_cont hM_η hη_bound
  have h3 := abs_integral_boxConvectionForm_mul_le a b u_V dL φ hη_cont hM_η hη_bound
  have hVk := abs_integral_boxConvectionForm_mul_le a b vL vL φ_n hη_cont hM_η hη_bound
  have huV := abs_integral_boxConvectionForm_mul_le a b u_V u_V φ hη_cont hM_η hη_bound
  have h1_bd' :
      |∫ t in Set.Icc tmin tmax, boxConvectionForm a b (dL t) φ_n (vL t) * η t| ≤
        boxConvectionConst * M_η * B_φ * ‖(boxL4Map a b).compLp dL‖ * B_L4 := by
    have hnn1 : 0 ≤ boxConvectionConst * M_η := mul_nonneg boxConvectionConst_pos.le hM_η
    have hstep1 : boxConvectionConst * M_η * ‖φ_n‖ * ‖(boxL4Map a b).compLp dL‖ ≤
        boxConvectionConst * M_η * B_φ * ‖(boxL4Map a b).compLp dL‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_le hnn1) (norm_nonneg _)
    exact h1.2.trans (mul_le_mul hstep1 hL4_Vk (norm_nonneg _)
      (mul_nonneg (mul_nonneg hnn1 (le_trans (norm_nonneg _) hφ_le)) (norm_nonneg _)))
  have h2_bd' :
      |∫ t in Set.Icc tmin tmax, boxConvectionForm a b (u_V t) (φ_n - φ) (vL t) * η t| ≤
        boxConvectionConst * M_η * ‖φ_n - φ‖ * ‖(boxL4Map a b).compLp u_V‖ * B_L4 :=
    h2.2.trans (mul_le_mul_of_nonneg_left hL4_Vk
      (mul_nonneg (mul_nonneg (mul_nonneg boxConvectionConst_pos.le hM_η) (norm_nonneg _))
        (norm_nonneg _)))
  have hmain := abs_sub_integral_trilinear_skew_diag_mul_le
    (boxConvectionForm a b) (boxConvectionForm_skew a b)
    vL u_V φ_n φ η h1.1 h1_bd' h2.1 h2_bd' h3.1 h3.2 hVk.1 huV.1
  rw [hcongr]
  exact hmain

private theorem tendsto_zero_lin_comb
    {e₁ e₂ : ℕ → ℝ} (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    (a₁ a₂ a₃ : ℝ) :
    Tendsto (fun k ↦ a₁ * e₁ k + a₂ * e₂ k + a₃ * e₁ k) atTop (𝓝 0) := by
  simpa using ((he₁.const_mul a₁).add (he₂.const_mul a₂)).add (he₁.const_mul a₃)

private theorem tendsto_integral_boxConvectionForm_diag_mul
    (a b : Fin 2 → ℝ) {tmin tmax C_V : ℝ}
    {v_k : ℕ → ℝ → boxEnergySpace a b}
    (hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hv_bdd : ∀ k, ‖(hv_memLp k).toLp (v_k k)‖ ≤ C_V)
    {u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    {u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    (hJuV : (boxVelocityProj a b).compLp u_V = u_H)
    (huH_lim : Tendsto
      (fun k ↦ (boxVelocityProj a b).compLp ((hv_memLp k).toLp (v_k k))) atTop (𝓝 u_H))
    {φ_k : ℕ → boxEnergySpace a b} {φ : boxEnergySpace a b}
    (hφ_lim : Tendsto φ_k atTop (𝓝 φ))
    {η : ℝ → ℝ} (hη_cont : ContinuousOn η (Set.Icc tmin tmax)) :
    Tendsto
      (fun k ↦ ∫ t in Set.Icc tmin tmax, boxConvectionForm a b (v_k k t) (v_k k t) (φ_k k) * η t)
      atTop
      (𝓝 (∫ t in Set.Icc tmin tmax, boxConvectionForm a b (u_V t) (u_V t) φ * η t)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cont
  let M_η : ℝ := max M₀ 0
  have hM_η : 0 ≤ M_η := le_max_right M₀ 0
  have hη_bound : ∀ t ∈ Set.Icc tmin tmax, |η t| ≤ M_η := fun t ht ↦
    (Real.norm_eq_abs (η t) ▸ hM₀ t ht).trans (le_max_left M₀ 0)
  let eL4 : ℕ → ℝ := fun k ↦ ‖(boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k) - u_V)‖
  have hL4_diff_lim : Tendsto eL4 atTop (𝓝 0) :=
    norm_compLp_boxL4Map_sub_tendsto_zero a b hv_memLp hv_bdd hJuV huH_lim
  let B_L4 : ℝ := ‖(boxL4Map a b).compLp u_V‖ + 1
  have hL4_Vk_ev :
      ∀ᶠ k in atTop, ‖(boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k))‖ ≤ B_L4 := by
    refine (Metric.tendsto_nhds.mp hL4_diff_lim 1 zero_lt_one).mono fun k hk ↦ ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hk
    have hsplit : (boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k)) =
        (boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k) - u_V) +
          (boxL4Map a b).compLp u_V :=
      (congrArg ((boxL4Map a b).compLp) (sub_add_cancel ((hv_memLp k).toLp (v_k k)) u_V)).symm.trans
        (((boxL4Map a b).compLpL 2 (volume.restrict (Set.Icc tmin tmax))).map_add
          ((hv_memLp k).toLp (v_k k) - u_V) u_V)
    calc
      ‖(boxL4Map a b).compLp ((hv_memLp k).toLp (v_k k))‖
          ≤ eL4 k + ‖(boxL4Map a b).compLp u_V‖ :=
            (congrArg norm hsplit).trans_le (norm_add_le _ _)
      _ ≤ B_L4 := by dsimp only [B_L4, eL4] at hk ⊢; linarith
  let B_φ : ℝ := ‖φ‖ + 1
  have hφ_norm_ev : ∀ᶠ k in atTop, ‖φ_k k‖ ≤ B_φ := by
    refine (Metric.tendsto_nhds.mp hφ_lim 1 zero_lt_one).mono fun k hk ↦ ?_
    rw [dist_eq_norm] at hk
    calc ‖φ_k k‖ ≤ ‖φ_k k - φ‖ + ‖φ‖ := by simpa using norm_add_le (φ_k k - φ) φ
      _ ≤ B_φ := by dsimp only [B_φ]; linarith
  let eφ : ℕ → ℝ := fun k ↦ ‖φ_k k - φ‖
  have hφ_diff_lim : Tendsto eφ atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
  let L4u : ℝ := ‖(boxL4Map a b).compLp u_V‖
  let a₁ : ℝ := boxConvectionConst * M_η * B_φ * B_L4
  let a₂ : ℝ := boxConvectionConst * M_η * L4u * B_L4
  let a₃ : ℝ := boxConvectionConst * M_η * ‖φ‖ * L4u
  have h_err_lim : Tendsto (fun k ↦ a₁ * eL4 k + a₂ * eφ k + a₃ * eL4 k) atTop (𝓝 0) :=
    tendsto_zero_lin_comb hL4_diff_lim hφ_diff_lim a₁ a₂ a₃
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ h_err_lim
  filter_upwards [hL4_Vk_ev, hφ_norm_ev] with k hL4_Vk hφ_k_le
  rw [norm_norm, Real.norm_eq_abs]
  have hbound := abs_sub_integral_boxConvectionForm_diag_mul_le a b (hv_memLp k) u_V (φ_k k) φ
    hη_cont hM_η hη_bound hL4_Vk hφ_k_le
  have hrw :
      boxConvectionConst * M_η * B_φ * eL4 k * B_L4 +
          boxConvectionConst * M_η * eφ k * L4u * B_L4 +
          boxConvectionConst * M_η * ‖φ‖ * L4u * eL4 k =
        a₁ * eL4 k + a₂ * eφ k + a₃ * eL4 k := by
    dsimp only [a₁, a₂, a₃]
    ring
  exact hbound.trans_eq hrw

private theorem integrable_and_abs_integral_grad_inner_mul_le
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ}
    (G : Lp (BoxL2Mat a b) 2 (volume.restrict (Set.Icc tmin tmax)))
    (ψ : boxEnergySpace a b) {η : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Set.Icc tmin tmax))
    (hη_mem : MemLp η 2 (volume.restrict (Set.Icc tmin tmax))) :
    Integrable (fun t ↦ ⟪G t, boxGradProj a b ψ⟫_ℝ * η t)
        (volume.restrict (Set.Icc tmin tmax)) ∧
      |∫ t in Set.Icc tmin tmax, ⟪G t, boxGradProj a b ψ⟫_ℝ * η t| ≤
        ‖ψ‖ * (‖G‖ * ‖hη_mem.toLp η‖) := by
  obtain ⟨hprod_int, hprod_le⟩ := integral_norm_mul_le_norm_mul_norm G (hη_mem.toLp η)
  have hmeas :
      AEStronglyMeasurable (fun t ↦ ⟪G t, boxGradProj a b ψ⟫_ℝ * η t)
        (volume.restrict (Set.Icc tmin tmax)) :=
    ((Lp.aestronglyMeasurable G).inner aestronglyMeasurable_const).mul
      (hη_cont.aestronglyMeasurable measurableSet_Icc)
  have hae_le :
      ∀ᵐ t ∂volume.restrict (Set.Icc tmin tmax),
        ‖⟪G t, boxGradProj a b ψ⟫_ℝ * η t‖ ≤ ‖ψ‖ * (‖G t‖ * ‖(hη_mem.toLp η) t‖) := by
    filter_upwards [hη_mem.coeFn_toLp] with t ht
    rw [Real.norm_eq_abs, abs_mul, ht, Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (G t) (boxGradProj a b ψ)
    have h2 := norm_boxGradProj_apply_le a b ψ
    calc
      |⟪G t, boxGradProj a b ψ⟫_ℝ| * |η t|
          ≤ (‖G t‖ * ‖ψ‖) * |η t| :=
            mul_le_mul_of_nonneg_right
              (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (abs_nonneg _)
      _ = ‖ψ‖ * (‖G t‖ * |η t|) := by ring
  have hint : Integrable (fun t ↦ ⟪G t, boxGradProj a b ψ⟫_ℝ * η t)
      (volume.restrict (Set.Icc tmin tmax)) :=
    (hprod_int.const_mul ‖ψ‖).mono' hmeas hae_le
  refine ⟨hint, ?_⟩
  calc
    |∫ t in Set.Icc tmin tmax, ⟪G t, boxGradProj a b ψ⟫_ℝ * η t|
        ≤ ∫ t in Set.Icc tmin tmax, ‖⟪G t, boxGradProj a b ψ⟫_ℝ * η t‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Icc tmin tmax, ‖ψ‖ * (‖G t‖ * ‖(hη_mem.toLp η) t‖) :=
          integral_mono_ae hint.norm (hprod_int.const_mul _) hae_le
    _ = ‖ψ‖ * ∫ t in Set.Icc tmin tmax, ‖G t‖ * ‖(hη_mem.toLp η) t‖ :=
          integral_const_mul _ _
    _ ≤ ‖ψ‖ * (‖G‖ * ‖hη_mem.toLp η‖) := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)

private theorem tendsto_integral_boxDiffusionForm_mul
    (a b : Fin 2 → ℝ) {tmin tmax C_G : ℝ}
    {v_k : ℕ → ℝ → boxEnergySpace a b}
    (hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hG_bdd : ∀ k, ‖(boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))‖ ≤ C_G)
    {u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    (huV_weak : ∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
      Tendsto (fun k ↦ ⟪(hv_memLp k).toLp (v_k k), ψ⟫_ℝ) atTop (𝓝 ⟪u_V, ψ⟫_ℝ))
    {φ_k : ℕ → boxEnergySpace a b} {φ : boxEnergySpace a b}
    (hφ_lim : Tendsto φ_k atTop (𝓝 φ))
    {η : ℝ → ℝ} (hη_cont : ContinuousOn η (Set.Icc tmin tmax)) :
    Tendsto
      (fun k ↦ ∫ t in Set.Icc tmin tmax, boxDiffusionForm a b (v_k k t) (φ_k k) * η t)
      atTop
      (𝓝 (∫ t in Set.Icc tmin tmax,
        ⟪((boxGradProj a b).compLp u_V) t, boxGradProj a b φ⟫_ℝ * η t)) := by
  have hψ_mem : MemLp (fun t ↦ η t • boxGradProj a b φ) 2 (volume.restrict (Set.Icc tmin tmax)) :=
    memLp_Icc_of_continuousOn (hη_cont.smul continuousOn_const) 2
  have hη_mem : MemLp η 2 (volume.restrict (Set.Icc tmin tmax)) :=
    memLp_Icc_of_continuousOn hη_cont 2
  have hinner_eq : ∀ w : Lp (BoxL2Mat a b) 2 (volume.restrict (Set.Icc tmin tmax)),
      ⟪w, hψ_mem.toLp (fun t ↦ η t • boxGradProj a b φ)⟫_ℝ =
        ∫ t in Set.Icc tmin tmax, ⟪w t, boxGradProj a b φ⟫_ℝ * η t := by
    intro w
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with t ht
    rw [ht, inner_smul_right, mul_comm]
  have hmain_lim :
      Tendsto
        (fun k ↦
          ∫ t in Set.Icc tmin tmax,
            ⟪((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) t, boxGradProj a b φ⟫_ℝ * η t)
        atTop
        (𝓝 (∫ t in Set.Icc tmin tmax,
          ⟪((boxGradProj a b).compLp u_V) t, boxGradProj a b φ⟫_ℝ * η t)) := by
    simp_rw [← hinner_eq]
    have hweak_G := weak_inner_tendsto_comp
      (E := Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (F := Lp (BoxL2Mat a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      ((boxGradProj a b).compLpL 2 (volume.restrict (Set.Icc tmin tmax)))
      (x_k := fun k ↦ (hv_memLp k).toLp (v_k k)) (x := u_V) huV_weak
      (hψ_mem.toLp (fun t ↦ η t • boxGradProj a b φ))
    exact hweak_G
  have herr_lim :
      Tendsto
        (fun k ↦
          ∫ t in Set.Icc tmin tmax,
            ⟪((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) t,
              boxGradProj a b (φ_k k - φ)⟫_ℝ * η t)
        atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom_lim :
        Tendsto (fun k ↦ (C_G * ‖hη_mem.toLp η‖) * ‖φ_k k - φ‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim)
    refine squeeze_zero_norm (fun k ↦ ?_) hdom_lim
    rw [norm_norm, Real.norm_eq_abs, sub_zero]
    obtain ⟨_, hb⟩ := integrable_and_abs_integral_grad_inner_mul_le a b
      ((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) (φ_k k - φ) hη_cont hη_mem
    have h1 :
        ‖φ_k k - φ‖ *
            (‖(boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))‖ * ‖hη_mem.toLp η‖) ≤
          (C_G * ‖hη_mem.toLp η‖) * ‖φ_k k - φ‖ := by
      rw [mul_comm (C_G * ‖hη_mem.toLp η‖)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hG_bdd k) (norm_nonneg (hη_mem.toLp η)))
        (norm_nonneg (φ_k k - φ))
    exact hb.trans h1
  have hsplit_eq :
      (fun k ↦ ∫ t in Set.Icc tmin tmax, boxDiffusionForm a b (v_k k t) (φ_k k) * η t) =
      fun k ↦
        (∫ t in Set.Icc tmin tmax,
            ⟪((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) t,
              boxGradProj a b (φ_k k - φ)⟫_ℝ * η t) +
        (∫ t in Set.Icc tmin tmax,
            ⟪((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) t,
              boxGradProj a b φ⟫_ℝ * η t) := by
    ext k
    obtain ⟨hint1, _⟩ := integrable_and_abs_integral_grad_inner_mul_le a b
      ((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) (φ_k k - φ) hη_cont hη_mem
    obtain ⟨hint2, _⟩ := integrable_and_abs_integral_grad_inner_mul_le a b
      ((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) φ hη_cont hη_mem
    have hae_sum :
        (fun t ↦ boxDiffusionForm a b (v_k k t) (φ_k k) * η t) =ᵐ[
          volume.restrict (Set.Icc tmin tmax)]
        fun t ↦
          ⟪((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) t,
              boxGradProj a b (φ_k k - φ)⟫_ℝ * η t +
            ⟪((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) t,
              boxGradProj a b φ⟫_ℝ * η t := by
      filter_upwards [(boxGradProj a b).coeFn_compLp ((hv_memLp k).toLp (v_k k)),
        (hv_memLp k).coeFn_toLp] with t hG hv
      rw [boxDiffusionForm_apply, hG, hv, ← add_mul, ← inner_add_right, ← map_add, sub_add_cancel]
    rw [integral_congr_ae hae_sum, integral_add hint1 hint2]
  rw [hsplit_eq]
  simpa using herr_lim.add hmain_lim

private theorem tendsto_integral_inner_vel_mul
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    {v_k : ℕ → ℝ → boxEnergySpace a b}
    (hu_memLp : ∀ k,
      MemLp (fun t ↦ boxVelocityProj a b (v_k k t)) 2 (volume.restrict (Set.Icc tmin tmax)))
    {u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    (huH_lim : Tendsto
      (fun k ↦ (hu_memLp k).toLp (fun t ↦ boxVelocityProj a b (v_k k t))) atTop (𝓝 u_H))
    (φ : boxEnergySpace a b) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Icc tmin tmax)) :
    Tendsto
      (fun k ↦
        ∫ t in Set.Icc tmin tmax,
          ⟪boxVelocityProj a b (v_k k t), boxVelocityProj a b φ⟫_ℝ *
            derivWithin η (Set.Icc tmin tmax) t)
      atTop
      (𝓝 (∫ t in Set.Icc tmin tmax,
        ⟪u_H t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t)) := by
  rcases ht.eq_or_lt with rfl | hlt
  · have hzero : ∀ k,
        (∫ t in Set.Icc tmin tmin,
          ⟪boxVelocityProj a b (v_k k t), boxVelocityProj a b φ⟫_ℝ *
            derivWithin η (Set.Icc tmin tmin) t) = 0 :=
      fun _ ↦ by simp
    have hrhs :
        (∫ t in Set.Icc tmin tmin,
          ⟪u_H t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmin) t) = 0 := by
      simp
    simp_rw [hzero, hrhs]
    exact tendsto_const_nhds
  · have hη'_cont : ContinuousOn (derivWithin η (Set.Icc tmin tmax)) (Set.Icc tmin tmax) :=
      ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).mp hη).2
    have hψ_mem :
        MemLp (fun t ↦ derivWithin η (Set.Icc tmin tmax) t • boxVelocityProj a b φ) 2
          (volume.restrict (Set.Icc tmin tmax)) :=
      memLp_Icc_of_continuousOn (hη'_cont.smul continuousOn_const) 2
    have hinner_eq : ∀ w : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
        ⟪w, hψ_mem.toLp (fun t ↦ derivWithin η (Set.Icc tmin tmax) t • boxVelocityProj a b φ)⟫_ℝ =
          ∫ t in Set.Icc tmin tmax,
            ⟪w t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t := by
      intro w
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ_mem.coeFn_toLp] with t ht_coe
      rw [ht_coe, inner_smul_right, mul_comm]
    have hcongr_k : ∀ k : ℕ,
        (∫ t in Set.Icc tmin tmax,
          ⟪boxVelocityProj a b (v_k k t), boxVelocityProj a b φ⟫_ℝ *
            derivWithin η (Set.Icc tmin tmax) t) =
        ⟪(hu_memLp k).toLp (fun t ↦ boxVelocityProj a b (v_k k t)),
          hψ_mem.toLp (fun t ↦ derivWithin η (Set.Icc tmin tmax) t • boxVelocityProj a b φ)⟫_ℝ := by
      intro k
      rw [hinner_eq]
      refine integral_congr_ae ?_
      filter_upwards [(hu_memLp k).coeFn_toLp] with t ht_coe
      rw [ht_coe]
    simp_rw [hcongr_k, ← hinner_eq]
    exact huH_lim.inner tendsto_const_nhds

private theorem tendsto_integral_forcing_mul
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ}
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    {φ_k : ℕ → boxEnergySpace a b} {φ : boxEnergySpace a b}
    (hφ_lim : Tendsto φ_k atTop (𝓝 φ))
    {η : ℝ → ℝ} (hη_cont : ContinuousOn η (Set.Icc tmin tmax)) :
    Tendsto
      (fun k ↦ ∫ t in Set.Icc tmin tmax, ℱ t (φ_k k) * η t)
      atTop
      (𝓝 (∫ t in Set.Icc tmin tmax, ℱ t φ * η t)) := by
  obtain ⟨hℱ_cont, hf_cont, _, hℱ_bound, _⟩ := (isAdmissibleBoxForcing_iff a b ℱ f).mp hℱ
  have hfη_int : Integrable (fun t ↦ f t * |η t|) (volume.restrict (Set.Icc tmin tmax)) :=
    (hf_cont.continuousOn.mul hη_cont.abs).integrableOn_Icc
  have hF_int : ∀ ψ : boxEnergySpace a b,
      Integrable (fun t ↦ ℱ t ψ * η t) (volume.restrict (Set.Icc tmin tmax)) := fun ψ ↦
    ((hℱ_cont.continuousOn.clm_apply continuousOn_const).mul hη_cont).integrableOn_Icc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom_lim :
      Tendsto (fun k ↦ (∫ t in Set.Icc tmin tmax, f t * |η t|) * ‖φ_k k - φ‖)
        atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim)
  refine squeeze_zero_norm (fun k ↦ ?_) hdom_lim
  rw [norm_norm, Real.norm_eq_abs, ← integral_sub (hF_int (φ_k k)) (hF_int φ)]
  have hae_le :
      ∀ᵐ t ∂volume.restrict (Set.Icc tmin tmax),
        ‖ℱ t (φ_k k) * η t - ℱ t φ * η t‖ ≤ ‖φ_k k - φ‖ * (f t * |η t|) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, ← sub_mul, ← map_sub, abs_mul]
    calc
      |ℱ t (φ_k k - φ)| * |η t|
          ≤ (f t * ‖φ_k k - φ‖) * |η t| :=
            mul_le_mul_of_nonneg_right (hℱ_bound t (φ_k k - φ)) (abs_nonneg _)
      _ = ‖φ_k k - φ‖ * (f t * |η t|) := by ring
  calc
    |∫ t in Set.Icc tmin tmax, (ℱ t (φ_k k) * η t - ℱ t φ * η t)|
        ≤ ∫ t in Set.Icc tmin tmax, ‖ℱ t (φ_k k) * η t - ℱ t φ * η t‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Icc tmin tmax, ‖φ_k k - φ‖ * (f t * |η t|) :=
          integral_mono_ae ((hF_int (φ_k k)).sub (hF_int φ)).norm
            (hfη_int.const_mul _) hae_le
    _ = (∫ t in Set.Icc tmin tmax, f t * |η t|) * ‖φ_k k - φ‖ := by
          rw [integral_const_mul, mul_comm]

private theorem forcing_integral_eq_inner_indicator
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {tmin t tmax : ℝ} (ht_le : t ≤ tmax)
    {ℱ : ℝ → StrongDual ℝ V} {r : ℝ → V}
    (hr_eq : ∀ s (w : V), ℱ s w = ⟪r s, w⟫_ℝ)
    (h_ind_mem : MemLp ((Set.Icc tmin t).indicator r) 2 (volume.restrict (Set.Icc tmin tmax)))
    (w : Lp V 2 (volume.restrict (Set.Icc tmin tmax))) :
    ⟪w, h_ind_mem.toLp ((Set.Icc tmin t).indicator r)⟫_ℝ =
      ∫ s in Set.Icc tmin t, ℱ s (w s) := by
  have hsub : Set.Icc tmin t ⊆ Set.Icc tmin tmax := Set.Icc_subset_Icc_right ht_le
  have hμ_sub :
      volume.restrict (Set.Icc tmin t) =
        (volume.restrict (Set.Icc tmin tmax)).restrict (Set.Icc tmin t) := by
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub]
  rw [L2.inner_def]
  have hae :
      (fun s ↦ ⟪w s, (h_ind_mem.toLp ((Set.Icc tmin t).indicator r)) s⟫_ℝ) =ᵐ[
        volume.restrict (Set.Icc tmin tmax)]
      (Set.Icc tmin t).indicator (fun s ↦ ℱ s (w s)) := by
    filter_upwards [h_ind_mem.coeFn_toLp] with s hs
    rw [hs]
    by_cases hst : s ∈ Set.Icc tmin t
    · rw [Set.indicator_of_mem hst, Set.indicator_of_mem hst, hr_eq s (w s), real_inner_comm]
    · rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem hst, inner_zero_right]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, ← hμ_sub]

private theorem forced_energy_inequality_abstract
    {H V 𝒢 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    {tmin t tmax : ℝ} (ht_le : t ≤ tmax)
    {u₀ : H} {J : V →L[ℝ] H} {G : V →L[ℝ] 𝒢}
    {v_k : ℕ → ℝ → V}
    (hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hu_init_lim : Tendsto (fun k ↦ J (v_k k tmin)) atTop (𝓝 u₀))
    {u_V : Lp V 2 (volume.restrict (Set.Icc tmin tmax))}
    (huV_weak : ∀ ψ : Lp V 2 (volume.restrict (Set.Icc tmin tmax)),
      Tendsto (fun k ↦ ⟪(hv_memLp k).toLp (v_k k), ψ⟫_ℝ) atTop (𝓝 ⟪u_V, ψ⟫_ℝ))
    {u_c : ℝ → H}
    (huc_weak : ∀ y : H, Tendsto (fun k ↦ ⟪J (v_k k t), y⟫_ℝ) atTop (𝓝 ⟪u_c t, y⟫_ℝ))
    {ℱ : ℝ → StrongDual ℝ V}
    (r : ℝ → V) (hr_cont : Continuous r)
    (hr_eq : ∀ s (w : V), ℱ s w = ⟪r s, w⟫_ℝ)
    (hk_energy : ∀ k : ℕ,
      ‖J (v_k k t)‖ ^ 2 +
        2 * ∫ s in Set.Icc tmin t, ‖(G.compLp ((hv_memLp k).toLp (v_k k))) s‖ ^ 2 ≤
        ‖J (v_k k tmin)‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (v_k k s)) :
    ‖u_c t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ‖(G.compLp u_V) s‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (u_V s) := by
  have hsub : Set.Icc tmin t ⊆ Set.Icc tmin tmax := Set.Icc_subset_Icc_right ht_le
  have h_ind_mem :
      MemLp ((Set.Icc tmin t).indicator r) 2 (volume.restrict (Set.Icc tmin tmax)) :=
    (memLp_Icc_of_continuousOn hr_cont.continuousOn 2).indicator measurableSet_Icc.nullMeasurableSet
  let rLp : Lp V 2 (volume.restrict (Set.Icc tmin tmax)) :=
    h_ind_mem.toLp ((Set.Icc tmin t).indicator r)
  have hinner_r : ∀ w : Lp V 2 (volume.restrict (Set.Icc tmin tmax)),
      ⟪w, rLp⟫_ℝ = ∫ s in Set.Icc tmin t, ℱ s (w s) :=
    forcing_integral_eq_inner_indicator ht_le hr_eq h_ind_mem
  have hk_forcing : ∀ k : ℕ,
      (∫ s in Set.Icc tmin t, ℱ s (v_k k s)) = ⟪(hv_memLp k).toLp (v_k k), rLp⟫_ℝ := fun k ↦ by
    rw [hinner_r]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ((hv_memLp k).coeFn_toLp)] with s hs
    rw [hs]
  have hB_lim :
      Tendsto
        (fun k ↦ ‖J (v_k k tmin)‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (v_k k s))
        atTop
        (𝓝 (‖u₀‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (u_V s))) := by
    have hB0 :
        Tendsto (fun k ↦ ‖J (v_k k tmin)‖ ^ 2 + 2 * ⟪(hv_memLp k).toLp (v_k k), rLp⟫_ℝ)
          atTop (𝓝 (‖u₀‖ ^ 2 + 2 * ⟪u_V, rLp⟫_ℝ)) :=
      (hu_init_lim.norm.pow 2).add ((huV_weak rLp).const_mul 2)
    simp_rw [← hk_forcing] at hB0
    rwa [← hinner_r u_V]
  have hweak_G :
      ∀ ψ : Lp 𝒢 2 (volume.restrict (Set.Icc tmin tmax)),
        Tendsto (fun k ↦ ⟪G.compLp ((hv_memLp k).toLp (v_k k)), ψ⟫_ℝ)
          atTop (𝓝 ⟪G.compLp u_V, ψ⟫_ℝ) := fun ψ ↦
    weak_inner_tendsto_comp (G.compLpL 2 (volume.restrict (Set.Icc tmin tmax))) huV_weak ψ
  exact norm_sq_add_two_integral_le_of_weak_tendsto ht_le huc_weak hweak_G hk_energy hB_lim

private theorem forced_energy_inequality_of_weak_limit
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ}
    {u₀ : boxVelocitySpace a b}
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    {v_k : ℕ → ℝ → boxEnergySpace a b}
    (hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hu_init_lim : Tendsto (fun k ↦ boxVelocityProj a b (v_k k tmin)) atTop (𝓝 u₀))
    {u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    (huV_weak : ∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
      Tendsto (fun k ↦ ⟪(hv_memLp k).toLp (v_k k), ψ⟫_ℝ) atTop (𝓝 ⟪u_V, ψ⟫_ℝ))
    {u_c : ℝ → boxVelocitySpace a b}
    (huc_weak : ∀ t ∈ Set.Icc tmin tmax, ∀ y : boxVelocitySpace a b,
      Tendsto (fun k ↦ ⟪boxVelocityProj a b (v_k k t), y⟫_ℝ) atTop (𝓝 ⟪u_c t, y⟫_ℝ))
    (hk_energy : ∀ k : ℕ, ∀ t ∈ Set.Icc tmin tmax,
      ‖boxVelocityProj a b (v_k k t)‖ ^ 2 +
        2 * ∫ s in Set.Icc tmin t,
          ‖((boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))) s‖ ^ 2 =
        ‖boxVelocityProj a b (v_k k tmin)‖ ^ 2 +
          2 * ∫ s in Set.Icc tmin t, ℱ s (v_k k s))
    {t : ℝ} (ht_mem : t ∈ Set.Icc tmin tmax) :
    ‖u_c t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ‖((boxGradProj a b).compLp u_V) s‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (u_V s) := by
  obtain ⟨_, _, _, _, r, hr_cont, hr_eq⟩ := (isAdmissibleBoxForcing_iff a b ℱ f).mp hℱ
  exact forced_energy_inequality_abstract ht_mem.2 hv_memLp hu_init_lim huV_weak
    (huc_weak t ht_mem) r hr_cont hr_eq (fun k ↦ le_of_eq (hk_energy k t ht_mem))

private theorem norm_compLp_boxGradProj_le_of_weak_tendsto
    (a b : Fin 2 → ℝ) {tmin tmax R : ℝ}
    {v_k : ℕ → ℝ → boxEnergySpace a b}
    (hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hG_bdd : ∀ k, ‖(boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))‖ ≤ R)
    {u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    (huV_weak : ∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
      Tendsto (fun k ↦ ⟪(hv_memLp k).toLp (v_k k), ψ⟫_ℝ) atTop (𝓝 ⟪u_V, ψ⟫_ℝ)) :
    ‖(boxGradProj a b).compLp u_V‖ ≤ R := by
  have hweak_G := weak_inner_tendsto_comp
    (E := Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
    (F := Lp (BoxL2Mat a b) 2 (volume.restrict (Set.Icc tmin tmax)))
    ((boxGradProj a b).compLpL 2 (volume.restrict (Set.Icc tmin tmax)))
    (x_k := fun k ↦ (hv_memLp k).toLp (v_k k)) (x := u_V) huV_weak
  have hself_le :
      ⟪(boxGradProj a b).compLp u_V, (boxGradProj a b).compLp u_V⟫_ℝ ≤
        R * ‖(boxGradProj a b).compLp u_V‖ := by
    refine le_of_tendsto (hweak_G ((boxGradProj a b).compLp u_V))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    calc
      ⟪(boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k)),
          (boxGradProj a b).compLp u_V⟫_ℝ
          ≤ |⟪(boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k)),
              (boxGradProj a b).compLp u_V⟫_ℝ| := le_abs_self _
      _ ≤ ‖(boxGradProj a b).compLp ((hv_memLp k).toLp (v_k k))‖ *
            ‖(boxGradProj a b).compLp u_V‖ := abs_real_inner_le_norm _ _
      _ ≤ R * ‖(boxGradProj a b).compLp u_V‖ :=
            mul_le_mul_of_nonneg_right (hG_bdd k) (norm_nonneg _)
  rw [real_inner_self_eq_norm_sq, sq] at hself_le
  by_cases hG0 : ‖(boxGradProj a b).compLp u_V‖ = 0
  · rw [hG0]; exact (norm_nonneg _).trans (hG_bdd 0)
  · exact le_of_mul_le_mul_right hself_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG0))

private theorem boxGalerkin_time_test_ibp
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    (m : ℕ) (U_m : ℝ → boxGalerkinSpace a b m)
    (hU_sol : IsVariationalSolution
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
      (fun s ↦ boxGalerkinForcing a b m (ℱ s)) tmin tmax U_m)
    (φ : boxEnergySpace a b) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Icc tmin tmax)) (hη_top : η tmax = 0) :
    -(∫ t in Set.Icc tmin tmax,
        ⟪boxVelTraj a b m U_m t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t) +
      (∫ t in Set.Icc tmin tmax,
        boxDiffusionForm a b (boxLiftTraj a b m U_m t)
          (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)) * η t) +
      (∫ t in Set.Icc tmin tmax,
        boxConvectionForm a b (boxLiftTraj a b m U_m t)
          (boxLiftTraj a b m U_m t)
          (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)) * η t) =
      ⟪boxVelTraj a b m U_m tmin, boxVelocityProj a b φ⟫_ℝ * η tmin +
        ∫ t in Set.Icc tmin tmax,
          ℱ t (boxGalerkinLift a b m (boxGalerkinTestProj a b m φ)) * η t := by
  obtain ⟨hℱ_cont, _, _, _, _⟩ := (isAdmissibleBoxForcing_iff a b ℱ f).mp hℱ
  have hℱ_m_cont :
      ContinuousOn (fun s ↦ boxGalerkinForcing a b m (ℱ s)) (Set.Icc tmin tmax) := by
    rw [Metric.continuousOn_iff]
    intro s _ ε hε
    have hL1 : 0 < ‖boxGalerkinLift a b m‖ + 1 := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hℱ_cont s
      (ε / (‖boxGalerkinLift a b m‖ + 1)) (div_pos hε hL1)
    refine ⟨δ, hδ_pos, fun t _ hts ↦ ?_⟩
    rw [dist_eq_norm]
    have hcomp : boxGalerkinForcing a b m (ℱ t) - boxGalerkinForcing a b m (ℱ s) =
        (ℱ t - ℱ s).comp (boxGalerkinLift a b m) := by ext x; rfl
    rw [hcomp]
    calc
      ‖(ℱ t - ℱ s).comp (boxGalerkinLift a b m)‖ ≤ ‖ℱ t - ℱ s‖ * ‖boxGalerkinLift a b m‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ℱ t - ℱ s‖ * (‖boxGalerkinLift a b m‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (‖boxGalerkinLift a b m‖ + 1)) * (‖boxGalerkinLift a b m‖ + 1) :=
        mul_lt_mul_of_pos_right (dist_eq_norm (ℱ t) (ℱ s) ▸ hδ t hts) hL1
      _ = ε := div_mul_cancel₀ ε hL1.ne'
  have hibp := variationalSolution_time_test_ibp ht hℱ_m_cont hU_sol
    (boxGalerkinTestProj a b m) φ hη hη_top
  have hpair : ∀ s : ℝ,
      ⟪U_m s, boxGalerkinTestProj a b m φ⟫_ℝ =
        ⟪boxVelTraj a b m U_m s, boxVelocityProj a b φ⟫_ℝ := by
    intro s
    change ⟪(U_m s : boxVelocitySpace a b),
        (boxGalerkinTestProj a b m φ : boxVelocitySpace a b)⟫_ℝ =
      ⟪boxVelocityProj a b (boxGalerkinLift a b m (U_m s)), boxVelocityProj a b φ⟫_ℝ
    rw [boxVelocityProj_boxGalerkinLift, coe_boxGalerkinTestProj_apply,
      ← inner_hilbertBasisProj_left_eq_right, hilbertBasisProj_def]
    have hx_proj :
        (hilbertBasisSubspace (boxVelocityBasis a b) (boxSpectralFinset a b) m).starProjection
          (U_m s : boxVelocitySpace a b) = (U_m s : boxVelocitySpace a b) :=
      (hilbertBasisSubspace (boxVelocityBasis a b)
        (boxSpectralFinset a b) m).starProjection_eq_self_iff.mpr (U_m s).2
    rw [hx_proj]
  simp_rw [hpair, boxGalerkinDiffusionForm_apply, boxGalerkinConvectionForm_apply,
    boxGalerkinForcing_apply] at hibp
  exact hibp

private theorem forced_weak_navier_stokes_of_galerkin_limit
    (a b : Fin 2 → ℝ) {tmin tmax C_V R : ℝ} (ht : tmin ≤ tmax)
    (u₀ : boxVelocitySpace a b)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    (U_m : ∀ m : ℕ, ℝ → boxGalerkinSpace a b m)
    (hU_sol : ∀ m : ℕ, IsVariationalSolution
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
      (fun s ↦ boxGalerkinForcing a b m (ℱ s)) tmin tmax (U_m m))
    (φ_seq : ℕ → ℕ) (hφ_mono : StrictMono φ_seq)
    (hv_memLp : ∀ k : ℕ, MemLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))) 2
      (volume.restrict (Set.Icc tmin tmax)))
    (hu_memLp : ∀ k : ℕ, MemLp (boxVelTraj a b (φ_seq k) (U_m (φ_seq k))) 2
      (volume.restrict (Set.Icc tmin tmax)))
    (hv_bdd : ∀ k : ℕ,
      ‖(hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)))‖ ≤ C_V)
    (hG_bdd : ∀ k : ℕ,
      ‖(boxGradProj a b).compLp
        ((hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))))‖ ≤ R)
    (hu_init_lim :
      Tendsto (fun k ↦ boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) tmin) atTop (𝓝 u₀))
    {u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    {u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))}
    (hJuV : (boxVelocityProj a b).compLp u_V = u_H)
    (huH_lim :
      Tendsto
        (fun k ↦ (hu_memLp k).toLp (boxVelTraj a b (φ_seq k) (U_m (φ_seq k))))
        atTop (𝓝 u_H))
    (huV_weak : ∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
      Tendsto
        (fun k ↦ ⟪(hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))), ψ⟫_ℝ)
        atTop (𝓝 ⟪u_V, ψ⟫_ℝ))
    (φ : boxEnergySpace a b) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Icc tmin tmax)) (hη_top : η tmax = 0) :
    -(∫ t in Set.Icc tmin tmax,
        ⟪u_H t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t) +
      (∫ t in Set.Icc tmin tmax,
        ⟪((boxGradProj a b).compLp u_V) t, boxGradProj a b φ⟫_ℝ * η t) +
      (∫ t in Set.Icc tmin tmax,
        boxConvectionForm a b (u_V t) (u_V t) φ * η t) =
      ⟪u₀, boxVelocityProj a b φ⟫_ℝ * η tmin +
        ∫ t in Set.Icc tmin tmax, ℱ t φ * η t := by
  let φ_k : ℕ → boxEnergySpace a b :=
    fun k ↦ boxGalerkinLift a b (φ_seq k) (boxGalerkinTestProj a b (φ_seq k) φ)
  have hφ_lim : Tendsto φ_k atTop (𝓝 φ) :=
    (tendsto_boxGalerkinLift_boxGalerkinTestProj a b φ).comp hφ_mono.tendsto_atTop
  have hJ_comp_eq : ∀ k : ℕ,
      (boxVelocityProj a b).compLp
          ((hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)))) =
        (hu_memLp k).toLp (boxVelTraj a b (φ_seq k) (U_m (φ_seq k))) := by
    intro k; apply Lp.ext
    filter_upwards [(boxVelocityProj a b).coeFn_compLp _, (hv_memLp k).coeFn_toLp,
      (hu_memLp k).coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]; rfl
  have huH_lim' :
      Tendsto
        (fun k ↦ (boxVelocityProj a b).compLp
          ((hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)))))
        atTop (𝓝 u_H) :=
    huH_lim.congr fun k ↦ (hJ_comp_eq k).symm
  have h_vel_lim := tendsto_integral_inner_vel_mul a b ht hu_memLp huH_lim φ hη
  have h_diff_lim := tendsto_integral_boxDiffusionForm_mul a b hv_memLp hG_bdd huV_weak
    hφ_lim hη.continuousOn
  have h_conv_lim := tendsto_integral_boxConvectionForm_diag_mul a b hv_memLp hv_bdd
    hJuV huH_lim' hφ_lim hη.continuousOn
  have h_forc_lim := tendsto_integral_forcing_mul a b hℱ hφ_lim hη.continuousOn
  have h_init_lim :
      Tendsto
        (fun k ↦ ⟪boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) tmin, boxVelocityProj a b φ⟫_ℝ * η tmin)
        atTop (𝓝 (⟪u₀, boxVelocityProj a b φ⟫_ℝ * η tmin)) :=
    (hu_init_lim.inner tendsto_const_nhds).mul_const (η tmin)
  have h_lhs_lim := (h_vel_lim.neg.add h_diff_lim).add h_conv_lim
  have h_rhs_lim := h_init_lim.add h_forc_lim
  have h_eq_fn :
      (fun k ↦
        -(∫ t in Set.Icc tmin tmax,
            ⟪boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) t, boxVelocityProj a b φ⟫_ℝ *
              derivWithin η (Set.Icc tmin tmax) t) +
          (∫ t in Set.Icc tmin tmax,
            boxDiffusionForm a b (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)) t) (φ_k k) * η t) +
          (∫ t in Set.Icc tmin tmax,
            boxConvectionForm a b (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)) t)
              (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)) t) (φ_k k) * η t)) =
      fun k ↦
        ⟪boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) tmin, boxVelocityProj a b φ⟫_ℝ * η tmin +
          ∫ t in Set.Icc tmin tmax, ℱ t (φ_k k) * η t :=
    funext fun k ↦ boxGalerkin_time_test_ibp a b ht hℱ (φ_seq k) (U_m (φ_seq k))
      (hU_sol (φ_seq k)) φ hη hη_top
  exact tendsto_nhds_unique (h_lhs_lim.congr fun k ↦ congrFun h_eq_fn k) h_rhs_lim

private theorem norm_grad_compLp_le_of_diss
    (a b : Fin 2 → ℝ) {tmin tmax R : ℝ} (hR_nn : 0 ≤ R)
    {m : ℕ} (U : ℝ → boxGalerkinSpace a b m)
    (hv_memLp : MemLp (boxLiftTraj a b m U) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hU_diss : ∫ t in Set.Icc tmin tmax,
      boxDiffusionForm a b (boxGalerkinLift a b m (U t)) (boxGalerkinLift a b m (U t)) ≤ R ^ 2) :
    ‖(boxGradProj a b).compLp (hv_memLp.toLp (boxLiftTraj a b m U))‖ ≤ R := by
  have hsq : ‖(boxGradProj a b).compLp (hv_memLp.toLp (boxLiftTraj a b m U))‖ ^ 2 ≤ R ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae :
        (fun t ↦
          ⟪((boxGradProj a b).compLp (hv_memLp.toLp (boxLiftTraj a b m U))) t,
            ((boxGradProj a b).compLp (hv_memLp.toLp (boxLiftTraj a b m U))) t⟫_ℝ) =ᵐ[
          volume.restrict (Set.Icc tmin tmax)]
        fun t ↦
          boxDiffusionForm a b (boxGalerkinLift a b m (U t)) (boxGalerkinLift a b m (U t)) := by
      filter_upwards [(boxGradProj a b).coeFn_compLp _, hv_memLp.coeFn_toLp] with t hG hv
      rw [hG, hv, boxDiffusionForm_apply]; rfl
    rw [integral_congr_ae hae]
    exact hU_diss
  exact le_of_sq_le_sq hsq hR_nn

private theorem energy_eq_compLp_grad
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ}
    {m : ℕ} (U : ℝ → boxGalerkinSpace a b m)
    (hv_memLp : MemLp (boxLiftTraj a b m U) 2 (volume.restrict (Set.Icc tmin tmax)))
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)}
    (hU_energy : ∀ t ∈ Set.Icc tmin tmax,
      ‖U t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t,
        boxDiffusionForm a b (boxGalerkinLift a b m (U s)) (boxGalerkinLift a b m (U s)) =
        ‖U tmin‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (boxGalerkinLift a b m (U s)))
    {t : ℝ} (ht_mem : t ∈ Set.Icc tmin tmax) :
    ‖boxVelTraj a b m U t‖ ^ 2 +
      2 * ∫ s in Set.Icc tmin t,
        ‖((boxGradProj a b).compLp (hv_memLp.toLp (boxLiftTraj a b m U))) s‖ ^ 2 =
      ‖boxVelTraj a b m U tmin‖ ^ 2 +
        2 * ∫ s in Set.Icc tmin t, ℱ s (boxLiftTraj a b m U s) := by
  have hgrad_int :
      (∫ s in Set.Icc tmin t,
        ‖((boxGradProj a b).compLp (hv_memLp.toLp (boxLiftTraj a b m U))) s‖ ^ 2) =
      ∫ s in Set.Icc tmin t,
        boxDiffusionForm a b (boxGalerkinLift a b m (U s)) (boxGalerkinLift a b m (U s)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht_mem.2)
        ((boxGradProj a b).coeFn_compLp _),
      ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht_mem.2)
        hv_memLp.coeFn_toLp] with s hG hv
    rw [hG, hv, boxDiffusionForm_self]; rfl
  rw [norm_boxVelTraj_eq, norm_boxVelTraj_eq, hgrad_int]
  exact hU_energy t ht_mem

private theorem unitSquare_uH_ne_zero
    {u₀ : boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)} (hu₀_ne : u₀ ≠ 0)
    {u_H : Lp (boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1))}
    {u_c : ℝ → boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)}
    (huc_ae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), u_c t = u_H t)
    (huc_cont : ContinuousOn (fun t ↦ ⟪u_c t, u₀⟫_ℝ) (Set.Icc (0 : ℝ) 1))
    (huc_init : u_c 0 = u₀) :
    u_H ≠ 0 := by
  intro huH0
  have hae_zero : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ⟪u_c t, u₀⟫_ℝ = 0 := by
    filter_upwards [huc_ae, Lp.coeFn_zero
      (boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1))] with t htc ht0
    rw [htc, huH0, ht0, Pi.zero_apply, inner_zero_left]
  have h0_val : ⟪u_c 0, u₀⟫_ℝ = 0 := by
    by_contra hne0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (huc_cont 0 ⟨le_rfl, zero_le_one⟩) (|⟪u_c 0, u₀⟫_ℝ| / 2) (by positivity)
    let r : ℝ := min 1 (δ / 2)
    have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hδ_pos)
    have hsub : Set.Icc (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc_right (min_le_left 1 (δ / 2))
    have hae_sub : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) r), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_zero,
        ae_restrict_mem measurableSet_Icc] with t ht0 ht_mem
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_mem.1]
        exact lt_of_le_of_lt (ht_mem.2.trans (min_le_right 1 (δ / 2))) (half_lt_self hδ_pos)
      have hval := hδ (hsub ht_mem) hdist
      rw [ht0, dist_zero_left, Real.norm_eq_abs] at hval
      linarith [abs_nonneg (⟪u_c 0, u₀⟫_ℝ)]
    have hnull : volume (Set.Icc (0 : ℝ) r) = 0 := by
      rw [ae_iff] at hae_sub
      have hset : {t : ℝ | ¬False} = Set.univ := by ext t; simp
      rw [hset, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hae_sub
      exact hae_sub
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hnull
    linarith
  rw [huc_init, inner_self_eq_zero] at h0_val
  exact hu₀_ne h0_val

private theorem boxLiftLp_toLp_eq
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (m : ℕ)
    (U : ℝ → boxGalerkinSpace a b m)
    (hU_cont : ContinuousOn U (Set.Icc tmin tmax))
    (hv_memLp : MemLp (boxLiftTraj a b m U) 2 (volume.restrict (Set.Icc tmin tmax))) :
    hv_memLp.toLp (boxLiftTraj a b m U) =
      boxGalerkinLiftLp a b tmin tmax m U hU_cont := by
  apply Lp.ext
  filter_upwards [hv_memLp.coeFn_toLp,
    coeFn_boxGalerkinLiftLp a b tmin tmax m U hU_cont] with t h1 h2
  rw [h1, h2]; rfl

private theorem boxVelLp_toLp_eq
    (a b : Fin 2 → ℝ) (tmin tmax : ℝ) (m : ℕ)
    (U : ℝ → boxGalerkinSpace a b m)
    (hU_cont : ContinuousOn U (Set.Icc tmin tmax))
    (hu_memLp : MemLp (boxVelTraj a b m U) 2 (volume.restrict (Set.Icc tmin tmax))) :
    hu_memLp.toLp (boxVelTraj a b m U) =
      boxGalerkinVelLp a b tmin tmax m U hU_cont := by
  apply Lp.ext
  filter_upwards [hu_memLp.coeFn_toLp,
    coeFn_boxGalerkinVelLp a b tmin tmax m U hU_cont] with t h1 h2
  rw [h1, h2]; rfl

private theorem tendsto_boxVelTraj_init
    (a b : Fin 2 → ℝ) (tmin : ℝ) (u₀ : boxVelocitySpace a b)
    (U_m : ∀ m : ℕ, ℝ → boxGalerkinSpace a b m)
    (hU_init : ∀ m : ℕ,
      U_m m tmin = hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀)
    {φ_seq : ℕ → ℕ} (hφ_mono : StrictMono φ_seq) :
    Tendsto (fun k ↦ boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) tmin) atTop (𝓝 u₀) := by
  have heq : (fun k ↦ boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) tmin) =
      fun k ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) (φ_seq k) u₀ := by
    ext k
    rw [boxVelTraj, boxLiftTraj, boxVelocityProj_boxGalerkinLift, hU_init (φ_seq k),
      coe_hilbertBasisProjOnto_apply]
  rw [heq]
  exact (tendsto_hilbertBasisProj_boxVelocityBasis a b u₀).comp hφ_mono.tendsto_atTop

end LerayHopfPassage

/-! ### 2. Forced and Unforced Rectangular Leray--Hopf Theorems (Theorems 2.3 & 2.2) -/

section MainRectangleLerayHopf

private theorem exists_forced_box_leray_hopf_aux
    (a b : Fin 2 → ℝ) {tmin tmax R : ℝ} (ht : tmin ≤ tmax) (hR_nn : 0 ≤ R)
    (u₀ : boxVelocitySpace a b)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f)
    (U_m : ∀ m : ℕ, ℝ → boxGalerkinSpace a b m)
    (hU_cont : ∀ m : ℕ, ContinuousOn (U_m m) (Set.Icc tmin tmax))
    (φ_seq : ℕ → ℕ)
    (u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
    (u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
    (hU_init : ∀ m : ℕ,
      U_m m tmin = hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m u₀)
    (hU_sol : ∀ m : ℕ, IsVariationalSolution
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m (boxConvectionForm a b))
      (fun s ↦ boxGalerkinForcing a b m (ℱ s)) tmin tmax (U_m m))
    (hU_norm : ∀ m : ℕ, ∀ t ∈ Set.Icc tmin tmax, ‖U_m m t‖ ≤ R)
    (hU_diss : ∀ m : ℕ, ∫ t in Set.Icc tmin tmax,
      boxDiffusionForm a b (boxGalerkinLift a b m (U_m m t))
        (boxGalerkinLift a b m (U_m m t)) ≤ R ^ 2)
    (hU_vnorm : ∀ m : ℕ,
      ‖boxGalerkinLiftLp a b tmin tmax m (U_m m) (hU_cont m)‖ ≤
        Real.sqrt (1 + (tmax - tmin)) * R)
    (hU_energy : ∀ m : ℕ, ∀ t ∈ Set.Icc tmin tmax,
      ‖U_m m t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t,
        boxDiffusionForm a b (boxGalerkinLift a b m (U_m m s))
          (boxGalerkinLift a b m (U_m m s)) =
        ‖U_m m tmin‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t,
          ℱ s (boxGalerkinLift a b m (U_m m s)))
    (hφ_mono : StrictMono φ_seq)
    (huH_lim : Tendsto
      (fun k ↦ boxGalerkinVelLp a b tmin tmax (φ_seq k) (U_m (φ_seq k)) (hU_cont (φ_seq k)))
      atTop (𝓝 u_H))
    (huV_weak : ∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
      Tendsto
        (fun k ↦ ⟪boxGalerkinLiftLp a b tmin tmax (φ_seq k) (U_m (φ_seq k))
          (hU_cont (φ_seq k)), ψ⟫_ℝ)
        atTop (𝓝 ⟪u_V, ψ⟫_ℝ))
    (hJuV : (boxVelocityProj a b).compLp u_V = u_H)
    (huV_norm : ‖u_V‖ ≤ Real.sqrt (1 + (tmax - tmin)) * R)
    (hw_proj : ∀ m : ℕ, ∃ w_m : ℝ → boxVelocitySpace a b,
      TendstoUniformlyOn
        (fun k t ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
          (boxVelocityProj a b (boxGalerkinLift a b (φ_seq k) (U_m (φ_seq k) t))))
        w_m atTop (Set.Icc tmin tmax)) :
    ∃ u_c : ℝ → boxVelocitySpace a b,
      (boxVelocityProj a b).compLp u_V = u_H ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc tmin tmax), u_c t = u_H t) ∧
      MemLp u_H ⊤ (volume.restrict (Set.Icc tmin tmax)) ∧
      eLpNorm u_H ⊤ (volume.restrict (Set.Icc tmin tmax)) ≤ ENNReal.ofReal R ∧
      ‖(boxGradProj a b).compLp u_V‖ ≤ R ∧
      ‖u_V‖ ≤ Real.sqrt (1 + (tmax - tmin)) * R ∧
      (∀ y : boxVelocitySpace a b,
        ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (Set.Icc tmin tmax)) ∧
      u_c tmin = u₀ ∧
      (∀ t ∈ Set.Icc tmin tmax, ‖u_c t‖ ≤ R) ∧
      (∀ t ∈ Set.Icc tmin tmax,
        ‖u_c t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ‖((boxGradProj a b).compLp u_V) s‖ ^ 2 ≤
          ‖u₀‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (u_V s)) ∧
      ∀ (φ : boxEnergySpace a b) {η : ℝ → ℝ},
        ContDiffOn ℝ 1 η (Set.Icc tmin tmax) → η tmax = 0 →
        -(∫ t in Set.Icc tmin tmax,
            ⟪u_H t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t) +
          (∫ t in Set.Icc tmin tmax,
            ⟪((boxGradProj a b).compLp u_V) t, boxGradProj a b φ⟫_ℝ * η t) +
          (∫ t in Set.Icc tmin tmax,
            boxConvectionForm a b (u_V t) (u_V t) φ * η t) =
          ⟪u₀, boxVelocityProj a b φ⟫_ℝ * η tmin +
            ∫ t in Set.Icc tmin tmax, ℱ t φ * η t := by
  have hv_memLp : ∀ k : ℕ, MemLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))) 2
      (volume.restrict (Set.Icc tmin tmax)) := fun k ↦
    memLp_boxGalerkinLift a b (boxGalerkinLift a b (φ_seq k)) (U_m (φ_seq k)) (hU_cont (φ_seq k))
  have hv_toLp_eq : ∀ k : ℕ,
      (hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))) =
        boxGalerkinLiftLp a b tmin tmax (φ_seq k) (U_m (φ_seq k)) (hU_cont (φ_seq k)) := fun k ↦
    boxLiftLp_toLp_eq a b tmin tmax (φ_seq k) (U_m (φ_seq k)) (hU_cont (φ_seq k)) (hv_memLp k)
  have huV_weak_traj :
      ∀ ψ : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)),
        Tendsto
          (fun k ↦ ⟪(hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))), ψ⟫_ℝ)
          atTop (𝓝 ⟪u_V, ψ⟫_ℝ) := fun ψ ↦
    (huV_weak ψ).congr fun k ↦ congrArg (fun x ↦ ⟪x, ψ⟫_ℝ) (hv_toLp_eq k).symm
  have hu_cont : ∀ k : ℕ,
      ContinuousOn (boxVelTraj a b (φ_seq k) (U_m (φ_seq k))) (Set.Icc tmin tmax) := fun k ↦
    (boxVelocityProj a b).continuous.comp_continuousOn
      ((boxGalerkinLift a b (φ_seq k)).continuous.comp_continuousOn (hU_cont (φ_seq k)))
  have hu_memLp_vol : ∀ k : ℕ,
      MemLp (boxVelTraj a b (φ_seq k) (U_m (φ_seq k))) 2 (volume.restrict (Set.Icc tmin tmax)) :=
    fun k ↦ memLp_Icc_of_continuousOn (hu_cont k) 2
  have hu_bdd : ∀ k : ℕ, ∀ t ∈ Set.Icc tmin tmax,
      ‖boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) t‖ ≤ R := fun k t ht_mem ↦ by
    rw [norm_boxVelTraj_eq]; exact hU_norm (φ_seq k) t ht_mem
  have hu_init_lim :
      Tendsto (fun k ↦ boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) tmin) atTop (𝓝 u₀) :=
    tendsto_boxVelTraj_init a b tmin u₀ U_m hU_init hφ_mono
  have hu_toLp_eq : ∀ k : ℕ,
      (hu_memLp_vol k).toLp (boxVelTraj a b (φ_seq k) (U_m (φ_seq k))) =
        boxGalerkinVelLp a b tmin tmax (φ_seq k) (U_m (φ_seq k)) (hU_cont (φ_seq k)) := fun k ↦
    boxVelLp_toLp_eq a b tmin tmax (φ_seq k) (U_m (φ_seq k)) (hU_cont (φ_seq k)) (hu_memLp_vol k)
  have huH_lim_traj :
      Tendsto
        (fun k ↦ (hu_memLp_vol k).toLp (boxVelTraj a b (φ_seq k) (U_m (φ_seq k))))
        atTop (𝓝 u_H) :=
    huH_lim.congr fun k ↦ (hu_toLp_eq k).symm
  have hrep := exists_weaklyContinuous_representative_of_uniform_proj ht hR_nn
    (boxVelocityBasis a b) (boxSpectralFinset_mono a b) (iUnion_boxSpectralFinset a b)
    hu_cont hu_bdd hu_memLp_vol huH_lim_traj hw_proj
  rcases hrep with ⟨u_c, huc_weak, _, huc_cont, huc_bdd, huc_ae, huc_init, huH_top, huH_memLp_top⟩
  have hG_bdd : ∀ k : ℕ,
      ‖(boxGradProj a b).compLp
        ((hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))))‖ ≤ R := fun k ↦
    norm_grad_compLp_le_of_diss a b hR_nn (U_m (φ_seq k)) (hv_memLp k) (hU_diss (φ_seq k))
  have hGuV_norm : ‖(boxGradProj a b).compLp u_V‖ ≤ R :=
    norm_compLp_boxGradProj_le_of_weak_tendsto a b hv_memLp hG_bdd huV_weak_traj
  have hk_energy : ∀ k : ℕ, ∀ t ∈ Set.Icc tmin tmax,
      ‖boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) t‖ ^ 2 +
        2 * ∫ s in Set.Icc tmin t,
          ‖((boxGradProj a b).compLp
            ((hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k))))) s‖ ^ 2 =
        ‖boxVelTraj a b (φ_seq k) (U_m (φ_seq k)) tmin‖ ^ 2 +
          2 * ∫ s in Set.Icc tmin t, ℱ s (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)) s) :=
    fun k _ ht_mem ↦
      energy_eq_compLp_grad a b (U_m (φ_seq k)) (hv_memLp k) (hU_energy (φ_seq k)) ht_mem
  have hv_bdd : ∀ k : ℕ,
      ‖(hv_memLp k).toLp (boxLiftTraj a b (φ_seq k) (U_m (φ_seq k)))‖ ≤
        Real.sqrt (1 + (tmax - tmin)) * R := fun k ↦
    (congrArg norm (hv_toLp_eq k)).trans_le (hU_vnorm (φ_seq k))
  have hforced_en : ∀ t ∈ Set.Icc tmin tmax,
      ‖u_c t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ‖((boxGradProj a b).compLp u_V) s‖ ^ 2 ≤
        ‖u₀‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (u_V s) := fun t ht_mem ↦
    forced_energy_inequality_of_weak_limit a b hℱ hv_memLp hu_init_lim
      huV_weak_traj huc_weak hk_energy ht_mem
  have hforced_wk : ∀ (φ : boxEnergySpace a b) {η : ℝ → ℝ},
      ContDiffOn ℝ 1 η (Set.Icc tmin tmax) → η tmax = 0 →
      -(∫ t in Set.Icc tmin tmax,
          ⟪u_H t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t) +
        (∫ t in Set.Icc tmin tmax,
          ⟪((boxGradProj a b).compLp u_V) t, boxGradProj a b φ⟫_ℝ * η t) +
        (∫ t in Set.Icc tmin tmax,
          boxConvectionForm a b (u_V t) (u_V t) φ * η t) =
        ⟪u₀, boxVelocityProj a b φ⟫_ℝ * η tmin +
          ∫ t in Set.Icc tmin tmax, ℱ t φ * η t := fun φ η hη hη_top ↦
    forced_weak_navier_stokes_of_galerkin_limit a b ht u₀ hℱ U_m hU_sol φ_seq
      hφ_mono hv_memLp hu_memLp_vol hv_bdd hG_bdd hu_init_lim hJuV huH_lim_traj huV_weak_traj
      φ hη hη_top
  exact ⟨u_c, hJuV, huc_ae, huH_memLp_top, huH_top, hGuV_norm, huV_norm,
    huc_cont, huc_init u₀ hu_init_lim, huc_bdd, hforced_en, hforced_wk⟩

private theorem zero_forcing_energy_cancel'
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {tmin t tmax : ℝ} {lhs rhs : ℝ}
    {u_V : Lp V 2 (volume.restrict (Set.Icc tmin tmax))}
    (ht : lhs ≤ rhs + 2 * ∫ s in Set.Icc tmin t, (0 : ℝ → StrongDual ℝ V) s (u_V s)) :
    lhs ≤ rhs := by
  have h0 : (∫ s in Set.Icc tmin t, (0 : ℝ → StrongDual ℝ V) s (u_V s)) = 0 := by
    have hz : (fun s ↦ (0 : ℝ → StrongDual ℝ V) s (u_V s)) = fun _ ↦ 0 := rfl
    rw [hz, integral_zero]
  linarith

private theorem zero_forcing_weak_cancel
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {tmin tmax : ℝ} {lhs rhs : ℝ} (φ : V) (η : ℝ → ℝ)
    (hw : lhs = rhs + ∫ t in Set.Icc tmin tmax, (0 : ℝ → StrongDual ℝ V) t φ * η t) :
    lhs = rhs := by
  have h0 : (∫ t in Set.Icc tmin tmax, (0 : ℝ → StrongDual ℝ V) t φ * η t) = 0 := by
    have hz : (fun t ↦ (0 : ℝ → StrongDual ℝ V) t φ * η t) = fun _ ↦ 0 := by
      ext t; exact zero_mul (η t)
    rw [hz, integral_zero]
  linarith

/-- Theorem 2.3 (`thm:forced-leray-hopf`, `eq:forced-energy-inequality`, `eq:forced-weak-equation`):
for every rectangle $Q = [a_1, b_1] \times [a_2, b_2] \subset \mathbb{R}^2$, compact time interval
$I = [t_{\min}, t_{\max}]$ ($t_{\min} \le t_{\max}$), initial datum $u_0 \in H_Q$, and admissible
forcing $\mathcal{F}$ with control function $f$, putting
$R = \bigl(\|u_0\|_{H_Q}^2 + (1 + C_Q^2)\int_I f(t)^2\,dt\bigr)^{1/2}$, there exist
$u_H \in L^2(I; H_Q)$, $u_V \in L^2(I; V_Q)$, and $u_c : \mathbb{R} \to H_Q$ such that:
- $J_Q u_V = u_H$ in $L^2(I; H_Q)$ and $u_c(t) = u_H(t)$ for almost every $t \in I$;
- $u_H \in L^\infty(I; H_Q)$ with $\|u_H\|_{L^\infty(I; H_Q)} \le R$,
  $\|G_Q u_V\|_{L^2(I; L^2(Q))} \le R$, and $\|u_V\|_{L^2(I; V_Q)} \le \sqrt{1 + |I|}\,R$;
- $t \mapsto \langle u_c(t), y \rangle_{H_Q}$ is continuous on $I$ for every $y \in H_Q$,
  $u_c(t_{\min}) = u_0$, and $\|u_c(t)\|_{H_Q} \le R$ for all $t \in I$;
- the forced energy inequality
  $\|u_c(t)\|_{H_Q}^2 + 2 \int_{t_{\min}}^t \|(G_Q u_V)(s)\|_{L^2(Q)}^2\,ds \le
  \|u_0\|_{H_Q}^2 + 2 \int_{t_{\min}}^t \mathcal{F}(s)(u_V(s))\,ds$ holds for every $t \in I$;
- the forced weak Navier--Stokes equation holds for every $\phi \in V_Q$ and every
  $\eta \in C^1(I)$ with $\eta(t_{\max}) = 0$. -/
theorem exists_forced_box_leray_hopf
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    (u₀ : boxVelocitySpace a b)
    {ℱ : ℝ → StrongDual ℝ (boxEnergySpace a b)} {f : ℝ → ℝ}
    (hℱ : IsAdmissibleBoxForcing a b ℱ f) :
    let R := boxForcedGalerkinRadius a b tmin tmax u₀ f
    ∃ (u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (u_c : ℝ → boxVelocitySpace a b),
      (boxVelocityProj a b).compLp u_V = u_H ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc tmin tmax), u_c t = u_H t) ∧
      MemLp u_H ⊤ (volume.restrict (Set.Icc tmin tmax)) ∧
      eLpNorm u_H ⊤ (volume.restrict (Set.Icc tmin tmax)) ≤ ENNReal.ofReal R ∧
      ‖(boxGradProj a b).compLp u_V‖ ≤ R ∧
      ‖u_V‖ ≤ Real.sqrt (1 + (tmax - tmin)) * R ∧
      (∀ y : boxVelocitySpace a b,
        ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (Set.Icc tmin tmax)) ∧
      u_c tmin = u₀ ∧
      (∀ t ∈ Set.Icc tmin tmax, ‖u_c t‖ ≤ R) ∧
      (∀ t ∈ Set.Icc tmin tmax,
        ‖u_c t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ‖((boxGradProj a b).compLp u_V) s‖ ^ 2 ≤
          ‖u₀‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ℱ s (u_V s)) ∧
      ∀ (φ : boxEnergySpace a b) {η : ℝ → ℝ},
        ContDiffOn ℝ 1 η (Set.Icc tmin tmax) → η tmax = 0 →
        -(∫ t in Set.Icc tmin tmax,
            ⟪u_H t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t) +
          (∫ t in Set.Icc tmin tmax,
            ⟪((boxGradProj a b).compLp u_V) t, boxGradProj a b φ⟫_ℝ * η t) +
          (∫ t in Set.Icc tmin tmax,
            boxConvectionForm a b (u_V t) (u_V t) φ * η t) =
          ⟪u₀, boxVelocityProj a b φ⟫_ℝ * η tmin +
            ∫ t in Set.Icc tmin tmax, ℱ t φ * η t := by
  intro R
  have hex := exists_forced_boxSpectralGalerkin_family a b ht u₀ hℱ
  rcases hex with ⟨U_m, hU_cont, φ_seq, u_H, u_V, hU_init, hU_sol, hU_norm, hU_diss, hU_vnorm,
    hU_energy, hφ_mono, huH_lim, huV_weak, hJuV, huV_norm, hw_proj⟩
  have haux := exists_forced_box_leray_hopf_aux a b ht
    (boxForcedGalerkinRadius_nonneg a b tmin tmax u₀ f) u₀ hℱ U_m hU_cont φ_seq u_H u_V
    hU_init hU_sol hU_norm hU_diss hU_vnorm hU_energy hφ_mono huH_lim huV_weak hJuV huV_norm hw_proj
  rcases haux with ⟨u_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨u_H, u_V, u_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Theorem 2.2 (`thm:box-energy-weak-limit`):
for every rectangle $Q = [a_1, b_1] \times [a_2, b_2] \subset \mathbb{R}^2$, compact time interval
$I = [t_{\min}, t_{\max}]$ ($t_{\min} \le t_{\max}$), and initial datum $u_0 \in H_Q$, there exist
$u_H \in L^2(I; H_Q)$, $u_V \in L^2(I; V_Q)$, and $u_c : \mathbb{R} \to H_Q$ satisfying the
unforced Leray--Hopf energy inequality and weak Navier--Stokes formulation with radius
$R_I(u_0) = \sqrt{1 + |I|}\,\|u_0\|_{H_Q}$. -/
theorem exists_unforced_box_leray_hopf
    (a b : Fin 2 → ℝ) {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    (u₀ : boxVelocitySpace a b) :
    ∃ (u_H : Lp (boxVelocitySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (u_V : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax)))
      (u_c : ℝ → boxVelocitySpace a b),
      (boxVelocityProj a b).compLp u_V = u_H ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc tmin tmax), u_c t = u_H t) ∧
      MemLp u_H ⊤ (volume.restrict (Set.Icc tmin tmax)) ∧
      eLpNorm u_H ⊤ (volume.restrict (Set.Icc tmin tmax)) ≤ ENNReal.ofReal ‖u₀‖ ∧
      ‖(boxGradProj a b).compLp u_V‖ ≤ ‖u₀‖ ∧
      ‖u_V‖ ≤ Real.sqrt (1 + (tmax - tmin)) * ‖u₀‖ ∧
      (∀ y : boxVelocitySpace a b,
        ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (Set.Icc tmin tmax)) ∧
      u_c tmin = u₀ ∧
      (∀ t ∈ Set.Icc tmin tmax, ‖u_c t‖ ≤ ‖u₀‖) ∧
      (∀ t ∈ Set.Icc tmin tmax,
        ‖u_c t‖ ^ 2 + 2 * ∫ s in Set.Icc tmin t, ‖((boxGradProj a b).compLp u_V) s‖ ^ 2 ≤
          ‖u₀‖ ^ 2) ∧
      ∀ (φ : boxEnergySpace a b) {η : ℝ → ℝ},
        ContDiffOn ℝ 1 η (Set.Icc tmin tmax) → η tmax = 0 →
        -(∫ t in Set.Icc tmin tmax,
            ⟪u_H t, boxVelocityProj a b φ⟫_ℝ * derivWithin η (Set.Icc tmin tmax) t) +
          (∫ t in Set.Icc tmin tmax,
            ⟪((boxGradProj a b).compLp u_V) t, boxGradProj a b φ⟫_ℝ * η t) +
          (∫ t in Set.Icc tmin tmax,
            boxConvectionForm a b (u_V t) (u_V t) φ * η t) =
          ⟪u₀, boxVelocityProj a b φ⟫_ℝ * η tmin := by
  have hforced := exists_forced_box_leray_hopf a b ht u₀ (isAdmissibleBoxForcing_zero a b)
  rcases hforced with ⟨u_H, u_V, u_c, hJuV, huc_ae, huH_memLp_top, huH_top, hGuV_norm, huV_norm,
    huc_cont, huc_init, huc_bdd, henergy, hweak⟩
  rw [boxForcedGalerkinRadius_zero_forcing] at huH_top hGuV_norm huV_norm huc_bdd
  exact ⟨u_H, u_V, u_c, hJuV, huc_ae, huH_memLp_top, huH_top, hGuV_norm, huV_norm,
    huc_cont, huc_init, huc_bdd,
    fun t ht_mem ↦ zero_forcing_energy_cancel' (henergy t ht_mem),
    fun φ η hη hη_top ↦ zero_forcing_weak_cancel φ η (hweak φ hη hη_top)⟩

/-- Non-vacuity witness on the unit square $Q = [0, 1]^2$ and time interval $I = [0, 1]$:
there exist a nonzero initial solenoidal velocity $u_0 \in H_Q$, a nonzero admissible dual forcing
$\mathcal{F} : \mathbb{R} \to V_Q'$ with control function $f$, and a forced Leray--Hopf solution
$(u_H, u_V, u_c)$ satisfying Theorem 2.3 (`thm:forced-leray-hopf`) with $u_c(0) = u_0 \ne 0$ and
$u_H \ne 0$. -/
theorem exists_nonzero_unitSquare_forced_box_leray_hopf :
    ∃ (u₀ : boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1))
      (ℱ : ℝ → StrongDual ℝ (boxEnergySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)))
      (f : ℝ → ℝ)
      (u_H : Lp (boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)) 2
        (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (u_V : Lp (boxEnergySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)) 2
        (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (u_c : ℝ → boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)),
      u₀ ≠ 0 ∧
      ℱ ≠ 0 ∧
      IsAdmissibleBoxForcing (0 : Fin 2 → ℝ) (fun _ ↦ 1) ℱ f ∧
      (boxVelocityProj (0 : Fin 2 → ℝ) (fun _ ↦ 1)).compLp u_V = u_H ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), u_c t = u_H t) ∧
      u_c 0 = u₀ ∧
      u_H ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖u_c t‖ ^ 2 +
            2 * ∫ s in Set.Icc (0 : ℝ) t,
              ‖((boxGradProj (0 : Fin 2 → ℝ) (fun _ ↦ 1)).compLp u_V) s‖ ^ 2 ≤
          ‖u₀‖ ^ 2 + 2 * ∫ s in Set.Icc (0 : ℝ) t, ℱ s (u_V s)) ∧
      ∀ (φ : boxEnergySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)) {η : ℝ → ℝ},
        ContDiffOn ℝ 1 η (Set.Icc (0 : ℝ) 1) → η 1 = 0 →
        -(∫ t in Set.Icc (0 : ℝ) 1,
            ⟪u_H t, boxVelocityProj (0 : Fin 2 → ℝ) (fun _ ↦ 1) φ⟫_ℝ *
              derivWithin η (Set.Icc (0 : ℝ) 1) t) +
          (∫ t in Set.Icc (0 : ℝ) 1,
            ⟪((boxGradProj (0 : Fin 2 → ℝ) (fun _ ↦ 1)).compLp u_V) t,
              boxGradProj (0 : Fin 2 → ℝ) (fun _ ↦ 1) φ⟫_ℝ * η t) +
          (∫ t in Set.Icc (0 : ℝ) 1,
            boxConvectionForm (0 : Fin 2 → ℝ) (fun _ ↦ 1) (u_V t) (u_V t) φ * η t) =
          ⟪u₀, boxVelocityProj (0 : Fin 2 → ℝ) (fun _ ↦ 1) φ⟫_ℝ * η 0 +
            ∫ t in Set.Icc (0 : ℝ) 1, ℱ t φ * η t := by
  have hv₀ := exists_ne_zero_boxEnergySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1) fun _ ↦ zero_lt_one
  rcases hv₀ with ⟨v₀, hv₀_ne, hu₀_ne, _⟩
  let u₀ : boxVelocitySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1) :=
    boxVelocityProj (0 : Fin 2 → ℝ) (fun _ ↦ 1) v₀
  let ℱ : ℝ → StrongDual ℝ (boxEnergySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)) :=
    fun _ ↦ InnerProductSpace.toDual ℝ (boxEnergySpace (0 : Fin 2 → ℝ) (fun _ ↦ 1)) v₀
  let f : ℝ → ℝ := fun _ ↦ ‖v₀‖
  have hℱ_adm : IsAdmissibleBoxForcing (0 : Fin 2 → ℝ) (fun _ ↦ 1) ℱ f :=
    isAdmissibleBoxForcing_of_continuous (0 : Fin 2 → ℝ) (fun _ ↦ 1) continuous_const
  have hℱ_ne : ℱ ≠ 0 := by
    intro h0
    have hval : ℱ 0 v₀ = 0 := by rw [h0]; rfl
    change ⟪v₀, v₀⟫_ℝ = 0 at hval
    exact hv₀_ne (inner_self_eq_zero.mp hval)
  have hsol := exists_forced_box_leray_hopf (0 : Fin 2 → ℝ) (fun _ ↦ 1) zero_le_one u₀ hℱ_adm
  rcases hsol with ⟨u_H, u_V, u_c, hJuV, huc_ae, _, _, _, _, huc_cont, huc_init, _, henergy, hweak⟩
  have huH_ne : u_H ≠ 0 := unitSquare_uH_ne_zero hu₀_ne huc_ae (huc_cont u₀) huc_init
  exact ⟨u₀, ℱ, f, u_H, u_V, u_c, hu₀_ne, hℱ_ne, hℱ_adm, hJuV, huc_ae, huc_init,
    huH_ne, henergy, hweak⟩

end MainRectangleLerayHopf

end Papers.arxiv_2609_33033

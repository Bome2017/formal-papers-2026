module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19559.CellMomentBounds
public import Papers.arxiv_2603_19559.CompandingQuantizer
public import Papers.arxiv_2603_19559.TailAndMixedLimits
public import Papers.arxiv_2603_19559.VarianceDecomposition

/-!
# Bivariate Mixed-Cell and Asymmetric Remainder Limits

This module formalizes the bivariate mixed-cell rectangle limit from Appendix A.4 of
`arXiv:2603.19559v1` together with the asymmetric mixed-term remainder limits under standard
Lean axioms:

- `Papers.«arxiv-2603.19559».lem_mixed_cell_tendsto`: for any `ContDiff ℝ 2` weight `φ` with
  `|φ| / (λ_X λ_Y) ∈ L^1(ℝ^2)`, `∫ φ(x, y) e_X(x) e_Y(y) dx dy = o(K_X^{-2} + K_Y^{-2})`.
- `Papers.«arxiv-2603.19559».tendsto_integral_y_mul_quantError_sq_mul_quantError_div`: under
  `|y| f_{X,Y}(x, y) / (λ_X(x)^2 λ_Y(y)) ∈ L^1(ℝ^2)`,
  `E[Y e_X^2 e_Y] = o(K_X^{-2} + K_Y^{-2})`.
- `Papers.«arxiv-2603.19559».tendsto_integral_x_mul_quantError_mul_quantError_sq_div`: under
  `|x| f_{X,Y}(x, y) / (λ_X(x) λ_Y(y)^2) ∈ L^1(ℝ^2)`,
  `E[X e_X e_Y^2] = o(K_X^{-2} + K_Y^{-2})`.
-/

@[expose] public section

namespace Papers.arxiv_2603_19559

open MeasureTheory Filter Topology Set

private theorem abs_mixed_four_diff_le_of_contDiff_two {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) {M : ℝ} (hM : 0 < M) :
    ∃ (B0 Bx By Bxy : ℝ), 0 ≤ B0 ∧ 0 ≤ Bx ∧ 0 ≤ By ∧ 0 ≤ Bxy ∧
      (∀ x ∈ Set.Icc (-M - 1) (M + 1), ∀ y ∈ Set.Icc (-M - 1) (M + 1), |φ x y| ≤ B0) ∧
      (∀ x₁ ∈ Set.Icc (-M - 1) (M + 1), ∀ x₂ ∈ Set.Icc (-M - 1) (M + 1),
        ∀ y ∈ Set.Icc (-M - 1) (M + 1), |φ x₁ y - φ x₂ y| ≤ Bx * |x₁ - x₂|) ∧
      (∀ x ∈ Set.Icc (-M - 1) (M + 1), ∀ y₁ ∈ Set.Icc (-M - 1) (M + 1),
        ∀ y₂ ∈ Set.Icc (-M - 1) (M + 1), |φ x y₁ - φ x y₂| ≤ By * |y₁ - y₂|) ∧
      (∀ x₁ ∈ Set.Icc (-M - 1) (M + 1), ∀ x₂ ∈ Set.Icc (-M - 1) (M + 1),
        ∀ y₁ ∈ Set.Icc (-M - 1) (M + 1), ∀ y₂ ∈ Set.Icc (-M - 1) (M + 1),
          |φ x₁ y₁ - φ x₁ y₂ - φ x₂ y₁ + φ x₂ y₂| ≤ Bxy * |x₁ - x₂| * |y₁ - y₂|) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-M - 1) (M + 1) ×ˢ Set.Icc (-M - 1) (M + 1)
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hφ_cont : Continuous (Function.uncurry φ) := hφ.continuous
  have hφ_diff : Differentiable ℝ (Function.uncurry φ) := hφ.differentiable (by decide)
  let Df : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (Function.uncurry φ)
  have hDf_c1 : ContDiff ℝ 1 Df := (contDiff_succ_iff_fderiv.mp hφ).2.2
  have hDf_cont : Continuous Df := hDf_c1.continuous
  let dxφ : ℝ × ℝ → ℝ := fun p ↦ Df p (1, 0)
  have hdxφ_c1 : ContDiff ℝ 1 dxφ := hDf_c1.clm_apply contDiff_const
  have hdxφ_diff : Differentiable ℝ dxφ := hdxφ_c1.differentiable one_ne_zero
  let Ddxφ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ dxφ
  have hDdxφ_cont : Continuous Ddxφ := hdxφ_c1.continuous_fderiv one_ne_zero
  obtain ⟨p0, _, hp0⟩ := hS_compact.exists_isMaxOn hS_ne hφ_cont.abs.continuousOn
  obtain ⟨p1, _, hp1⟩ := hS_compact.exists_isMaxOn hS_ne hDf_cont.norm.continuousOn
  obtain ⟨p2, _, hp2⟩ := hS_compact.exists_isMaxOn hS_ne hDdxφ_cont.norm.continuousOn
  let B0 : ℝ := |Function.uncurry φ p0|
  let Bx : ℝ := ‖Df p1‖
  let By : ℝ := ‖Df p1‖
  let Bxy : ℝ := ‖Ddxφ p2‖
  refine ⟨B0, Bx, By, Bxy, abs_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _,
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy; exact hp0 (show (x, y) ∈ S from Set.mem_prod.2 ⟨hx, hy⟩)
  · intro x₁ hx₁ x₂ hx₂ y hy
    have hD_bd : ∀ p ∈ S, ‖Df p‖ ≤ Bx := fun p hp ↦ hp1 hp
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Function.uncurry φ)
      (x := (x₂, y)) (y := (x₁, y)) (fun p _ ↦ hφ_diff p) hD_bd
      ((convex_Icc _ _).prod (convex_Icc _ _))
      (Set.mem_prod.2 ⟨hx₂, hy⟩) (Set.mem_prod.2 ⟨hx₁, hy⟩)
    have hdist : ‖(x₁, y) - (x₂, y)‖ = |x₁ - x₂| := by
      change ‖(x₁ - x₂, y - y)‖ = |x₁ - x₂|
      rw [Prod.norm_mk, sub_self, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)]
    rw [Real.norm_eq_abs, hdist] at hmvt; exact hmvt
  · intro x hx y₁ hy₁ y₂ hy₂
    have hD_bd : ∀ p ∈ S, ‖Df p‖ ≤ By := fun p hp ↦ hp1 hp
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Function.uncurry φ)
      (x := (x, y₂)) (y := (x, y₁)) (fun p _ ↦ hφ_diff p) hD_bd
      ((convex_Icc _ _).prod (convex_Icc _ _))
      (Set.mem_prod.2 ⟨hx, hy₂⟩) (Set.mem_prod.2 ⟨hx, hy₁⟩)
    have hdist : ‖(x, y₁) - (x, y₂)‖ = |y₁ - y₂| := by
      change ‖(x - x, y₁ - y₂)‖ = |y₁ - y₂|
      rw [Prod.norm_mk, sub_self, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
    rw [Real.norm_eq_abs, hdist] at hmvt; exact hmvt
  · intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    have hdx_lip : ∀ t ∈ Set.Icc (-M - 1) (M + 1),
        |dxφ (t, y₁) - dxφ (t, y₂)| ≤ Bxy * |y₁ - y₂| := by
      intro t ht
      have h_bd : ∀ p ∈ S, ‖Ddxφ p‖ ≤ Bxy := fun p hp ↦ hp2 hp
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := dxφ)
        (x := (t, y₂)) (y := (t, y₁)) (fun p _ ↦ hdxφ_diff p) h_bd
        ((convex_Icc _ _).prod (convex_Icc _ _))
        (Set.mem_prod.2 ⟨ht, hy₂⟩) (Set.mem_prod.2 ⟨ht, hy₁⟩)
      have hdist : ‖(t, y₁) - (t, y₂)‖ = |y₁ - y₂| := by
        change ‖(t - t, y₁ - y₂)‖ = |y₁ - y₂|
        rw [Prod.norm_mk, sub_self, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
      rw [Real.norm_eq_abs, hdist] at hmvt; exact hmvt
    let g : ℝ → ℝ := fun t ↦ φ t y₁ - φ t y₂
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (dxφ (t, y₁) - dxφ (t, y₂)) t := by
      intro t
      have hline : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) t := fun y ↦
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have h1 : HasDerivAt (Function.uncurry φ ∘ fun s : ℝ ↦ (s, y₁)) (dxφ (t, y₁)) t :=
        (hφ_diff (t, y₁)).hasFDerivAt.comp_hasDerivAt t (hline y₁)
      have h2 : HasDerivAt (Function.uncurry φ ∘ fun s : ℝ ↦ (s, y₂)) (dxφ (t, y₂)) t :=
        (hφ_diff (t, y₂)).hasFDerivAt.comp_hasDerivAt t (hline y₂)
      exact h1.sub h2
    have hg_diff : ∀ t ∈ Set.Icc (-M - 1) (M + 1), DifferentiableAt ℝ g t :=
      fun t _ ↦ (hg_deriv t).differentiableAt
    have hg_bd : ∀ t ∈ Set.Icc (-M - 1) (M + 1), ‖deriv g t‖ ≤ Bxy * |y₁ - y₂| := by
      intro t ht; rw [(hg_deriv t).deriv, Real.norm_eq_abs]; exact hdx_lip t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff hg_bd
      (convex_Icc (-M - 1) (M + 1)) hx₂ hx₁
    have heq : g x₁ - g x₂ = φ x₁ y₁ - φ x₁ y₂ - φ x₂ y₁ + φ x₂ y₂ := by dsimp [g]; ring
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (by ring)

private theorem setIntegral_prod_Icc_split {lamX lamY : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hlamX : IsPointDensity lamX) (hlamY : IsPointDensity lamY)
    (hφ_cont : Continuous (Function.uncurry φ))
    {K_X K_Y i0 i1 j0 j1 : ℕ} (hi01 : 1 < i0) (hi0_le_i1 : i0 ≤ i1) (hi1K : i1 < K_X)
    (hj01 : 1 < j0) (hj0_le_j1 : j0 ≤ j1) (hj1K : j1 < K_Y)
    (hInt : Integrable (fun p : ℝ × ℝ ↦
      φ p.1 p.2 * quantError (compandingQuantizer lamX K_X) p.1 *
        quantError (compandingQuantizer lamY K_Y) p.2)) :
    (∫ p in Set.Icc (cellBoundary lamX K_X (i0 - 1)) (cellBoundary lamX K_X i1) ×ˢ
        Set.Icc (cellBoundary lamY K_Y (j0 - 1)) (cellBoundary lamY K_Y j1),
      φ p.1 p.2 * quantError (compandingQuantizer lamX K_X) p.1 *
        quantError (compandingQuantizer lamY K_Y) p.2) =
      ∑ i ∈ Finset.Icc i0 i1, ∑ j ∈ Finset.Icc j0 j1,
        ∫ x in cellBoundary lamX K_X (i - 1)..cellBoundary lamX K_X i,
          ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
            φ x y * (x - reproPoint lamX K_X i) * (y - reproPoint lamY K_Y j) := by
  let a0 := cellBoundary lamX K_X (i0 - 1); let b1 := cellBoundary lamX K_X i1
  let c0 := cellBoundary lamY K_Y (j0 - 1); let d1 := cellBoundary lamY K_Y j1
  let F : ℝ × ℝ → ℝ := fun p ↦
    φ p.1 p.2 * quantError (compandingQuantizer lamX K_X) p.1 *
      quantError (compandingQuantizer lamY K_Y) p.2
  have h_prod_eq : (∫ p in Set.Icc a0 b1 ×ˢ Set.Icc c0 d1, F p) =
      ∫ x in Set.Icc a0 b1, ∫ y in Set.Icc c0 d1, F (x, y) := by
    have h_int_on : Integrable F ((volume.restrict (Set.Icc a0 b1)).prod
        (volume.restrict (Set.Icc c0 d1))) := by
      rw [Measure.prod_restrict]; exact hInt.integrableOn
    change (∫ p, F p ∂((volume.prod volume).restrict (Set.Icc a0 b1 ×ˢ Set.Icc c0 d1))) = _
    rw [← Measure.prod_restrict, integral_prod F h_int_on]
  have h_y_split : ∀ x : ℝ, (∫ y in Set.Icc c0 d1, F (x, y)) =
      ∑ j ∈ Finset.Icc j0 j1,
        ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
          (φ x y * quantError (compandingQuantizer lamX K_X) x) *
            (y - reproPoint lamY K_Y j) := by
    intro x
    have h_cont_x : Continuous (fun y : ℝ ↦ φ x y * quantError (compandingQuantizer lamX K_X) x) :=
      (hφ_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const
    have h_lhs : (∫ y in Set.Icc c0 d1, F (x, y)) =
        ∫ y in Set.Icc c0 d1, (φ x y * quantError (compandingQuantizer lamX K_X) x) *
          (y - compandingQuantizer lamY K_Y y) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      dsimp [F]; rw [quantError_def (compandingQuantizer lamY K_Y) y]; rfl
    exact h_lhs.trans (setIntegral_Icc_compander_split hlamY h_cont_x hj01 hj0_le_j1 hj1K)
  have hG_cont : ∀ j : ℕ, Continuous (fun x : ℝ ↦
      ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
        φ x y * (y - reproPoint lamY K_Y j)) := fun j ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ φ x y * (y - reproPoint lamY K_Y j))
      (hφ_cont.mul (continuous_snd.sub continuous_const)) _ _
  have h_int_j : ∀ j ∈ Finset.Icc j0 j1, IntegrableOn (fun x : ℝ ↦
      ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
        (φ x y * quantError (compandingQuantizer lamX K_X) x) *
          (y - reproPoint lamY K_Y j)) (Set.Icc a0 b1) := by
    intro j _
    let c := cellBoundary lamY K_Y (j - 1); let d := cellBoundary lamY K_Y j
    let G_j : ℝ → ℝ := fun x ↦ ∫ y in c..d, φ x y * (y - reproPoint lamY K_Y j)
    have h_eq_fn : (fun x : ℝ ↦ ∫ y in c..d,
        (φ x y * quantError (compandingQuantizer lamX K_X) x) * (y - reproPoint lamY K_Y j)) =
        fun x : ℝ ↦ G_j x * quantError (compandingQuantizer lamX K_X) x := by
      ext x; dsimp [G_j]; rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_; rw [mul_right_comm]
    rw [h_eq_fn]
    obtain ⟨S, _, hS⟩ := exists_finset_range_compandingQuantizer_subset hlamX (by omega : 1 ≤ K_X)
    have hS_ne : S.Nonempty := ⟨compandingQuantizer lamX K_X 0, hS ⟨0, rfl⟩⟩
    let C_S : ℝ := S.sup' hS_ne fun s ↦ |s|
    have hQ_bd : ∀ x, |compandingQuantizer lamX K_X x| ≤ C_S :=
      fun x ↦ Finset.le_sup' (fun s ↦ |s|) (hS ⟨x, rfl⟩)
    have h_ne_x : (Set.Icc a0 b1).Nonempty :=
      ⟨a0, le_rfl, cellBoundary_le_cellBoundary' hlamX (by omega) (by omega) (by omega)⟩
    obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn h_ne_x (hG_cont j).abs.continuousOn
    let M_G : ℝ := |G_j x_max|
    have hq_meas : Measurable (fun x : ℝ ↦ quantError (compandingQuantizer lamX K_X) x) := by
      simp only [quantError_def]; exact measurable_id.sub (measurable_compandingQuantizer hlamX K_X)
    have h_meas : Measurable (fun x : ℝ ↦ G_j x * quantError (compandingQuantizer lamX K_X) x) :=
      (hG_cont j).measurable.mul hq_meas
    have h_dom : Continuous (fun x : ℝ ↦ M_G * (|x| + C_S)) := by fun_prop
    refine h_dom.integrableOn_Icc.mono' h_meas.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with x hx
    rw [Real.norm_eq_abs, abs_mul, quantError_def]
    exact mul_le_mul (hx_max hx)
      ((abs_sub x (compandingQuantizer lamX K_X x)).trans (add_le_add_right (hQ_bd x) |x|))
      (abs_nonneg _) (abs_nonneg _)
  rw [h_prod_eq]; simp_rw [h_y_split]; rw [integral_finsetSum _ h_int_j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let G_j : ℝ → ℝ := fun x ↦
    ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
      φ x y * (y - reproPoint lamY K_Y j)
  have h_re : (fun x : ℝ ↦ ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
      (φ x y * quantError (compandingQuantizer lamX K_X) x) * (y - reproPoint lamY K_Y j)) =
      fun x : ℝ ↦ G_j x * (x - compandingQuantizer lamX K_X x) := by
    ext x; dsimp [G_j]; rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [quantError_def (compandingQuantizer lamX K_X) x, mul_right_comm]; rfl
  rw [h_re, setIntegral_Icc_compander_split hlamX (hG_cont j) hi01 hi0_le_i1 hi1K]
  refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp [G_j]; rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_; rw [mul_right_comm]

private theorem sum_Icc_cellWidth {lam : ℝ → ℝ} (K : ℕ) {i0 i1 : ℕ} (hi : i0 ≤ i1) :
    (∑ i ∈ Finset.Icc i0 i1, cellWidth lam K i) =
      cellBoundary lam K i1 - cellBoundary lam K (i0 - 1) := by
  induction i1, hi using Nat.le_induction with
  | base => simp [cellWidth_def]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih, cellWidth_def, Nat.add_sub_cancel]
    ring

/-- Appendix A.4 Lemma 4 (`\label{lem:mixed_cell_bound}`) in asymptotic form: for any `ContDiff ℝ 2`
weight `φ` with `|φ| / (λ_X λ_Y)` integrable on `ℝ × ℝ`, the mixed quantization error expectation
satisfies `∫ φ(x, y) e_X(x) e_Y(y) dx dy = o(K_X^{-2} + K_Y^{-2})` along `atTop ×ˢ atTop`. -/
theorem lem_mixed_cell_tendsto {lamX lamY : ℝ → ℝ} (hlamX : IsPointDensity lamX)
    (htailX : HasRegularCompandingTail lamX) (hlamY : IsPointDensity lamY)
    (htailY : HasRegularCompandingTail lamY) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_int : Integrable (fun p : ℝ × ℝ ↦ |φ p.1 p.2| / (lamX p.1 * lamY p.2))) :
    Tendsto (fun K : ℕ × ℕ ↦
      (∫ p : ℝ × ℝ, φ p.1 p.2 * quantError (compandingQuantizer lamX K.1) p.1 *
        quantError (compandingQuantizer lamY K.2) p.2) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨cX, hcX_pos, hbdX⟩ := abs_sub_compandingQuantizer_le hlamX htailX
  obtain ⟨cY, hcY_pos, hbdY⟩ := abs_sub_compandingQuantizer_le hlamY htailY
  have htail_lim : Tendsto (fun M : ℝ ↦ (1 / (8 * cX * cY)) *
      ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2))
      atTop (𝓝 0) := by
    simpa using (tendsto_setIntegral_compl_prod_Icc_zero hφ_int).const_mul (1 / (8 * cX * cY))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 2) (half_pos hε)
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M0 1)
  have hM_tail_lt : (1 / (8 * cX * cY)) *
      ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2) <
      ε / 2 := by
    have hd := hM0 M (le_max_left M0 1)
    rw [Real.dist_eq, sub_zero] at hd
    exact (abs_lt.1 hd).2
  obtain ⟨C_MX, C_MY, K_MX, K_MY, hCMX_pos, hCMY_pos, hKMX2, hKMY2, hrect_bd⟩ :=
    exists_mixed_cell_rect_bound hlamX hlamY hM_pos
  obtain ⟨C_X0, K_X0, _, hKX0, h_covX⟩ := exists_reproPoint_sub_cellMidpoint_bound hlamX hM_pos
  obtain ⟨C_Y0, K_Y0, _, hKY0, h_covY⟩ := exists_reproPoint_sub_cellMidpoint_bound hlamY hM_pos
  obtain ⟨B0, Bx, By, Bxy, hB0, hBx, hBy, hBxy, hB0_bd, hBx_bd, hBy_bd, hBxy_bd⟩ :=
    abs_mixed_four_diff_le_of_contDiff_two hφ hM_pos
  have hI_ne : (Set.Icc (-M - 1) (M + 1)).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨xminX, _, hxminX⟩ := isCompact_Icc.exists_isMinOn hI_ne hlamX.continuous.continuousOn
  obtain ⟨xminY, _, hxminY⟩ := isCompact_Icc.exists_isMinOn hI_ne hlamY.continuous.continuousOn
  let lminX := lamX xminX
  let lminY := lamY xminY
  have hlminX_pos : 0 < lminX := hlamX.pos xminX
  have hlminY_pos : 0 < lminY := hlamY.pos xminY
  let C_rect : ℝ := B0 * C_MX * C_MY + Bx * C_MY + By * C_MX + Bxy
  let C_comp : ℝ := C_rect * ((2 * M + 2) / lminX ^ 2) * ((2 * M + 2) / lminY ^ 2) + 1
  have hC_comp_pos : 0 < C_comp := by
    have hB_nn : 0 ≤ C_rect := by dsimp [C_rect]; positivity
    have hM_nn : 0 ≤ 2 * M + 2 := by positivity
    positivity
  let K_eps : ℕ := Nat.ceil (2 * C_comp / ε) + 1
  let K_0X : ℕ := max (max K_MX K_X0) K_eps
  let K_0Y : ℕ := max (max K_MY K_Y0) K_eps
  filter_upwards [prod_mem_prod (eventually_ge_atTop K_0X) (eventually_ge_atTop K_0Y)] with K hK
  rcases hK with ⟨hKX_all, hKY_all⟩
  have hKX_MX : K_MX ≤ K.1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKX_all
  have hKX_X0 : K_X0 ≤ K.1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKX_all
  have hKX_eps : K_eps ≤ K.1 := le_trans (le_max_right _ _) hKX_all
  have hKY_MY : K_MY ≤ K.2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKY_all
  have hKY_Y0 : K_Y0 ≤ K.2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKY_all
  have hKY_eps : K_eps ≤ K.2 := le_trans (le_max_right _ _) hKY_all
  have hKX_2 : 2 ≤ K.1 := le_trans hKMX2 hKX_MX
  have hKY_2 : 2 ≤ K.2 := le_trans hKMY2 hKY_MY
  have hKX_pos : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hKX_2)
  have hKY_pos : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hKY_2)
  obtain ⟨hcovX, hintX⟩ := h_covX K.1 hKX_X0
  obtain ⟨hcovY, hintY⟩ := h_covY K.2 hKY_Y0
  obtain ⟨i0, ⟨hi01, hi0K⟩, hi0_mem⟩ := hcovX (-M) ⟨le_rfl, by linarith⟩
  obtain ⟨i1, ⟨hi11, hi1K⟩, hi1_mem⟩ := hcovX M ⟨by linarith, le_rfl⟩
  obtain ⟨j0, ⟨hj01, hj0K⟩, hj0_mem⟩ := hcovY (-M) ⟨le_rfl, by linarith⟩
  obtain ⟨j1, ⟨hj11, hj1K⟩, hj1_mem⟩ := hcovY M ⟨by linarith, le_rfl⟩
  have hi0_le_i1 : i0 ≤ i1 := by
    have hcdf := strictMono_compressorCDF hlamX
      (hi0_mem.1.trans_lt ((by linarith : -M < M).trans hi1_mem.2))
    rw [compressorCDF_cellBoundary hlamX (Nat.sub_pos_of_lt hi01)
      (lt_trans (Nat.sub_lt (zero_lt_one.trans hi01) zero_lt_one) hi0K),
      compressorCDF_cellBoundary hlamX (zero_lt_one.trans hi11) hi1K,
      div_lt_div_iff_of_pos_right hKX_pos] at hcdf
    have : i0 - 1 < i1 := Nat.cast_lt.1 hcdf; omega
  have hj0_le_j1 : j0 ≤ j1 := by
    have hcdf := strictMono_compressorCDF hlamY
      (hj0_mem.1.trans_lt ((by linarith : -M < M).trans hj1_mem.2))
    rw [compressorCDF_cellBoundary hlamY (Nat.sub_pos_of_lt hj01)
      (lt_trans (Nat.sub_lt (zero_lt_one.trans hj01) zero_lt_one) hj0K),
      compressorCDF_cellBoundary hlamY (zero_lt_one.trans hj11) hj1K,
      div_lt_div_iff_of_pos_right hKY_pos] at hcdf
    have : j0 - 1 < j1 := Nat.cast_lt.1 hcdf; omega
  let F : ℝ × ℝ → ℝ := fun p ↦
    φ p.1 p.2 * quantError (compandingQuantizer lamX K.1) p.1 *
      quantError (compandingQuantizer lamY K.2) p.2
  have hF_meas : Measurable F := by
    have hqX : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamX K.1) p.1) := by
      simp_rw [quantError_def]
      exact measurable_fst.sub ((measurable_compandingQuantizer hlamX K.1).comp measurable_fst)
    have hqY : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamY K.2) p.2) := by
      simp_rw [quantError_def]
      exact measurable_snd.sub ((measurable_compandingQuantizer hlamY K.2).comp measurable_snd)
    exact (hφ.continuous.measurable.mul hqX).mul hqY
  have hF_pt : ∀ p : ℝ × ℝ, ‖F p‖ ≤
      (1 / (4 * cX * cY * ((K.1 : ℝ) * (K.2 : ℝ)))) * (|φ p.1 p.2| / (lamX p.1 * lamY p.2)) := by
    intro p
    have hlamX_nn : 0 ≤ lamX p.1 := hlamX.nonneg p.1
    have hlamY_nn : 0 ≤ lamY p.2 := hlamY.nonneg p.2
    have hprod :=
      mul_le_mul (hbdX K.1 hKX_2 p.1) (hbdY K.2 hKY_2 p.2) (abs_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (abs_nonneg (φ p.1 p.2))
    calc
      ‖F p‖ = |φ p.1 p.2| * (|p.1 - compandingQuantizer lamX K.1 p.1| *
          |p.2 - compandingQuantizer lamY K.2 p.2|) := by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, quantError_def, quantError_def, mul_assoc]
      _ ≤ |φ p.1 p.2| * ((1 / (2 * cX * (K.1 : ℝ) * lamX p.1)) *
          (1 / (2 * cY * (K.2 : ℝ) * lamY p.2))) := hmul
      _ = _ := by
        have hneX : lamX p.1 ≠ 0 := hlamX.ne_zero p.1
        have hneY : lamY p.2 ≠ 0 := hlamY.ne_zero p.2
        field_simp; ring
  have hF_int : Integrable F :=
    (hφ_int.const_mul (1 / (4 * cX * cY * ((K.1 : ℝ) * (K.2 : ℝ))))).mono'
      hF_meas.aestronglyMeasurable (Eventually.of_forall hF_pt)
  let a0 := cellBoundary lamX K.1 (i0 - 1); let b1 := cellBoundary lamX K.1 i1
  let c0 := cellBoundary lamY K.2 (j0 - 1); let d1 := cellBoundary lamY K.2 j1
  let R_M := Set.Icc a0 b1 ×ˢ Set.Icc c0 d1
  have h_all_neX : ∀ i ∈ Finset.Icc i0 i1, (quantCell lamX K.1 i ∩ Set.Icc (-M) M).Nonempty := by
    intro i hi; rw [Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.1 with rfl | hgt
    · exact ⟨-M, hi0_mem, le_rfl, by linarith⟩
    · refine ⟨cellBoundary lamX K.1 (i - 1),
        ⟨le_rfl, cellBoundary_lt_cellBoundary hlamX (by omega) (by omega)⟩,
        hi0_mem.2.le.trans (cellBoundary_le_cellBoundary' hlamX (by omega) (by omega) (by omega)),
        (cellBoundary_le_cellBoundary' hlamX (by omega) (by omega) (by omega)).trans hi1_mem.1⟩
  have h_all_neY : ∀ j ∈ Finset.Icc j0 j1, (quantCell lamY K.2 j ∩ Set.Icc (-M) M).Nonempty := by
    intro j hj; rw [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hgt
    · exact ⟨-M, hj0_mem, le_rfl, by linarith⟩
    · refine ⟨cellBoundary lamY K.2 (j - 1),
        ⟨le_rfl, cellBoundary_lt_cellBoundary hlamY (by omega) (by omega)⟩,
        hj0_mem.2.le.trans (cellBoundary_le_cellBoundary' hlamY (by omega) (by omega) (by omega)),
        (cellBoundary_le_cellBoundary' hlamY (by omega) (by omega) (by omega)).trans hj1_mem.1⟩
  have h_comp_bd : |∫ p in R_M, F p| ≤ C_comp / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2) := by
    change |∫ p in Set.Icc (cellBoundary lamX K.1 (i0 - 1)) (cellBoundary lamX K.1 i1) ×ˢ
        Set.Icc (cellBoundary lamY K.2 (j0 - 1)) (cellBoundary lamY K.2 j1),
      φ p.1 p.2 * quantError (compandingQuantizer lamX K.1) p.1 *
        quantError (compandingQuantizer lamY K.2) p.2| ≤ _
    rw [setIntegral_prod_Icc_split hlamX hlamY hφ.continuous hi01 hi0_le_i1 hi1K
      hj01 hj0_le_j1 hj1K hF_int]
    have h_y_int_cont : ∀ j : ℕ, Continuous (fun x : ℝ ↦
        ∫ y in cellBoundary lamY K.2 (j - 1)..cellBoundary lamY K.2 j,
          φ x y * (y - reproPoint lamY K.2 j)) := fun j ↦
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ φ x y * (y - reproPoint lamY K.2 j))
        (hφ.continuous.mul (continuous_snd.sub continuous_const)) _ _
    have h_cell_bd : ∀ i ∈ Finset.Icc i0 i1, ∀ j ∈ Finset.Icc j0 j1,
        |∫ x in cellBoundary lamX K.1 (i - 1)..cellBoundary lamX K.1 i,
          ∫ y in cellBoundary lamY K.2 (j - 1)..cellBoundary lamY K.2 j,
            φ x y * (x - reproPoint lamX K.1 i) * (y - reproPoint lamY K.2 j)| ≤
          C_rect * cellWidth lamX K.1 i ^ 3 * cellWidth lamY K.2 j ^ 3 := by
      intro i hi j hj
      rw [Finset.mem_Icc] at hi hj
      have hi1' : 1 < i := lt_of_lt_of_le hi01 hi.1
      have hiK' : i < K.1 := lt_of_le_of_lt hi.2 hi1K
      have hj1' : 1 < j := lt_of_lt_of_le hj01 hj.1
      have hjK' : j < K.2 := lt_of_le_of_lt hj.2 hj1K
      have hneX := h_all_neX i (Finset.mem_Icc.2 hi)
      have hneY := h_all_neY j (Finset.mem_Icc.2 hj)
      have hsubX := (hintX i hi1' hiK' hneX).1
      have hsubY := (hintY j hj1' hjK' hneY).1
      exact hrect_bd hB0 hBx hBy hBxy hKX_MX hKY_MY hi1' hiK' hj1' hjK' hneX hneY
        hB0_bd (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun x _ ↦ (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
        (h_y_int_cont j).continuousOn
        (fun x hx ↦ hBx_bd x hx _ (hsubX ⟨(reproPoint_mem_quantCell hlamX hi1' hiK').1,
          (reproPoint_mem_quantCell hlamX hi1' hiK').2.le⟩) _
          (hsubY ⟨(reproPoint_mem_quantCell hlamY hj1' hjK').1,
            (reproPoint_mem_quantCell hlamY hj1' hjK').2.le⟩))
        (fun y hy ↦ hBy_bd _ (hsubX ⟨(reproPoint_mem_quantCell hlamX hi1' hiK').1,
          (reproPoint_mem_quantCell hlamX hi1' hiK').2.le⟩) y hy _
          (hsubY ⟨(reproPoint_mem_quantCell hlamY hj1' hjK').1,
            (reproPoint_mem_quantCell hlamY hj1' hjK').2.le⟩))
        (fun x hx y hy ↦ hBxy_bd x hx _ (hsubX ⟨(reproPoint_mem_quantCell hlamX hi1' hiK').1,
          (reproPoint_mem_quantCell hlamX hi1' hiK').2.le⟩) y hy _
          (hsubY ⟨(reproPoint_mem_quantCell hlamY hj1' hjK').1,
            (reproPoint_mem_quantCell hlamY hj1' hjK').2.le⟩))
    have hΔ_bd : ∀ i ∈ Finset.Icc i0 i1,
        cellWidth lamX K.1 i ^ 3 ≤ (1 / ((K.1 : ℝ) ^ 2 * lminX ^ 2)) * cellWidth lamX K.1 i := by
      intro i hi; rw [Finset.mem_Icc] at hi
      have hi1' : 1 < i := lt_of_lt_of_le hi01 hi.1
      have hiK' : i < K.1 := lt_of_le_of_lt hi.2 hi1K
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_cellWidth_eq hlamX hi1' hiK'
      have hξ_big : ξ ∈ Set.Icc (-M - 1) (M + 1) :=
        (hintX i hi1' hiK' (h_all_neX i (Finset.mem_Icc.2 hi))).1 ⟨hξ.1, hξ.2.le⟩
      have hΔ_pos := cellWidth_pos hlamX hi1' hiK'
      have hΔ_le : cellWidth lamX K.1 i ≤ 1 / ((K.1 : ℝ) * lminX) := by
        rw [hξ_eq]
        exact one_div_le_one_div_of_le (mul_pos hKX_pos hlminX_pos)
          (mul_le_mul_of_nonneg_left (hxminX hξ_big) hKX_pos.le)
      have hΔ2 : cellWidth lamX K.1 i ^ 2 ≤ 1 / ((K.1 : ℝ) ^ 2 * lminX ^ 2) :=
        (pow_le_pow_left₀ hΔ_pos.le hΔ_le 2).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right hΔ2 hΔ_pos.le).trans_eq' (by ring)
    have hδ_bd : ∀ j ∈ Finset.Icc j0 j1,
        cellWidth lamY K.2 j ^ 3 ≤ (1 / ((K.2 : ℝ) ^ 2 * lminY ^ 2)) * cellWidth lamY K.2 j := by
      intro j hj; rw [Finset.mem_Icc] at hj
      have hj1' : 1 < j := lt_of_lt_of_le hj01 hj.1
      have hjK' : j < K.2 := lt_of_le_of_lt hj.2 hj1K
      obtain ⟨η, hη, hη_eq⟩ := exists_cellWidth_eq hlamY hj1' hjK'
      have hη_big : η ∈ Set.Icc (-M - 1) (M + 1) :=
        (hintY j hj1' hjK' (h_all_neY j (Finset.mem_Icc.2 hj))).1 ⟨hη.1, hη.2.le⟩
      have hδ_pos := cellWidth_pos hlamY hj1' hjK'
      have hδ_le : cellWidth lamY K.2 j ≤ 1 / ((K.2 : ℝ) * lminY) := by
        rw [hη_eq]
        exact one_div_le_one_div_of_le (mul_pos hKY_pos hlminY_pos)
          (mul_le_mul_of_nonneg_left (hxminY hη_big) hKY_pos.le)
      have hδ2 : cellWidth lamY K.2 j ^ 2 ≤ 1 / ((K.2 : ℝ) ^ 2 * lminY ^ 2) :=
        (pow_le_pow_left₀ hδ_pos.le hδ_le 2).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right hδ2 hδ_pos.le).trans_eq' (by ring)
    have ha0_big : a0 ∈ Set.Icc (-M - 1) (M + 1) :=
      (hintX i0 hi01 (lt_of_le_of_lt hi0_le_i1 hi1K)
        (h_all_neX i0 (Finset.mem_Icc.2 ⟨le_rfl, hi0_le_i1⟩))).1
        ⟨le_rfl, (cellBoundary_lt_cellBoundary hlamX hi01 (lt_of_le_of_lt hi0_le_i1 hi1K)).le⟩
    have hb1_big : b1 ∈ Set.Icc (-M - 1) (M + 1) :=
      (hintX i1 (lt_of_lt_of_le hi01 hi0_le_i1) hi1K
        (h_all_neX i1 (Finset.mem_Icc.2 ⟨hi0_le_i1, le_rfl⟩))).1
        ⟨(cellBoundary_lt_cellBoundary hlamX (lt_of_lt_of_le hi01 hi0_le_i1) hi1K).le, le_rfl⟩
    have hc0_big : c0 ∈ Set.Icc (-M - 1) (M + 1) :=
      (hintY j0 hj01 (lt_of_le_of_lt hj0_le_j1 hj1K)
        (h_all_neY j0 (Finset.mem_Icc.2 ⟨le_rfl, hj0_le_j1⟩))).1
        ⟨le_rfl, (cellBoundary_lt_cellBoundary hlamY hj01 (lt_of_le_of_lt hj0_le_j1 hj1K)).le⟩
    have hd1_big : d1 ∈ Set.Icc (-M - 1) (M + 1) :=
      (hintY j1 (lt_of_lt_of_le hj01 hj0_le_j1) hj1K
        (h_all_neY j1 (Finset.mem_Icc.2 ⟨hj0_le_j1, le_rfl⟩))).1
        ⟨(cellBoundary_lt_cellBoundary hlamY (lt_of_lt_of_le hj01 hj0_le_j1) hj1K).le, le_rfl⟩
    have h_sum_Δ : (∑ i ∈ Finset.Icc i0 i1, cellWidth lamX K.1 i ^ 3) ≤
        ((2 * M + 2) / lminX ^ 2) / (K.1 : ℝ) ^ 2 := by
      calc (∑ i ∈ Finset.Icc i0 i1, cellWidth lamX K.1 i ^ 3)
          ≤ ∑ i ∈ Finset.Icc i0 i1, (1 / ((K.1 : ℝ) ^ 2 * lminX ^ 2)) * cellWidth lamX K.1 i :=
            Finset.sum_le_sum hΔ_bd
        _ = (1 / ((K.1 : ℝ) ^ 2 * lminX ^ 2)) * (b1 - a0) := by
            rw [← Finset.mul_sum, sum_Icc_cellWidth K.1 hi0_le_i1]
        _ ≤ ((2 * M + 2) / lminX ^ 2) / (K.1 : ℝ) ^ 2 :=
            (mul_le_mul_of_nonneg_left (by linarith [ha0_big.1, hb1_big.2] : b1 - a0 ≤ 2 * M + 2)
              (by positivity)).trans_eq (by ring)
    have h_sum_δ : (∑ j ∈ Finset.Icc j0 j1, cellWidth lamY K.2 j ^ 3) ≤
        ((2 * M + 2) / lminY ^ 2) / (K.2 : ℝ) ^ 2 := by
      calc (∑ j ∈ Finset.Icc j0 j1, cellWidth lamY K.2 j ^ 3)
          ≤ ∑ j ∈ Finset.Icc j0 j1, (1 / ((K.2 : ℝ) ^ 2 * lminY ^ 2)) * cellWidth lamY K.2 j :=
            Finset.sum_le_sum hδ_bd
        _ = (1 / ((K.2 : ℝ) ^ 2 * lminY ^ 2)) * (d1 - c0) := by
            rw [← Finset.mul_sum, sum_Icc_cellWidth K.2 hj0_le_j1]
        _ ≤ ((2 * M + 2) / lminY ^ 2) / (K.2 : ℝ) ^ 2 :=
            (mul_le_mul_of_nonneg_left (by linarith [hc0_big.1, hd1_big.2] : d1 - c0 ≤ 2 * M + 2)
              (by positivity)).trans_eq (by ring)
    have h_sum_Δ_nn : 0 ≤ ∑ i ∈ Finset.Icc i0 i1, cellWidth lamX K.1 i ^ 3 :=
      Finset.sum_nonneg fun i hi ↦ pow_nonneg (cellWidth_pos hlamX
        (lt_of_lt_of_le hi01 (Finset.mem_Icc.1 hi).1)
        (lt_of_le_of_lt (Finset.mem_Icc.1 hi).2 hi1K)).le 3
    have h_sum_δ_nn : 0 ≤ ∑ j ∈ Finset.Icc j0 j1, cellWidth lamY K.2 j ^ 3 :=
      Finset.sum_nonneg fun j hj ↦ pow_nonneg (cellWidth_pos hlamY
        (lt_of_lt_of_le hj01 (Finset.mem_Icc.1 hj).1)
        (lt_of_le_of_lt (Finset.mem_Icc.1 hj).2 hj1K)).le 3
    have hC_rect_nn : 0 ≤ C_rect := by dsimp [C_rect]; positivity
    have h_abs_double :
        |∑ i ∈ Finset.Icc i0 i1, ∑ j ∈ Finset.Icc j0 j1,
          ∫ x in cellBoundary lamX K.1 (i - 1)..cellBoundary lamX K.1 i,
            ∫ y in cellBoundary lamY K.2 (j - 1)..cellBoundary lamY K.2 j,
              φ x y * (x - reproPoint lamX K.1 i) * (y - reproPoint lamY K.2 j)| ≤
          C_rect * (∑ i ∈ Finset.Icc i0 i1, cellWidth lamX K.1 i ^ 3) *
            (∑ j ∈ Finset.Icc j0 j1, cellWidth lamY K.2 j ^ 3) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j hj ↦ h_cell_bd i hi j hj))).trans_eq ?_
      simp_rw [← Finset.mul_sum, mul_assoc]; rw [← Finset.mul_sum, ← Finset.sum_mul]
    refine h_abs_double.trans ?_
    calc C_rect * (∑ i ∈ Finset.Icc i0 i1, cellWidth lamX K.1 i ^ 3) *
          (∑ j ∈ Finset.Icc j0 j1, cellWidth lamY K.2 j ^ 3)
        ≤ C_rect * (((2 * M + 2) / lminX ^ 2) / (K.1 : ℝ) ^ 2) *
            (((2 * M + 2) / lminY ^ 2) / (K.2 : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_sum_Δ hC_rect_nn) h_sum_δ h_sum_δ_nn
            (mul_nonneg hC_rect_nn (by positivity))
      _ = (C_rect * ((2 * M + 2) / lminX ^ 2) * ((2 * M + 2) / lminY ^ 2)) /
            ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2) := by ring
      _ ≤ C_comp / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by dsimp [C_comp]; linarith) (by positivity)
  have h_sub_compl : R_Mᶜ ⊆ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ := fun p hp hpM ↦
    hp ⟨⟨hi0_mem.1.trans hpM.1.1, hpM.1.2.trans hi1_mem.2.le⟩,
      ⟨hj0_mem.1.trans hpM.2.1, hpM.2.2.trans hj1_mem.2.le⟩⟩
  have h_tail_bd : |∫ p in R_Mᶜ, F p| < (ε / 2) * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) := by
    have h1 : |∫ p in R_Mᶜ, F p| ≤
        (1 / (4 * cX * cY * ((K.1 : ℝ) * (K.2 : ℝ)))) *
          ∫ p in R_Mᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2) := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono hF_int.integrableOn.norm (hφ_int.integrableOn.const_mul _) hF_pt).trans_eq
          (integral_const_mul _ _))
    have h2 : (∫ p in R_Mᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2)) ≤
        ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2) :=
      setIntegral_mono_set hφ_int.integrableOn
        (Eventually.of_forall fun p ↦
          div_nonneg (abs_nonneg _) (mul_pos (hlamX.pos p.1) (hlamY.pos p.2)).le)
        h_sub_compl.eventuallySubset
    have h_int_tail_nn : 0 ≤ ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ,
        |φ p.1 p.2| / (lamX p.1 * lamY p.2) :=
      setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc).compl fun p _ ↦
        div_nonneg (abs_nonneg _) (mul_pos (hlamX.pos p.1) (hlamY.pos p.2)).le
    have h_half := one_div_mul_le_half_inv_sq_add_inv_sq (K.1 : ℝ) (K.2 : ℝ)
    have h3 : (1 / (4 * cX * cY * ((K.1 : ℝ) * (K.2 : ℝ)))) *
          ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2) ≤
        ((1 / (8 * cX * cY)) *
          ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2)) *
          (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) := by
      calc
        (1 / (4 * cX * cY * ((K.1 : ℝ) * (K.2 : ℝ)))) *
            ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2)
          = ((1 / (4 * cX * cY)) *
              ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2)) *
              (1 / ((K.1 : ℝ) * (K.2 : ℝ))) := by ring
        _ ≤ ((1 / (4 * cX * cY)) *
              ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2)) *
              ((1 / 2) * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left h_half (mul_nonneg (by positivity) h_int_tail_nn)
        _ = ((1 / (8 * cX * cY)) *
              ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, |φ p.1 p.2| / (lamX p.1 * lamY p.2)) *
              (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) := by ring
    have hdenom : 0 < 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity) |>.trans h3) |>.trans_lt
      (mul_lt_mul_of_pos_right hM_tail_lt hdenom)
  have h_split := integral_add_compl (measurableSet_Icc.prod measurableSet_Icc) hF_int (s := R_M)
  have hdenom : 0 < 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by positivity
  have h_div_comp : (C_comp / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2)) /
      (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) < ε / 2 := by
    have hK1_ge1 : (1 : ℝ) ≤ (K.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ K.1)
    have hfrac : (C_comp / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2)) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) ≤ C_comp / (K.1 : ℝ) := by
      have hu : 0 < 1 / (K.1 : ℝ) ^ 2 := by positivity
      have hv : 0 < 1 / (K.2 : ℝ) ^ 2 := by positivity
      have huv : 1 / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2) =
          (1 / (K.1 : ℝ) ^ 2) * (1 / (K.2 : ℝ) ^ 2) := by ring
      have hle1 : (1 / (K.1 : ℝ) ^ 2) * (1 / (K.2 : ℝ) ^ 2) /
          (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) ≤ 1 / (K.1 : ℝ) := by
        rw [div_le_iff₀ (add_pos hu hv)]
        have hsq : 1 / (K.1 : ℝ) ^ 2 ≤ 1 / (K.1 : ℝ) :=
          one_div_le_one_div_of_le hKX_pos (by nlinarith)
        calc
          (1 / (K.1 : ℝ) ^ 2) * (1 / (K.2 : ℝ) ^ 2)
            ≤ (1 / (K.1 : ℝ)) * (1 / (K.2 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hsq hv.le
          _ ≤ (1 / (K.1 : ℝ)) * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc
        (C_comp / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2)) / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)
          = C_comp * ((1 / (K.1 : ℝ) ^ 2) * (1 / (K.2 : ℝ) ^ 2) /
              (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) := by rw [← huv]; ring
        _ ≤ C_comp * (1 / (K.1 : ℝ)) := mul_le_mul_of_nonneg_left hle1 hC_comp_pos.le
        _ = C_comp / (K.1 : ℝ) := by ring
    have hgt : 2 * C_comp / ε < (K.1 : ℝ) := (Nat.le_ceil _).trans_lt
      (lt_of_lt_of_le (by dsimp [K_eps]; push_cast; linarith) (Nat.cast_le.2 hKX_eps))
    have hK_eps : C_comp / (K.1 : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hKX_pos]; have := (div_lt_iff₀ hε).1 hgt; linarith
    exact hfrac.trans_lt hK_eps
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hdenom, ← h_split]
  have h_tot : |∫ p in R_M, F p| + |∫ p in R_Mᶜ, F p| <
      C_comp / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2) +
        (ε / 2) * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) :=
    add_lt_add_of_le_of_lt h_comp_bd h_tail_bd
  have h_abs_le :
      |(∫ p in R_M, F p) + ∫ p in R_Mᶜ, F p| / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) ≤
      (|∫ p in R_M, F p| + |∫ p in R_Mᶜ, F p|) / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (abs_add_le (∫ p in R_M, F p) (∫ p in R_Mᶜ, F p)) hdenom.le
  have h_lt_sum : (|∫ p in R_M, F p| + |∫ p in R_Mᶜ, F p|) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) <
      (C_comp / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ) ^ 2)) / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) +
        ε / 2 := by
    have := div_lt_div_of_pos_right h_tot hdenom
    refine this.trans_eq ?_; rw [add_div, mul_div_cancel_right₀ _ hdenom.ne']
  exact h_abs_le.trans_lt (h_lt_sum.trans (by linarith))

/-- Asymmetric mixed-term limit `E[Y e_X^2 e_Y] = o(K_X^{-2} + K_Y^{-2})` along
`atTop ×ˢ atTop` under `|y| f_{X,Y}(x, y) / (λ_X(x)^2 λ_Y(y)) ∈ L^1(ℝ^2)`. -/
theorem tendsto_integral_y_mul_quantError_sq_mul_quantError_div {lamX lamY : ℝ → ℝ}
    (hlamX : IsPointDensity lamX) (htailX : HasRegularCompandingTail lamX)
    (hlamY : IsPointDensity lamY) (htailY : HasRegularCompandingTail lamY)
    (fXY : ℝ → ℝ → ℝ) (hfXY_nonneg : ∀ p : ℝ × ℝ, 0 ≤ fXY p.1 p.2)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ |p.2| * fXY p.1 p.2 / (lamX p.1 ^ 2 * lamY p.2))) :
    Tendsto (fun K : ℕ × ℕ ↦
      (∫ p : ℝ × ℝ, p.2 * quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
        quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨cX, hcX_pos, hbdX⟩ := abs_sub_compandingQuantizer_le hlamX htailX
  obtain ⟨cY, hcY_pos, hbdY⟩ := abs_sub_compandingQuantizer_le hlamY htailY
  let dom : ℝ × ℝ → ℝ := fun p ↦ |p.2| * fXY p.1 p.2 / (lamX p.1 ^ 2 * lamY p.2)
  let C : ℝ := (∫ p : ℝ × ℝ, dom p) / (8 * cX ^ 2 * cY) + 1
  have hpf_aemeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 * fXY p.1 p.2) volume := by
    have hsign : Measurable (fun p : ℝ × ℝ ↦ if (0 : ℝ) ≤ p.2 then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_Ici.preimage measurable_snd) measurable_const measurable_const
    have hlam_cont : Continuous (fun p : ℝ × ℝ ↦ lamX p.1 ^ 2 * lamY p.2) :=
      ((hlamX.continuous.comp continuous_fst).pow 2).mul (hlamY.continuous.comp continuous_snd)
    refine (hsign.aestronglyMeasurable.mul
      (hInt.aestronglyMeasurable.mul hlam_cont.aestronglyMeasurable)).congr
      (Eventually.of_forall fun p ↦ ?_)
    change ((if (0 : ℝ) ≤ p.2 then (1 : ℝ) else -1) * (dom p * (lamX p.1 ^ 2 * lamY p.2))) = _
    dsimp only [dom]
    have hne : lamX p.1 ^ 2 * lamY p.2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (hlamX.ne_zero p.1)) (hlamY.ne_zero p.2)
    rw [div_mul_cancel₀ _ hne]
    by_cases hp : (0 : ℝ) ≤ p.2
    · simp [hp, abs_of_nonneg hp]
    · have hlt : p.2 < 0 := lt_of_not_ge hp
      simp [hp, abs_of_neg hlt]
  refine squeeze_zero_norm' ?_ (tendsto_inv_sq_mul_inv_div_add C)
  filter_upwards [prod_mem_prod (eventually_ge_atTop 2) (eventually_ge_atTop 2)] with K hK
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK.1)
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK.2)
  have hdenom : 0 < 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by positivity
  let g : ℝ × ℝ → ℝ := fun p ↦
    p.2 * quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
      quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2
  have hg_aemeas : AEStronglyMeasurable g volume := by
    have hqX2 : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamX K.1) p.1 ^ 2) := by
      simp_rw [quantError_def]
      exact (measurable_fst.sub ((measurable_compandingQuantizer hlamX K.1).comp
        measurable_fst)).pow_const 2
    have hqY : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamY K.2) p.2) := by
      simp_rw [quantError_def]
      exact measurable_snd.sub ((measurable_compandingQuantizer hlamY K.2).comp measurable_snd)
    refine ((hqX2.mul hqY).aestronglyMeasurable.mul hpf_aemeas).congr
      (Eventually.of_forall fun p ↦ ?_)
    change (quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
      quantError (compandingQuantizer lamY K.2) p.2) * (p.2 * fXY p.1 p.2) = _
    dsimp only [g]; ring
  have hpt : ∀ p : ℝ × ℝ, ‖g p‖ ≤
      (1 / (8 * cX ^ 2 * cY * ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)))) * dom p := by
    intro p
    have hlamX_nn : 0 ≤ lamX p.1 := hlamX.nonneg p.1
    have hlamY_nn : 0 ≤ lamY p.2 := hlamY.nonneg p.2
    have h1 : |p.1 - compandingQuantizer lamX K.1 p.1| ^ 2 ≤
        (1 / (2 * cX * (K.1 : ℝ) * lamX p.1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbdX K.1 hK.1 p.1) 2
    have h2 : |p.2 - compandingQuantizer lamY K.2 p.2| ≤ 1 / (2 * cY * (K.2 : ℝ) * lamY p.2) :=
      hbdY K.2 hK.2 p.2
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (abs_nonneg p.2)) (hfXY_nonneg p)
    calc
      ‖g p‖ = |p.2| * (|p.1 - compandingQuantizer lamX K.1 p.1| ^ 2 *
          |p.2 - compandingQuantizer lamY K.2 p.2|) * fXY p.1 p.2 := by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hfXY_nonneg p),
          quantError_def, quantError_def, mul_assoc |p.2|]
      _ ≤ |p.2| * ((1 / (2 * cX * (K.1 : ℝ) * lamX p.1)) ^ 2 *
          (1 / (2 * cY * (K.2 : ℝ) * lamY p.2))) * fXY p.1 p.2 := hmul
      _ = _ := by
        have hneX : lamX p.1 ≠ 0 := hlamX.ne_zero p.1
        have hneY : lamY p.2 ≠ 0 := hlamY.ne_zero p.2
        dsimp only [dom]; field_simp; ring
  have hmaj_int : Integrable (fun p : ℝ × ℝ ↦
      (1 / (8 * cX ^ 2 * cY * ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)))) * dom p) := hInt.const_mul _
  have hg_int : Integrable g := hmaj_int.mono' hg_aemeas (Eventually.of_forall hpt)
  have h_abs_le : |∫ p : ℝ × ℝ, g p| ≤ C / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)) := by
    calc
      |∫ p : ℝ × ℝ, g p| = ‖∫ p : ℝ × ℝ, g p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : ℝ × ℝ, ‖g p‖ := norm_integral_le_integral_norm g
      _ ≤ ∫ p : ℝ × ℝ, (1 / (8 * cX ^ 2 * cY * ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)))) * dom p :=
          integral_mono hg_int.norm hmaj_int hpt
      _ = ((∫ p : ℝ × ℝ, dom p) / (8 * cX ^ 2 * cY)) / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)) := by
          rw [integral_const_mul]; ring
      _ ≤ C / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)) :=
          div_le_div_of_nonneg_right (by dsimp [C]; linarith) (mul_pos (sq_pos_of_pos hK1) hK2).le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hdenom]
  exact div_le_div_of_nonneg_right h_abs_le hdenom.le

/-- Asymmetric mixed-term limit `E[X e_X e_Y^2] = o(K_X^{-2} + K_Y^{-2})` along
`atTop ×ˢ atTop` under `|x| f_{X,Y}(x, y) / (λ_X(x) λ_Y(y)^2) ∈ L^1(ℝ^2)`. -/
theorem tendsto_integral_x_mul_quantError_mul_quantError_sq_div {lamX lamY : ℝ → ℝ}
    (hlamX : IsPointDensity lamX) (htailX : HasRegularCompandingTail lamX)
    (hlamY : IsPointDensity lamY) (htailY : HasRegularCompandingTail lamY)
    (fXY : ℝ → ℝ → ℝ) (hfXY_nonneg : ∀ p : ℝ × ℝ, 0 ≤ fXY p.1 p.2)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ |p.1| * fXY p.1 p.2 / (lamX p.1 * lamY p.2 ^ 2))) :
    Tendsto (fun K : ℕ × ℕ ↦
      (∫ p : ℝ × ℝ, p.1 * quantError (compandingQuantizer lamX K.1) p.1 *
        quantError (compandingQuantizer lamY K.2) p.2 ^ 2 * fXY p.1 p.2) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨cX, hcX_pos, hbdX⟩ := abs_sub_compandingQuantizer_le hlamX htailX
  obtain ⟨cY, hcY_pos, hbdY⟩ := abs_sub_compandingQuantizer_le hlamY htailY
  let dom : ℝ × ℝ → ℝ := fun p ↦ |p.1| * fXY p.1 p.2 / (lamX p.1 * lamY p.2 ^ 2)
  let C : ℝ := (∫ p : ℝ × ℝ, dom p) / (8 * cX * cY ^ 2) + 1
  have hpf_aemeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * fXY p.1 p.2) volume := by
    have hsign : Measurable (fun p : ℝ × ℝ ↦ if (0 : ℝ) ≤ p.1 then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_const measurable_const
    have hlam_cont : Continuous (fun p : ℝ × ℝ ↦ lamX p.1 * lamY p.2 ^ 2) :=
      (hlamX.continuous.comp continuous_fst).mul ((hlamY.continuous.comp continuous_snd).pow 2)
    refine (hsign.aestronglyMeasurable.mul
      (hInt.aestronglyMeasurable.mul hlam_cont.aestronglyMeasurable)).congr
      (Eventually.of_forall fun p ↦ ?_)
    change ((if (0 : ℝ) ≤ p.1 then (1 : ℝ) else -1) * (dom p * (lamX p.1 * lamY p.2 ^ 2))) = _
    dsimp only [dom]
    rw [div_mul_cancel₀ _ (mul_ne_zero (hlamX.ne_zero p.1) (pow_ne_zero 2 (hlamY.ne_zero p.2)))]
    by_cases hp : (0 : ℝ) ≤ p.1
    · simp [hp, abs_of_nonneg hp]
    · simp [hp, abs_of_neg (lt_of_not_ge hp)]
  refine squeeze_zero_norm' ?_ (tendsto_inv_mul_inv_sq_div_add C)
  filter_upwards [prod_mem_prod (eventually_ge_atTop 2) (eventually_ge_atTop 2)] with K hK
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK.1)
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK.2)
  have hdenom : 0 < 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by positivity
  let g : ℝ × ℝ → ℝ := fun p ↦ p.1 * quantError (compandingQuantizer lamX K.1) p.1 *
    quantError (compandingQuantizer lamY K.2) p.2 ^ 2 * fXY p.1 p.2
  have hg_aemeas : AEStronglyMeasurable g volume := by
    have hqX : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamX K.1) p.1) := by
      simp_rw [quantError_def]
      exact measurable_fst.sub ((measurable_compandingQuantizer hlamX K.1).comp measurable_fst)
    have hqY2 : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamY K.2) p.2 ^ 2) := by
      simp_rw [quantError_def]
      exact (measurable_snd.sub ((measurable_compandingQuantizer hlamY K.2).comp
        measurable_snd)).pow_const 2
    refine ((hqX.mul hqY2).aestronglyMeasurable.mul hpf_aemeas).congr
      (Eventually.of_forall fun p ↦ ?_)
    change (quantError (compandingQuantizer lamX K.1) p.1 *
      quantError (compandingQuantizer lamY K.2) p.2 ^ 2) * (p.1 * fXY p.1 p.2) = _
    dsimp only [g]; ring
  have hpt : ∀ p : ℝ × ℝ, ‖g p‖ ≤
      (1 / (8 * cX * cY ^ 2 * ((K.1 : ℝ) * (K.2 : ℝ) ^ 2))) * dom p := by
    intro p
    have hlamX_nn := hlamX.nonneg p.1; have hlamY_nn := hlamY.nonneg p.2
    have h1 := hbdX K.1 hK.1 p.1
    have h2 : |p.2 - compandingQuantizer lamY K.2 p.2| ^ 2 ≤
        (1 / (2 * cY * (K.2 : ℝ) * lamY p.2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbdY K.2 hK.2 p.2) 2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) (abs_nonneg p.1)) (hfXY_nonneg p)
    calc
      ‖g p‖ = |p.1| * (|p.1 - compandingQuantizer lamX K.1 p.1| *
          |p.2 - compandingQuantizer lamY K.2 p.2| ^ 2) * fXY p.1 p.2 := by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hfXY_nonneg p),
          quantError_def, quantError_def, mul_assoc |p.1|]
      _ ≤ |p.1| * ((1 / (2 * cX * (K.1 : ℝ) * lamX p.1)) *
          (1 / (2 * cY * (K.2 : ℝ) * lamY p.2)) ^ 2) * fXY p.1 p.2 := hmul
      _ = _ := by
        have hneX := hlamX.ne_zero p.1; have hneY := hlamY.ne_zero p.2
        dsimp only [dom]; field_simp; ring
  have hmaj_int : Integrable (fun p : ℝ × ℝ ↦
      (1 / (8 * cX * cY ^ 2 * ((K.1 : ℝ) * (K.2 : ℝ) ^ 2))) * dom p) := hInt.const_mul _
  have hg_int : Integrable g := hmaj_int.mono' hg_aemeas (Eventually.of_forall hpt)
  have h_abs_le : |∫ p : ℝ × ℝ, g p| ≤ C / ((K.1 : ℝ) * (K.2 : ℝ) ^ 2) := by
    calc
      |∫ p : ℝ × ℝ, g p| = ‖∫ p : ℝ × ℝ, g p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : ℝ × ℝ, ‖g p‖ := norm_integral_le_integral_norm g
      _ ≤ ∫ p : ℝ × ℝ, (1 / (8 * cX * cY ^ 2 * ((K.1 : ℝ) * (K.2 : ℝ) ^ 2))) * dom p :=
          integral_mono hg_int.norm hmaj_int hpt
      _ = ((∫ p : ℝ × ℝ, dom p) / (8 * cX * cY ^ 2)) / ((K.1 : ℝ) * (K.2 : ℝ) ^ 2) := by
          rw [integral_const_mul]; ring
      _ ≤ C / ((K.1 : ℝ) * (K.2 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by dsimp [C]; linarith) (mul_pos hK1 (sq_pos_of_pos hK2)).le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hdenom]
  exact div_le_div_of_nonneg_right h_abs_le hdenom.le

end Papers.arxiv_2603_19559

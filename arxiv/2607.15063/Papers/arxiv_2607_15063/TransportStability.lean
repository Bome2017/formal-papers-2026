module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Huang, Eric Chung, Wing Tat Leung,
   "An Adaptive and Physics-Preserving Multiscale Method for Two-Phase Flow Simulations in
   High-Contrast Heterogeneous Porous Media", arXiv:2607.15063,
   https://arxiv.org/abs/2607.15063. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15063.Defs

/-!
# Front-Aware Buckley–Leverett Transport Stability and Flux Conservation

This module formalizes the front-layer $L^2(\Omega)$ bound, smooth-plus-front $L^2(\Omega)$
decomposition, discrete finite-volume flux-pairing conservation identity, and smooth-region
$L^2(\Omega)$ stability for the explicit upwind Buckley–Leverett operator $\mathcal{L}_u$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15063.linfPressNorm`, `Papers.arxiv_2607_15063.UpwindCFLCondition`,
  `Papers.arxiv_2607_15063.smoothStabConst`, `Papers.arxiv_2607_15063.smoothVelConst`:
  discrete $L^\infty(\Omega)$ cell-average norm, hyperbolic upwind CFL condition, and explicit
  stability and velocity-perturbation constants $C_{\mathrm{st}}$ and $C_{\mathrm{v}}$.
* `Papers.arxiv_2607_15063.frontLayer_l2_error_le`,
  `Papers.arxiv_2607_15063.l2PressureNormOn_fullCells_le_smooth_add_front`,
  `Papers.arxiv_2607_15063.l2PressureNormOn_fullCells_le_smooth_add_sqrt_area`: front-layer
  $L^2$ error bound `(4.13)` and smooth-region plus front-layer $L^2(\Omega)$ splitting `(4.36)`.
* `Papers.arxiv_2607_15063.upwind_weight_sum_le`,
  `Papers.arxiv_2607_15063.upwind_flux_conservation_identity`,
  `Papers.arxiv_2607_15063.smooth_upwind_stability`,
  `Papers.arxiv_2607_15063.smooth_upwind_stability_weighted`: secant weight-sum bound `(4.16)`,
  discrete finite-volume flux conservation `(4.18)`, and smooth-region $L^2$ stability `(4.14)`.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 4.3, Lemma 4.3 (i)–(ii)
  (`(4.13)`–`(4.14)`, `(4.16)`–`(4.18)`, lines 979–1289).
* `main.tex`, Section 4.3, Theorem 4.3 (`(4.36)`, lines 2003–2017):
  smooth-region plus front-layer $L^2(\Omega)$ error splitting.
-/

public section

noncomputable section

open FiniteElement.MixedCEM

namespace Papers.arxiv_2607_15063

/-! ### 1. Discrete $L^\infty$ Pressure Norm, CFL Condition, and Explicit Stability Constants -/

/-- Discrete $L^\infty(\Omega)$ norm $\|q\|_{L^\infty(\Omega)} = \max_{K^h \in \mathcal{T}_h}
|q|_{K^h}|$ of a piecewise-constant field $q \in Q_h$. -/
def linfPressNorm (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ |q p.1 p.2|)

theorem linfPressNorm_def (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) :
    linfPressNorm G q =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ |q p.1 p.2|) :=
  by rfl

theorem abs_le_linfPressNorm (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    |q i j| ≤ linfPressNorm G q :=
  Finset.le_sup' (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ |q p.1 p.2|) (Finset.mem_univ (i, j))

theorem linfPressNorm_nonneg (G : NestedGrid2D) (q : P0Space G.fineN1 G.fineN2) :
    0 ≤ linfPressNorm G q :=
  (abs_nonneg _).trans (abs_le_linfPressNorm G q ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩)

@[simp]
theorem linfPressNorm_zero (G : NestedGrid2D) : linfPressNorm G 0 = 0 := by
  apply le_antisymm _ (linfPressNorm_nonneg G 0)
  rw [linfPressNorm_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ by simp

/-- Hyperbolic upwind CFL condition ensuring nonnegativity of the diagonal convex-combination
weight in the explicit Buckley–Leverett update $\mathcal{L}_u$. -/
def UpwindCFLCondition (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (u : RT0Space G.fineN1 G.fineN2) : Prop :=
  ∀ (i : Fin G.fineN1) (j : Fin G.fineN2),
    (Δt / (F.porosity * G.cellArea i j)) *
      (∑ d : Dir2D,
        if 0 < cellOutwardFlux u i j d then
          edgeLength G i j d * cellOutwardFlux u i j d * F.lipFracFlow
        else 0) ≤ 1

theorem upwindCFLCondition_def (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (u : RT0Space G.fineN1 G.fineN2) :
    UpwindCFLCondition G F Δt u =
      (∀ (i : Fin G.fineN1) (j : Fin G.fineN2),
        (Δt / (F.porosity * G.cellArea i j)) *
          (∑ d : Dir2D,
            if 0 < cellOutwardFlux u i j d then
              edgeLength G i j d * cellOutwardFlux u i j d * F.lipFracFlow
            else 0) ≤ 1) := by rfl

@[simp]
theorem upwindCFLCondition_iff (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (u : RT0Space G.fineN1 G.fineN2) :
    UpwindCFLCondition G F Δt u ↔
      ∀ (i : Fin G.fineN1) (j : Fin G.fineN2),
        (Δt / (F.porosity * G.cellArea i j)) *
          (∑ d : Dir2D,
            if 0 < cellOutwardFlux u i j d then
              edgeLength G i j d * cellOutwardFlux u i j d * F.lipFracFlow
            else 0) ≤ 1 := Iff.rfl

private lemma sum_edgeLength_div_cellArea_le (G : NestedGrid2D)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (∑ d : Dir2D, edgeLength G i j d) / G.cellArea i j ≤ 4 / G.fineMinWidth := by
  have hw1 : 0 < G.fineWidth1 i := G.fineWidth1_pos i
  have hw2 : 0 < G.fineWidth2 j := G.fineWidth2_pos j
  have hmin : 0 < G.fineMinWidth := G.fineMinWidth_pos
  have hsplit : (∑ d : Dir2D, edgeLength G i j d) / G.cellArea i j =
      2 / G.fineWidth2 j + 2 / G.fineWidth1 i := by
    rw [sum_edgeLength, G.cellArea_def]
    field_simp
  rw [hsplit]
  have h1 : 2 / G.fineWidth2 j ≤ 2 / G.fineMinWidth :=
    div_le_div_of_nonneg_left (by norm_num) hmin (G.fineMinWidth_le_width2 j)
  have h2 : 2 / G.fineWidth1 i ≤ 2 / G.fineMinWidth :=
    div_le_div_of_nonneg_left (by norm_num) hmin (G.fineMinWidth_le_width1 i)
  have h4 : 2 / G.fineMinWidth + 2 / G.fineMinWidth = 4 / G.fineMinWidth := by ring
  linarith

/-- Global $L^\infty$ CFL condition `4 * Δt * L_f * ‖u‖_{L^∞} / (φ * h_min) ≤ 1` implies the
cellwise upwind CFL condition `UpwindCFLCondition`. -/
theorem upwindCFLCondition_of_linfVelNorm_le (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt : ℝ}
    (hΔt : 0 ≤ Δt) (u : RT0Space G.fineN1 G.fineN2)
    (hcfl : (4 * Δt * F.lipFracFlow * linfVelNorm G u) / (F.porosity * G.fineMinWidth) ≤ 1) :
    UpwindCFLCondition G F Δt u := by
  intro i j
  have hφ : 0 < F.porosity := F.porosity_pos
  have hA : 0 < G.cellArea i j := G.cellArea_pos i j
  have hmin : 0 < G.fineMinWidth := G.fineMinWidth_pos
  have hsum : (∑ d : Dir2D,
      if 0 < cellOutwardFlux u i j d then
        edgeLength G i j d * cellOutwardFlux u i j d * F.lipFracFlow
      else 0) ≤
      (∑ d : Dir2D, edgeLength G i j d) * (F.lipFracFlow * linfVelNorm G u) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    split_ifs with hpos
    · have habs : cellOutwardFlux u i j d ≤ linfVelNorm G u := by
        rw [← abs_of_pos hpos]
        exact abs_cellOutwardFlux_le_linfVelNorm G u i j d
      calc edgeLength G i j d * cellOutwardFlux u i j d * F.lipFracFlow
          ≤ edgeLength G i j d * linfVelNorm G u * F.lipFracFlow :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left habs (edgeLength_nonneg G i j d)) F.lipFracFlow_nonneg
        _ = edgeLength G i j d * (F.lipFracFlow * linfVelNorm G u) := by ring
    · exact mul_nonneg (edgeLength_nonneg G i j d)
        (mul_nonneg F.lipFracFlow_nonneg (linfVelNorm_nonneg G u))
  have harea := sum_edgeLength_div_cellArea_le G i j
  have hfac_nn : 0 ≤ Δt * F.lipFracFlow * linfVelNorm G u / F.porosity :=
    div_nonneg (mul_nonneg (mul_nonneg hΔt F.lipFracFlow_nonneg) (linfVelNorm_nonneg G u)) hφ.le
  calc (Δt / (F.porosity * G.cellArea i j)) *
        (∑ d : Dir2D,
          if 0 < cellOutwardFlux u i j d then
            edgeLength G i j d * cellOutwardFlux u i j d * F.lipFracFlow
          else 0)
      ≤ (Δt / (F.porosity * G.cellArea i j)) *
          ((∑ d : Dir2D, edgeLength G i j d) * (F.lipFracFlow * linfVelNorm G u)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hΔt (mul_pos hφ hA).le)
    _ = ((∑ d : Dir2D, edgeLength G i j d) / G.cellArea i j) *
          (Δt * F.lipFracFlow * linfVelNorm G u / F.porosity) := by ring
    _ ≤ (4 / G.fineMinWidth) * (Δt * F.lipFracFlow * linfVelNorm G u / F.porosity) :=
        mul_le_mul_of_nonneg_right harea hfac_nn
    _ = (4 * Δt * F.lipFracFlow * linfVelNorm G u) / (F.porosity * G.fineMinWidth) := by ring
    _ ≤ 1 := hcfl

/-- Explicit smooth-region stability constant
$C_{\mathrm{st}} = \phi^{-1}\bigl(L_f \|F_t\|_{L^\infty(\Omega)} +
\frac{2 L_{df,w} \zeta_h}{h_{\min}\sqrt{\kappa_{\min}}} \|u\|_{L^\infty(\Omega)}\bigr)$
(`(4.14)`, `(4.16)`). -/
def smoothStabConst (G : NestedGrid2D) (F : TwoPhaseFluid) (κmin ζh : ℝ)
    (Ft : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) : ℝ :=
  F.porosity⁻¹ *
    (F.lipFracFlow * linfPressNorm G Ft +
      2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) * linfVelNorm G u)

theorem smoothStabConst_def (G : NestedGrid2D) (F : TwoPhaseFluid) (κmin ζh : ℝ)
    (Ft : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    smoothStabConst G F κmin ζh Ft u =
      F.porosity⁻¹ *
        (F.lipFracFlow * linfPressNorm G Ft +
          2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) * linfVelNorm G u) := by rfl

theorem smoothStabConst_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) {κmin ζh : ℝ}
    (hκmin : 0 < κmin) (hζh : 0 ≤ ζh)
    (Ft : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    0 ≤ smoothStabConst G F κmin ζh Ft u := by
  rw [smoothStabConst_def]
  have h1 : 0 ≤ F.lipFracFlow * linfPressNorm G Ft :=
    mul_nonneg F.lipFracFlow_nonneg (linfPressNorm_nonneg G Ft)
  have h2 : 0 ≤ 2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) * linfVelNorm G u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) F.LdfW_nonneg) hζh)
      (mul_pos G.fineMinWidth_pos (Real.sqrt_pos.mpr hκmin)).le) (linfVelNorm_nonneg G u)
  exact mul_nonneg (inv_nonneg.mpr F.porosity_pos.le) (add_nonneg h1 h2)

theorem smoothStabConst_le_of_bounds (G : NestedGrid2D) (F : TwoPhaseFluid) {κmin ζh Mf U : ℝ}
    (hκmin : 0 < κmin) (hζh : 0 ≤ ζh)
    {Ft : P0Space G.fineN1 G.fineN2} {u : RT0Space G.fineN1 G.fineN2}
    (hFt : linfPressNorm G Ft ≤ Mf) (hu : linfVelNorm G u ≤ U) :
    smoothStabConst G F κmin ζh Ft u ≤
      F.porosity⁻¹ *
        (F.lipFracFlow * Mf + 2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) * U) := by
  rw [smoothStabConst_def]
  have hcoeff : 0 ≤ 2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) F.LdfW_nonneg) hζh)
      (mul_pos G.fineMinWidth_pos (Real.sqrt_pos.mpr hκmin)).le
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hFt F.lipFracFlow_nonneg)
      (mul_le_mul_of_nonneg_left hu hcoeff))
    (inv_nonneg.mpr F.porosity_pos.le)

/-- Explicit smooth-region velocity-perturbation constant
$C_{\mathrm{v}} = \sqrt{24 (h / h_{\min})} \, \phi^{-1} L_f \zeta_h h_{\min}^{-1}$
(`(4.15)`, `(4.21)`). -/
def smoothVelConst (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) : ℝ :=
  Real.sqrt (24 * (G.fineMeshSize / G.fineMinWidth)) *
    F.porosity⁻¹ * F.lipFracFlow * ζh / G.fineMinWidth

theorem smoothVelConst_def (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) :
    smoothVelConst G F ζh =
      Real.sqrt (24 * (G.fineMeshSize / G.fineMinWidth)) *
        F.porosity⁻¹ * F.lipFracFlow * ζh / G.fineMinWidth := by rfl

theorem smoothVelConst_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) {ζh : ℝ} (hζh : 0 ≤ ζh) :
    0 ≤ smoothVelConst G F ζh := by
  rw [smoothVelConst_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (inv_nonneg.mpr F.porosity_pos.le)) F.lipFracFlow_nonneg) hζh) G.fineMinWidth_pos.le

theorem smoothVelConst_uniform (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ)
    (hunif : G.fineMeshSize = G.fineMinWidth) :
    smoothVelConst G F ζh =
      2 * Real.sqrt 6 * F.porosity⁻¹ * F.lipFracFlow * ζh / G.fineMinWidth := by
  rw [smoothVelConst_def, hunif, div_self G.fineMinWidth_pos.ne', mul_one]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h24 : Real.sqrt (24 : ℝ) = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 4 * 6 by norm_num, Real.sqrt_mul (by norm_num), h4]
  rw [h24]

/-! ### 2. Front-Layer $L^2$ Contribution `(4.13)` and Smooth + Front Decomposition `(4.36)` -/

/-- **Lemma 4.3 (i)** (`(4.13)`, area form): under $0 \le S_w^h, S_w^H \le 1$, the front-layer
saturation error satisfies $\|S_w^h - S_w^H\|_{L^2(\Omega_{\mathcal{B}})} \le
|\Omega_{\mathcal{B}}|^{1/2}$. -/
theorem frontLayer_l2_error_le_sqrt_area (G : NestedGrid2D)
    (Bcells : Finset (Fin G.fineN1 × Fin G.fineN2))
    {Sw_h Sw_H : P0Space G.fineN1 G.fineN2}
    (hSw_h : ∀ i j, Sw_h i j ∈ Set.Icc (0 : ℝ) 1)
    (hSw_H : ∀ i j, Sw_H i j ∈ Set.Icc (0 : ℝ) 1) :
    l2PressureNormOn G Bcells (Sw_h - Sw_H) ≤
      Real.sqrt (∑ p ∈ Bcells, G.cellArea p.1 p.2) := by
  rw [l2PressureNormOn_def]
  apply Real.sqrt_le_sqrt
  rw [l2PressureFormOn_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1 := hSw_h p.1 p.2
  have h2 := hSw_H p.1 p.2
  have habs : |Sw_h p.1 p.2 - Sw_H p.1 p.2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsq : (Sw_h p.1 p.2 - Sw_H p.1 p.2) * (Sw_h p.1 p.2 - Sw_H p.1 p.2) ≤ 1 := by
    have hsq' : |Sw_h p.1 p.2 - Sw_H p.1 p.2| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, sq, one_pow] at hsq'
    exact hsq'
  simp only [Pi.sub_apply]
  calc G.cellArea p.1 p.2 * (Sw_h p.1 p.2 - Sw_H p.1 p.2) * (Sw_h p.1 p.2 - Sw_H p.1 p.2)
      = G.cellArea p.1 p.2 * ((Sw_h p.1 p.2 - Sw_H p.1 p.2) * (Sw_h p.1 p.2 - Sw_H p.1 p.2)) := by
        ring
    _ ≤ G.cellArea p.1 p.2 * 1 := mul_le_mul_of_nonneg_left hsq (G.cellArea_pos p.1 p.2).le
    _ = G.cellArea p.1 p.2 := mul_one _

/-- **Lemma 4.3 (i)** (`(4.13)`): under $0 \le S_w^h, S_w^H \le 1$ and
$|\Omega_{\mathcal{B}}| \le \delta_h$, $\|S_w^h - S_w^H\|_{L^2(\Omega_{\mathcal{B}})} \le
\delta_h^{1/2}$. -/
theorem frontLayer_l2_error_le (G : NestedGrid2D)
    (Bcells : Finset (Fin G.fineN1 × Fin G.fineN2))
    {Sw_h Sw_H : P0Space G.fineN1 G.fineN2}
    (hSw_h : ∀ i j, Sw_h i j ∈ Set.Icc (0 : ℝ) 1)
    (hSw_H : ∀ i j, Sw_H i j ∈ Set.Icc (0 : ℝ) 1)
    {δh : ℝ} (harea : ∑ p ∈ Bcells, G.cellArea p.1 p.2 ≤ δh) :
    l2PressureNormOn G Bcells (Sw_h - Sw_H) ≤ Real.sqrt δh :=
  (frontLayer_l2_error_le_sqrt_area G Bcells hSw_h hSw_H).trans (Real.sqrt_le_sqrt harea)

/-- Orthogonal $L^2(\Omega)$ decomposition into smooth region `Gcells` and front layer
`G.fullCells \ Gcells`. -/
theorem l2PressureNormOn_fullCells_le_smooth_add_front (G : NestedGrid2D)
    (Gcells : Finset (Fin G.fineN1 × Fin G.fineN2))
    (eS : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G G.fullCells eS ≤
      l2PressureNormOn G Gcells eS + l2PressureNormOn G (G.fullCells \ Gcells) eS := by
  have hunion : Gcells ∪ (G.fullCells \ Gcells) = G.fullCells := by
    rw [G.fullCells_eq_univ, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hdisj : Disjoint Gcells (G.fullCells \ Gcells) := disjoint_sdiff_self_right
  have ha : 0 ≤ l2PressureNormOn G Gcells eS := l2PressureNormOn_nonneg G Gcells eS
  have hb : 0 ≤ l2PressureNormOn G (G.fullCells \ Gcells) eS :=
    l2PressureNormOn_nonneg G (G.fullCells \ Gcells) eS
  have hsplit : l2PressureFormOn G G.fullCells eS eS =
      l2PressureFormOn G Gcells eS eS + l2PressureFormOn G (G.fullCells \ Gcells) eS eS := by
    conv_lhs => rw [← hunion]
    exact l2PressureFormOn_union_disjoint G hdisj eS eS
  have hsq : l2PressureNormOn G G.fullCells eS ^ 2 ≤
      (l2PressureNormOn G Gcells eS + l2PressureNormOn G (G.fullCells \ Gcells) eS) ^ 2 := by
    rw [sq_l2PressureNormOn G G.fullCells eS, add_sq, sq_l2PressureNormOn G Gcells eS,
      sq_l2PressureNormOn G (G.fullCells \ Gcells) eS]
    nlinarith [l2PressureFormOn_self_nonneg G Gcells eS,
      l2PressureFormOn_self_nonneg G (G.fullCells \ Gcells) eS]
  calc l2PressureNormOn G G.fullCells eS
      = Real.sqrt (l2PressureNormOn G G.fullCells eS ^ 2) :=
        (Real.sqrt_sq (l2PressureNormOn_nonneg G G.fullCells eS)).symm
    _ ≤ Real.sqrt ((l2PressureNormOn G Gcells eS +
          l2PressureNormOn G (G.fullCells \ Gcells) eS) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2PressureNormOn G Gcells eS + l2PressureNormOn G (G.fullCells \ Gcells) eS :=
        Real.sqrt_sq (add_nonneg ha hb)

/-- Smooth-region plus front-layer $L^2(\Omega)$ error bound `(4.36)` (`main.tex:2013–2017`). -/
theorem l2PressureNormOn_fullCells_le_smooth_add_sqrt_area (G : NestedGrid2D)
    (Gcells : Finset (Fin G.fineN1 × Fin G.fineN2))
    {Sw_h Sw_H : P0Space G.fineN1 G.fineN2}
    (hSw_h : ∀ i j, Sw_h i j ∈ Set.Icc (0 : ℝ) 1)
    (hSw_H : ∀ i j, Sw_H i j ∈ Set.Icc (0 : ℝ) 1)
    {δh : ℝ} (harea : ∑ p ∈ G.fullCells \ Gcells, G.cellArea p.1 p.2 ≤ δh) :
    l2PressureNormOn G G.fullCells (Sw_h - Sw_H) ≤
      l2PressureNormOn G Gcells (Sw_h - Sw_H) + Real.sqrt δh := by
  linarith [l2PressureNormOn_fullCells_le_smooth_add_front G Gcells (Sw_h - Sw_H),
    frontLayer_l2_error_le G (G.fullCells \ Gcells) hSw_h hSw_H harea]

/-! ### 3. Discrete Cauchy–Schwarz, Flux Conservation `(4.18)`, and Smooth Stability `(4.14)` -/

private lemma sum_mul_sq_le_sq_mul_sq_finset {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : 0 ≤ ∑ i ∈ s, (f a * g i - g a * f i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp : (∑ i ∈ s, (f a * g i - g a * f i) ^ 2) =
        f a ^ 2 * (∑ i ∈ s, g i ^ 2) - 2 * f a * g a * (∑ i ∈ s, f i * g i) +
          g a ^ 2 * (∑ i ∈ s, f i ^ 2) := by
      have hterm : ∀ i ∈ s, (f a * g i - g a * f i) ^ 2 =
          f a ^ 2 * g i ^ 2 - 2 * f a * g a * (f i * g i) + g a ^ 2 * f i ^ 2 := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith

private lemma sq_sum_weighted_le {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (y : ι → ℝ) :
    (∑ i ∈ s, w i * y i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * y i ^ 2) := by
  have h1 : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * y i)) = ∑ i ∈ s, w i * y i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have h2 : (∑ i ∈ s, Real.sqrt (w i) ^ 2) = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi)
  have h3 : (∑ i ∈ s, (Real.sqrt (w i) * y i) ^ 2) = ∑ i ∈ s, w i * y i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hcs := sum_mul_sq_le_sq_mul_sq_finset s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ Real.sqrt (w i) * y i)
  rwa [h1, h2, h3] at hcs

private lemma sq_add_sum_weighted_le {ι : Type*} (s : Finset ι) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (y₀ : ℝ) (y : ι → ℝ) :
    (w₀ * y₀ + ∑ i ∈ s, w i * y i) ^ 2 ≤
      (w₀ + ∑ i ∈ s, w i) * (w₀ * y₀ ^ 2 + ∑ i ∈ s, w i * y i ^ 2) := by
  have hcs := sq_sum_weighted_le s hw y
  have hdiff : 0 ≤ ∑ i ∈ s, w i * (y₀ - y i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hexp : (∑ i ∈ s, w i * (y₀ - y i) ^ 2) =
      (∑ i ∈ s, w i) * y₀ ^ 2 - 2 * y₀ * (∑ i ∈ s, w i * y i) + ∑ i ∈ s, w i * y i ^ 2 := by
    have hterm : ∀ i ∈ s, w i * (y₀ - y i) ^ 2 =
        w i * y₀ ^ 2 - 2 * y₀ * (w i * y i) + w i * y i ^ 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  nlinarith

private def posFlux (x : ℝ) : ℝ := if 0 < x then x else 0

private def negFlux (x : ℝ) : ℝ := if x < 0 then -x else 0

private lemma posFlux_nonneg (x : ℝ) : 0 ≤ posFlux x := by
  dsimp only [posFlux]; split_ifs with h
  · exact h.le
  · exact le_rfl

private lemma negFlux_nonneg (x : ℝ) : 0 ≤ negFlux x := by
  dsimp only [negFlux]; split_ifs with h
  · linarith
  · exact le_rfl

private lemma max_zero_eq_posFlux (x : ℝ) : max x 0 = posFlux x := by
  dsimp only [posFlux]; split_ifs with h
  · exact max_eq_left h.le
  · exact max_eq_right (not_lt.mp h)

private lemma min_zero_eq_neg_negFlux (x : ℝ) : min x 0 = -negFlux x := by
  dsimp only [negFlux]; split_ifs with h
  · rw [min_eq_left h.le, neg_neg]
  · rw [min_eq_right (not_lt.mp h), neg_zero]

private lemma posFlux_sub_negFlux (x : ℝ) : posFlux x - negFlux x = x := by
  dsimp only [posFlux, negFlux]; split_ifs <;> linarith

private lemma posFlux_neg (x : ℝ) : posFlux (-x) = negFlux x := by
  dsimp only [posFlux, negFlux]; split_ifs <;> linarith

private lemma negFlux_le_abs (x : ℝ) : negFlux x ≤ |x| := by
  dsimp only [negFlux]; split_ifs with h
  · rw [abs_of_neg h]
  · exact abs_nonneg x

private def secantField (F : TwoPhaseFluid) {M₁ M₂ : ℕ} (S₁ S₂ : P0Space M₁ M₂) :
    P0Space M₁ M₂ :=
  fun i j ↦ F.secantFracFlow (S₁ i j) (S₂ i j)

private lemma secantField_apply (F : TwoPhaseFluid) {M₁ M₂ : ℕ} (S₁ S₂ : P0Space M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) :
    secantField F S₁ S₂ i j = F.secantFracFlow (S₁ i j) (S₂ i j) := by rfl

private lemma neighborVal_sub {M₁ M₂ : ℕ} (S₁ S₂ : P0Space M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    neighborVal (S₁ - S₂) i j d = neighborVal S₁ i j d - neighborVal S₂ i j d := by
  simp only [neighborVal_apply, Pi.sub_apply]

private lemma neighborVal_secantField (F : TwoPhaseFluid) {M₁ M₂ : ℕ} (S₁ S₂ : P0Space M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    neighborVal (secantField F S₁ S₂) i j d =
      F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) := by
  simp only [neighborVal_apply, secantField_apply]

private lemma neighborVal_mem_Icc {M₁ M₂ : ℕ} {S : P0Space M₁ M₂}
    (hS : ∀ i j, S i j ∈ Set.Icc (0 : ℝ) 1) (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    neighborVal S i j d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [neighborVal_apply]; exact hS _ _

private lemma upwindUpdateOp_sub_linear (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    (Fw : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2)
    {S₁ S₂ : P0Space G.fineN1 G.fineN2}
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1)
    (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (upwindUpdateOp G F Δt Fw u S₁ - upwindUpdateOp G F Δt Fw u S₂) i j =
      (1 - (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (S₁ i j) (S₂ i j)) * (S₁ - S₂) i j +
      (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) *
          (neighborVal S₁ i j d - neighborVal S₂ i j d) := by
  simp only [Pi.sub_apply, upwindUpdateOp_apply]
  have hsum :
      (∑ d : Dir2D, edgeLength G i j d *
        (max (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (S₁ i j) +
          min (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (neighborVal S₁ i j d))) -
      (∑ d : Dir2D, edgeLength G i j d *
        (max (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (S₂ i j) +
          min (cellOutwardFlux u i j d) 0 * F.fracFlow .wetting (neighborVal S₂ i j d))) =
      (∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
        F.secantFracFlow (S₁ i j) (S₂ i j)) * (S₁ i j - S₂ i j) -
      ∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
        F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) *
        (neighborVal S₁ i j d - neighborVal S₂ i j d) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hsec1 := F.fracFlow_sub_eq_secantFracFlow_mul (hS₁ i j) (hS₂ i j)
    have hsec2 := F.fracFlow_sub_eq_secantFracFlow_mul
      (neighborVal_mem_Icc hS₁ i j d) (neighborVal_mem_Icc hS₂ i j d)
    rw [max_zero_eq_posFlux, min_zero_eq_neg_negFlux]
    linear_combination edgeLength G i j d * posFlux (cellOutwardFlux u i j d) * hsec1 -
      edgeLength G i j d * negFlux (cellOutwardFlux u i j d) * hsec2
  linear_combination -(Δt / (F.porosity * G.cellArea i j)) * hsum

/-- Secant weight-sum bound `(4.16)` (`main.tex:1083–1136`): on every cell `(i, j) ∈ G_next`,
the convex-combination weight sum $r_{i,j}$ satisfies
$0 \le r_{i,j} \le 1 + C_{\mathrm{st}} \Delta t$. -/
theorem upwind_weight_sum_le (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt κmin ζh : ℝ}
    (hΔt : 0 ≤ Δt) (hκmin : 0 < κmin) (hζh : 0 ≤ ζh)
    (Ft : P0Space G.fineN1 G.fineN2) {u : RT0Space G.fineN1 G.fineN2}
    (hu_noflow : u ∈ globalNoFlowSubmodule G)
    (hu_div : ∀ i j, RT0Space.divOp G u i j = Ft i j)
    (hcfl : UpwindCFLCondition G F Δt u)
    {S₁ S₂ : P0Space G.fineN1 G.fineN2}
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1)
    (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    {G_curr G_next : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hsub : G_next ⊆ G_curr)
    (hclosed : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux u p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hjump : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      |neighborVal S₁ i j d - S₁ i j| + |neighborVal S₂ i j d - S₂ i j| ≤
        ζh / Real.sqrt κmin)
    {i : Fin G.fineN1} {j : Fin G.fineN2} (hij : (i, j) ∈ G_next) :
    0 ≤ (1 - (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d *
          (if 0 < cellOutwardFlux u i j d then cellOutwardFlux u i j d else 0) *
          F.secantFracFlow (S₁ i j) (S₂ i j)) ∧
      (1 - (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d *
          (if 0 < cellOutwardFlux u i j d then cellOutwardFlux u i j d else 0) *
          F.secantFracFlow (S₁ i j) (S₂ i j)) +
        (Δt / (F.porosity * G.cellArea i j)) *
          ∑ d : Dir2D, edgeLength G i j d *
            (if cellOutwardFlux u i j d < 0 then -cellOutwardFlux u i j d else 0) *
            F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) ≤
        1 + smoothStabConst G F κmin ζh Ft u * Δt := by
  change 0 ≤ (1 - (Δt / (F.porosity * G.cellArea i j)) *
      ∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
        F.secantFracFlow (S₁ i j) (S₂ i j)) ∧
    (1 - (Δt / (F.porosity * G.cellArea i j)) *
      ∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
        F.secantFracFlow (S₁ i j) (S₂ i j)) +
      (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) ≤
      1 + smoothStabConst G F κmin ζh Ft u * Δt
  have hφ : 0 < F.porosity := F.porosity_pos
  have hA : 0 < G.cellArea i j := G.cellArea_pos i j
  have hcoeff_nn : 0 ≤ Δt / (F.porosity * G.cellArea i j) := div_nonneg hΔt (mul_pos hφ hA).le
  have hθ_nn : 0 ≤ F.secantFracFlow (S₁ i j) (S₂ i j) :=
    F.secantFracFlow_nonneg (hS₁ i j) (hS₂ i j)
  have hθ_le : F.secantFracFlow (S₁ i j) (S₂ i j) ≤ F.lipFracFlow :=
    F.secantFracFlow_le_lipFracFlow (hS₁ i j) (hS₂ i j)
  have hdiag : 0 ≤ 1 - (Δt / (F.porosity * G.cellArea i j)) *
      ∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
        F.secantFracFlow (S₁ i j) (S₂ i j) := by
    have hsum : (∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (S₁ i j) (S₂ i j)) ≤
        ∑ d : Dir2D, if 0 < cellOutwardFlux u i j d then
          edgeLength G i j d * cellOutwardFlux u i j d * F.lipFracFlow else 0 := by
      refine Finset.sum_le_sum fun d _ ↦ ?_
      dsimp only [posFlux]
      split_ifs with hpos
      · exact mul_le_mul_of_nonneg_left hθ_le
          (mul_nonneg (edgeLength_nonneg G i j d) hpos.le)
      · simp
    linarith [hcfl i j, mul_le_mul_of_nonneg_left hsum hcoeff_nn]
  refine ⟨hdiag, ?_⟩
  have hdiv_sum : (∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux u i j d) =
      G.cellArea i j * Ft i j := by
    rw [sum_edgeLength_mul_cellOutwardFlux, hu_div i j]
  have hid :
      (∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
        F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d)) -
      (∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
        F.secantFracFlow (S₁ i j) (S₂ i j)) =
      -(G.cellArea i j * Ft i j) * F.secantFracFlow (S₁ i j) (S₂ i j) +
        ∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
          (F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
            F.secantFracFlow (S₁ i j) (S₂ i j)) := by
    have hmul_div : -(G.cellArea i j * Ft i j) * F.secantFracFlow (S₁ i j) (S₂ i j) =
        -((∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux u i j d) *
          F.secantFracFlow (S₁ i j) (S₂ i j)) := by rw [hdiv_sum]; ring
    rw [hmul_div, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hp := posFlux_sub_negFlux (cellOutwardFlux u i j d)
    linear_combination -edgeLength G i j d * F.secantFracFlow (S₁ i j) (S₂ i j) * hp
  have hterm1 : (Δt / (F.porosity * G.cellArea i j)) *
      (-(G.cellArea i j * Ft i j) * F.secantFracFlow (S₁ i j) (S₂ i j)) ≤
      F.porosity⁻¹ * (F.lipFracFlow * linfPressNorm G Ft) * Δt := by
    have heq : (Δt / (F.porosity * G.cellArea i j)) *
        (-(G.cellArea i j * Ft i j) * F.secantFracFlow (S₁ i j) (S₂ i j)) =
        F.porosity⁻¹ * ((-Ft i j) * F.secantFracFlow (S₁ i j) (S₂ i j)) * Δt := by
      field_simp [hφ.ne', hA.ne']
    rw [heq]
    have hprod : (-Ft i j) * F.secantFracFlow (S₁ i j) (S₂ i j) ≤
        F.lipFracFlow * linfPressNorm G Ft := by
      calc (-Ft i j) * F.secantFracFlow (S₁ i j) (S₂ i j)
          ≤ |-Ft i j| * F.secantFracFlow (S₁ i j) (S₂ i j) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hθ_nn
        _ = |Ft i j| * F.secantFracFlow (S₁ i j) (S₂ i j) := by rw [abs_neg]
        _ ≤ linfPressNorm G Ft * F.lipFracFlow :=
            mul_le_mul (abs_le_linfPressNorm G Ft i j) hθ_le hθ_nn (linfPressNorm_nonneg G Ft)
        _ = F.lipFracFlow * linfPressNorm G Ft := mul_comm _ _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hφ.le)) hΔt
  have hdiff_bound : ∀ d : Dir2D,
      negFlux (cellOutwardFlux u i j d) *
        (F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
          F.secantFracFlow (S₁ i j) (S₂ i j)) ≤
      (F.LdfW / 2) * (ζh / Real.sqrt κmin) * linfVelNorm G u := by
    intro d
    by_cases hneg : cellOutwardFlux u i j d < 0
    · have hbdry : isBdryEdge G i j d = false := by
        cases hb : isBdryEdge G i j d
        · rfl
        · exfalso
          linarith [cellOutwardFlux_eq_zero_of_isBdryEdge_of_mem_globalNoFlow hu_noflow hb]
      have hnbr_mem : neighborCell G i j d ∈ G_curr := hclosed (i, j) hij d hneg
      have hsec_diff :
          F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
            F.secantFracFlow (S₁ i j) (S₂ i j) ≤
          (F.LdfW / 2) * (ζh / Real.sqrt κmin) := by
        calc F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
              F.secantFracFlow (S₁ i j) (S₂ i j)
            ≤ |F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
                F.secantFracFlow (S₁ i j) (S₂ i j)| := le_abs_self _
          _ ≤ (F.LdfW / 2) *
                (|neighborVal S₁ i j d - S₁ i j| + |neighborVal S₂ i j d - S₂ i j|) :=
              F.abs_secantFracFlow_sub_le
                (neighborVal_mem_Icc hS₁ i j d) (neighborVal_mem_Icc hS₂ i j d)
                (hS₁ i j) (hS₂ i j)
          _ ≤ (F.LdfW / 2) * (ζh / Real.sqrt κmin) :=
              mul_le_mul_of_nonneg_left
                (hjump i j (hsub hij) d hbdry hnbr_mem)
                (div_nonneg F.LdfW_nonneg (by norm_num))
      have hflux_le : negFlux (cellOutwardFlux u i j d) ≤ linfVelNorm G u :=
        (negFlux_le_abs _).trans (abs_cellOutwardFlux_le_linfVelNorm G u i j d)
      have hbase_nn : 0 ≤ (F.LdfW / 2) * (ζh / Real.sqrt κmin) :=
        mul_nonneg (div_nonneg F.LdfW_nonneg (by norm_num))
          (div_nonneg hζh (Real.sqrt_pos.mpr hκmin).le)
      calc negFlux (cellOutwardFlux u i j d) *
            (F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
              F.secantFracFlow (S₁ i j) (S₂ i j))
          ≤ negFlux (cellOutwardFlux u i j d) * ((F.LdfW / 2) * (ζh / Real.sqrt κmin)) :=
            mul_le_mul_of_nonneg_left hsec_diff (negFlux_nonneg _)
        _ ≤ linfVelNorm G u * ((F.LdfW / 2) * (ζh / Real.sqrt κmin)) :=
            mul_le_mul_of_nonneg_right hflux_le hbase_nn
        _ = (F.LdfW / 2) * (ζh / Real.sqrt κmin) * linfVelNorm G u := mul_comm _ _
    · have hnf0 : negFlux (cellOutwardFlux u i j d) = 0 := by
        dsimp only [negFlux]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg
      rw [hnf0, zero_mul]
      exact mul_nonneg (mul_nonneg (div_nonneg F.LdfW_nonneg (by norm_num))
        (div_nonneg hζh (Real.sqrt_pos.mpr hκmin).le)) (linfVelNorm_nonneg G u)
  have hterm2 : (Δt / (F.porosity * G.cellArea i j)) *
      (∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
        (F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
          F.secantFracFlow (S₁ i j) (S₂ i j))) ≤
      F.porosity⁻¹ * (2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) *
        linfVelNorm G u) * Δt := by
    have hsum_le :
        (∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
          (F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
            F.secantFracFlow (S₁ i j) (S₂ i j))) ≤
        (∑ d : Dir2D, edgeLength G i j d) *
          ((F.LdfW / 2) * (ζh / Real.sqrt κmin) * linfVelNorm G u) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdiff_bound d) (edgeLength_nonneg G i j d)
    have hbase_nn : 0 ≤ (F.LdfW / 2) * (ζh / Real.sqrt κmin) * linfVelNorm G u :=
      mul_nonneg (mul_nonneg (div_nonneg F.LdfW_nonneg (by norm_num))
        (div_nonneg hζh (Real.sqrt_pos.mpr hκmin).le)) (linfVelNorm_nonneg G u)
    have hsqrt_ne : Real.sqrt κmin ≠ 0 := (Real.sqrt_pos.mpr hκmin).ne'
    have hmin_ne : G.fineMinWidth ≠ 0 := G.fineMinWidth_pos.ne'
    calc (Δt / (F.porosity * G.cellArea i j)) *
          (∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
            (F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) -
              F.secantFracFlow (S₁ i j) (S₂ i j)))
        ≤ (Δt / (F.porosity * G.cellArea i j)) *
            ((∑ d : Dir2D, edgeLength G i j d) *
              ((F.LdfW / 2) * (ζh / Real.sqrt κmin) * linfVelNorm G u)) :=
          mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
      _ = F.porosity⁻¹ * (((∑ d : Dir2D, edgeLength G i j d) / G.cellArea i j) *
            ((F.LdfW / 2) * (ζh / Real.sqrt κmin) * linfVelNorm G u)) * Δt := by ring
      _ ≤ F.porosity⁻¹ * ((4 / G.fineMinWidth) *
            ((F.LdfW / 2) * (ζh / Real.sqrt κmin) * linfVelNorm G u)) * Δt :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (sum_edgeLength_div_cellArea_le G i j) hbase_nn)
              (inv_nonneg.mpr hφ.le)) hΔt
      _ = F.porosity⁻¹ * (2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) *
            linfVelNorm G u) * Δt := by
          congr 1; field_simp [hmin_ne, hsqrt_ne]; ring
  rw [smoothStabConst_def, mul_add]
  have hr_eq :
      (1 - (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (S₁ i j) (S₂ i j)) +
      (Δt / (F.porosity * G.cellArea i j)) *
        ∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) =
      1 + (Δt / (F.porosity * G.cellArea i j)) *
        ((∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d)) -
        (∑ d : Dir2D, edgeLength G i j d * posFlux (cellOutwardFlux u i j d) *
          F.secantFracFlow (S₁ i j) (S₂ i j))) := by ring
  rw [hr_eq, hid, mul_add]
  linarith

/-- Discrete finite-volume flux-pairing conservation identity `(4.18)` (`main.tex:1235–1255`)
under homogeneous no-flow boundary conditions `u ∈ globalNoFlowSubmodule G`. -/
theorem upwind_flux_conservation_identity (G : NestedGrid2D) (F : TwoPhaseFluid) (Δt : ℝ)
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ globalNoFlowSubmodule G)
    (d θ : P0Space G.fineN1 G.fineN2) :
    (∑ p ∈ G.fullCells, F.porosity * G.cellArea p.1 p.2 *
      (1 - (Δt / (F.porosity * G.cellArea p.1 p.2)) *
        ∑ dir : Dir2D, if 0 < cellOutwardFlux u p.1 p.2 dir then
          edgeLength G p.1 p.2 dir * cellOutwardFlux u p.1 p.2 dir * θ p.1 p.2 else 0) *
      d p.1 p.2 ^ 2) +
    (∑ p ∈ G.fullCells, Δt *
      ∑ dir : Dir2D, if cellOutwardFlux u p.1 p.2 dir < 0 then
        edgeLength G p.1 p.2 dir * (-cellOutwardFlux u p.1 p.2 dir) *
          neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2 else 0) =
    ∑ p ∈ G.fullCells, F.porosity * G.cellArea p.1 p.2 * d p.1 p.2 ^ 2 := by
  let term : (Fin G.fineN1 × Fin G.fineN2) × Dir2D → ℝ :=
    fun t ↦ edgeLength G t.1.1 t.1.2 t.2 * posFlux (cellOutwardFlux u t.1.1 t.1.2 t.2) *
      θ t.1.1 t.1.2 * d t.1.1 t.1.2 ^ 2
  let swap : (Fin G.fineN1 × Fin G.fineN2) × Dir2D → (Fin G.fineN1 × Fin G.fineN2) × Dir2D :=
    fun t ↦ if isBdryEdge G t.1.1 t.1.2 t.2 then t
      else (neighborCell G t.1.1 t.1.2 t.2, t.2.opposite)
  have hinv : Function.Involutive swap := by
    rintro ⟨⟨i, j⟩, dir⟩
    dsimp only [swap]
    by_cases hb : isBdryEdge G i j dir = true
    · simp [hb]
    · simp only [Bool.not_eq_true] at hb
      simp [hb, isBdryEdge_neighborCell_opposite hb, neighborCell_opposite_of_not_bdry hb]
  have hswap_eq : ∀ t : (Fin G.fineN1 × Fin G.fineN2) × Dir2D,
      term (swap t) =
        edgeLength G t.1.1 t.1.2 t.2 * negFlux (cellOutwardFlux u t.1.1 t.1.2 t.2) *
          neighborVal θ t.1.1 t.1.2 t.2 * neighborVal d t.1.1 t.1.2 t.2 ^ 2 := by
    rintro ⟨⟨i, j⟩, dir⟩
    dsimp only [swap, term]
    by_cases hb : isBdryEdge G i j dir = true
    · have hu0 := cellOutwardFlux_eq_zero_of_isBdryEdge_of_mem_globalNoFlow hu hb
      have hp0 : posFlux (cellOutwardFlux u i j dir) = 0 := by simp [posFlux, hu0]
      have hn0 : negFlux (cellOutwardFlux u i j dir) = 0 := by simp [negFlux, hu0]
      simp [hb, hp0, hn0]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, edgeLength_neighborCell_opposite hb,
        cellOutwardFlux_neighborCell_opposite u hb, posFlux_neg, neighborVal_eq_neighborCell]
  have hbij : (∑ t : (Fin G.fineN1 × Fin G.fineN2) × Dir2D, term (swap t)) =
      ∑ t : (Fin G.fineN1 × Fin G.fineN2) × Dir2D, term t :=
    Equiv.sum_comp (Function.Involutive.toPerm swap hinv) term
  have hpair :
      (∑ p ∈ G.fullCells,
        ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * negFlux (cellOutwardFlux u p.1 p.2 dir) *
          neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2) =
      ∑ p ∈ G.fullCells,
        ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * posFlux (cellOutwardFlux u p.1 p.2 dir) *
          θ p.1 p.2 * d p.1 p.2 ^ 2 := by
    rw [G.fullCells_eq_univ]
    have hL : (∑ p : Fin G.fineN1 × Fin G.fineN2,
          ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * negFlux (cellOutwardFlux u p.1 p.2 dir) *
            neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2) =
        ∑ t : (Fin G.fineN1 × Fin G.fineN2) × Dir2D, term (swap t) := by
      have hL0 := Fintype.sum_prod_type
        (fun t : (Fin G.fineN1 × Fin G.fineN2) × Dir2D ↦ term (swap t))
      rw [hL0]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun dir _ ↦
        (hswap_eq (p, dir)).symm
    have hR : (∑ p : Fin G.fineN1 × Fin G.fineN2,
          ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * posFlux (cellOutwardFlux u p.1 p.2 dir) *
            θ p.1 p.2 * d p.1 p.2 ^ 2) =
        ∑ t : (Fin G.fineN1 × Fin G.fineN2) × Dir2D, term t :=
      (Fintype.sum_prod_type term).symm
    rw [hL, hR, hbij]
  have hφ : F.porosity ≠ 0 := F.porosity_pos.ne'
  have h1 : (∑ p ∈ G.fullCells, F.porosity * G.cellArea p.1 p.2 *
        (1 - (Δt / (F.porosity * G.cellArea p.1 p.2)) *
          ∑ dir : Dir2D, if 0 < cellOutwardFlux u p.1 p.2 dir then
            edgeLength G p.1 p.2 dir * cellOutwardFlux u p.1 p.2 dir * θ p.1 p.2 else 0) *
        d p.1 p.2 ^ 2) =
      (∑ p ∈ G.fullCells, F.porosity * G.cellArea p.1 p.2 * d p.1 p.2 ^ 2) -
        Δt * ∑ p ∈ G.fullCells, ∑ dir : Dir2D,
          edgeLength G p.1 p.2 dir * posFlux (cellOutwardFlux u p.1 p.2 dir) *
            θ p.1 p.2 * d p.1 p.2 ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hA : G.cellArea p.1 p.2 ≠ 0 := (G.cellArea_pos p.1 p.2).ne'
    have hif : (∑ dir : Dir2D, if 0 < cellOutwardFlux u p.1 p.2 dir then
          edgeLength G p.1 p.2 dir * cellOutwardFlux u p.1 p.2 dir * θ p.1 p.2 else 0) =
        ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * posFlux (cellOutwardFlux u p.1 p.2 dir) *
          θ p.1 p.2 := by
      refine Finset.sum_congr rfl fun dir _ ↦ ?_
      dsimp only [posFlux]; split_ifs <;> ring
    have hcancel : F.porosity * G.cellArea p.1 p.2 *
        (1 - (Δt / (F.porosity * G.cellArea p.1 p.2)) *
          ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * posFlux (cellOutwardFlux u p.1 p.2 dir) *
            θ p.1 p.2) =
        F.porosity * G.cellArea p.1 p.2 -
          Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * posFlux (cellOutwardFlux u p.1 p.2 dir) *
            θ p.1 p.2 := by
      have hdiv : F.porosity * G.cellArea p.1 p.2 * (Δt / (F.porosity * G.cellArea p.1 p.2)) = Δt :=
        mul_div_cancel₀ Δt (mul_ne_zero hφ hA)
      linear_combination -(∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
        posFlux (cellOutwardFlux u p.1 p.2 dir) * θ p.1 p.2) * hdiv
    rw [hif, hcancel, sub_mul, mul_assoc Δt, Finset.sum_mul]
  have h2 : (∑ p ∈ G.fullCells, Δt *
        ∑ dir : Dir2D, if cellOutwardFlux u p.1 p.2 dir < 0 then
          edgeLength G p.1 p.2 dir * (-cellOutwardFlux u p.1 p.2 dir) *
            neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2 else 0) =
      Δt * ∑ p ∈ G.fullCells, ∑ dir : Dir2D,
        edgeLength G p.1 p.2 dir * negFlux (cellOutwardFlux u p.1 p.2 dir) *
          neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    dsimp only [negFlux]; split_ifs <;> ring
  rw [h1, h2, hpair]
  ring

/-- **Lemma 4.3 (ii)** (squared form): smooth-region $L^2$ stability of $\mathcal{L}_u$ across
an upwind-closed smooth transition `G_curr → G_next`. -/
theorem smooth_upwind_stability_sq (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt κmin ζh : ℝ}
    (hΔt : 0 ≤ Δt) (hκmin : 0 < κmin) (hζh : 0 ≤ ζh)
    (Fw Ft : P0Space G.fineN1 G.fineN2)
    {u : RT0Space G.fineN1 G.fineN2}
    (hu_noflow : u ∈ globalNoFlowSubmodule G)
    (hu_div : ∀ i j, RT0Space.divOp G u i j = Ft i j)
    (hcfl : UpwindCFLCondition G F Δt u)
    {S₁ S₂ : P0Space G.fineN1 G.fineN2}
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1)
    (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    {G_curr G_next : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hsub : G_next ⊆ G_curr)
    (hclosed : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux u p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hjump : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      |neighborVal S₁ i j d - S₁ i j| + |neighborVal S₂ i j d - S₂ i j| ≤
        ζh / Real.sqrt κmin) :
    l2PressureFormOn G G_next
      (upwindUpdateOp G F Δt Fw u S₁ - upwindUpdateOp G F Δt Fw u S₂)
      (upwindUpdateOp G F Δt Fw u S₁ - upwindUpdateOp G F Δt Fw u S₂) ≤
    (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
      l2PressureFormOn G G_curr (S₁ - S₂) (S₁ - S₂) := by
  classical
  have hφ : 0 < F.porosity := F.porosity_pos
  let d : P0Space G.fineN1 G.fineN2 := S₁ - S₂
  let D : P0Space G.fineN1 G.fineN2 :=
    upwindUpdateOp G F Δt Fw u S₁ - upwindUpdateOp G F Δt Fw u S₂
  let θ : P0Space G.fineN1 G.fineN2 := secantField F S₁ S₂
  let wDiag : Fin G.fineN1 × Fin G.fineN2 → ℝ := fun p ↦
    1 - (Δt / (F.porosity * G.cellArea p.1 p.2)) *
      ∑ dir : Dir2D, edgeLength G p.1 p.2 dir * posFlux (cellOutwardFlux u p.1 p.2 dir) *
        θ p.1 p.2
  let wIn : Fin G.fineN1 × Fin G.fineN2 → Dir2D → ℝ := fun p dir ↦
    (Δt / (F.porosity * G.cellArea p.1 p.2)) *
      (edgeLength G p.1 p.2 dir * negFlux (cellOutwardFlux u p.1 p.2 dir) *
        neighborVal θ p.1 p.2 dir)
  have hwDiag_nn : ∀ p : Fin G.fineN1 × Fin G.fineN2, 0 ≤ wDiag p := by
    intro ⟨i, j⟩
    have hcoeff_nn : 0 ≤ Δt / (F.porosity * G.cellArea i j) :=
      div_nonneg hΔt (mul_pos hφ (G.cellArea_pos i j)).le
    have hsum : (∑ dir : Dir2D, edgeLength G i j dir * posFlux (cellOutwardFlux u i j dir) *
          θ i j) ≤
        ∑ dir : Dir2D, if 0 < cellOutwardFlux u i j dir then
          edgeLength G i j dir * cellOutwardFlux u i j dir * F.lipFracFlow else 0 := by
      refine Finset.sum_le_sum fun dir _ ↦ ?_
      dsimp only [posFlux]
      split_ifs with hpos
      · exact mul_le_mul_of_nonneg_left
          (F.secantFracFlow_le_lipFracFlow (hS₁ i j) (hS₂ i j))
          (mul_nonneg (edgeLength_nonneg G i j dir) hpos.le)
      · simp
    linarith [hcfl i j, mul_le_mul_of_nonneg_left hsum hcoeff_nn]
  have hwIn_nn : ∀ (p : Fin G.fineN1 × Fin G.fineN2) (dir : Dir2D), 0 ≤ wIn p dir := by
    intro ⟨i, j⟩ dir
    have hθ_nbr : 0 ≤ neighborVal θ i j dir := by
      rw [neighborVal_secantField]
      exact F.secantFracFlow_nonneg
        (neighborVal_mem_Icc hS₁ i j dir) (neighborVal_mem_Icc hS₂ i j dir)
    exact mul_nonneg (div_nonneg hΔt (mul_pos hφ (G.cellArea_pos i j)).le)
      (mul_nonneg (mul_nonneg (edgeLength_nonneg G i j dir) (negFlux_nonneg _)) hθ_nbr)
  have hcell_sq : ∀ p ∈ G_next,
      F.porosity * G.cellArea p.1 p.2 * D p.1 p.2 ^ 2 ≤
        (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
          (F.porosity * G.cellArea p.1 p.2 * wDiag p * d p.1 p.2 ^ 2 +
            Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
              negFlux (cellOutwardFlux u p.1 p.2 dir) *
              neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2) := by
    intro ⟨i, j⟩ hij
    have hlin : D i j = wDiag (i, j) * d i j +
        ∑ dir : Dir2D, wIn (i, j) dir * neighborVal d i j dir := by
      have h := upwindUpdateOp_sub_linear G F Δt Fw u hS₁ hS₂ i j
      change (upwindUpdateOp G F Δt Fw u S₁ - upwindUpdateOp G F Δt Fw u S₂) i j = _
      rw [h]
      have hsum_in : (Δt / (F.porosity * G.cellArea i j)) *
          (∑ d : Dir2D, edgeLength G i j d * negFlux (cellOutwardFlux u i j d) *
            F.secantFracFlow (neighborVal S₁ i j d) (neighborVal S₂ i j d) *
            (neighborVal S₁ i j d - neighborVal S₂ i j d)) =
          ∑ dir : Dir2D, wIn (i, j) dir * neighborVal d i j dir := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun dir _ ↦ ?_
        dsimp only [wIn, d, θ]
        rw [neighborVal_secantField, neighborVal_sub]
        ring
      rw [hsum_in]
      rfl
    have hjensen := sq_add_sum_weighted_le Finset.univ (hwDiag_nn (i, j))
      (fun dir _ ↦ hwIn_nn (i, j) dir) (d i j) (fun dir ↦ neighborVal d i j dir)
    have hr := (upwind_weight_sum_le G F hΔt hκmin hζh Ft hu_noflow hu_div hcfl
      hS₁ hS₂ hsub hclosed hjump hij).2
    have hpos_sum : (∑ dir : Dir2D, edgeLength G i j dir * posFlux (cellOutwardFlux u i j dir) *
          θ i j) =
        ∑ dir : Dir2D, edgeLength G i j dir *
          (if 0 < cellOutwardFlux u i j dir then cellOutwardFlux u i j dir else 0) *
          F.secantFracFlow (S₁ i j) (S₂ i j) := by
      refine Finset.sum_congr rfl fun dir _ ↦ ?_
      dsimp only [posFlux, θ]; rw [secantField_apply]
    have hneg_sum : (∑ dir : Dir2D, edgeLength G i j dir * negFlux (cellOutwardFlux u i j dir) *
          neighborVal θ i j dir) =
        ∑ dir : Dir2D, edgeLength G i j dir *
          (if cellOutwardFlux u i j dir < 0 then -cellOutwardFlux u i j dir else 0) *
          F.secantFracFlow (neighborVal S₁ i j dir) (neighborVal S₂ i j dir) := by
      refine Finset.sum_congr rfl fun dir _ ↦ ?_
      rw [neighborVal_secantField]; rfl
    have hr' : wDiag (i, j) + ∑ dir : Dir2D, wIn (i, j) dir ≤
        1 + smoothStabConst G F κmin ζh Ft u * Δt := by
      dsimp only [wDiag, wIn]
      rw [← Finset.mul_sum, hpos_sum, hneg_sum]
      exact hr
    have hinner_nn : 0 ≤ wDiag (i, j) * d i j ^ 2 +
        ∑ dir : Dir2D, wIn (i, j) dir * neighborVal d i j dir ^ 2 :=
      add_nonneg (mul_nonneg (hwDiag_nn (i, j)) (sq_nonneg _))
        (Finset.sum_nonneg fun dir _ ↦ mul_nonneg (hwIn_nn (i, j) dir) (sq_nonneg _))
    have hDsq : D i j ^ 2 ≤ (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
        (wDiag (i, j) * d i j ^ 2 +
          ∑ dir : Dir2D, wIn (i, j) dir * neighborVal d i j dir ^ 2) := by
      rw [hlin]
      exact hjensen.trans (mul_le_mul_of_nonneg_right hr' hinner_nn)
    have hA : G.cellArea i j ≠ 0 := (G.cellArea_pos i j).ne'
    have hpull : F.porosity * G.cellArea i j *
        (wDiag (i, j) * d i j ^ 2 +
          ∑ dir : Dir2D, wIn (i, j) dir * neighborVal d i j dir ^ 2) =
        F.porosity * G.cellArea i j * wDiag (i, j) * d i j ^ 2 +
          Δt * ∑ dir : Dir2D, edgeLength G i j dir *
            negFlux (cellOutwardFlux u i j dir) *
            neighborVal θ i j dir * neighborVal d i j dir ^ 2 := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun dir _ ↦ ?_)
      dsimp only [wIn]
      field_simp [hφ.ne', hA]
    calc F.porosity * G.cellArea i j * D i j ^ 2
        ≤ F.porosity * G.cellArea i j * ((1 + smoothStabConst G F κmin ζh Ft u * Δt) *
            (wDiag (i, j) * d i j ^ 2 +
              ∑ dir : Dir2D, wIn (i, j) dir * neighborVal d i j dir ^ 2)) :=
          mul_le_mul_of_nonneg_left hDsq (mul_pos hφ (G.cellArea_pos i j)).le
      _ = (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
            (F.porosity * G.cellArea i j *
              (wDiag (i, j) * d i j ^ 2 +
                ∑ dir : Dir2D, wIn (i, j) dir * neighborVal d i j dir ^ 2)) := by ring
      _ = (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
            (F.porosity * G.cellArea i j * wDiag (i, j) * d i j ^ 2 +
              Δt * ∑ dir : Dir2D, edgeLength G i j dir *
                negFlux (cellOutwardFlux u i j dir) *
                neighborVal θ i j dir * neighborVal d i j dir ^ 2) := by rw [hpull]
  let d' : P0Space G.fineN1 G.fineN2 := fun i j ↦ if (i, j) ∈ G_curr then d i j else 0
  have hmatch :
      (∑ p ∈ G_next,
        (F.porosity * G.cellArea p.1 p.2 * wDiag p * d p.1 p.2 ^ 2 +
          Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
            negFlux (cellOutwardFlux u p.1 p.2 dir) *
            neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2)) =
      ∑ p ∈ G_next,
        (F.porosity * G.cellArea p.1 p.2 * wDiag p * d' p.1 p.2 ^ 2 +
          Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
            negFlux (cellOutwardFlux u p.1 p.2 dir) *
            neighborVal θ p.1 p.2 dir * neighborVal d' p.1 p.2 dir ^ 2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hd_self : d' p.1 p.2 = d p.1 p.2 := ite_eq_left_iff.mpr fun h ↦ absurd (hsub hp) h
    rw [hd_self]
    refine congrArg (F.porosity * G.cellArea p.1 p.2 * wDiag p * d p.1 p.2 ^ 2 + Δt * ·) ?_
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    by_cases hneg : cellOutwardFlux u p.1 p.2 dir < 0
    · have hnbr := hclosed p hp dir hneg
      have hdnbr : neighborVal d' p.1 p.2 dir = neighborVal d p.1 p.2 dir := by
        rw [neighborVal_eq_neighborCell G d', neighborVal_eq_neighborCell G d]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hnbr h
      rw [hdnbr]
    · have hnf0 : negFlux (cellOutwardFlux u p.1 p.2 dir) = 0 := by
        dsimp only [negFlux]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg
      simp [hnf0]
  have hsub_full :
      (∑ p ∈ G_next,
        (F.porosity * G.cellArea p.1 p.2 * wDiag p * d' p.1 p.2 ^ 2 +
          Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
            negFlux (cellOutwardFlux u p.1 p.2 dir) *
            neighborVal θ p.1 p.2 dir * neighborVal d' p.1 p.2 dir ^ 2)) ≤
      ∑ p ∈ G.fullCells,
        (F.porosity * G.cellArea p.1 p.2 * wDiag p * d' p.1 p.2 ^ 2 +
          Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
            negFlux (cellOutwardFlux u p.1 p.2 dir) *
            neighborVal θ p.1 p.2 dir * neighborVal d' p.1 p.2 dir ^ 2) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (by rw [G.fullCells_eq_univ]; exact Finset.subset_univ _) ?_
    intro p _ _
    refine add_nonneg
      (mul_nonneg (mul_nonneg (mul_pos hφ (G.cellArea_pos p.1 p.2)).le (hwDiag_nn p))
        (sq_nonneg _))
      (mul_nonneg hΔt (Finset.sum_nonneg fun dir _ ↦ ?_))
    have hθ_nbr : 0 ≤ neighborVal θ p.1 p.2 dir := by
      rw [neighborVal_secantField]
      exact F.secantFracFlow_nonneg
        (neighborVal_mem_Icc hS₁ p.1 p.2 dir) (neighborVal_mem_Icc hS₂ p.1 p.2 dir)
    exact mul_nonneg (mul_nonneg (mul_nonneg (edgeLength_nonneg G p.1 p.2 dir) (negFlux_nonneg _))
      hθ_nbr) (sq_nonneg _)
  have hcons :
      (∑ p ∈ G.fullCells,
        (F.porosity * G.cellArea p.1 p.2 * wDiag p * d' p.1 p.2 ^ 2 +
          Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
            negFlux (cellOutwardFlux u p.1 p.2 dir) *
            neighborVal θ p.1 p.2 dir * neighborVal d' p.1 p.2 dir ^ 2)) =
      ∑ p ∈ G.fullCells, F.porosity * G.cellArea p.1 p.2 * d' p.1 p.2 ^ 2 := by
    have h := upwind_flux_conservation_identity G F Δt hu_noflow d' θ
    rw [Finset.sum_add_distrib]
    convert h using 2
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [wDiag]
      refine congrArg (fun x ↦ F.porosity * G.cellArea p.1 p.2 *
        (1 - Δt / (F.porosity * G.cellArea p.1 p.2) * x) * d' p.1 p.2 ^ 2) ?_
      refine Finset.sum_congr rfl fun dir _ ↦ ?_
      dsimp only [posFlux]; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun dir _ ↦ ?_
      dsimp only [negFlux]; split_ifs <;> ring
  have hcurr_sum :
      (∑ p ∈ G.fullCells, F.porosity * G.cellArea p.1 p.2 * d' p.1 p.2 ^ 2) =
      ∑ p ∈ G_curr, F.porosity * G.cellArea p.1 p.2 * d p.1 p.2 ^ 2 := by
    rw [G.fullCells_eq_univ, ← Finset.sum_subset (Finset.subset_univ G_curr)]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hd_eq : d' p.1 p.2 = d p.1 p.2 := ite_eq_left_iff.mpr fun h ↦ absurd hp h
      rw [hd_eq]
    · intro p _ hp
      have hd_eq : d' p.1 p.2 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp
      simp [hd_eq]
  have hC_nn : 0 ≤ 1 + smoothStabConst G F κmin ζh Ft u * Δt :=
    add_nonneg zero_le_one (mul_nonneg (smoothStabConst_nonneg G F hκmin hζh Ft u) hΔt)
  have htot :
      (∑ p ∈ G_next, F.porosity * G.cellArea p.1 p.2 * D p.1 p.2 ^ 2) ≤
      (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
        (∑ p ∈ G_curr, F.porosity * G.cellArea p.1 p.2 * d p.1 p.2 ^ 2) := by
    calc (∑ p ∈ G_next, F.porosity * G.cellArea p.1 p.2 * D p.1 p.2 ^ 2)
        ≤ ∑ p ∈ G_next, (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
            (F.porosity * G.cellArea p.1 p.2 * wDiag p * d p.1 p.2 ^ 2 +
              Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
                negFlux (cellOutwardFlux u p.1 p.2 dir) *
                neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2) :=
          Finset.sum_le_sum hcell_sq
      _ = (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
            ∑ p ∈ G_next, (F.porosity * G.cellArea p.1 p.2 * wDiag p * d p.1 p.2 ^ 2 +
              Δt * ∑ dir : Dir2D, edgeLength G p.1 p.2 dir *
                negFlux (cellOutwardFlux u p.1 p.2 dir) *
                neighborVal θ p.1 p.2 dir * neighborVal d p.1 p.2 dir ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
            (∑ p ∈ G_curr, F.porosity * G.cellArea p.1 p.2 * d p.1 p.2 ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nn
          rw [hmatch]; exact hsub_full.trans_eq (hcons.trans hcurr_sum)
  have hL_pull : (∑ p ∈ G_next, F.porosity * G.cellArea p.1 p.2 * D p.1 p.2 ^ 2) =
      F.porosity * l2PressureFormOn G G_next D D := by
    rw [l2PressureFormOn_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hR_pull : (∑ p ∈ G_curr, F.porosity * G.cellArea p.1 p.2 * d p.1 p.2 ^ 2) =
      F.porosity * l2PressureFormOn G G_curr d d := by
    rw [l2PressureFormOn_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hL_pull, hR_pull] at htot
  have hdiv : F.porosity * l2PressureFormOn G G_next D D ≤
      F.porosity * ((1 + smoothStabConst G F κmin ζh Ft u * Δt) *
        l2PressureFormOn G G_curr d d) := by
    linarith [htot, show (1 + smoothStabConst G F κmin ζh Ft u * Δt) *
      (F.porosity * l2PressureFormOn G G_curr d d) =
      F.porosity * ((1 + smoothStabConst G F κmin ζh Ft u * Δt) *
        l2PressureFormOn G G_curr d d) by ring]
  exact le_of_mul_le_mul_left hdiv hφ

/-- **Lemma 4.3 (ii)** (`(4.14)`): smooth-region $L^2$ stability
$\|\mathcal{L}_u S_1 - \mathcal{L}_u S_2\|_{2,\mathcal{G}_h^{n+1}} \le
(1 + C_{\mathrm{st}} \Delta t)\|S_1 - S_2\|_{2,\mathcal{G}_h^n}$. -/
theorem smooth_upwind_stability (G : NestedGrid2D) (F : TwoPhaseFluid) {Δt κmin ζh : ℝ}
    (hΔt : 0 ≤ Δt) (hκmin : 0 < κmin) (hζh : 0 ≤ ζh)
    (Fw Ft : P0Space G.fineN1 G.fineN2)
    {u : RT0Space G.fineN1 G.fineN2}
    (hu_noflow : u ∈ globalNoFlowSubmodule G)
    (hu_div : ∀ i j, RT0Space.divOp G u i j = Ft i j)
    (hcfl : UpwindCFLCondition G F Δt u)
    {S₁ S₂ : P0Space G.fineN1 G.fineN2}
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1)
    (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    {G_curr G_next : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hsub : G_next ⊆ G_curr)
    (hclosed : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux u p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hjump : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      |neighborVal S₁ i j d - S₁ i j| + |neighborVal S₂ i j d - S₂ i j| ≤
        ζh / Real.sqrt κmin) :
    l2PressureNormOn G G_next
      (upwindUpdateOp G F Δt Fw u S₁ - upwindUpdateOp G F Δt Fw u S₂) ≤
    (1 + smoothStabConst G F κmin ζh Ft u * Δt) * l2PressureNormOn G G_curr (S₁ - S₂) := by
  have hsq := smooth_upwind_stability_sq G F hΔt hκmin hζh Fw Ft hu_noflow hu_div hcfl
    hS₁ hS₂ hsub hclosed hjump
  set C := smoothStabConst G F κmin ζh Ft u * Δt
  have hC_nn : 0 ≤ C := mul_nonneg (smoothStabConst_nonneg G F hκmin hζh Ft u) hΔt
  have h1C_nn : 0 ≤ 1 + C := add_nonneg zero_le_one hC_nn
  have hsqrt : Real.sqrt (1 + C) ≤ 1 + C := by
    have hle : 1 + C ≤ (1 + C) ^ 2 := by nlinarith
    calc Real.sqrt (1 + C) ≤ Real.sqrt ((1 + C) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 + C := Real.sqrt_sq h1C_nn
  rw [l2PressureNormOn_def, l2PressureNormOn_def]
  calc Real.sqrt (l2PressureFormOn G G_next _ _)
      ≤ Real.sqrt ((1 + C) * l2PressureFormOn G G_curr (S₁ - S₂) (S₁ - S₂)) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 + C) * Real.sqrt (l2PressureFormOn G G_curr (S₁ - S₂) (S₁ - S₂)) :=
        Real.sqrt_mul h1C_nn _
    _ ≤ (1 + C) * Real.sqrt (l2PressureFormOn G G_curr (S₁ - S₂) (S₁ - S₂)) :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)

/-- Bridge from the weighted jump modulus `(4.11)` to the unweighted jump sum bound. -/
theorem jump_sum_le_of_weighted_jump {G : NestedGrid2D}
    {κ₁ κ₂ S₁ S₂ : P0Space G.fineN1 G.fineN2}
    {Gset : Finset (Fin G.fineN1 × Fin G.fineN2)} {κmin ζh : ℝ}
    (hκmin : 0 < κmin) (hκ₁ : ∀ i j, κmin ≤ κ₁ i j) (hκ₂ : ∀ i j, κmin ≤ κ₂ i j)
    (hjump : ∀ i j, (i, j) ∈ Gset → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ Gset →
      Real.sqrt (max (κ₁ i j) (neighborVal κ₁ i j d)) * |S₁ i j - neighborVal S₁ i j d| +
        Real.sqrt (max (κ₂ i j) (neighborVal κ₂ i j d)) * |S₂ i j - neighborVal S₂ i j d| ≤ ζh)
    {i : Fin G.fineN1} {j : Fin G.fineN2} (hij : (i, j) ∈ Gset)
    {d : Dir2D} (hbdry : isBdryEdge G i j d = false) (hnbr : neighborCell G i j d ∈ Gset) :
    |neighborVal S₁ i j d - S₁ i j| + |neighborVal S₂ i j d - S₂ i j| ≤
      ζh / Real.sqrt κmin := by
  have hs_pos : 0 < Real.sqrt κmin := Real.sqrt_pos.mpr hκmin
  have h1 : Real.sqrt κmin ≤ Real.sqrt (max (κ₁ i j) (neighborVal κ₁ i j d)) :=
    Real.sqrt_le_sqrt ((hκ₁ i j).trans (le_max_left _ _))
  have h2 : Real.sqrt κmin ≤ Real.sqrt (max (κ₂ i j) (neighborVal κ₂ i j d)) :=
    Real.sqrt_le_sqrt ((hκ₂ i j).trans (le_max_left _ _))
  have hj := hjump i j hij d hbdry hnbr
  rw [abs_sub_comm (S₁ i j), abs_sub_comm (S₂ i j)] at hj
  have hmul : Real.sqrt κmin *
      (|neighborVal S₁ i j d - S₁ i j| + |neighborVal S₂ i j d - S₂ i j|) ≤ ζh := by
    calc Real.sqrt κmin *
          (|neighborVal S₁ i j d - S₁ i j| + |neighborVal S₂ i j d - S₂ i j|)
        = Real.sqrt κmin * |neighborVal S₁ i j d - S₁ i j| +
            Real.sqrt κmin * |neighborVal S₂ i j d - S₂ i j| := mul_add _ _ _
      _ ≤ Real.sqrt (max (κ₁ i j) (neighborVal κ₁ i j d)) * |neighborVal S₁ i j d - S₁ i j| +
            Real.sqrt (max (κ₂ i j) (neighborVal κ₂ i j d)) * |neighborVal S₂ i j d - S₂ i j| :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      _ ≤ ζh := hj
  exact (le_div_iff₀' hs_pos).mpr hmul

/-- **Lemma 4.3 (ii)** (`(4.14)`) directly under the permeability-weighted jump modulus `(4.11)`. -/
theorem smooth_upwind_stability_weighted (G : NestedGrid2D) (F : TwoPhaseFluid)
    {Δt κmin ζh : ℝ} (hΔt : 0 ≤ Δt) (hκmin : 0 < κmin) (hζh : 0 ≤ ζh)
    (Fw Ft : P0Space G.fineN1 G.fineN2)
    {u : RT0Space G.fineN1 G.fineN2}
    (hu_noflow : u ∈ globalNoFlowSubmodule G)
    (hu_div : ∀ i j, RT0Space.divOp G u i j = Ft i j)
    (hcfl : UpwindCFLCondition G F Δt u)
    {S₁ S₂ κ₁ κ₂ : P0Space G.fineN1 G.fineN2}
    (hS₁ : ∀ i j, S₁ i j ∈ Set.Icc (0 : ℝ) 1)
    (hS₂ : ∀ i j, S₂ i j ∈ Set.Icc (0 : ℝ) 1)
    (hκ₁ : ∀ i j, κmin ≤ κ₁ i j) (hκ₂ : ∀ i j, κmin ≤ κ₂ i j)
    {G_curr G_next : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hsub : G_next ⊆ G_curr)
    (hclosed : ∀ p ∈ G_next, ∀ d : Dir2D,
      cellOutwardFlux u p.1 p.2 d < 0 → neighborCell G p.1 p.2 d ∈ G_curr)
    (hjump : ∀ i j, (i, j) ∈ G_curr → ∀ d : Dir2D, isBdryEdge G i j d = false →
      neighborCell G i j d ∈ G_curr →
      Real.sqrt (max (κ₁ i j) (neighborVal κ₁ i j d)) * |S₁ i j - neighborVal S₁ i j d| +
        Real.sqrt (max (κ₂ i j) (neighborVal κ₂ i j d)) * |S₂ i j - neighborVal S₂ i j d| ≤ ζh) :
    l2PressureNormOn G G_next
      (upwindUpdateOp G F Δt Fw u S₁ - upwindUpdateOp G F Δt Fw u S₂) ≤
    (1 + smoothStabConst G F κmin ζh Ft u * Δt) * l2PressureNormOn G G_curr (S₁ - S₂) :=
  smooth_upwind_stability G F hΔt hκmin hζh Fw Ft hu_noflow hu_div hcfl hS₁ hS₂ hsub hclosed
    (fun _ _ hij _ hbdry hnbr ↦
      jump_sum_le_of_weighted_jump hκmin hκ₁ hκ₂ hjump hij hbdry hnbr)

end Papers.arxiv_2607_15063

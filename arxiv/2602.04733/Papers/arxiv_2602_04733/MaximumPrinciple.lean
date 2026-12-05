module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kushaeva, S. Nasyrov, "Comparison of
   hyperbolic metric and triangular ratio metric in a square", arXiv:2602.04733,
   https://arxiv.org/abs/2602.04733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConformalRadius
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Papers.arxiv_2602_04733.Constants
public import Papers.arxiv_2602_04733.RegionSeparation
public import Papers.arxiv_2602_04733.SquareMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Maximum Principle Reduction and Diagonal/Boundary Asymptotics on the Square

This module establishes the diagonal limit, strict center-uniqueness of the conformal-radius
ratio, joint continuity of `ratioExt`, holomorphic representations `holoG1`..`holoG4` on
`regionG1`..`regionG4`, the strict lower bound `1 < ratioExt x y` for distinct points in
`openSquare`, the boundary limit `1` at `frontier openSquare`, and the maximum-principle reduction
of `ratioExt x` to `sigmaUnion x ∩ openSquare`. All proofs rely only on standard Lean axioms.

## Main declarations

* `Clambda0_eq_legendreK_sqrt_two_div_two`, `Clambda0_bounds`, `Efun_strictMonoOn_Icc`.
* `conformalRadius_openSquare_eq`, `two_mul_infDist_div_conformalRadius_le_Clambda0`,
  `two_mul_infDist_div_conformalRadius_zero`, `two_mul_infDist_div_conformalRadius_lt_Clambda0`.
* `ratioExt`, `continuousOn_ratioExt`, `tendsto_ratio_nhdsNE`, `holoG1`..`holoG4`,
  `differentiableOn_holoG1`..`differentiableOn_holoG4`,
  `norm_holoG1_eq_ratioExt`..`norm_holoG4_eq_ratioExt`.
* `triangularRatioDist_lt_tanh_hyperbolic_openSquare`, `one_lt_ratioExt_of_ne`,
  `tendsto_ratioExt_frontier`.
* `lemma_t3_continuousExt`, `ratioExt_lt_max_of_notMem_sigmaUnion`, `lemma_t3_offdiag`.

## Source correspondence

Formalizes the introduction conformal-radius formulas (lines 98–109, 136–143) and Section 1
Lemma 3 (lines 309–341) of `arXiv:2602.04733v2`
(`Kushaeva_Nasyrov_25_05_2026arx.tex`). See `README.md` (`## Formalization Notes`) for the
holomorphic factor sign correction (`holoG1` uses `y - conj x + 2 * I`) and the diagonal
attainment repair (`lemma_t3_continuousExt` and `lemma_t3_offdiag`).
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2602_04733

/-! ### 1. Constant and `Efun` Supplements -/

/-- Exact identification `Clambda0 = K(√2 / 2)` via Legendre's complete elliptic integral. -/
theorem Clambda0_eq_legendreK_sqrt_two_div_two :
    Clambda0 = TauCeti.Real.legendreK (Real.sqrt 2 / 2) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [show Real.sqrt 2 / 2 = 1 / Real.sqrt 2 by
    rw [div_eq_div_iff two_ne_zero h2.ne', Real.mul_self_sqrt zero_le_two, one_mul],
    Clambda0_eq_legendreK]

/-- Verified rational enclosure `1.854048 < Clambda0 < 1.854102`. -/
theorem Clambda0_bounds : 1854048 / 1000000 < Clambda0 ∧ Clambda0 < 1854102 / 1000000 := by
  obtain ⟨h1, h2⟩ := Cconst_bounds; rw [Clambda0_def]; exact ⟨by linarith, by linarith⟩

/-- `Efun` is strictly increasing on `[0, r0]`. -/
theorem Efun_strictMonoOn_Icc : StrictMonoOn Efun (Set.Icc (0 : ℝ) r0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁.1 hlt
  rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
  · rw [show Efun 0 = 0 by simp [Efun_def], Efun_def]
    have := Afun_pos hr₂_pos.ne'
    have := Bfun_pos hr₂_pos (hr₂.2.trans r0_mem_Ioo.2.le)
    positivity
  · exact Efun_strictMonoOn ⟨hr₁_pos, hr₁.2⟩ ⟨hr₂_pos, hr₂.2⟩ hlt

/-! ### 2. Conformal Radius Formula and Strict Center Maximum on `openSquare` -/

/-- Exact conformal radius of `openSquare` at `x ∈ openSquare` in terms of `squareInv`. -/
theorem conformalRadius_openSquare_eq {x : ℂ} (hx : x ∈ openSquare) :
    Complex.conformalRadius x openSquare = (1 - ‖squareInv x‖ ^ 2) / ‖deriv squareInv x‖ := by
  obtain ⟨f, hf⟩ := Complex.exists_hasConformalMap_of_isSimplyConnected isOpen_openSquare
    isSimplyConnected_openSquare openSquare_ne_univ hx
  have himg := (Complex.conformalRadius_image hf differentiableOn_squareInv bijOn_squareInv).2
  have hmem := bijOn_squareInv.mapsTo hx
  rw [Complex.conformalRadius_ball_zero_of_mem hmem] at himg
  have hpos : 0 < 1 - ‖squareInv x‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.mp hmem, norm_nonneg (squareInv x)]
  have hd_ne : ‖deriv squareInv x‖ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at himg; linarith
  rw [eq_div_iff hd_ne, mul_comm, ← himg]

/-- For every `x ∈ openSquare`, `2 * dist(x, Kᶜ) / conformalRadius x openSquare ≤ Clambda0`. -/
theorem two_mul_infDist_div_conformalRadius_le_Clambda0 {x : ℂ} (hx : x ∈ openSquare) :
    2 * Metric.infDist x openSquareᶜ / Complex.conformalRadius x openSquare ≤ Clambda0 := by
  rw [Clambda0_def, Cconst_def]; exact (conformalRadius_openSquare_ge_diagonal_bound hx).2

/-- At the center `0 ∈ openSquare`, `2 * dist(0, Kᶜ) / conformalRadius 0 openSquare = Clambda0`. -/
theorem two_mul_infDist_div_conformalRadius_zero :
    2 * Metric.infDist (0 : ℂ) openSquareᶜ / Complex.conformalRadius (0 : ℂ) openSquare =
      Clambda0 := by
  rw [dist_openSquare_compl zero_mem_openSquare, conformalRadius_zero_openSquare, Clambda0_def,
    Cconst_def]
  simp [div_inv_eq_mul]

private lemma not_surjOn_homothety_openSquare {x : ℂ} {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ¬ Set.SurjOn (fun w : ℂ ↦ (d : ℂ) * w + x) openSquare openSquare := by
  intro hsurj
  let r : ℝ := if 0 ≤ x.re then -1 + (1 - d) / 2 else 1 - (1 - d) / 2
  have hr_sq : (r : ℂ) ∈ openSquare := by
    dsimp [r]; split_ifs <;> (rw [mem_openSquare]; exact ⟨⟨by simp; linarith, by simp; linarith⟩,
      by simp⟩)
  obtain ⟨w, hw, heq⟩ := hsurj hr_sq
  have hre := congrArg Complex.re heq
  simp only [add_re, re_ofReal_mul, ofReal_re] at hre
  have hw_re := (mem_openSquare.mp hw).1
  dsimp [r] at hre; split_ifs at hre <;> nlinarith [hw_re.1, hw_re.2]

/-- Strict uniqueness of the center maximum: for `x ∈ openSquare` with `x ≠ 0`,
`2 * dist(x, Kᶜ) / conformalRadius x openSquare < Clambda0`. -/
theorem two_mul_infDist_div_conformalRadius_lt_Clambda0 {x : ℂ} (hx : x ∈ openSquare)
    (hx0 : x ≠ 0) :
    2 * Metric.infDist x openSquareᶜ / Complex.conformalRadius x openSquare < Clambda0 := by
  set d : ℝ := Metric.infDist x openSquareᶜ
  have hd_eq : d = min (1 - |x.re|) (1 - |x.im|) := dist_openSquare_compl hx
  have hx_abs := mem_openSquare_iff_abs.mp hx
  have hd_pos : 0 < d := by rw [hd_eq]; exact lt_min (by linarith) (by linarith)
  have hd_lt1 : d < 1 := by
    rw [hd_eq]; by_contra hge
    have h1 := le_trans (not_lt.mp hge) (min_le_left _ _)
    have h2 := le_trans (not_lt.mp hge) (min_le_right _ _)
    exact hx0 (Complex.ext (abs_nonpos_iff.mp (by linarith)) (abs_nonpos_iff.mp (by linarith)))
  let T : ℂ → ℂ := fun w ↦ (d : ℂ) * w + x
  have hT_maps : MapsTo T openSquare openSquare := fun w hw ↦
    (conformalRadius_openSquare_ge_diagonal_bound hx).1 ⟨w, hw, rfl⟩
  let a : ℂ := squareInv x
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (bijOn_squareInv.mapsTo hx)
  let M : ℂ → ℂ := fun η ↦ (η - a) / (1 - conj a * η)
  let g : ℂ → ℂ := fun z ↦ squareInv (T (squareMap z))
  let h : ℂ → ℂ := M ∘ g
  have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ bijOn_squareInv.mapsTo (hT_maps (bijOn_squareMap.mapsTo hz))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hT_diff : DifferentiableOn ℂ T openSquare :=
      (differentiableOn_id.const_mul (d : ℂ)).add (differentiableOn_const x)
    exact differentiableOn_squareInv.comp
      (hT_diff.comp differentiableOn_squareMap bijOn_squareMap.mapsTo)
      (hT_maps.comp bijOn_squareMap.mapsTo)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hg_diff hg_maps
  have hh0 : h 0 = 0 := by simp [h, M, g, T, a, squareMap_zero]
  have hh_maps_cl : MapsTo h (Metric.ball 0 1) (Metric.closedBall (h 0) 1) := fun z hz ↦ by
    rw [hh0]; exact Metric.ball_subset_closedBall
      ((TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hg_maps hz)
  have hlt1 : ‖deriv h 0‖ < 1 := lt_of_le_of_ne
    (Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff hh_maps_cl one_pos) fun heq ↦ by
    obtain ⟨C, hC_norm, hC_eq⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
      hh_diff hh_maps_cl ⟨0, Metric.mem_ball_self one_pos, by simpa [dslope_same] using heq⟩
    have hC_norm1 : ‖C‖ = 1 := by simpa using hC_norm
    have hC_ne : C ≠ 0 := norm_ne_zero_iff.mp (by rw [hC_norm1]; exact one_ne_zero)
    refine not_surjOn_homothety_openSquare (x := x) hd_pos hd_lt1 fun w₀ hw₀ ↦ ?_
    have hη₀ : squareInv w₀ ∈ Metric.ball (0 : ℂ) 1 := bijOn_squareInv.mapsTo hw₀
    let z₀ : ℂ := C⁻¹ * M (squareInv w₀)
    have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hC_norm1, inv_one, one_mul]
      exact mem_ball_zero_iff.mp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hη₀)
    have hhz₀ : h z₀ = M (squareInv w₀) := by
      have hc := hC_eq hz₀; simp only [hh0, sub_zero, zero_add, smul_eq_mul] at hc
      rw [hc, show z₀ * C = C * z₀ by ring]; exact mul_inv_cancel_left₀ hC_ne _
    have hg_eq : g z₀ = squareInv w₀ := by
      have hlinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha
      have h1 := hlinv (hg_maps hz₀); have h2 := hlinv hη₀
      dsimp only at h1 h2; dsimp only [h, Function.comp_apply, M] at hhz₀
      rw [← h1, hhz₀, h2]
    refine ⟨squareMap z₀, bijOn_squareMap.mapsTo hz₀, ?_⟩
    change T (squareMap z₀) = w₀
    rw [← squareMap_squareInv (hT_maps (bijOn_squareMap.mapsTo hz₀)),
      show squareInv (T (squareMap z₀)) = g z₀ from rfl, hg_eq, squareMap_squareInv hw₀]
  have h1a2_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1aa_eq : 1 - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  have hg0_eq : g 0 = a := by simp [g, T, a, squareMap_zero]
  have hT0_eq : T (squareMap 0) = x := by simp [T, squareMap_zero]
  have hd_M : HasDerivAt M ((1 - conj a * a) / (1 - conj a * a) ^ 2) (g 0) := by
    rw [hg0_eq]; exact TauCeti.hasDerivAt_unitDiscMoebiusFormula a a
      (by rw [h1aa_eq]; exact ofReal_ne_zero.mpr h1a2_pos.ne')
  have hd_inv : HasDerivAt squareInv (deriv squareInv x) (T (squareMap 0)) := by
    rw [hT0_eq]
    exact (differentiableOn_squareInv.differentiableAt (isOpen_openSquare.mem_nhds hx)).hasDerivAt
  have hd_h := hd_M.comp 0 (hd_inv.comp 0
    (((by simpa [T] using ((hasDerivAt_id (squareMap 0)).const_mul (d : ℂ)).add_const x :
      HasDerivAt T (d : ℂ) (squareMap 0))).comp 0 (differentiableOn_squareMap.differentiableAt
      (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasDerivAt))
  have hC_pos : 0 < Cconst := Cconst_pos
  have hrad_pos : 0 < Complex.conformalRadius x openSquare :=
    Complex.conformalRadius_pos_of_isSimplyConnected isOpen_openSquare
      isSimplyConnected_openSquare openSquare_ne_univ hx
  have hderiv_norm : ‖deriv h 0‖ = d / (Cconst * Complex.conformalRadius x openSquare) := by
    rw [hd_h.deriv, deriv_squareMap_zero, ← Cconst_def]
    have hinv_eq : (1 - conj a * a) / (1 - conj a * a) ^ 2 = (((1 - ‖a‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [h1aa_eq, ofReal_inv]; field_simp [ofReal_ne_zero.mpr h1a2_pos.ne']
    rw [hinv_eq, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1a2_pos.le),
      Real.norm_of_nonneg hd_pos.le, Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le),
      conformalRadius_openSquare_eq hx]
    have hd_inv_ne : ‖deriv squareInv x‖ ≠ 0 := fun h0 ↦ by
      have hp := hrad_pos; rw [conformalRadius_openSquare_eq hx, h0, div_zero] at hp
      exact lt_irrefl 0 hp
    dsimp only [a]; field_simp [h1a2_pos.ne', hC_pos.ne', hd_inv_ne]
  rw [hderiv_norm, div_lt_one (mul_pos hC_pos hrad_pos)] at hlt1
  rw [Clambda0_def, div_lt_iff₀ hrad_pos]; linarith

/-! ### 3. Continuous Extension `ratioExt`, Symmetries, and Unified `dslope` Formula -/

/-- Continuous extension across `x = y` of `\tanh(\rho_K(x, y) / 2) / s_K(x, y)` on `openSquare`,
taking value `2 * infDist x openSquareᶜ / conformalRadius x openSquare` on the diagonal. -/
noncomputable def ratioExt (x y : ℂ) : ℝ :=
  if x = y then 2 * Metric.infDist x openSquareᶜ / Complex.conformalRadius x openSquare
  else Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
    Metric.triangularRatioDist openSquare x y

/-- Defining equation for `ratioExt`. -/
theorem ratioExt_def (x y : ℂ) :
    ratioExt x y =
      if x = y then 2 * Metric.infDist x openSquareᶜ / Complex.conformalRadius x openSquare
      else Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y := by rfl

/-- Diagonal evaluation of `ratioExt`. -/
@[simp]
theorem ratioExt_self (x : ℂ) :
    ratioExt x x = 2 * Metric.infDist x openSquareᶜ / Complex.conformalRadius x openSquare := by
  simp [ratioExt]

/-- Off-diagonal evaluation of `ratioExt`. -/
theorem ratioExt_of_ne {x y : ℂ} (h : x ≠ y) :
    ratioExt x y =
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y := by simp [ratioExt, h]

/-- Symmetry `ratioExt x y = ratioExt y x` for all `x, y : ℂ`. -/
theorem ratioExt_comm (x y : ℂ) : ratioExt x y = ratioExt y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [ratioExt_of_ne h, ratioExt_of_ne (Ne.symm h), Complex.domainHyperbolicDist_comm,
      Metric.triangularRatioDist_comm]

private lemma infDist_le_unit_mul {u v : ℂ} (huv : u * v = 1) (hu : ‖u‖ = 1)
    (himg : (u * ·) '' openSquare = openSquare) (z : ℂ) :
    Metric.infDist z openSquareᶜ ≤ Metric.infDist (u * z) openSquareᶜ := by
  refine (Metric.le_infDist ⟨2, fun h ↦ by rw [mem_openSquare] at h; norm_num at h⟩).mpr
    fun w hw ↦ ?_
  have hvw : v * w ∈ openSquareᶜ := fun hm ↦ hw (himg ▸ ⟨v * w, hm, by
    dsimp only; rw [← mul_assoc, huv, one_mul]⟩)
  rw [show w = u * (v * w) by rw [← mul_assoc, huv, one_mul], dist_eq_norm, ← mul_sub, norm_mul,
    hu, one_mul, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hvw

private lemma ratioExt_unit_mul {a b : ℂ} (hab : a * b = 1) (ha_norm : ‖a‖ = 1) (hb_norm : ‖b‖ = 1)
    (ha_img : (a * ·) '' openSquare = openSquare) (hb_img : (b * ·) '' openSquare = openSquare)
    {x y : ℂ}
    (hdh : Complex.domainHyperbolicDist openSquare (a * x) (a * y) =
      Complex.domainHyperbolicDist openSquare x y)
    (htr : Metric.triangularRatioDist openSquare (a * x) (a * y) =
      Metric.triangularRatioDist openSquare x y) :
    ratioExt (a * x) (a * y) = ratioExt x y := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha_norm]; exact one_ne_zero)
  by_cases h : x = y
  · subst h; simp only [ratioExt_self]
    rw [le_antisymm (by simpa [← mul_assoc, mul_comm b a, hab] using
        infDist_le_unit_mul (mul_comm a b ▸ hab) hb_norm hb_img (a * x))
        (infDist_le_unit_mul hab ha_norm ha_img x),
      show Complex.conformalRadius (a * x) openSquare = Complex.conformalRadius x openSquare by
        simpa [ha_img, ha_norm] using Complex.conformalRadius_affine ha0 0 x openSquare]
  · rw [ratioExt_of_ne ((mul_right_injective₀ ha0).ne h), ratioExt_of_ne h, hdh, htr]

/-- Negation preserves `ratioExt`. -/
theorem ratioExt_neg (x y : ℂ) : ratioExt (-x) (-y) = ratioExt x y := by
  simpa using ratioExt_unit_mul (a := -1) (b := -1) (by ring) (by simp) (by simp)
    (by simpa using openSquare_neg) (by simpa using openSquare_neg)
    (by simpa using domainHyperbolicDist_openSquare_neg x y)
    (by simpa using triangularRatioDist_openSquare_neg x y)

/-- Quarter-turn rotation `I * ·` preserves `ratioExt`. -/
theorem ratioExt_I_mul (x y : ℂ) : ratioExt (I * x) (I * y) = ratioExt x y :=
  ratioExt_unit_mul (by simp) norm_I (by simp) openSquare_I_mul openSquare_neg_I_mul
    (domainHyperbolicDist_openSquare_I_mul x y) (triangularRatioDist_openSquare_I_mul x y)

/-- Quarter-turn rotation `-I * ·` preserves `ratioExt`. -/
theorem ratioExt_neg_I_mul (x y : ℂ) : ratioExt (-I * x) (-I * y) = ratioExt x y :=
  ratioExt_unit_mul (by simp) (by simp) norm_I openSquare_neg_I_mul openSquare_I_mul
    (domainHyperbolicDist_openSquare_neg_I_mul x y) (triangularRatioDist_openSquare_neg_I_mul x y)

/-- Any `x ∈ openSquare` can be rotated into `triangleAOD` by one of `id`, `(-·)`, `(I * ·)`,
`(-I * ·)`, preserving `openSquare` and `ratioExt`. -/
theorem symm_orbit_triangleAOD_ratioExt {x : ℂ} (hx : x ∈ openSquare) (y : ℂ) :
    ∃ f : ℂ → ℂ, (f = id ∨ f = (-·) ∨ f = (I * ·) ∨ f = (-I * ·)) ∧
      f x ∈ triangleAOD ∧ (y ∈ openSquare → f y ∈ openSquare) ∧
      ratioExt (f x) (f y) = ratioExt x y := by
  obtain ⟨f, hf_cases, hfx, hfy, _, _⟩ := symm_orbit_triangleAOD hx y
  refine ⟨f, hf_cases, hfx, hfy, ?_⟩
  rcases hf_cases with rfl | rfl | rfl | rfl
  exacts [rfl, ratioExt_neg x y, ratioExt_I_mul x y, ratioExt_neg_I_mul x y]

private lemma one_sub_conj_squareInv_mul_ne_zero {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) : 1 - conj (squareInv x) * squareInv y ≠ 0 := fun h0 ↦ by
  have hx1 : ‖squareInv x‖ < 1 := mem_ball_zero_iff.mp (bijOn_squareInv.mapsTo hx)
  have hy1 : ‖squareInv y‖ < 1 := mem_ball_zero_iff.mp (bijOn_squareInv.mapsTo hy)
  have hnorm : ‖conj (squareInv x) * squareInv y‖ = 1 := by
    rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  nlinarith [norm_nonneg (squareInv x), norm_nonneg (squareInv y)]

private lemma ratioExt_eq_dslope {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    ratioExt x y =
      (‖dslope squareInv x y‖ / ‖1 - conj (squareInv x) * squareInv y‖) *
        Metric.triangularBoundarySum openSquare x y := by
  by_cases hxy : x = y
  · subst hxy
    have h1pos : 0 < 1 - ‖squareInv x‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (bijOn_squareInv.mapsTo hx), norm_nonneg (squareInv x)]
    have hden : ‖1 - conj (squareInv x) * squareInv x‖ = 1 - ‖squareInv x‖ ^ 2 := by
      rw [show (1 : ℂ) - conj (squareInv x) * squareInv x = ((1 - ‖squareInv x‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.conj_mul']; push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h1pos.le]
    have hsum : Metric.triangularBoundarySum openSquare x x = 2 * Metric.infDist x openSquareᶜ := by
      rw [Metric.triangularBoundarySum_self, infDist_frontier_openSquare hx,
        dist_openSquare_compl hx]
    rw [ratioExt_self, conformalRadius_openSquare_eq hx, dslope_same, hden, hsum]
    have hd_ne : ‖deriv squareInv x‖ ≠ 0 := fun h0 ↦ by
      have hr := Complex.conformalRadius_pos_of_isSimplyConnected isOpen_openSquare
        isSimplyConnected_openSquare openSquare_ne_univ hx
      rw [conformalRadius_openSquare_eq hx, h0, div_zero] at hr; exact lt_irrefl 0 hr
    field_simp [h1pos.ne', hd_ne]
  · rw [ratioExt_of_ne hxy, tanh_half_domainHyperbolicDist_openSquare hx hy,
      Metric.triangularRatioDist_def]
    have hden_symm : ‖1 - conj (squareInv y) * squareInv x‖ =
        ‖1 - conj (squareInv x) * squareInv y‖ := by
      rw [← Complex.norm_conj (1 - conj (squareInv y) * squareInv x), map_sub, map_one, map_mul,
        Complex.conj_conj, mul_comm]
    have hdslope : ‖dslope squareInv x y‖ = ‖squareInv x - squareInv y‖ / dist x y := by
      rw [dslope_of_ne squareInv (Ne.symm hxy), slope_def_field, norm_div,
        norm_sub_rev (squareInv y) (squareInv x), dist_comm x y, dist_eq_norm]
    rw [hden_symm, hdslope]
    field_simp [(dist_pos.mpr hxy).ne', (Metric.triangularBoundarySum_pos_of_mem_isOpen
      isOpen_openSquare frontier_openSquare_nonempty hx y).ne',
      norm_ne_zero_iff.mpr (one_sub_conj_squareInv_mul_ne_zero hx hy)]

/-! ### 4. Holomorphic Representations `holoG1..holoG4`, Joint Continuity, and Diagonal Limit -/

/-- Holomorphic representation on `openSquare` whose modulus equals `ratioExt x` on `regionG1 x`. -/
noncomputable def holoG1 (x y : ℂ) : ℂ :=
  dslope squareInv x y * (y - conj x + 2 * I) / (1 - conj (squareInv x) * squareInv y)

/-- Holomorphic representation on `openSquare` whose modulus equals `ratioExt x` on `regionG2 x`. -/
noncomputable def holoG2 (x y : ℂ) : ℂ :=
  dslope squareInv x y * (y + conj x + 2) / (1 - conj (squareInv x) * squareInv y)

/-- Holomorphic representation on `openSquare` whose modulus equals `ratioExt x` on `regionG3 x`. -/
noncomputable def holoG3 (x y : ℂ) : ℂ :=
  dslope squareInv x y * (y - conj x - 2 * I) / (1 - conj (squareInv x) * squareInv y)

/-- Holomorphic representation on `openSquare` whose modulus equals `ratioExt x` on `regionG4 x`. -/
noncomputable def holoG4 (x y : ℂ) : ℂ :=
  dslope squareInv x y * (y + conj x - 2) / (1 - conj (squareInv x) * squareInv y)

/-- Defining equation for `holoG1`. -/
theorem holoG1_def (x y : ℂ) : holoG1 x y =
    dslope squareInv x y * (y - conj x + 2 * I) / (1 - conj (squareInv x) * squareInv y) := by rfl

/-- Defining equation for `holoG2`. -/
theorem holoG2_def (x y : ℂ) : holoG2 x y =
    dslope squareInv x y * (y + conj x + 2) / (1 - conj (squareInv x) * squareInv y) := by rfl

/-- Defining equation for `holoG3`. -/
theorem holoG3_def (x y : ℂ) : holoG3 x y =
    dslope squareInv x y * (y - conj x - 2 * I) / (1 - conj (squareInv x) * squareInv y) := by rfl

/-- Defining equation for `holoG4`. -/
theorem holoG4_def (x y : ℂ) : holoG4 x y =
    dslope squareInv x y * (y + conj x - 2) / (1 - conj (squareInv x) * squareInv y) := by rfl

private lemma differentiableOn_holo_aux {x : ℂ} (hx : x ∈ openSquare) (c : ℂ) :
    DifferentiableOn ℂ
      (fun y ↦ dslope squareInv x y * (y + c) / (1 - conj (squareInv x) * squareInv y))
      openSquare :=
  (((Complex.differentiableOn_dslope (isOpen_openSquare.mem_nhds hx)).mpr
    differentiableOn_squareInv).mul (differentiableOn_id.add (differentiableOn_const c))).div
    ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const _).mul
      differentiableOn_squareInv)) fun _ hy ↦ one_sub_conj_squareInv_mul_ne_zero hx hy

/-- For `x ∈ openSquare`, `holoG1 x` is complex differentiable on `openSquare`. -/
theorem differentiableOn_holoG1 {x : ℂ} (hx : x ∈ openSquare) :
    DifferentiableOn ℂ (holoG1 x) openSquare :=
  (differentiableOn_holo_aux hx (-conj x + 2 * I)).congr fun _ _ ↦ by rw [holoG1_def]; ring

/-- For `x ∈ openSquare`, `holoG2 x` is complex differentiable on `openSquare`. -/
theorem differentiableOn_holoG2 {x : ℂ} (hx : x ∈ openSquare) :
    DifferentiableOn ℂ (holoG2 x) openSquare :=
  (differentiableOn_holo_aux hx (conj x + 2)).congr fun _ _ ↦ by rw [holoG2_def]; ring

/-- For `x ∈ openSquare`, `holoG3 x` is complex differentiable on `openSquare`. -/
theorem differentiableOn_holoG3 {x : ℂ} (hx : x ∈ openSquare) :
    DifferentiableOn ℂ (holoG3 x) openSquare :=
  (differentiableOn_holo_aux hx (-conj x - 2 * I)).congr fun _ _ ↦ by rw [holoG3_def]; ring

/-- For `x ∈ openSquare`, `holoG4 x` is complex differentiable on `openSquare`. -/
theorem differentiableOn_holoG4 {x : ℂ} (hx : x ∈ openSquare) :
    DifferentiableOn ℂ (holoG4 x) openSquare :=
  (differentiableOn_holo_aux hx (conj x - 2)).congr fun _ _ ↦ by rw [holoG4_def]; ring

private lemma norm_holo_aux {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) (c : ℂ)
    {D : ℝ} (hD : ‖y + c‖ = D) (hsum : Metric.triangularBoundarySum openSquare x y = D) :
    ‖dslope squareInv x y * (y + c) / (1 - conj (squareInv x) * squareInv y)‖ = ratioExt x y := by
  rw [norm_div, norm_mul, hD, ratioExt_eq_dslope hx hy, hsum, mul_div_right_comm]

/-- On `regionG1 x` (`x ∈ triangleAOD`), `‖holoG1 x y‖ = ratioExt x y`. -/
theorem norm_holoG1_eq_ratioExt {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG1 x) :
    ‖holoG1 x y‖ = ratioExt x y := by
  have h : ‖y + (-conj x + 2 * I)‖ = D1 x y := by
    rw [D1_def, ← Complex.norm_conj (x - conj y + 2 * I), map_add, map_sub, Complex.conj_conj,
      map_mul, map_ofNat, conj_I, show conj x - y + 2 * -I = -(y + (-conj x + 2 * I)) by ring,
      norm_neg]
  simpa [holoG1_def, sub_eq_add_neg, add_assoc] using
    norm_holo_aux hx.1 hy.1 _ h (lemma_l1_G1 hx hy).2.2.2.1

/-- On `regionG2 x` (`x ∈ triangleAOD`), `‖holoG2 x y‖ = ratioExt x y`. -/
theorem norm_holoG2_eq_ratioExt {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG2 x) :
    ‖holoG2 x y‖ = ratioExt x y := by
  have h : ‖y + (conj x + 2)‖ = D2 x y := by
    rw [D2_def, ← Complex.norm_conj (x + conj y + 2), map_add, map_add, Complex.conj_conj,
      map_ofNat, show conj x + y + 2 = y + (conj x + 2) by ring]
  simpa [holoG2_def, add_assoc] using norm_holo_aux hx.1 hy.1 _ h (lemma_l1_G2 hx hy).2.2.2.1

/-- On `regionG3 x` (`x ∈ triangleAOD`), `‖holoG3 x y‖ = ratioExt x y`. -/
theorem norm_holoG3_eq_ratioExt {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG3 x) :
    ‖holoG3 x y‖ = ratioExt x y := by
  have h : ‖y + (-conj x - 2 * I)‖ = D3 x y := by
    rw [D3_def, ← Complex.norm_conj (x - conj y - 2 * I), map_sub, map_sub, Complex.conj_conj,
      map_mul, map_ofNat, conj_I, show conj x - y - 2 * -I = -(y + (-conj x - 2 * I)) by ring,
      norm_neg]
  simpa [holoG3_def, sub_eq_add_neg, add_assoc] using
    norm_holo_aux hx.1 hy.1 _ h (lemma_l1_G3 hx hy).2.2.2.1

/-- On `regionG4 x` (`x ∈ triangleAOD`), `‖holoG4 x y‖ = ratioExt x y`. -/
theorem norm_holoG4_eq_ratioExt {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ regionG4 x) :
    ‖holoG4 x y‖ = ratioExt x y := by
  have h : ‖y + (conj x - 2)‖ = D4 x y := by
    rw [D4_def, ← Complex.norm_conj (x + conj y - 2), map_sub, map_add, Complex.conj_conj,
      map_ofNat, show conj x + y - 2 = y + (conj x - 2) by ring]
  simpa [holoG4_def, sub_eq_add_neg, add_assoc] using
    norm_holo_aux hx.1 hy.1 _ h (lemma_l1_G4 hx hy).2.2.2.1

/-- Explicit counterexample showing that the literal sign `y - conj x - 2 * I` on `openG1 x` does
not have modulus equal to the off-diagonal hyperbolic-to-triangular-ratio quotient. -/
theorem erratum_line331_holomorphic_factor_sign :
    ∃ x ∈ triangleAOD, ∃ y ∈ openG1 x, y ≠ x ∧
      ‖dslope squareInv x y * (y - conj x - 2 * I) / (1 - conj (squareInv x) * squareInv y)‖ ≠
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
          Metric.triangularRatioDist openSquare x y := by
  let x : ℂ := -I / 2; let y : ℂ := -3 * I / 4
  have hx_sq : x ∈ openSquare := by rw [mem_openSquare]; simp [x]; norm_num
  have hy_sq : y ∈ openSquare := by rw [mem_openSquare]; simp [y]; norm_num
  have hy_G1 : y ∈ openG1 x := ⟨hy_sq,
    by rw [det2_vertexA_pPoint_eq (by simp [x])]; simp [x, y]; norm_num,
    by rw [det2_vertexD_qPoint_eq (by simp [x])]; simp [x, y]; norm_num,
    by simp [x, y]; norm_num⟩
  have hyx : y ≠ x := fun h ↦ by
    have := congrArg Complex.im h; simp [x, y] at this; norm_num at this
  refine ⟨x, ⟨hx_sq, by simp [x]; norm_num⟩, y, hy_G1, hyx, ?_⟩
  rw [← ratioExt_of_ne hyx.symm, ← norm_holoG1_eq_ratioExt ⟨hx_sq, by simp [x]; norm_num⟩
    (openG1_subset_regionG1 x hy_G1), holoG1_def, norm_div, norm_div, norm_mul, norm_mul]
  intro heq
  have hd_ne : ‖dslope squareInv x y‖ ≠ 0 := by
    rw [dslope_of_ne squareInv hyx, slope_def_field, norm_div]
    exact div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
      hyx (bijOn_squareInv.injOn hy_sq hx_sq h))) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))
  have h1 : ‖y - conj x - 2 * I‖ = 13 / 4 := by
    rw [show y - conj x - 2 * I = ((-13 / 4 : ℝ) : ℂ) * I by
      dsimp [x, y]; rw [map_div₀, map_neg, conj_I, map_ofNat]; push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; norm_num
  have h2 : ‖y - conj x + 2 * I‖ = 3 / 4 := by
    rw [show y - conj x + 2 * I = ((3 / 4 : ℝ) : ℂ) * I by
      dsimp [x, y]; rw [map_div₀, map_neg, conj_I, map_ofNat]; push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; norm_num
  rw [h1, h2] at heq
  have hfac := mul_left_cancel₀ hd_ne (mul_right_cancel₀ (inv_ne_zero
    (norm_ne_zero_iff.mpr (one_sub_conj_squareInv_mul_ne_zero hx_sq hy_sq))) heq)
  norm_num at hfac

private lemma continuousOn_dslope_squareInv :
    ContinuousOn (fun p : ℂ × ℂ ↦ dslope squareInv p.1 p.2) (openSquare ×ˢ openSquare) := by
  refine continuousOn_of_forall_continuousAt fun ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩ ↦ ?_
  by_cases hxy₀ : x₀ = y₀
  · subst hxy₀
    have hd_at : ContinuousAt (deriv squareInv) x₀ :=
      (differentiableOn_squareInv.deriv isOpen_openSquare).continuousOn.continuousAt
        (isOpen_openSquare.mem_nhds hx₀)
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hball_sq⟩ := Metric.isOpen_iff.mp isOpen_openSquare x₀ hx₀
    obtain ⟨δ₂, hδ₂, hball_d⟩ := Metric.continuousAt_iff.mp hd_at (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨x, y⟩ hp ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hp; rw [dslope_same, dist_eq_norm]
    by_cases hxy : x = y
    · subst hxy; rw [dslope_same, ← dist_eq_norm]
      exact (hball_d (Metric.ball_subset_ball (min_le_right _ _) hp.1)).trans (half_lt_self hε)
    · let g : ℂ → ℂ := fun w ↦ squareInv w - deriv squareInv x₀ * w
      have hmvt := (convex_ball x₀ (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw ↦ ((differentiableOn_squareInv.differentiableAt (isOpen_openSquare.mem_nhds
          (hball_sq (Metric.ball_subset_ball (min_le_left _ _) hw)))).hasDerivAt.sub
          (by simpa using (hasDerivAt_id w).const_mul (deriv squareInv x₀))).hasDerivWithinAt)
        (fun w hw ↦ dist_eq_norm (deriv squareInv w) (deriv squareInv x₀) ▸
          (hball_d (Metric.ball_subset_ball (min_le_right _ _) hw)).le) hp.1 hp.2
      have hquot : dslope squareInv x y - deriv squareInv x₀ = (g y - g x) / (y - x) := by
        rw [dslope_of_ne squareInv (Ne.symm hxy), slope_def_field]
        dsimp only [g]; field_simp [sub_ne_zero.mpr (Ne.symm hxy)]; ring
      rw [hquot, norm_div]
      exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))).mpr hmvt).trans_lt
        (half_lt_self hε)
  · have hcont_inv := differentiableOn_squareInv.continuousOn
    have hq_at : ContinuousAt
        (fun p : ℂ × ℂ ↦ (squareInv p.2 - squareInv p.1) / (p.2 - p.1)) (x₀, y₀) :=
      (((hcont_inv.continuousAt (isOpen_openSquare.mem_nhds hy₀)).comp
        continuous_snd.continuousAt).sub
        ((hcont_inv.continuousAt (isOpen_openSquare.mem_nhds hx₀)).comp
          continuous_fst.continuousAt)).div
        (continuous_snd.continuousAt.sub continuous_fst.continuousAt)
        (sub_ne_zero.mpr (Ne.symm hxy₀))
    refine hq_at.congr (Filter.eventuallyEq_of_mem
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxy₀) fun ⟨x, y⟩ hne ↦ ?_)
    dsimp only at hne ⊢; rw [dslope_of_ne squareInv (Ne.symm hne), slope_def_field]

/-- Joint continuity of `ratioExt` on `openSquare ×ˢ openSquare`. -/
theorem continuousOn_ratioExt :
    ContinuousOn (fun p : ℂ × ℂ ↦ ratioExt p.1 p.2) (openSquare ×ˢ openSquare) := by
  have hcont_inv := differentiableOn_squareInv.continuousOn
  have hfst : ContinuousOn (fun p : ℂ × ℂ ↦ squareInv p.1) (openSquare ×ˢ openSquare) :=
    hcont_inv.comp continuousOn_fst (fun _ hp ↦ hp.1)
  have hsnd : ContinuousOn (fun p : ℂ × ℂ ↦ squareInv p.2) (openSquare ×ˢ openSquare) :=
    hcont_inv.comp continuousOn_snd (fun _ hp ↦ hp.2)
  have hden : ContinuousOn
      (fun p : ℂ × ℂ ↦ ‖1 - conj (squareInv p.1) * squareInv p.2‖) (openSquare ×ˢ openSquare) :=
    (continuousOn_const.sub ((Complex.continuous_conj.comp_continuousOn hfst).mul hsnd)).norm
  exact ((continuousOn_dslope_squareInv.norm.div hden fun ⟨_, _⟩ ⟨hx, hy⟩ ↦
    norm_ne_zero_iff.mpr (one_sub_conj_squareInv_mul_ne_zero hx hy)).mul
    (Metric.continuous_triangularBoundarySum frontier_openSquare_nonempty).continuousOn).congr
    fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ ratioExt_eq_dslope hx hy

/-- **Diagonal limit**: for every `x ∈ openSquare`, as `y → x` (`y ≠ x`),
`\tanh(\rho_K(x, y) / 2) / s_K(x, y) → 2 * dist(x, Kᶜ) / conformalRadius x openSquare`. -/
theorem tendsto_ratio_nhdsNE {x : ℂ} (hx : x ∈ openSquare) :
    Tendsto
      (fun y ↦ Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y)
      (𝓝[≠] x)
      (𝓝 (2 * Metric.infDist x openSquareᶜ / Complex.conformalRadius x openSquare)) := by
  have hx_cont : ContinuousAt (ratioExt x) x :=
    (continuousOn_ratioExt.continuousAt ((isOpen_openSquare.prod isOpen_openSquare).mem_nhds
      ⟨hx, hx⟩)).comp (ContinuousAt.prodMk continuousAt_const continuousAt_id)
  have htend : Tendsto (ratioExt x) (𝓝[≠] x) (𝓝 (ratioExt x x)) :=
    hx_cont.tendsto.mono_left nhdsWithin_le_nhds
  rw [ratioExt_self] at htend
  exact htend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y hy; exact ratioExt_of_ne (Ne.symm hy))

/-! ### 5. Strict Half-Plane Lower Bound and Boundary Limit `→ 1` -/

private lemma pseudoHyperbolicExpr_map_lt_of_not_surjOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hnsurj : ¬ Set.SurjOn f (Metric.ball 0 1) (Metric.ball 0 1))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball 0 1) (hz₂ : z₂ ∈ Metric.ball 0 1) (hne : z₁ ≠ z₂) :
    TauCeti.pseudoHyperbolicExpr (f z₁) (f z₂) < TauCeti.pseudoHyperbolicExpr z₁ z₂ := by
  refine lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_map_le hf hmaps hz₁ hz₂) fun heq ↦ hnsurj ?_
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
  let g := TauCeti.schwarzPickConjugate f z₂
  obtain ⟨hg_diff, hg_maps, hg0⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hf hmaps hz₂_lt
  change DifferentiableOn ℂ g (Metric.ball 0 1) at hg_diff
  change MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) at hg_maps; change g 0 = 0 at hg0
  have hg_maps_cl : MapsTo g (Metric.ball 0 1) (Metric.closedBall (g 0) 1) := fun w hw ↦ by
    rw [hg0]; exact Metric.ball_subset_closedBall (hg_maps hw)
  let w₁ : ℂ := (z₁ - z₂) / (1 - conj z₂ * z₁)
  have hw₁_ne : w₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) fun h0 ↦ by
    have h1 : ‖conj z₂ * z₁‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1; nlinarith [norm_nonneg z₁, norm_nonneg z₂]
  have hgw₁ : g w₁ = (f z₁ - f z₂) / (1 - conj (f z₂) * f z₁) :=
    TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula hz₂_lt hz₁_lt
  have hdslope : ‖dslope g 0 w₁‖ = 1 / 1 := by
    rw [dslope_of_ne g hw₁_ne, slope_def_field, hg0, sub_zero, sub_zero, norm_div, div_one, hgw₁,
      show ‖(f z₁ - f z₂) / (1 - conj (f z₂) * f z₁)‖ =
        TauCeti.pseudoHyperbolicExpr (f z₁) (f z₂) by
        rw [TauCeti.pseudoHyperbolicExpr_def, norm_div],
      heq, show TauCeti.pseudoHyperbolicExpr z₁ z₂ = ‖w₁‖ by
        rw [TauCeti.pseudoHyperbolicExpr_def, norm_div],
      div_self (norm_ne_zero_iff.mpr hw₁_ne)]
  obtain ⟨C, hC_norm, hC_eq⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    hg_diff hg_maps_cl ⟨w₁, TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₂_lt hz₁,
      hdslope⟩
  have hC_norm1 : ‖C‖ = 1 := by simpa using hC_norm
  have hC_ne : C ≠ 0 := norm_ne_zero_iff.mp (by rw [hC_norm1]; exact one_ne_zero)
  intro u hu
  have hfz₂_lt : ‖f z₂‖ < 1 := mem_ball_zero_iff.mp (hmaps hz₂)
  let η : ℂ := (u - f z₂) / (1 - conj (f z₂) * u); let ξ : ℂ := C⁻¹ * η
  have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hC_norm1, inv_one, one_mul]
    exact mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hfz₂_lt hu)
  have hgξ : g ξ = η := by
    have hc := hC_eq hξ_mem; simp only [hg0, sub_zero, zero_add, smul_eq_mul] at hc
    rw [hc, show ξ * C = C * ξ by ring]; exact mul_inv_cancel_left₀ hC_ne _
  let z : ℂ := (ξ - (-z₂)) / (1 - conj (-z₂) * ξ)
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hz₂_lt) hξ_mem
  refine ⟨z, hz_mem, ?_⟩
  have hlinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hfz₂_lt
  have h1 := hlinv (hmaps hz_mem); have h2 := hlinv hu
  rw [show g ξ = (f z - f z₂) / (1 - conj (f z₂) * f z) by
    simp [g, TauCeti.schwarzPickConjugate_def, z]] at hgξ
  dsimp only at h1 h2; rw [← h1, hgξ]; exact h2

private lemma triangularRatioDist_lt_tanh_of_halfPlane {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) (hne : x ≠ y)
    (hsub : openSquare ⊆ (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet)
    (hden : ‖(x - b) / a - conj ((y - b) / a)‖ =
      Metric.triangularBoundarySum openSquare x y / ‖a‖) :
    Metric.triangularRatioDist openSquare x y <
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) := by
  let u : ℂ := (x - b) / a; let v : ℂ := (y - b) / a
  have hu : u ∈ UpperHalfPlane.upperHalfPlaneSet := by
    rcases hsub hx with ⟨u', hu', hux⟩; simpa [u, ← hux, mul_div_cancel_left₀ _ ha] using hu'
  have hv : v ∈ UpperHalfPlane.upperHalfPlaneSet := by
    rcases hsub hy with ⟨v', hv', hvy⟩; simpa [v, ← hvy, mul_div_cancel_left₀ _ ha] using hv'
  have hs_eq : Metric.triangularRatioDist openSquare x y =
      Metric.triangularRatioDist UpperHalfPlane.upperHalfPlaneSet u v := by
    rw [Complex.triangularRatioDist_upperHalfPlaneSet (le_of_lt hu) (le_of_lt hv),
      Metric.triangularRatioDist_def, dist_eq_norm, hden,
      show u - v = (x - y) / a by simp only [u, v]; ring, norm_div,
      div_div_div_cancel_right₀ (norm_pos_iff.mpr ha).ne']
  let ψ : ℂ → ℂ := fun w ↦ (w - b) / a; let cayley : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  let F : ℂ → ℂ := cayley ∘ ψ ∘ squareMap
  have hψ_maps : MapsTo ψ openSquare UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
    rcases hsub hw with ⟨w', hw', rfl⟩; simpa [ψ, mul_div_cancel_left₀ _ ha] using hw'
  have hF_maps : MapsTo F (Metric.ball 0 1) (Metric.ball 0 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo.comp
      (hψ_maps.comp bijOn_squareMap.mapsTo)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (TauCeti.differentiableOn_sub_I_div_add_I.mono fun _ hw ↦
      TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw)).comp
      (((differentiableOn_id.sub (differentiableOn_const b)).div_const a).comp
        differentiableOn_squareMap bijOn_squareMap.mapsTo)
      (hψ_maps.comp bijOn_squareMap.mapsTo)
  have hF_nsurj : ¬ Set.SurjOn F (Metric.ball 0 1) (Metric.ball 0 1) := fun hsurj ↦ by
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let R : ℝ := (3 + ‖b‖) / ‖a‖ + 1; have hR_pos : 0 < R := by positivity
    let u₀ : ℂ := (R : ℂ) * I
    have hu₀ : u₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simpa [UpperHalfPlane.upperHalfPlaneSet, u₀] using hR_pos
    obtain ⟨z, hz, hFz⟩ := hsurj (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hu₀)
    have hψz_eq : ψ (squareMap z) = u₀ :=
      TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.injOn
        (hψ_maps (bijOn_squareMap.mapsTo hz)) hu₀ hFz
    have hsq_eq : squareMap z = a * u₀ + b := by
      dsimp only [ψ] at hψz_eq; rw [div_eq_iff ha] at hψz_eq; linear_combination hψz_eq
    have habs := mem_openSquare_iff_abs.mp (hsq_eq ▸ bijOn_squareMap.mapsTo hz)
    have hle : ‖a * u₀ + b‖ ≤ 2 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [habs.1, habs.2])
    have h1 : ‖a * u₀‖ - ‖b‖ ≤ ‖a * u₀ + b‖ := by
      simpa [sub_eq_add_neg] using norm_sub_norm_le (a * u₀) (-b)
    have h2 : ‖a * u₀‖ = ‖a‖ * R := by simp [u₀, Real.norm_of_nonneg hR_pos.le]
    have h3 : ‖a‖ * R - ‖b‖ = 3 + ‖a‖ := by dsimp only [R]; field_simp [ha_pos.ne']; ring
    linarith
  have hlt := pseudoHyperbolicExpr_map_lt_of_not_surjOn hF_diff hF_maps hF_nsurj
    (bijOn_squareInv.mapsTo hx) (bijOn_squareInv.mapsTo hy)
    (fun h ↦ hne (bijOn_squareInv.injOn hx hy h))
  rw [show F (squareInv x) = cayley u by simp [F, ψ, u, squareMap_squareInv hx],
    show F (squareInv y) = cayley v by simp [F, ψ, v, squareMap_squareInv hy]] at hlt
  have hcu : ‖cayley u‖ < 1 :=
    mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hu)
  have hcv : ‖cayley v‖ < 1 :=
    mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hv)
  rw [hs_eq, Complex.triangularRatioDist_eq_tanh_domainHyperbolicDist_upperHalfPlaneSet hu hv,
    Complex.domainHyperbolicDist_upperHalfPlaneSet hu hv,
    show (u - I) / (u + I) = cayley u from rfl, show (v - I) / (v + I) = cayley v from rfl,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (TauCeti.hyperbolicDist_nonneg _ _)),
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), TauCeti.tanh_hyperbolicDist hcu hcv,
    tanh_half_domainHyperbolicDist_openSquare hx hy, ← norm_div, ← TauCeti.pseudoHyperbolicExpr_def]
  exact hlt

/-- **Strict half-plane lower bound on `openSquare`**: for all distinct `x, y ∈ openSquare`,
`s_K(x, y) < \tanh(\rho_K(x, y) / 2)`. -/
theorem triangularRatioDist_lt_tanh_hyperbolic_openSquare {x y : ℂ}
    (hx : x ∈ openSquare) (hy : y ∈ openSquare) (hne : x ≠ y) :
    Metric.triangularRatioDist openSquare x y <
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) := by
  have hsum := triangularBoundarySum_openSquare_eq_min hx hy
  rcases min_cases (min (D1 x y) (D2 x y)) (min (D3 x y) (D4 x y)) with ⟨hm1, _⟩ | ⟨hm1, _⟩
  · rcases min_cases (D1 x y) (D2 x y) with ⟨hm2, _⟩ | ⟨hm2, _⟩
    · refine triangularRatioDist_lt_tanh_of_halfPlane one_ne_zero (-I) hx hy hne ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        exact ⟨z + I, by simpa [UpperHalfPlane.upperHalfPlaneSet] using
          (by linarith [hz.2.1] : 0 < z.im + 1), by ring⟩
      · rw [hsum, hm1, hm2, D1_def, norm_one]
        simp only [div_one, map_sub, map_neg, conj_I]; congr 1; ring
    · refine triangularRatioDist_lt_tanh_of_halfPlane (neg_ne_zero.mpr I_ne_zero) (-1)
        hx hy hne ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        exact ⟨I * (z + 1), by simpa [UpperHalfPlane.upperHalfPlaneSet] using
          (by linarith [hz.1.1] : 0 < z.re + 1), by
          dsimp only; rw [show -I * (I * (z + 1)) + -1 = -(I * I) * (z + 1) - 1 by ring, I_mul_I]
          ring⟩
      · rw [show (x - (-1)) / (-I) - conj ((y - (-1)) / (-I)) = I * (x + conj y + 2) by
          simp only [div_eq_mul_inv, show (-I)⁻¹ = I by simp [inv_neg], map_mul, map_sub, map_neg,
            conj_I, map_one]; ring,
          norm_mul, norm_I, one_mul, hsum, hm1, hm2, D2_def, norm_neg, norm_I, div_one]
  · rcases min_cases (D3 x y) (D4 x y) with ⟨hm2, _⟩ | ⟨hm2, _⟩
    · refine triangularRatioDist_lt_tanh_of_halfPlane (neg_ne_zero.mpr one_ne_zero) I
        hx hy hne ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        exact ⟨-z + I, by simpa [UpperHalfPlane.upperHalfPlaneSet] using sub_pos.mpr hz.2.2,
          by ring⟩
      · rw [show (x - I) / (-1) - conj ((y - I) / (-1)) = -(x - conj y - 2 * I) by simp; ring,
          norm_neg, hsum, hm1, hm2, D3_def, norm_neg, norm_one, div_one]
    · refine triangularRatioDist_lt_tanh_of_halfPlane I_ne_zero 1 hx hy hne ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        exact ⟨-I * (z - 1), by simpa [UpperHalfPlane.upperHalfPlaneSet] using sub_pos.mpr hz.1.2,
          by dsimp only; rw [show I * (-I * (z - 1)) + 1 = -(I * I) * (z - 1) + 1 by ring, I_mul_I]
             ring⟩
      · rw [show (x - 1) / I - conj ((y - 1) / I) = -I * (x + conj y - 2) by
          simp only [div_eq_mul_inv, inv_I, map_mul, map_sub, map_neg, conj_I, map_one]; ring,
          norm_mul, norm_neg, norm_I, one_mul, hsum, hm1, hm2, D4_def, div_one]

/-- For all distinct `x, y ∈ openSquare`, `1 < ratioExt x y`. -/
theorem one_lt_ratioExt_of_ne {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hne : x ≠ y) : 1 < ratioExt x y := by
  have hpos : 0 < Metric.triangularRatioDist openSquare x y := by
    rw [Metric.triangularRatioDist_def]
    exact div_pos (dist_pos.mpr hne) (Metric.triangularBoundarySum_pos_of_mem_isOpen
      isOpen_openSquare frontier_openSquare_nonempty hx y)
  rw [ratioExt_of_ne hne, one_lt_div hpos]
  exact triangularRatioDist_lt_tanh_hyperbolic_openSquare hx hy hne

/-- **Boundary limit**: for fixed `x ∈ openSquare` and `z ∈ frontier openSquare`, `ratioExt x y → 1`
as `y → z` within `openSquare`. -/
theorem tendsto_ratioExt_frontier {x z : ℂ} (hx : x ∈ openSquare) (hz : z ∈ frontier openSquare) :
    Tendsto (ratioExt x) (𝓝[openSquare] z) (𝓝 1) := by
  have hxz : x ≠ z := fun h ↦ by
    rw [← h, frontier, isOpen_openSquare.interior_eq] at hz; exact hz.2 hx
  have hdist_pos : 0 < dist x z := dist_pos.mpr hxz
  have hev_ne : ∀ᶠ y in 𝓝[openSquare] z, y ∈ openSquare ∧ y ≠ x :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxz.symm))
  have h_hi : ∀ᶠ y in 𝓝[openSquare] z, ratioExt x y ≤ (dist x z + dist z y) / dist x y := by
    filter_upwards [hev_ne] with y ⟨hy, hyx⟩
    have hd_pos : 0 < dist x y := dist_pos.mpr hyx.symm
    have hs_pos : 0 < Metric.triangularRatioDist openSquare x y := by
      rw [Metric.triangularRatioDist_def]
      exact div_pos hd_pos (Metric.triangularBoundarySum_pos_of_mem_isOpen isOpen_openSquare
        frontier_openSquare_nonempty hx y)
    calc ratioExt x y ≤ 1 / Metric.triangularRatioDist openSquare x y := by
            rw [ratioExt_of_ne hyx.symm]
            exact div_le_div_of_nonneg_right (Real.tanh_lt_one _).le hs_pos.le
      _ = Metric.triangularBoundarySum openSquare x y / dist x y := by
            rw [Metric.triangularRatioDist_def, one_div_div]
      _ ≤ (dist x z + dist z y) / dist x y :=
            div_le_div_of_nonneg_right (Metric.triangularBoundarySum_le_dist_add hz x y) hd_pos.le
  have hc : ContinuousAt (fun y ↦ (dist x z + dist z y) / dist x y) z :=
    ((continuousAt_const.add (continuous_const.dist continuous_id).continuousAt).div
      (continuous_const.dist continuous_id).continuousAt hdist_pos.ne')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [div_self hdist_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [hev_ne] with y ⟨hy, hyx⟩; exact (one_lt_ratioExt_of_ne hx hy hyx.symm).le)
    h_hi

/-! ### 6. Maximum Principle Reduction to `sigmaUnion x` -/

private noncomputable def ratioClosed (x y : ℂ) : ℝ := by
  classical exact if y ∈ openSquare then ratioExt x y else 1

private lemma ratioClosed_of_mem (x : ℂ) {y : ℂ} (hy : y ∈ openSquare) :
    ratioClosed x y = ratioExt x y := by classical simp [ratioClosed, hy]

private lemma ratioClosed_of_notMem (x : ℂ) {y : ℂ} (hy : y ∉ openSquare) :
    ratioClosed x y = 1 := by classical simp [ratioClosed, hy]

private lemma continuous_ratioClosed {x : ℂ} (hx : x ∈ openSquare) :
    Continuous (ratioClosed x) := by
  rw [continuous_iff_continuousAt]; intro y₀
  by_cases hy₀ : y₀ ∈ openSquare
  · exact ((continuousOn_ratioExt.continuousAt ((isOpen_openSquare.prod isOpen_openSquare).mem_nhds
      ⟨hx, hy₀⟩)).comp (ContinuousAt.prodMk continuousAt_const continuousAt_id)).congr
      (Filter.eventuallyEq_of_mem (isOpen_openSquare.mem_nhds hy₀)
        fun y hy ↦ (ratioClosed_of_mem x hy).symm)
  · by_cases hy₀_cl : y₀ ∈ closure openSquare
    · have hy₀_fr : y₀ ∈ frontier openSquare := by
        rw [frontier, isOpen_openSquare.interior_eq]; exact ⟨hy₀_cl, hy₀⟩
      rw [ContinuousAt, ratioClosed_of_notMem x hy₀, tendsto_def]; intro s hs
      obtain ⟨U, hU_open, hy₀U, hU_sub⟩ := by
        have hev := (tendsto_ratioExt_frontier hx hy₀_fr) hs
        rwa [Filter.mem_map, mem_nhdsWithin] at hev
      refine Filter.mem_of_superset (hU_open.mem_nhds hy₀U) fun y hyU ↦ ?_
      change ratioClosed x y ∈ s
      by_cases hy : y ∈ openSquare
      · rw [ratioClosed_of_mem x hy]; exact hU_sub ⟨hyU, hy⟩
      · rw [ratioClosed_of_notMem x hy]; exact mem_of_mem_nhds hs
    · exact (continuousAt_const (y := (1 : ℝ))).congr
        (Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hy₀_cl) fun y hy ↦
          (ratioClosed_of_notMem x fun h ↦ hy (subset_closure h)).symm)

private lemma convex_det2_lt (a b : ℂ) : Convex ℝ {y : ℂ | det2 a b y < 0} := by
  have heq : {y : ℂ | det2 a b y < 0} =
      (((b.re - a.re) • Complex.imCLM - (b.im - a.im) • Complex.reCLM) ⁻¹'
        Set.Iio ((b.re - a.re) * a.im - (b.im - a.im) * a.re)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, det2_def,
      sub_apply, smul_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact (convex_Iio _).linear_preimage
    ((b.re - a.re) • Complex.imCLM - (b.im - a.im) • Complex.reCLM).toLinearMap

private lemma convex_det2_gt (a b : ℂ) : Convex ℝ {y : ℂ | 0 < det2 a b y} := by
  have heq : {y : ℂ | 0 < det2 a b y} = {y : ℂ | det2 b a y < 0} := by
    ext y; simp only [Set.mem_ofPred_eq, det2_def]; constructor <;> intro h <;> linarith
  rw [heq]; exact convex_det2_lt b a

private lemma exists_one_lt_ratioExt {x : ℂ} (hx : x ∈ openSquare) :
    ∃ w₀ ∈ openSquare, 1 < ratioExt x w₀ := by
  let w₀ : ℂ := if x = 0 then (1 / 2 : ℂ) else 0
  have hw₀_sq : w₀ ∈ openSquare := by dsimp [w₀]; split_ifs <;> (rw [mem_openSquare]; norm_num)
  have hw₀_ne : x ≠ w₀ := by
    dsimp [w₀]; split_ifs with h0
    · rw [h0]; norm_num
    · exact h0
  exact ⟨w₀, hw₀_sq, one_lt_ratioExt_of_ne hx hw₀_sq hw₀_ne⟩

private lemma not_isMaxOn_openG {x w : ℂ} (hx : x ∈ openSquare) {G : Set ℂ}
    (hG_open : IsOpen G) (hG_conv : Convex ℝ G) (hG_sub : G ⊆ openSquare)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f openSquare)
    (hf_norm : ∀ u ∈ G, ‖f u‖ = ratioExt x u)
    (hw : w ∈ G) (hmax : ∀ u ∈ openSquare, ratioExt x u ≤ ratioExt x w)
    {z : ℂ} (hz_cl : z ∈ closure G) (hz_fr : z ∈ frontier openSquare) : False := by
  obtain ⟨w₀, hw₀_sq, hw₀_gt1⟩ := exists_one_lt_ratioExt hx
  have hgt1 : 1 < ratioExt x w := hw₀_gt1.trans_le (hmax w₀ hw₀_sq)
  have heq_f := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hG_conv.isPreconnected hG_open
    (hf_diff.mono hG_sub) hw fun u hu ↦ by
      change ‖f u‖ ≤ ‖f w‖; rw [hf_norm u hu, hf_norm w hw]; exact hmax u (hG_sub hu)
  have heq_cl : ∀ u ∈ closure G, ratioClosed x u = ratioExt x w :=
    closure_minimal (fun u hu ↦ by
      have hfu : ‖f u‖ = ‖f w‖ := heq_f hu
      change ratioClosed x u = ratioExt x w
      rw [ratioClosed_of_mem x (hG_sub hu), ← hf_norm u hu, hfu, hf_norm w hw])
      (isClosed_eq (continuous_ratioClosed hx) continuous_const)
  have hz_not : z ∉ openSquare := fun h ↦ by
    rw [frontier, isOpen_openSquare.interior_eq] at hz_fr; exact hz_fr.2 h
  linarith [heq_cl z hz_cl, ratioClosed_of_notMem x hz_not]

private lemma mem_sigmaUnion_of_isMax_openSquare {x w : ℂ} (hx : x ∈ triangleAOD)
    (hw : w ∈ openSquare) (hmax : ∀ u ∈ openSquare, ratioExt x u ≤ ratioExt x w) :
    w ∈ sigmaUnion x := by
  by_contra hnot
  have hw_not_fr : w ∉ frontier openSquare := fun hfr ↦ by
    rw [frontier, isOpen_openSquare.interior_eq] at hfr; exact hfr.2 hw
  have hx1 := one_add_re_pos_of_mem_triangleAOD hx
  have hx2 := one_sub_re_pos_of_mem_triangleAOD hx
  have hx3 := one_add_im_pos_of_mem_triangleAOD hx
  have hx4 := one_sub_im_pos_of_mem_triangleAOD hx
  rcases openSquare_subset_union_regionG hx hw with ((h1 | h2) | h3) | h4
  · refine not_isMaxOn_openG hx.1 (isOpen_openG1 x) ?_
      ((openG1_subset_regionG1 x).trans (regionG1_subset_openSquare x))
      (differentiableOn_holoG1 hx.1)
      (fun u hu ↦ norm_holoG1_eq_ratioExt hx (openG1_subset_regionG1 x hu)) ?_ hmax (z := -I)
      ?_ (sideAD_subset_frontier_openSquare (mem_sideAD.mpr ⟨by simp, by simp⟩))
    · rw [show openG1 x = openSquare ∩ {u | det2 vertexA (pPoint x) u < 0} ∩
          {u | 0 < det2 vertexD (qPoint x) u} ∩ (Complex.imCLM ⁻¹' Set.Iio (-x.im)) by
        ext u; simp [mem_openG1, and_assoc]]
      exact ((convex_openSquare.inter (convex_det2_lt _ _)).inter (convex_det2_gt _ _)).inter
        ((convex_Iio _).linear_preimage Complex.imCLM.toLinearMap)
    · by_contra hno
      rcases frontier_openG1_subset hx (by rw [frontier, (isOpen_openG1 x).interior_eq]; exact
        ⟨regionG1_subset_closure_openG1 hx h1, hno⟩) with ((hs | hs) | hs) | hs
      exacts [hw_not_fr (sideAD_subset_frontier_openSquare hs),
        hnot (Or.inl (Or.inl (Or.inl (Or.inl hs)))), hnot (Or.inl (Or.inr hs)), hnot (Or.inr hs)]
    · rw [closure_openG1_eq hx]
      exact ⟨sideAD_subset_frontier_openSquare (mem_sideAD.mpr ⟨by simp, by simp⟩) |>.1,
        by rw [det2_vertexA_pPoint_eq hx1.ne']; simp; nlinarith [div_pos hx4 hx1],
        by rw [det2_vertexD_qPoint_eq hx2.ne']; simp; nlinarith [div_pos hx4 hx2],
        by simp; linarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).1]⟩
  · refine not_isMaxOn_openG hx.1 (isOpen_openG2 x) ?_
      ((openG2_subset_regionG2 x).trans (regionG2_subset_openSquare x))
      (differentiableOn_holoG2 hx.1)
      (fun u hu ↦ norm_holoG2_eq_ratioExt hx (openG2_subset_regionG2 x hu)) ?_ hmax (z := -1)
      ?_ (sideAB_subset_frontier_openSquare (mem_sideAB.mpr ⟨by simp, by simp⟩))
    · rw [show openG2 x = openSquare ∩ {u | 0 < det2 vertexA (pPoint x) u} ∩
          {u | det2 vertexB (pPoint x) u < 0} by ext u; simp [mem_openG2, and_assoc]]
      exact (convex_openSquare.inter (convex_det2_gt _ _)).inter (convex_det2_lt _ _)
    · by_contra hno
      rcases frontier_openG2_subset hx (by rw [frontier, (isOpen_openG2 x).interior_eq]; exact
        ⟨regionG2_subset_closure_openG2 hx h2, hno⟩) with (hs | hs) | hs
      exacts [hw_not_fr (sideAB_subset_frontier_openSquare hs),
        hnot (Or.inl (Or.inl (Or.inl (Or.inl hs)))),
        hnot (Or.inl (Or.inl (Or.inl (Or.inr hs))))]
    · rw [closure_openG2_eq hx]
      exact ⟨sideAB_subset_frontier_openSquare (mem_sideAB.mpr ⟨by simp, by simp⟩) |>.1,
        by rw [det2_vertexA_pPoint_eq hx1.ne']; simp; nlinarith [div_pos hx4 hx1],
        by rw [det2_vertexB_pPoint_eq hx1.ne']; simp; nlinarith [div_pos hx3 hx1]⟩
  · refine not_isMaxOn_openG hx.1 (isOpen_openG3 x) ?_
      ((openG3_subset_regionG3 x).trans (regionG3_subset_openSquare x))
      (differentiableOn_holoG3 hx.1)
      (fun u hu ↦ norm_holoG3_eq_ratioExt hx (openG3_subset_regionG3 x hu)) ?_ hmax (z := I)
      ?_ (sideBC_subset_frontier_openSquare (mem_sideBC.mpr ⟨by simp, by simp⟩))
    · rw [show openG3 x = openSquare ∩ {u | 0 < det2 vertexB (pPoint x) u} ∩
          {u | det2 vertexC (qPoint x) u < 0} ∩ (Complex.imCLM ⁻¹' Set.Ioi (-x.im)) by
        ext u; simp [mem_openG3, and_assoc]]
      exact ((convex_openSquare.inter (convex_det2_gt _ _)).inter (convex_det2_lt _ _)).inter
        ((convex_Ioi _).linear_preimage Complex.imCLM.toLinearMap)
    · by_contra hno
      rcases frontier_openG3_subset hx (by rw [frontier, (isOpen_openG3 x).interior_eq]; exact
        ⟨regionG3_subset_closure_openG3 hx h3, hno⟩) with ((hs | hs) | hs) | hs
      exacts [hw_not_fr (sideBC_subset_frontier_openSquare hs),
        hnot (Or.inl (Or.inl (Or.inl (Or.inr hs)))),
        hnot (Or.inl (Or.inl (Or.inr hs))), hnot (Or.inr hs)]
    · rw [closure_openG3_eq hx]
      exact ⟨sideBC_subset_frontier_openSquare (mem_sideBC.mpr ⟨by simp, by simp⟩) |>.1,
        by rw [det2_vertexB_pPoint_eq hx1.ne']; simp; nlinarith [div_pos hx3 hx1],
        by rw [det2_vertexC_qPoint_eq hx2.ne']; simp; nlinarith [div_pos hx3 hx2],
        by simp; linarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).2]⟩
  · refine not_isMaxOn_openG hx.1 (isOpen_openG4 x) ?_
      ((openG4_subset_regionG4 x).trans (regionG4_subset_openSquare x))
      (differentiableOn_holoG4 hx.1)
      (fun u hu ↦ norm_holoG4_eq_ratioExt hx (openG4_subset_regionG4 x hu)) ?_ hmax (z := 1)
      ?_ (sideCD_subset_frontier_openSquare (mem_sideCD.mpr ⟨by simp, by simp⟩))
    · rw [show openG4 x = openSquare ∩ {u | 0 < det2 vertexC (qPoint x) u} ∩
          {u | det2 vertexD (qPoint x) u < 0} by ext u; simp [mem_openG4, and_assoc]]
      exact (convex_openSquare.inter (convex_det2_gt _ _)).inter (convex_det2_lt _ _)
    · by_contra hno
      rcases frontier_openG4_subset hx (by rw [frontier, (isOpen_openG4 x).interior_eq]; exact
        ⟨regionG4_subset_closure_openG4 hx h4, hno⟩) with (hs | hs) | hs
      exacts [hw_not_fr (sideCD_subset_frontier_openSquare hs),
        hnot (Or.inl (Or.inl (Or.inr hs))), hnot (Or.inl (Or.inr hs))]
    · rw [closure_openG4_eq hx]
      exact ⟨sideCD_subset_frontier_openSquare (mem_sideCD.mpr ⟨by simp, by simp⟩) |>.1,
        by rw [det2_vertexC_qPoint_eq hx2.ne']; simp; nlinarith [div_pos hx3 hx2],
        by rw [det2_vertexD_qPoint_eq hx2.ne']; simp; nlinarith [div_pos hx4 hx2]⟩

/-- **Maximum Principle reduction (continuous extension)**: for every `x ∈ triangleAOD`, the
maximum of `ratioExt x` over `openSquare` is attained at a point `y ∈ sigmaUnion x ∩ openSquare`. -/
theorem lemma_t3_continuousExt {x : ℂ} (hx : x ∈ triangleAOD) :
    ∃ y ∈ sigmaUnion x ∩ openSquare, ∀ w ∈ openSquare, ratioExt x w ≤ ratioExt x y := by
  have hcl_sq : IsCompact (closure openSquare) := by
    rw [closure_openSquare]; exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨y, _, hy_max⟩ := hcl_sq.exists_isMaxOn
    ⟨0, subset_closure zero_mem_openSquare⟩ (continuous_ratioClosed hx.1).continuousOn
  obtain ⟨w₀, hw₀_sq, hw₀_gt1⟩ := exists_one_lt_ratioExt hx.1
  have hy_gt1 : 1 < ratioClosed x y :=
    hw₀_gt1.trans_le (ratioClosed_of_mem x hw₀_sq ▸ hy_max (subset_closure hw₀_sq))
  have hy_sq : y ∈ openSquare := by by_contra hn; linarith [ratioClosed_of_notMem x hn]
  have hmax_sq : ∀ w ∈ openSquare, ratioExt x w ≤ ratioExt x y := fun w hw ↦ by
    simpa [ratioClosed_of_mem x hw, ratioClosed_of_mem x hy_sq] using hy_max (subset_closure hw)
  exact ⟨y, ⟨mem_sigmaUnion_of_isMax_openSquare hx hy_sq hmax_sq, hy_sq⟩, hmax_sq⟩

/-- Strict maximum principle outside `sigmaUnion x`: for `x ∈ triangleAOD` and
`w ∈ openSquare \ sigmaUnion x`, there exists `y ∈ sigmaUnion x ∩ openSquare` with
`ratioExt x w < ratioExt x y`. -/
theorem ratioExt_lt_max_of_notMem_sigmaUnion {x w : ℂ} (hx : x ∈ triangleAOD)
    (hw : w ∈ openSquare) (hnot : w ∉ sigmaUnion x) :
    ∃ y ∈ sigmaUnion x ∩ openSquare, ratioExt x w < ratioExt x y := by
  obtain ⟨y, hy, hmax⟩ := lemma_t3_continuousExt hx
  refine ⟨y, hy, lt_of_le_of_ne (hmax w hw) fun heq ↦ hnot ?_⟩
  exact mem_sigmaUnion_of_isMax_openSquare hx hw fun u hu ↦ heq ▸ hmax u hu

/-- **Off-diagonal Maximum Principle reduction**: for every `x ∈ openSquare` strictly inside the
angle `|x.re| < -x.im` of `triangleAOD`, there exists `y ∈ sigmaUnion x ∩ openSquare` with `y ≠ x`
maximizing `\tanh(\rho_K(x, w) / 2) / s_K(x, w)` over all `w ∈ openSquare \ {x}`. -/
theorem lemma_t3_offdiag {x : ℂ} (hx : x ∈ openSquare) (hre : |x.re| < -x.im) :
    ∃ y ∈ sigmaUnion x ∩ openSquare, y ≠ x ∧
      ∀ w ∈ openSquare, w ≠ x →
        Real.tanh ((Complex.domainHyperbolicDist openSquare x w).toReal / 2) /
            Metric.triangularRatioDist openSquare x w ≤
          Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
            Metric.triangularRatioDist openSquare x y := by
  have hx_tri : x ∈ triangleAOD := ⟨hx, hre.le⟩
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hre
  have hx_im_pos : 0 < 1 + x.im := one_add_im_pos_of_mem_triangleAOD hx_tri
  have h12 : D1 x x < D2 x x := by nlinarith [D1_sq_sub_D2_sq x x, D1_nonneg x x, D2_nonneg x x]
  have h13 : D1 x x < D3 x x := (D1_lt_D3_iff x x).mpr (by linarith [abs_nonneg x.re])
  have h14 : D1 x x < D4 x x := by nlinarith [D4_sq_sub_D1_sq x x, D1_nonneg x x, D4_nonneg x x]
  have hsum : Metric.triangularBoundarySum openSquare x x = D1 x x := by
    rw [triangularBoundarySum_openSquare_eq_min hx hx, min_eq_left h12.le,
      min_eq_left (le_min h13.le h14.le)]
  have hx_not_sig : x ∉ sigmaUnion x := by
    rw [mem_sigmaUnion_iff_tie_five hx_tri (subset_closure hx), hsum]
    rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
  obtain ⟨y, hy, hmax⟩ := lemma_t3_continuousExt hx_tri
  have hyx : y ≠ x := fun h ↦ hx_not_sig (h ▸ hy.1)
  refine ⟨y, hy, hyx, fun w hw hwx ↦ ?_⟩
  rw [← ratioExt_of_ne hwx.symm, ← ratioExt_of_ne hyx.symm]; exact hmax w hw

end Papers.arxiv_2602_04733

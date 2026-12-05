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

public import Papers.arxiv_2602_04733.Constants
public import Papers.arxiv_2602_04733.RegionSeparation
public import Papers.arxiv_2602_04733.SquareMap

import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Strict Hyperbolic Contraction under Homotheties and Compact-Core Reduction

This module establishes the strict hyperbolic domain-monotonicity and homothety-expansion
steps on the open square `openSquare = (-1, 1)^2` under standard Lean axioms:

1. **Strict Schwarz-Pick contraction for proper affine sub-squares**: conformal invariance of
   `Complex.domainHyperbolicDist` under complex similarities `w ↦ s * w + c` (`0 < s`), and
   strict decrease of both `Complex.domainHyperbolicDist openSquare` and
   `Real.tanh ((Complex.domainHyperbolicDist openSquare · ·).toReal / 2)` whenever the affine
   image `(fun w ↦ (s : ℂ) * w + c) '' openSquare` is strictly contained in `openSquare`,
   proved via `squareMap`/`squareInv` conjugation and Schwarz-Pick rigidity on the unit disc.
2. **Corner homothety strict increase**: for any corner `v` (`|v.re| = |v.im| = 1`) and
   `0 < ε`, expanding `(x, y)` by `cornerHomothety v (1 + ε)` strictly increases
   `Real.tanh ((Complex.domainHyperbolicDist openSquare · ·).toReal / 2)`, yielding
   `lemma_t4_homothety_strict_increase` along `sigmaUnion x \ segSigma5 x`.
3. **Boundary-square doubling and reduction to `compactCore = [-63/64, 63/64]^2`**: far-pair
   boundary estimate (`< 3 / 2 < Clambda0` when `1 / 16 ≤ dist x y` near the boundary),
   half-size boundary-square doubling when `dist x y < 1 / 16` near the boundary, and inductive
   reduction `exists_compactCore_or_lt_three_halves` / `exists_compactCore_or_lt_Clambda0`.

## Main declarations

* `isHyperbolicOpen_affine_openSquare`, `domainHyperbolicDist_affine_openSquare`,
  `domainHyperbolicDist_affine_ssubset_lt`, `tanh_half_domainHyperbolicDist_affine_ssubset_lt`.
* `cornerHomothety_tanh_hyperbolic_lt`, `lemma_t4_homothety_strict_increase`.
* `compactCore`, `isCompact_compactCore`, `far_pair_boundary_ratio_lt_three_halves`,
  `near_boundary_half_square_doubling`, `exists_compactCore_or_lt_three_halves`,
  `three_halves_lt_Clambda0`, `exists_compactCore_or_lt_Clambda0`.

## Source correspondence

Formalizes the homothety domain-expansion argument in the proof of Lemma 4 (lines 345–417 of
`Kushaeva_Nasyrov_25_05_2026arx.tex`, `arXiv:2602.04733v2`),
together with the boundary-square doubling reduction to a compact sub-square ensuring interior
attainment away from `∂K`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### 1. Strict Schwarz-Pick Contraction on Proper Affine Sub-Squares -/

private lemma isOpen_affine_openSquare {s : ℝ} (hs : 0 < s) (c : ℂ) :
    IsOpen ((fun w ↦ (s : ℂ) * w + c) '' openSquare) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let ψ : ℂ → ℂ := fun w ↦ (w - c) / (s : ℂ)
  have heq : (fun w ↦ (s : ℂ) * w + c) '' openSquare = ψ ⁻¹' openSquare := by
    ext w; refine ⟨?_, fun hw ↦ ⟨ψ w, hw, by simp [ψ, mul_div_cancel₀ _ hs0]⟩⟩
    rintro ⟨z, hz, rfl⟩; simpa [ψ, hs0] using hz
  rw [heq]; exact isOpen_openSquare.preimage (by fun_prop)

/-- Any positive real scaling and translation `(fun w ↦ (s : ℂ) * w + c) '' openSquare` (`0 < s`)
is a hyperbolic open set in `ℂ`. -/
theorem isHyperbolicOpen_affine_openSquare {s : ℝ} (hs : 0 < s) (c : ℂ) :
    Complex.IsHyperbolicOpen ((fun w ↦ (s : ℂ) * w + c) '' openSquare) := by
  let Q := (fun w ↦ (s : ℂ) * w + c) '' openSquare
  have hdisj : Disjoint Q (Metric.ball ((s : ℂ) * 4 + c) s) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hball
    rw [Metric.mem_ball, dist_eq_norm,
      show (s : ℂ) * w + c - ((s : ℂ) * 4 + c) = (s : ℂ) * (w - 4) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hball
    have hw_re : w.re < 1 := (mem_openSquare.mp hw).1.2
    have hre : 3 < ‖w - (4 : ℂ)‖ :=
      (by rw [show (w - (4 : ℂ)).re = w.re - 4 by simp, abs_of_neg (by linarith)]; linarith :
        (3 : ℝ) < |(w - (4 : ℂ)).re|).trans_le (Complex.abs_re_le_norm _)
    nlinarith
  exact Complex.isHyperbolicOpen_of_disjoint_ball (isOpen_affine_openSquare hs c) hs hdisj

/-- Similarity invariance of `Complex.domainHyperbolicDist` on affine images of `openSquare`
under `w ↦ (s : ℂ) * w + c` (`0 < s`). -/
theorem domainHyperbolicDist_affine_openSquare {s : ℝ} (hs : 0 < s) (c x y : ℂ) :
    Complex.domainHyperbolicDist ((fun w ↦ (s : ℂ) * w + c) '' openSquare)
      ((s : ℂ) * x + c) ((s : ℂ) * y + c) =
      Complex.domainHyperbolicDist openSquare x y := by
  let φ : ℂ → ℂ := fun w ↦ (s : ℂ) * w + c
  let ψ : ℂ → ℂ := fun w ↦ (w - c) / (s : ℂ)
  let Q : Set ℂ := φ '' openSquare
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hQ : Complex.IsHyperbolicOpen Q := isHyperbolicOpen_affine_openSquare hs c
  by_cases hx : x ∈ openSquare
  · have hφ_diff : DifferentiableOn ℂ φ openSquare := by fun_prop
    have hψ_diff : DifferentiableOn ℂ ψ Q := by fun_prop
    have hψ_maps : MapsTo ψ Q openSquare := by rintro _ ⟨w, hw, rfl⟩; simpa [φ, ψ, hs0] using hw
    have hle1 := Complex.domainHyperbolicDist_map_le isHyperbolicOpen_openSquare hQ
      hφ_diff (Set.mapsTo_image φ openSquare) hx y
    have hle2 := Complex.domainHyperbolicDist_map_le hQ isHyperbolicOpen_openSquare
      hψ_diff hψ_maps (Set.mem_image_of_mem φ hx) (φ y)
    have hψx : ψ (φ x) = x := by simp [φ, ψ, hs0]
    have hψy : ψ (φ y) = y := by simp [φ, ψ, hs0]
    rw [hψx, hψy] at hle2; exact le_antisymm hle1 hle2
  · have hφx : φ x ∉ Q := fun ⟨w, hw, heq⟩ ↦
      hx ((mul_left_cancel₀ hs0 (add_right_cancel heq)) ▸ hw)
    exact (Complex.domainHyperbolicDist_eq_top_of_notMem_left hφx).trans
      (Complex.domainHyperbolicDist_eq_top_of_notMem_left hx).symm

/-- **Strict Schwarz-Pick contraction of `tanh(ρ_K / 2)` for proper affine sub-squares**: if
`(fun w ↦ (s : ℂ) * w + c) '' openSquare ⊂ openSquare`, then for all distinct `x, y ∈ openSquare`,
the affine map strictly contracts
`Real.tanh ((Complex.domainHyperbolicDist openSquare · ·).toReal / 2)`. -/
theorem tanh_half_domainHyperbolicDist_affine_ssubset_lt {s : ℝ} {c : ℂ}
    (hssub : (fun w ↦ (s : ℂ) * w + c) '' openSquare ⊂ openSquare)
    {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) (hne : x ≠ y) :
    Real.tanh
        ((Complex.domainHyperbolicDist openSquare ((s : ℂ) * x + c) ((s : ℂ) * y + c)).toReal /
          2) <
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) := by
  let φ : ℂ → ℂ := fun w ↦ (s : ℂ) * w + c
  let h : ℂ → ℂ := fun z ↦ squareInv (φ (squareMap z))
  have hφ_maps : MapsTo (φ ∘ squareMap) (Metric.ball (0 : ℂ) 1) openSquare :=
    fun z hz ↦ hssub.subset ⟨squareMap z, bijOn_squareMap.mapsTo hz, rfl⟩
  have h_maps : MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ bijOn_squareInv.mapsTo (hφ_maps hz)
  have h_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_squareInv.comp
      ((by fun_prop : Differentiable ℂ φ).differentiableOn.comp differentiableOn_squareMap
        (Set.mapsTo_univ _ _)) hφ_maps
  let z₁ : ℂ := squareInv x; let z₂ : ℂ := squareInv y
  have hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1 := bijOn_squareInv.mapsTo hx
  have hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1 := bijOn_squareInv.mapsTo hy
  have hz_ne : z₁ ≠ z₂ := fun heq ↦ hne <| by
    rw [← squareMap_squareInv hx, ← squareMap_squareInv hy]; exact congrArg squareMap heq
  have h_lt : TauCeti.pseudoHyperbolicExpr (h z₁) (h z₂) <
      TauCeti.pseudoHyperbolicExpr z₁ z₂ := by
    refine lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_map_le h_diff h_maps hz₁ hz₂) fun heq ↦ ?_
    have hbij := TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq h_diff h_maps hz₁ hz₂ hz_ne heq
    obtain ⟨w₀, hw₀_sq, hw₀_not⟩ := Set.exists_of_ssubset hssub
    obtain ⟨z₀, hz₀_ball, hz₀_eq⟩ := hbij.surjOn (bijOn_squareInv.mapsTo hw₀_sq)
    have hw₀_eq : φ (squareMap z₀) = w₀ := by
      calc φ (squareMap z₀) = squareMap (h z₀) := (squareMap_squareInv (hφ_maps hz₀_ball)).symm
        _ = squareMap (squareInv w₀) := by rw [hz₀_eq]
        _ = w₀ := squareMap_squareInv hw₀_sq
    exact hw₀_not ⟨squareMap z₀, bijOn_squareMap.mapsTo hz₀_ball, hw₀_eq⟩
  have hφx : φ x ∈ openSquare := hssub.subset ⟨x, hx, rfl⟩
  have hφy : φ y ∈ openSquare := hssub.subset ⟨y, hy, rfl⟩
  have hz₁_apply : h z₁ = squareInv (φ x) := by dsimp only [h, z₁]; rw [squareMap_squareInv hx]
  have hz₂_apply : h z₂ = squareInv (φ y) := by dsimp only [h, z₂]; rw [squareMap_squareInv hy]
  rw [tanh_half_domainHyperbolicDist_openSquare hφx hφy,
    tanh_half_domainHyperbolicDist_openSquare hx hy]
  simpa only [TauCeti.pseudoHyperbolicExpr_def, norm_div, hz₁_apply, hz₂_apply, z₁, z₂] using h_lt

/-- **Strict Schwarz-Pick contraction of `domainHyperbolicDist openSquare` for proper affine
sub-squares**: if `(fun w ↦ (s : ℂ) * w + c) '' openSquare ⊂ openSquare`, then for all distinct
`x, y ∈ openSquare`,
`domainHyperbolicDist openSquare ((s : ℂ) * x + c) ((s : ℂ) * y + c) <
domainHyperbolicDist openSquare x y`. -/
theorem domainHyperbolicDist_affine_ssubset_lt {s : ℝ} {c : ℂ}
    (hssub : (fun w ↦ (s : ℂ) * w + c) '' openSquare ⊂ openSquare)
    {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) (hne : x ≠ y) :
    Complex.domainHyperbolicDist openSquare ((s : ℂ) * x + c) ((s : ℂ) * y + c) <
      Complex.domainHyperbolicDist openSquare x y := by
  have htanh := tanh_half_domainHyperbolicDist_affine_ssubset_lt hssub hx hy hne
  have htoReal :
      (Complex.domainHyperbolicDist openSquare ((s : ℂ) * x + c) ((s : ℂ) * y + c)).toReal <
        (Complex.domainHyperbolicDist openSquare x y).toReal := by
    by_contra hge
    have hle := Real.tanh_strictMono.monotone
      (by linarith [not_lt.mp hge] :
        (Complex.domainHyperbolicDist openSquare x y).toReal / 2 ≤
          (Complex.domainHyperbolicDist openSquare ((s : ℂ) * x + c) ((s : ℂ) * y + c)).toReal / 2)
    linarith
  have hφx : (s : ℂ) * x + c ∈ openSquare := hssub.subset ⟨x, hx, rfl⟩
  have hφy : (s : ℂ) * y + c ∈ openSquare := hssub.subset ⟨y, hy, rfl⟩
  have hne1 : Complex.domainHyperbolicDist openSquare ((s : ℂ) * x + c) ((s : ℂ) * y + c) ≠ ⊤ :=
    domainHyperbolicDist_openSquare_eq hφx hφy ▸ ENNReal.ofReal_ne_top
  have hne2 : Complex.domainHyperbolicDist openSquare x y ≠ ⊤ :=
    domainHyperbolicDist_openSquare_eq hx hy ▸ ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_lt_toReal hne1 hne2).mp htoReal

/-! ### 2. Corner Homothety Strict Hyperbolic Increase and `sigmaUnion \ segSigma5` Step -/

/-- **Strict hyperbolic expansion under corner homothety**: for any square vertex `v`
(`|v.re| = |v.im| = 1`), `0 < ε`, and distinct `x, y ∈ ℂ` whose images
`x' = cornerHomothety v (1 + ε) x` and `y' = cornerHomothety v (1 + ε) y` lie in `openSquare`,
the hyperbolic distance in `openSquare` strictly increases from `(x, y)` to `(x', y')`. -/
theorem cornerHomothety_tanh_hyperbolic_lt {v : ℂ} (hre : |v.re| = 1) (him : |v.im| = 1)
    {ε : ℝ} (hε : 0 < ε) {x y : ℂ} (hne : x ≠ y)
    (hx' : cornerHomothety v (1 + ε) x ∈ openSquare)
    (hy' : cornerHomothety v (1 + ε) y ∈ openSquare) :
    Complex.domainHyperbolicDist (cornerHomothety v (1 + ε) '' openSquare)
        (cornerHomothety v (1 + ε) x) (cornerHomothety v (1 + ε) y) =
      Complex.domainHyperbolicDist openSquare x y ∧
    Complex.domainHyperbolicDist openSquare x y <
      Complex.domainHyperbolicDist openSquare
        (cornerHomothety v (1 + ε) x) (cornerHomothety v (1 + ε) y) ∧
    Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
      Real.tanh
        ((Complex.domainHyperbolicDist openSquare
          (cornerHomothety v (1 + ε) x) (cornerHomothety v (1 + ε) y)).toReal / 2) := by
  let α : ℝ := 1 + ε; have hα : 0 < α := by linarith
  have hhom_eq : cornerHomothety v α = fun w ↦ (α : ℂ) * w + (v - (α : ℂ) * v) := by
    ext w; rw [cornerHomothety_def]; ring
  have hconf : Complex.domainHyperbolicDist (cornerHomothety v α '' openSquare)
      (cornerHomothety v α x) (cornerHomothety v α y) =
      Complex.domainHyperbolicDist openSquare x y := by
    rw [hhom_eq]; exact domainHyperbolicDist_affine_openSquare hα (v - (α : ℂ) * v) x y
  let s : ℝ := α⁻¹
  have hαs : (α : ℂ) * (s : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne', Complex.ofReal_one]
  let c : ℂ := v - (s : ℂ) * v; let ψ : ℂ → ℂ := fun w ↦ (s : ℂ) * w + c
  have hψ_left : ∀ z : ℂ, ψ (cornerHomothety v α z) = z := fun z ↦ by
    dsimp only [ψ, c]; rw [cornerHomothety_def]
    calc (s : ℂ) * (v + (α : ℂ) * (z - v)) + (v - (s : ℂ) * v)
        = ((α : ℂ) * (s : ℂ)) * (z - v) + v := by ring
      _ = z := by rw [hαs, one_mul, sub_add_cancel]
  have hψ_right : ∀ w : ℂ, cornerHomothety v α (ψ w) = w := fun w ↦ by
    dsimp only [ψ, c]; rw [cornerHomothety_def]
    calc v + (α : ℂ) * ((s : ℂ) * w + (v - (s : ℂ) * v) - v)
        = v + ((α : ℂ) * (s : ℂ)) * (w - v) := by ring
      _ = w := by rw [hαs, one_mul, add_sub_cancel]
  have hexp := openSquare_ssubset_image_cornerHomothety hre him hε
  have hψ_ssub : ψ '' openSquare ⊂ openSquare := by
    refine ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hexp.ne ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hzw⟩ := hexp.subset hw; rw [← hzw, hψ_left]; exact hz
    · ext w
      refine ⟨fun hw ↦ ⟨ψ w, heq ▸ Set.mem_image_of_mem ψ hw, hψ_right w⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩; rw [← heq] at hz; obtain ⟨u, hu, rfl⟩ := hz; rwa [hψ_right]
  have hne' : cornerHomothety v α x ≠ cornerHomothety v α y := fun heq ↦
    hne (by rw [← hψ_left x, ← hψ_left y, heq])
  have hrho_lt := domainHyperbolicDist_affine_ssubset_lt hψ_ssub hx' hy' hne'
  have htanh_lt := tanh_half_domainHyperbolicDist_affine_ssubset_lt hψ_ssub hx' hy' hne'
  have hx_eq : (s : ℂ) * cornerHomothety v α x + c = x := hψ_left x
  have hy_eq : (s : ℂ) * cornerHomothety v α y + c = y := hψ_left y
  rw [hx_eq, hy_eq] at hrho_lt htanh_lt
  exact ⟨hconf, hrho_lt, htanh_lt⟩

private lemma triangularRatioDist_openSquare_pos {x y : ℂ} (hx : x ∈ openSquare) (hne : x ≠ y) :
    0 < Metric.triangularRatioDist openSquare x y :=
  div_pos (dist_pos.mpr hne)
    (Metric.triangularBoundarySum_pos_of_mem_isOpen isOpen_openSquare
      frontier_openSquare_nonempty hx y)

private lemma homothety_strict_increase_of_vertex (v : ℂ) (hre : |v.re| = 1) (him : |v.im| = 1)
    {x y : ℂ} (hx : x ∈ openSquare) (hne : x ≠ y)
    (hloc : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let x' := cornerHomothety v (1 + ε) x; let y' := cornerHomothety v (1 + ε) y
      x' ∈ openSquare ∧ y' ∈ openSquare ∧ Metric.triangularBoundarySum openSquare x' y' =
        (1 + ε) * Metric.triangularBoundarySum openSquare x y ∧
        Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y) :
    ∃ x' ∈ openSquare, ∃ y' ∈ openSquare, x' ≠ y' ∧
      Metric.triangularRatioDist openSquare x' y' =
        Metric.triangularRatioDist openSquare x y ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
          Metric.triangularRatioDist openSquare x y <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) /
          Metric.triangularRatioDist openSquare x' y' := by
  obtain ⟨ε₀, hε₀, hε_prop⟩ := hloc
  let ε : ℝ := ε₀ / 2; have hε_pos : 0 < ε := half_pos hε₀
  obtain ⟨hx', hy', _, hsK⟩ := hε_prop ε ⟨hε_pos, half_lt_self hε₀⟩
  let x' := cornerHomothety v (1 + ε) x; let y' := cornerHomothety v (1 + ε) y
  have hne' : x' ≠ y' := fun heq ↦ by
    have hd := dist_cornerHomothety v (1 + ε) x y
    rw [show cornerHomothety v (1 + ε) x = x' from rfl,
      show cornerHomothety v (1 + ε) y = y' from rfl, heq, dist_self,
      abs_of_pos (by linarith : 0 < 1 + ε)] at hd
    exact hne (dist_eq_zero.mp (by nlinarith))
  have htanh := (cornerHomothety_tanh_hyperbolic_lt hre him hε_pos hne hx' hy').2.2
  refine ⟨x', hx', y', hy', hne', hsK, ?_⟩
  rw [hsK]; exact div_lt_div_of_pos_right htanh (triangularRatioDist_openSquare_pos hx hne)

/-- **Corner-homothety strict ratio increase off `segSigma5`**: if `x ∈ triangleAOD` and
`y ∈ (sigmaUnion x ∩ openSquare) \ segSigma5 x` with `x ≠ y`, there exist distinct
`x', y' ∈ openSquare` with `s_K(x', y') = s_K(x, y)` and strictly larger ratio
`tanh(ρ_K(x, y) / 2) / s_K(x, y) < tanh(ρ_K(x', y') / 2) / s_K(x', y')`. -/
theorem lemma_t4_homothety_strict_increase {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy_sig : y ∈ sigmaUnion x) (hy_open : y ∈ openSquare) (hy_not5 : y ∉ segSigma5 x)
    (hne : x ≠ y) :
    ∃ x' ∈ openSquare, ∃ y' ∈ openSquare, x' ≠ y' ∧
      Metric.triangularRatioDist openSquare x' y' =
        Metric.triangularRatioDist openSquare x y ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
          Metric.triangularRatioDist openSquare x y <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) /
          Metric.triangularRatioDist openSquare x' y' := by
  have hyp : y ≠ pPoint x := fun hp ↦
    hy_not5 (hp ▸ segSigma5_def x ▸ left_mem_segment ℝ (pPoint x) (qPoint x))
  have hyq : y ≠ qPoint x := fun hq ↦
    hy_not5 (hq ▸ segSigma5_def x ▸ right_mem_segment ℝ (pPoint x) (qPoint x))
  rw [sigmaUnion_def] at hy_sig
  rcases hy_sig with (((hy1 | hy2) | hy3) | hy4) | hy5
  · exact homothety_strict_increase_of_vertex vertexA (by simp) (by simp) hx.1 hne
      (homothety_sK_eq_segSigma1 hx ⟨hy1, hy_open⟩ hyp)
  · exact homothety_strict_increase_of_vertex vertexB (by simp) (by simp) hx.1 hne
      (homothety_sK_eq_segSigma2 hx ⟨hy2, hy_open⟩ hyp)
  · exact homothety_strict_increase_of_vertex vertexC (by simp) (by simp) hx.1 hne
      (homothety_sK_eq_segSigma3 hx ⟨hy3, hy_open⟩ hyq)
  · exact homothety_strict_increase_of_vertex vertexD (by simp) (by simp) hx.1 hne
      (homothety_sK_eq_segSigma4 hx ⟨hy4, hy_open⟩ hyq)
  · exact False.elim (hy_not5 hy5)

/-! ### 3. Boundary-Square Doubling and Reduction to `compactCore = [-63/64, 63/64]^2` -/

/-- The compact interior sub-square `[-63/64, 63/64]^2 ⊆ openSquare`. -/
noncomputable def compactCore : Set ℂ :=
  Set.Icc (-63 / 64 : ℝ) (63 / 64) ×ℂ Set.Icc (-63 / 64 : ℝ) (63 / 64)

/-- Definitional formula for `compactCore`. -/
theorem compactCore_def :
    compactCore = Set.Icc (-63 / 64 : ℝ) (63 / 64) ×ℂ Set.Icc (-63 / 64 : ℝ) (63 / 64) := by
  rw [compactCore]

/-- Coordinate membership characterization for `compactCore`. -/
@[simp, grind =]
theorem mem_compactCore {z : ℂ} :
    z ∈ compactCore ↔ (-63 / 64 ≤ z.re ∧ z.re ≤ 63 / 64) ∧ (-63 / 64 ≤ z.im ∧ z.im ≤ 63 / 64) := by
  rw [compactCore_def, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc]

/-- Absolute-value membership characterization for `compactCore`. -/
theorem mem_compactCore_iff_abs {z : ℂ} :
    z ∈ compactCore ↔ |z.re| ≤ 63 / 64 ∧ |z.im| ≤ 63 / 64 := by
  rw [mem_compactCore, show (-63 / 64 : ℝ) = -(63 / 64) by norm_num, abs_le, abs_le]

/-- `compactCore` is compact in `ℂ`. -/
theorem isCompact_compactCore : IsCompact compactCore := by
  rw [compactCore_def]; exact isCompact_Icc.reProdIm isCompact_Icc

/-- `compactCore` is contained in `openSquare`. -/
theorem compactCore_subset_openSquare : compactCore ⊆ openSquare := fun _ hz ↦ by
  rw [mem_compactCore_iff_abs] at hz; rw [mem_openSquare_iff_abs]
  exact ⟨lt_of_le_of_lt hz.1 (by norm_num), lt_of_le_of_lt hz.2 (by norm_num)⟩

/-- The origin belongs to `compactCore`. -/
theorem zero_mem_compactCore : (0 : ℂ) ∈ compactCore := by simp [mem_compactCore]; norm_num

private lemma exists_frontier_lt_of_notMem_compactCore {x : ℂ} (hx : x ∈ openSquare)
    (hnot : x ∉ compactCore) :
    ∃ z ∈ frontier openSquare, dist x z < 1 / 64 := by
  rw [mem_compactCore_iff_abs, not_and_or, not_le, not_le] at hnot
  have hmin : min (1 - |x.re|) (1 - |x.im|) < 1 / 64 := by
    rcases hnot with hre | him
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans_lt (by linarith)
  rwa [← infDist_frontier_openSquare hx, Metric.infDist_lt_iff frontier_openSquare_nonempty] at hmin

private lemma far_pair_lt_three_halves_left {x y : ℂ} (hx : x ∈ openSquare)
    (hx_not : x ∉ compactCore) (hfar : 1 / 16 ≤ dist x y) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y < 3 / 2 := by
  obtain ⟨z, hz_fr, hdz⟩ := exists_frontier_lt_of_notMem_compactCore hx hx_not
  have hsum_le := Metric.triangularBoundarySum_le_dist_add hz_fr x y
  have htri : dist z y ≤ dist x z + dist x y := dist_comm x z ▸ dist_triangle z x y
  have hsum_pos := Metric.triangularBoundarySum_pos_of_mem_isOpen isOpen_openSquare
    frontier_openSquare_nonempty hx y
  have hsK_gt : 2 / 3 < Metric.triangularRatioDist openSquare x y := by
    rw [Metric.triangularRatioDist_def, lt_div_iff₀ hsum_pos]; linarith
  have htanh_lt := Real.tanh_lt_one ((Complex.domainHyperbolicDist openSquare x y).toReal / 2)
  rw [div_lt_iff₀ (by linarith)]; linarith

/-- **Far-pair boundary estimate**: if `x, y ∈ openSquare` satisfy `1 / 16 ≤ dist x y` and at
least one of `x, y` lies outside `compactCore`, then
`tanh(ρ_K(x, y) / 2) / s_K(x, y) < 3 / 2`. -/
theorem far_pair_boundary_ratio_lt_three_halves {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hfar : 1 / 16 ≤ dist x y)
    (hnot : ¬ (x ∈ compactCore ∧ y ∈ compactCore)) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y < 3 / 2 := by
  rcases not_and_or.mp hnot with hx_not | hy_not
  · exact far_pair_lt_three_halves_left hx hx_not hfar
  · rw [Complex.domainHyperbolicDist_comm openSquare x y,
      Metric.triangularRatioDist_comm openSquare x y]
    exact far_pair_lt_three_halves_left hy hy_not (dist_comm x y ▸ hfar)

private lemma near_bottom_half_square_doubling {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hne : x ≠ y) (hnear : dist x y < 1 / 16)
    (hxim : x.im < -63 / 64) :
    ∃ x' ∈ openSquare, ∃ y' ∈ openSquare,
      dist x' y' = 2 * dist x y ∧
      Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) := by
  have hx_sq := mem_openSquare.mp hx; have hy_sq := mem_openSquare.mp hy
  have hyx_re : |y.re - x.re| < 1 / 16 :=
    lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (y - x))
      (by rwa [← dist_eq_norm, dist_comm])
  have hyx_im : |y.im - x.im| < 1 / 16 :=
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (y - x))
      (by rwa [← dist_eq_norm, dist_comm])
  set c_re : ℝ := max (-1 / 2 : ℝ) (min (1 / 2) x.re)
  have hc_lo : -1 / 2 ≤ c_re := le_max_left _ _
  have hc_hi : c_re ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  let c : ℂ := (c_re : ℂ) - (1 / 2 : ℂ) * I
  have hc_re : c.re = c_re := by simp [c]
  have hc_im : c.im = -1 / 2 := by simp [c]; ring
  let φ : ℂ → ℂ := fun w ↦ ((1 / 2 : ℝ) : ℂ) * w + c
  let Q : Set ℂ := φ '' openSquare
  have hQ_eq : Q = Set.Ioo (c_re - 1 / 2) (c_re + 1 / 2) ×ℂ Set.Ioo (-1 : ℝ) 0 := by
    ext z; simp only [Q, φ, Set.mem_image, mem_openSquare, Complex.mem_reProdIm, Set.mem_Ioo]
    refine ⟨?_, fun ⟨⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩ ↦ ⟨(2 : ℂ) * (z - c), ?_, by push_cast; ring⟩⟩
    · rintro ⟨w, ⟨⟨hw1, hw2⟩, ⟨hw3, hw4⟩⟩, rfl⟩
      simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, hc_re, hc_im]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have hre2 : ((2 : ℂ) * (z - c)).re = 2 * (z.re - c_re) := by simp [hc_re]
      have him2 : ((2 : ℂ) * (z - c)).im = 2 * (z.im + 1 / 2) := by simp [hc_im]; ring
      rw [hre2, him2]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hQ_open : IsOpen Q := hQ_eq ▸ isOpen_Ioo.reProdIm isOpen_Ioo
  have hQ_sub : Q ⊆ openSquare := by
    rw [hQ_eq]; rintro z ⟨⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hQ_ssub : Q ⊂ openSquare := ssubset_of_subset_not_subset hQ_sub fun hall ↦ by
    have hm : ((1 / 2 : ℂ) * I) ∈ Q := hall (by simp [mem_openSquare]; norm_num)
    rw [hQ_eq, Complex.mem_reProdIm] at hm
    have him : ((1 / 2 : ℂ) * I).im < 0 := hm.2.2; norm_num at him
  have hcre_le_x : -1 / 2 < c_re → c_re ≤ x.re := fun hclt ↦ by
    have hcre_eq : c_re = min (1 / 2) x.re := max_eq_right <| by
      by_contra hle; have h1 : c_re = -1 / 2 := max_eq_left (not_le.mp hle).le; linarith
    exact hcre_eq ▸ min_le_right _ _
  have hx_le_cre : c_re < 1 / 2 → x.re ≤ c_re := fun hclt ↦ by
    have hmin_lt : min (1 / 2) x.re < 1 / 2 :=
      (le_max_right (-1 / 2 : ℝ) (min (1 / 2) x.re)).trans_lt hclt
    have hmin_eq : min (1 / 2) x.re = x.re :=
      min_eq_right (not_lt.mp fun hgt ↦ by linarith [min_eq_left hgt.le])
    rw [show c_re = max (-1 / 2) (min (1 / 2) x.re) from rfl, hmin_eq]; exact le_max_right _ _
  have hclamp : ∀ u : ℝ, -1 < u → u < 1 → |u - x.re| < 1 / 16 →
      c_re - 1 / 2 < u ∧ u < c_re + 1 / 2 := fun u hu1 hu2 hux ↦ by
    rcases abs_lt.mp hux with ⟨hux1, hux2⟩
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hc_lo with hce | hclt
      · linarith
      · linarith [hcre_le_x hclt]
    · rcases eq_or_lt_of_le hc_hi with hce | hclt
      · linarith
      · linarith [hx_le_cre hclt]
  have hxQ : x ∈ Q := hQ_eq ▸ ⟨hclamp x.re hx_sq.1.1 hx_sq.1.2 (by simp),
    ⟨hx_sq.2.1, by linarith⟩⟩
  have hyQ : y ∈ Q := hQ_eq ▸ ⟨hclamp y.re hy_sq.1.1 hy_sq.1.2 hyx_re,
    ⟨hy_sq.2.1, by linarith [(abs_lt.mp hyx_im).2]⟩⟩
  let zStar : ℂ := (x.re : ℂ) - I
  have hzStar_re : zStar.re = x.re := by simp [zStar]
  have hzStar_im : zStar.im = -1 := by simp [zStar]
  have hzStar_fr : zStar ∈ frontier openSquare :=
    sideAD_subset_frontier_openSquare
      (mem_sideAD.mpr ⟨⟨hzStar_re ▸ hx_sq.1.1.le, hzStar_re ▸ hx_sq.1.2.le⟩, hzStar_im⟩)
  have hxzStar : dist x zStar = x.im + 1 := by
    have hs : x - zStar = ((x.im + 1 : ℝ) : ℂ) * I :=
      Complex.ext (by simp [zStar]) (by simp [zStar])
    rw [dist_eq_norm, hs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hx_sq.2.1])]
  have hsumK_lt : Metric.triangularBoundarySum openSquare x y < 1 / 4 := by
    have hle := Metric.triangularBoundarySum_le_dist_add hzStar_fr x y
    have htri : dist zStar y ≤ dist x zStar + dist x y := dist_comm x zStar ▸ dist_triangle _ _ _
    linarith
  obtain ⟨hsumQ_le, hneQ⟩ := Metric.triangularBoundarySum_le_of_subset
    hQ_open isOpen_openSquare hQ_sub frontier_openSquare_nonempty hxQ y
  have hclQ : closure Q = Set.Icc (c_re - 1 / 2) (c_re + 1 / 2) ×ℂ Set.Icc (-1 : ℝ) 0 := by
    rw [hQ_eq, Complex.closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by norm_num)]
  have hsumK_le : Metric.triangularBoundarySum openSquare x y ≤
      Metric.triangularBoundarySum Q x y := by
    refine (Metric.le_triangularBoundarySum_iff hneQ).mpr fun w hw ↦ ?_
    rw [frontier, hQ_open.interior_eq] at hw; rcases hw with ⟨hw_cl, hw_not⟩
    rw [hclQ, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hw_cl
    rw [hQ_eq, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hw_not
    by_cases him_lo : w.im = -1
    · exact Metric.triangularBoundarySum_le_dist_add
        (sideAD_subset_frontier_openSquare
          (mem_sideAD.mpr ⟨⟨by linarith, by linarith⟩, him_lo⟩)) x y
    · by_cases him_hi : w.im = 0
      · have hdw : 63 / 64 < dist x w :=
          lt_of_lt_of_le (by rw [sub_im, him_hi, zero_sub, abs_of_pos (by linarith)]; linarith)
            ((Complex.abs_im_le_norm (w - x)).trans_eq (by rw [← dist_eq_norm, dist_comm]))
        linarith [(dist_nonneg : 0 ≤ dist w y)]
      · have hw_im_open : -1 < w.im ∧ w.im < 0 :=
          ⟨lt_of_le_of_ne hw_cl.2.1 (Ne.symm him_lo), lt_of_le_of_ne hw_cl.2.2 him_hi⟩
        have hw_re_eq : w.re = c_re - 1 / 2 ∨ w.re = c_re + 1 / 2 := by
          by_contra hboth; push Not at hboth
          exact hw_not ⟨⟨lt_of_le_of_ne hw_cl.1.1 (Ne.symm hboth.1),
            lt_of_le_of_ne hw_cl.1.2 hboth.2⟩, hw_im_open⟩
        rcases hw_re_eq with hre_lo | hre_hi
        · rcases eq_or_lt_of_le hc_lo with hce | hclt
          · exact Metric.triangularBoundarySum_le_dist_add
              (sideAB_subset_frontier_openSquare
                (mem_sideAB.mpr ⟨by linarith, ⟨hw_cl.2.1, by linarith [hw_cl.2.2]⟩⟩)) x y
          · have hle_x := hcre_le_x hclt
            have hdw : 1 / 2 ≤ dist x w :=
              le_trans (by rw [sub_re, hre_lo, abs_of_nonneg (by linarith)]; linarith)
                ((Complex.abs_re_le_norm (x - w)).trans_eq (dist_eq_norm x w).symm)
            linarith [(dist_nonneg : 0 ≤ dist w y)]
        · rcases eq_or_lt_of_le hc_hi with hce | hclt
          · exact Metric.triangularBoundarySum_le_dist_add
              (sideCD_subset_frontier_openSquare
                (mem_sideCD.mpr ⟨by linarith, ⟨hw_cl.2.1, by linarith [hw_cl.2.2]⟩⟩)) x y
          · have hge_x := hx_le_cre hclt
            have hdw : 1 / 2 ≤ dist x w :=
              le_trans (by rw [sub_re, hre_hi, abs_of_nonneg (by linarith)]; linarith)
                ((Complex.abs_re_le_norm (w - x)).trans_eq (by rw [← dist_eq_norm, dist_comm]))
            linarith [(dist_nonneg : 0 ≤ dist w y)]
  have hsum_eq := le_antisymm hsumQ_le hsumK_le
  let x' : ℂ := (2 : ℂ) * (x - c); let y' : ℂ := (2 : ℂ) * (y - c)
  have hφx' : φ x' = x := by dsimp only [φ, x']; push_cast; ring
  have hφy' : φ y' = y := by dsimp only [φ, y']; push_cast; ring
  have hhalf_ne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hx'_sq : x' ∈ openSquare := by
    obtain ⟨w, hw, hw_eq⟩ := hxQ
    exact (mul_left_cancel₀ hhalf_ne (add_right_cancel (hw_eq.trans hφx'.symm))) ▸ hw
  have hy'_sq : y' ∈ openSquare := by
    obtain ⟨w, hw, hw_eq⟩ := hyQ
    exact (mul_left_cancel₀ hhalf_ne (add_right_cancel (hw_eq.trans hφy'.symm))) ▸ hw
  have hdist' : dist x' y' = 2 * dist x y := by
    rw [dist_eq_norm, dist_eq_norm,
      show x' - y' = (2 : ℂ) * (x - y) by dsimp only [x', y']; ring,
      norm_mul, Complex.norm_ofNat]
  have hne' : x' ≠ y' := fun heq ↦ hne (by rw [← hφx', ← hφy', heq])
  have hsK_eq : Metric.triangularRatioDist openSquare x' y' =
      Metric.triangularRatioDist openSquare x y := by
    have haff := Complex.triangularRatioDist_affine openSquare hhalf_ne c x' y'
    change Metric.triangularRatioDist Q (φ x') (φ y') =
      Metric.triangularRatioDist openSquare x' y' at haff
    rw [← haff, hφx', hφy', Metric.triangularRatioDist_def, Metric.triangularRatioDist_def,
      hsum_eq]
  have htanh_lt := tanh_half_domainHyperbolicDist_affine_ssubset_lt hQ_ssub hx'_sq hy'_sq hne'
  change Real.tanh ((Complex.domainHyperbolicDist openSquare (φ x') (φ y')).toReal / 2) < _
    at htanh_lt
  rw [hφx', hφy'] at htanh_lt
  exact ⟨x', hx'_sq, y', hy'_sq, hdist', hsK_eq, htanh_lt⟩

private lemma near_boundary_left_doubling {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hne : x ≠ y) (hnear : dist x y < 1 / 16)
    (hx_not : x ∉ compactCore) :
    ∃ x' ∈ openSquare, ∃ y' ∈ openSquare,
      dist x' y' = 2 * dist x y ∧
      Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) := by
  have hrot : ∀ (a : ℂ), ‖a‖ = 1 → a * x ∈ openSquare → a * y ∈ openSquare →
      (a * x).im < -63 / 64 →
      Metric.triangularRatioDist openSquare (a * x) (a * y) =
        Metric.triangularRatioDist openSquare x y →
      Complex.domainHyperbolicDist openSquare (a * x) (a * y) =
        Complex.domainHyperbolicDist openSquare x y →
      ∃ x' ∈ openSquare, ∃ y' ∈ openSquare, dist x' y' = 2 * dist x y ∧
        Metric.triangularRatioDist openSquare x' y' =
          Metric.triangularRatioDist openSquare x y ∧
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
          Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) :=
    fun a ha hax hay haim hsK_a hrho_a ↦ by
      have hda : dist (a * x) (a * y) = dist x y := by
        rw [dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul, dist_eq_norm]
      have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
      obtain ⟨x', hx', y', hy', hd, hsK, ht⟩ := near_bottom_half_square_doubling hax hay
        (mul_right_injective₀ ha0 |>.ne hne) (hda.trans_lt hnear) haim
      rw [hda] at hd; rw [hsK_a] at hsK; rw [hrho_a] at ht
      exact ⟨x', hx', y', hy', hd, hsK, ht⟩
  rw [mem_compactCore, not_and_or] at hx_not
  rcases hx_not with hre | him
  · rcases not_and_or.mp hre with h1 | h2
    · exact hrot I Complex.norm_I (I_mul_mem_openSquare hx) (I_mul_mem_openSquare hy)
        (by simp; linarith [not_le.mp h1]) (triangularRatioDist_openSquare_I_mul x y)
        (domainHyperbolicDist_openSquare_I_mul x y)
    · have h_nI : ∀ z ∈ openSquare, -I * z ∈ openSquare := fun z hz ↦ by
        rw [show -I * z = -(I * z) by ring]; exact neg_mem_openSquare (I_mul_mem_openSquare hz)
      exact hrot (-I) (by simp) (h_nI x hx) (h_nI y hy) (by simp; linarith [not_le.mp h2])
        (triangularRatioDist_openSquare_neg_I_mul x y)
        (domainHyperbolicDist_openSquare_neg_I_mul x y)
  · rcases not_and_or.mp him with h1 | h2
    · exact near_bottom_half_square_doubling hx hy hne hnear (not_le.mp h1)
    · exact hrot (-1) (by simp) (by simpa using neg_mem_openSquare hx)
        (by simpa using neg_mem_openSquare hy) (by simp; linarith [not_le.mp h2])
        (by simpa using triangularRatioDist_openSquare_neg x y)
        (by simpa using domainHyperbolicDist_openSquare_neg x y)

/-- **Near-boundary half-square doubling**: if `x, y ∈ openSquare` are distinct with
`dist x y < 1 / 16` and not both in `compactCore`, there exist `x', y' ∈ openSquare` with
`dist x' y' = 2 * dist x y`, `s_K(x', y') = s_K(x, y)`, and
`tanh(ρ_K(x, y) / 2) < tanh(ρ_K(x', y') / 2)`. -/
theorem near_boundary_half_square_doubling {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hne : x ≠ y) (hnear : dist x y < 1 / 16)
    (hnot : ¬ (x ∈ compactCore ∧ y ∈ compactCore)) :
    ∃ x' ∈ openSquare, ∃ y' ∈ openSquare,
      dist x' y' = 2 * dist x y ∧
      Metric.triangularRatioDist openSquare x' y' = Metric.triangularRatioDist openSquare x y ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) := by
  rcases not_and_or.mp hnot with hx_not | hy_not
  · exact near_boundary_left_doubling hx hy hne hnear hx_not
  · obtain ⟨y', hy', x', hx', hd, hsK, ht⟩ :=
      near_boundary_left_doubling hy hx hne.symm (dist_comm x y ▸ hnear) hy_not
    refine ⟨x', hx', y', hy', by rw [dist_comm x' y', hd, dist_comm y x], ?_, ?_⟩
    · rw [Metric.triangularRatioDist_comm openSquare x' y', hsK,
        Metric.triangularRatioDist_comm openSquare y x]
    · rw [Complex.domainHyperbolicDist_comm openSquare x y,
        Complex.domainHyperbolicDist_comm openSquare x' y']
      exact ht

private lemma compactCore_or_lt_three_halves_step :
    ∀ (k : ℕ) {x y : ℂ}, x ∈ openSquare → y ∈ openSquare → x ≠ y →
      (1 / 16 : ℝ) / (2 : ℝ) ^ k ≤ dist x y →
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
          Metric.triangularRatioDist openSquare x y < 3 / 2 ∨
        ∃ x' ∈ compactCore, ∃ y' ∈ compactCore, x' ≠ y' ∧
          Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
              Metric.triangularRatioDist openSquare x y ≤
            Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) /
              Metric.triangularRatioDist openSquare x' y'
  | 0, x, y, hx, hy, hne, hd => by
      by_cases hcc : x ∈ compactCore ∧ y ∈ compactCore
      · exact Or.inr ⟨x, hcc.1, y, hcc.2, hne, le_rfl⟩
      · simp only [pow_zero, div_one] at hd
        exact Or.inl (far_pair_boundary_ratio_lt_three_halves hx hy hd hcc)
  | k + 1, x, y, hx, hy, hne, hd => by
      by_cases hcc : x ∈ compactCore ∧ y ∈ compactCore
      · exact Or.inr ⟨x, hcc.1, y, hcc.2, hne, le_rfl⟩
      · rcases le_or_gt (1 / 16 : ℝ) (dist x y) with hfar | hnear
        · exact Or.inl (far_pair_boundary_ratio_lt_three_halves hx hy hfar hcc)
        · obtain ⟨x₁, hx₁, y₁, hy₁, hd₁, hsK₁, ht₁⟩ :=
            near_boundary_half_square_doubling hx hy hne hnear hcc
          have hne₁ : x₁ ≠ y₁ := fun heq ↦ by
            rw [heq, dist_self] at hd₁; exact hne (dist_eq_zero.mp (by linarith))
          have hd₁_ge : (1 / 16 : ℝ) / (2 : ℝ) ^ k ≤ dist x₁ y₁ := by
            have hstep : (1 / 16 : ℝ) / (2 : ℝ) ^ k =
                2 * ((1 / 16 : ℝ) / (2 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
            linarith
          have hrat_lt :
              Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
                  Metric.triangularRatioDist openSquare x y <
                Real.tanh ((Complex.domainHyperbolicDist openSquare x₁ y₁).toReal / 2) /
                  Metric.triangularRatioDist openSquare x₁ y₁ := by
            rw [hsK₁]
            exact div_lt_div_of_pos_right ht₁ (triangularRatioDist_openSquare_pos hx hne)
          rcases compactCore_or_lt_three_halves_step k hx₁ hy₁ hne₁ hd₁_ge with hlt | ⟨x', hx',
              y', hy', hne', hle⟩
          · exact Or.inl (hrat_lt.trans hlt)
          · exact Or.inr ⟨x', hx', y', hy', hne', hrat_lt.le.trans hle⟩

private lemma natCast_lt_two_pow : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
      have ih := natCast_lt_two_pow k
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      push_cast [pow_succ]; linarith

/-- **Compact-core reduction (`< 3 / 2` form)**: for any distinct `x, y ∈ openSquare`, either
`tanh(ρ_K(x, y) / 2) / s_K(x, y) < 3 / 2` or there exist distinct `x', y' ∈ compactCore` whose
ratio `tanh(ρ_K(x', y') / 2) / s_K(x', y')` is at least `tanh(ρ_K(x, y) / 2) / s_K(x, y)`. -/
theorem exists_compactCore_or_lt_three_halves {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hne : x ≠ y) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y < 3 / 2 ∨
      ∃ x' ∈ compactCore, ∃ y' ∈ compactCore, x' ≠ y' ∧
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
            Metric.triangularRatioDist openSquare x y ≤
          Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) /
            Metric.triangularRatioDist openSquare x' y' := by
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / 16 : ℝ) / dist x y)
  have hk_pow : (1 / 16 : ℝ) / dist x y < (2 : ℝ) ^ k := hk.trans (natCast_lt_two_pow k)
  have hd_ge : (1 / 16 : ℝ) / (2 : ℝ) ^ k ≤ dist x y := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hd_pos).mp hk_pow]
  exact compactCore_or_lt_three_halves_step k hx hy hne hd_ge

/-- The sharp ratio constant `Clambda0 = 2 * Cconst` strictly exceeds `3 / 2`. -/
theorem three_halves_lt_Clambda0 : (3 / 2 : ℝ) < Clambda0 := by
  rw [Clambda0_def]; linarith [Cconst_bounds.1]

/-- **Compact-core reduction (`< Clambda0` form)**: for any distinct `x, y ∈ openSquare`, either
`tanh(ρ_K(x, y) / 2) / s_K(x, y) < Clambda0` or there exist distinct `x', y' ∈ compactCore` whose
ratio `tanh(ρ_K(x', y') / 2) / s_K(x', y')` is at least `tanh(ρ_K(x, y) / 2) / s_K(x, y)`. -/
theorem exists_compactCore_or_lt_Clambda0 {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) (hne : x ≠ y) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y < Clambda0 ∨
      ∃ x' ∈ compactCore, ∃ y' ∈ compactCore, x' ≠ y' ∧
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
            Metric.triangularRatioDist openSquare x y ≤
          Real.tanh ((Complex.domainHyperbolicDist openSquare x' y').toReal / 2) /
            Metric.triangularRatioDist openSquare x' y' := by
  rcases exists_compactCore_or_lt_three_halves hx hy hne with hlt | hex
  · exact Or.inl (hlt.trans three_halves_lt_Clambda0)
  · exact Or.inr hex

end Papers.arxiv_2602_04733

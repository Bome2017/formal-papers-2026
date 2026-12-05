module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2608_24081.ZonoidDefs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Counterexample $L_p$-Zonotopes, Projection Areas, and Volumes

This module defines the planar $L_p$-zonotope family $A, B_t, K_t \subset \mathbb{R}^2$ from
Section 2.1 of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`) and computes their support functions, projection areas onto $e_1^\perp$, and
2-dimensional volumes:

1. **`planarCounterA`, `planarCounterB`, `planarCounterK`**: the planar $L_p$-zonotopes
   $A = [-e_0, e_0] \oplus_p [-e_1, e_1]$,
   $B_t = [-e_0, e_0] \oplus_p [-(e_0 + t e_1), e_0 + t e_1]$, and the sheared body
   $K_t = 2^{1/p}[-(e_0 - \frac{t}{3} e_1), e_0 - \frac{t}{3} e_1] \oplus_p [-e_1, e_1]
   \oplus_p [-(e_0 + \frac{2t}{3} e_1), e_0 + \frac{2t}{3} e_1]$.
2. **Projection areas onto $e_1^\perp$**: $\mathrm{vol}_1(P_{e_1^\perp} A) = 2$,
   $\mathrm{vol}_1(P_{e_1^\perp} B_t) = 2 \cdot 2^{1/p}$, and
   $\mathrm{vol}_1(P_{e_1^\perp}(A \oplus_p B_t)) = 2 \cdot 3^{1/p}$.
3. **Volume identities**: $\mathrm{vol}_2(A) > 0$, $\mathrm{vol}_2(B_t) = t\,\mathrm{vol}_2(A)$
   for $t \ge 0$, $\mathrm{vol}_2(A \oplus_p B_0) = 3^{1/p}\,\mathrm{vol}_2(A)$, and the
   area-preserving shear identity $\mathrm{vol}_2(K_t) = \mathrm{vol}_2(A \oplus_p B_t)$.

## Main declarations

- `Papers.arxiv_2608_24081.planarCounterA`, `Papers.arxiv_2608_24081.planarCounterB`,
  `Papers.arxiv_2608_24081.planarCounterK`
- `Papers.arxiv_2608_24081.projArea_planarCounterA`,
  `Papers.arxiv_2608_24081.projArea_planarCounterB`,
  `Papers.arxiv_2608_24081.projArea_planarCounterA_lpMinkowskiSum_B`
- `Papers.arxiv_2608_24081.volume_real_planarCounterA_pos`,
  `Papers.arxiv_2608_24081.volume_real_planarCounterB`,
  `Papers.arxiv_2608_24081.volume_real_planarCounterA_lpMinkowskiSum_B_zero`,
  `Papers.arxiv_2608_24081.volume_real_planarCounterK`

## Source correspondence

- Section 2.1 (L387–535): `planarCounterA`, `planarCounterB`, `planarCounterK`,
  `projArea_planarCounter*`, `volume_real_planarCounter*`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private def e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

private lemma inner_single_zero (u : E2) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), u⟫ = u 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma inner_single_one (u : E2) :
    ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), u⟫ = u 1 := by
  simp [EuclideanSpace.inner_single_left]

private lemma inner_e₀ (u : E2) : ⟪e₀, u⟫ = u 0 := inner_single_zero u

private lemma inner_e₁ (u : E2) : ⟪e₁, u⟫ = u 1 := inner_single_one u

private lemma inner_e₀_right (x : E2) : ⟪x, e₀⟫ = x 0 := by
  rw [real_inner_comm, inner_e₀]

private lemma inner_e₁_right (x : E2) : ⟪x, e₁⟫ = x 1 := by
  rw [real_inner_comm, inner_e₁]

private lemma rpow_rpow_inv {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma rpow_inv_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma eq_of_innerSupportFun_eq_e2 {K L : ConvexBody E2}
    (h : ∀ u : E2, K.innerSupportFun u = L.innerSupportFun u) : K = L := by
  apply ConvexBody.eq_iff_supportFun_eq.mpr
  ext φ
  set u : E2 := (InnerProductSpace.toDual ℝ E2).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ E2 u :=
    ((InnerProductSpace.toDual ℝ E2).apply_symm_apply φ).symm
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual, h u]

private lemma innerSupportFun_lpMinkowskiSum_real_e2 {p : ℝ} (hp : 1 ≤ p)
    (A B : ConvexBody E2) (hA : (0 : E2) ∈ A) (hB : (0 : E2) ∈ B) (u : E2) :
    (A.lpMinkowskiSum (one_le_ennrealOfReal hp) B hA hB).innerSupportFun u =
      (A.innerSupportFun u ^ p + B.innerSupportFun u ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [ConvexBody.innerSupportFun_lpMinkowskiSum,
    Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
    Convex.supportFun_eq_innerSupportFun, Convex.supportFun_eq_innerSupportFun]

private lemma innerSupportFun_smul_nonneg_e2 {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E2) (u : E2) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  rw [ConvexBody.innerSupportFun_def, ConvexBody.coe_smul, ← Set.image_smul]
  have himg : (fun x : E2 ↦ ⟪x, u⟫) '' ((c • ·) '' (K : Set E2)) =
      (c * ·) '' ((fun x : E2 ↦ ⟪x, u⟫) '' (K : Set E2)) := by
    ext r; simp only [Set.mem_image, exists_exists_and_eq_and, real_inner_smul_left]
  rw [himg, ConvexBody.innerSupportFun_def]
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x, hx⟩ := K.nonempty
    have himg0 : ((0 : ℝ) * ·) '' ((fun x : E2 ↦ ⟪x, u⟫) '' (K : Set E2)) = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff, zero_mul]
      exact ⟨by rintro ⟨_, ⟨y, _, rfl⟩, rfl⟩; rfl, fun hr ↦ ⟨⟪x, u⟫, ⟨x, hx, rfl⟩, hr.symm⟩⟩
    rw [himg0, csSup_singleton, zero_mul]
  · have hcomp := K.isCompact.image (f := fun x : E2 ↦ ⟪x, u⟫)
      (continuous_id.inner (continuous_const : Continuous fun _ : E2 ↦ u))
    exact ((OrderIso.mulLeft₀ c hc_pos).map_csSup'
      (K.nonempty.image (fun x : E2 ↦ ⟪x, u⟫)) hcomp.bddAbove).symm

/-- The planar $L_p$-zonotope $A = [-e_0, e_0] \oplus_p [-e_1, e_1]$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarCounterA {p : ℝ} (hp : 1 ≤ p) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  (ConvexBody.symmSegment e₀).lpMinkowskiSum (one_le_ennrealOfReal hp)
    (ConvexBody.symmSegment e₁) (zero_mem_symmSegment e₀) (zero_mem_symmSegment e₁)

/-- Definitional unfolding of `planarCounterA`. -/
theorem planarCounterA_def {p : ℝ} (hp : 1 ≤ p) :
    planarCounterA hp =
      (ConvexBody.symmSegment (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).lpMinkowskiSum
        (one_le_ennrealOfReal hp)
        (ConvexBody.symmSegment (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        (zero_mem_symmSegment _) (zero_mem_symmSegment _) := (rfl)

/-- The origin belongs to `planarCounterA hp`. -/
theorem zero_mem_planarCounterA {p : ℝ} (hp : 1 ≤ p) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarCounterA hp := by
  rw [planarCounterA_def, ← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
  exact Convex.zero_mem_lpMinkowskiSum
    (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)
    (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)

/-- `planarCounterA hp` is an $L_p$-zonotope. -/
theorem isLpZonotope_planarCounterA {p : ℝ} (hp : 1 ≤ p) :
    IsLpZonotope p (planarCounterA hp) :=
  (isLpZonotope_symmSegment hp _).lpMinkowskiSum hp (isLpZonotope_symmSegment hp _)
    (zero_mem_symmSegment _) (zero_mem_symmSegment _)

/-- Support function of `planarCounterA hp`: $h_A(u) = (|u_0|^p + |u_1|^p)^{1/p}$. -/
@[simp]
theorem innerSupportFun_planarCounterA {p : ℝ} (hp : 1 ≤ p)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (planarCounterA hp).innerSupportFun u = (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) := by
  rw [planarCounterA_def, innerSupportFun_lpMinkowskiSum_real_e2 hp,
    ConvexBody.innerSupportFun_symmSegment, ConvexBody.innerSupportFun_symmSegment,
    inner_single_zero, inner_single_one]

/-- The planar $L_p$-zonotope $B_t = [-e_0, e_0] \oplus_p [-(e_0 + t e_1), e_0 + t e_1]$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarCounterB {p : ℝ} (hp : 1 ≤ p) (t : ℝ) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  (ConvexBody.symmSegment e₀).lpMinkowskiSum (one_le_ennrealOfReal hp)
    (ConvexBody.symmSegment (e₀ + t • e₁))
    (zero_mem_symmSegment e₀) (zero_mem_symmSegment (e₀ + t • e₁))

/-- Definitional unfolding of `planarCounterB`. -/
theorem planarCounterB_def {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    planarCounterB hp t =
      (ConvexBody.symmSegment (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).lpMinkowskiSum
        (one_le_ennrealOfReal hp)
        (ConvexBody.symmSegment
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        (zero_mem_symmSegment _) (zero_mem_symmSegment _) := (rfl)

/-- The origin belongs to `planarCounterB hp t`. -/
theorem zero_mem_planarCounterB {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarCounterB hp t := by
  rw [planarCounterB_def, ← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
  exact Convex.zero_mem_lpMinkowskiSum
    (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)
    (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)

/-- `planarCounterB hp t` is an $L_p$-zonotope. -/
theorem isLpZonotope_planarCounterB {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    IsLpZonotope p (planarCounterB hp t) :=
  (isLpZonotope_symmSegment hp _).lpMinkowskiSum hp (isLpZonotope_symmSegment hp _)
    (zero_mem_symmSegment _) (zero_mem_symmSegment _)

/-- Support function of `planarCounterB hp t`:
$h_{B_t}(u) = (|u_0|^p + |u_0 + t u_1|^p)^{1/p}$. -/
@[simp]
theorem innerSupportFun_planarCounterB {p : ℝ} (hp : 1 ≤ p) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (planarCounterB hp t).innerSupportFun u = (|u 0| ^ p + |u 0 + t * u 1| ^ p) ^ (1 / p) := by
  rw [planarCounterB_def, innerSupportFun_lpMinkowskiSum_real_e2 hp,
    ConvexBody.innerSupportFun_symmSegment, ConvexBody.innerSupportFun_symmSegment,
    inner_add_left, real_inner_smul_left, inner_single_zero, inner_single_one]

/-- Support function of $A \oplus_p B_t$:
$h_{A \oplus_p B_t}(u) = (2 |u_0|^p + |u_1|^p + |u_0 + t u_1|^p)^{1/p}$. -/
theorem innerSupportFun_planarCounterA_lpMinkowskiSum_B {p : ℝ} (hp : 1 ≤ p) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ((planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp) (planarCounterB hp t)
      (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp t)).innerSupportFun u =
      (2 * |u 0| ^ p + |u 1| ^ p + |u 0 + t * u 1| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [innerSupportFun_lpMinkowskiSum_real_e2 hp, innerSupportFun_planarCounterA,
    innerSupportFun_planarCounterB, rpow_rpow_inv (by positivity) hp_pos,
    rpow_rpow_inv (by positivity) hp_pos]
  ring_nf

/-- The sheared planar body
$K_t = 2^{1/p}[-(e_0 - (t/3)e_1), e_0 - (t/3)e_1] \oplus_p [-e_1, e_1] \oplus_p
[-(e_0 + (2t/3)e_1), e_0 + (2t/3)e_1]$ in `EuclideanSpace ℝ (Fin 2)`. -/
def planarCounterK {p : ℝ} (hp : 1 ≤ p) (t : ℝ) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  ((2 : ℝ) ^ (1 / p) • ConvexBody.symmSegment (e₀ - (t / 3) • e₁)).lpMinkowskiSum
    (one_le_ennrealOfReal hp)
    ((ConvexBody.symmSegment e₁).lpMinkowskiSum (one_le_ennrealOfReal hp)
      (ConvexBody.symmSegment (e₀ + (2 * t / 3) • e₁))
      (zero_mem_symmSegment _) (zero_mem_symmSegment _))
    (by rw [← SetLike.mem_coe, ConvexBody.coe_smul]; exact ⟨0, zero_mem_symmSegment _, smul_zero _⟩)
    (by
      rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
      exact Convex.zero_mem_lpMinkowskiSum
        (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)
        (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _))

/-- Definitional unfolding of `planarCounterK`. -/
theorem planarCounterK_def {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    planarCounterK hp t =
      ((2 : ℝ) ^ (1 / p) •
        ConvexBody.symmSegment
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
            (t / 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).lpMinkowskiSum
        (one_le_ennrealOfReal hp)
        ((ConvexBody.symmSegment (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).lpMinkowskiSum
          (one_le_ennrealOfReal hp)
          (ConvexBody.symmSegment
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (2 * t / 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
          (zero_mem_symmSegment _) (zero_mem_symmSegment _))
        (by
          rw [← SetLike.mem_coe, ConvexBody.coe_smul]
          exact ⟨0, zero_mem_symmSegment _, smul_zero _⟩)
        (by
          rw [← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
          exact Convex.zero_mem_lpMinkowskiSum
            (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)
            (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)) := (rfl)

/-- The origin belongs to `planarCounterK hp t`. -/
theorem zero_mem_planarCounterK {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarCounterK hp t := by
  rw [planarCounterK_def, ← SetLike.mem_coe, ConvexBody.coe_lpMinkowskiSum]
  exact Convex.zero_mem_lpMinkowskiSum
    (ConvexBody.isCompact _).isBounded
    (by rw [ConvexBody.coe_smul]; exact ⟨0, zero_mem_symmSegment _, smul_zero _⟩)
    (ConvexBody.isCompact _).isBounded
    (by
      rw [ConvexBody.coe_lpMinkowskiSum]
      exact Convex.zero_mem_lpMinkowskiSum
        (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _)
        (ConvexBody.isCompact _).isBounded (zero_mem_symmSegment _))

/-- Support function of `planarCounterK hp t`:
$h_{K_t}(u) = (2 |u_0 - (t/3) u_1|^p + |u_1|^p + |u_0 + (2t/3) u_1|^p)^{1/p}$. -/
@[simp]
theorem innerSupportFun_planarCounterK {p : ℝ} (hp : 1 ≤ p) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (planarCounterK hp t).innerSupportFun u =
      (2 * |u 0 - (t / 3) * u 1| ^ p + |u 1| ^ p + |u 0 + (2 * t / 3) * u 1| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h2pos : 0 ≤ (2 : ℝ) ^ (1 / p) := by positivity
  rw [planarCounterK_def, innerSupportFun_lpMinkowskiSum_real_e2 hp,
    innerSupportFun_smul_nonneg_e2 h2pos,
    ConvexBody.innerSupportFun_symmSegment, inner_sub_left, real_inner_smul_left,
    inner_single_zero, inner_single_one, Real.mul_rpow h2pos (by positivity),
    rpow_rpow_inv zero_le_two hp_pos,
    innerSupportFun_lpMinkowskiSum_real_e2 hp, ConvexBody.innerSupportFun_symmSegment,
    ConvexBody.innerSupportFun_symmSegment, inner_single_one, inner_add_left,
    real_inner_smul_left, inner_single_zero, inner_single_one, rpow_rpow_inv (by positivity) hp_pos]
  ring_nf

/-- At $t = 0$, `planarCounterK hp 0` coincides with $A \oplus_p B_0$. -/
theorem planarCounterK_zero {p : ℝ} (hp : 1 ≤ p) :
    planarCounterK hp 0 =
      (planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp) (planarCounterB hp 0)
        (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp 0) :=
  eq_of_innerSupportFun_eq_e2 fun u ↦ by
    simp only [innerSupportFun_planarCounterK, innerSupportFun_planarCounterA_lpMinkowskiSum_B,
      zero_div, zero_mul, sub_zero, add_zero]
    ring_nf

private def orthE1Equiv : (ℝ ∙ e₁)ᗮ ≃ₗᵢ[ℝ] ℝ where
  toFun y := (y : E2) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨r • e₀, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]⟩
  left_inv y := by
    ext i
    have hy1 : (y : E2) 1 = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      rwa [inner_e₁_right] at h
    fin_cases i <;> simp [e₀, hy1]
  right_inv r := by simp [e₀]
  norm_map' y := by
    have hy1 : (y : E2) 1 = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      rwa [inner_e₁_right] at h
    change ‖(y : E2) 0‖ = ‖(y : E2)‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hy1, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (norm_nonneg _)]

private lemma projArea_e₁_eq_supportFun (K : ConvexBody E2) :
    K.projArea e₁ = K.innerSupportFun e₀ + K.innerSupportFun (-e₀) := by
  rw [ConvexBody.projArea_def, norm_e₁, one_mul]
  have hpre : orthE1Equiv.symm ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ e₁)ᗮ.starProjection '' (K : Set E2)) : Set (ℝ ∙ e₁)ᗮ) =
      Set.Icc (-K.innerSupportFun (-e₀)) (K.innerSupportFun e₀) := by
    ext r; simp only [Set.mem_preimage, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, hxr⟩
      have hx0 : x 0 = r := by
        have hdiff : x - (orthE1Equiv.symm r : E2) ∈ ℝ ∙ e₁ := by
          rw [← hxr]; simp
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
        have h0 := congrArg (fun v : E2 ↦ v 0) hc
        change c * e₁ 0 = x 0 - (r • e₀) 0 at h0
        simp [e₀, e₁] at h0
        linarith
      refine ⟨?_, ?_⟩
      · have hle2 := K.inner_le_innerSupportFun (-e₀) hx
        rw [inner_neg_right, inner_e₀_right, hx0] at hle2
        linarith
      · have hle1 := K.inner_le_innerSupportFun e₀ hx
        rw [inner_e₀_right, hx0] at hle1
        exact hle1
    · rintro ⟨hr1, hr2⟩
      obtain ⟨x₁, hx₁, hmax⟩ := Convex.exists_mem_inner_eq_supportFun K.isCompact K.nonempty e₀
      obtain ⟨x₂, hx₂, hmin⟩ := Convex.exists_mem_inner_eq_supportFun K.isCompact K.nonempty (-e₀)
      rw [Convex.supportFun_eq_innerSupportFun] at hmax hmin
      rw [inner_e₀_right] at hmax
      rw [inner_neg_right, inner_e₀_right] at hmin
      let P₀ : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
      have hp1 : P₀ x₁ = x₁ 0 := rfl
      have hp2 : P₀ x₂ = x₂ 0 := rfl
      have hmem : r ∈ P₀ '' (K : Set E2) :=
        (K.convex.linear_image P₀).ordConnected.out
          ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ ⟨by rw [hp2]; linarith, by rw [hp1]; linarith⟩
      obtain ⟨x, hx, hx0⟩ := hmem
      refine ⟨x, hx, ?_⟩
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (orthE1Equiv.symm r).2 ?_
      intro w hw
      have hw1 : w 1 = 0 := by
        have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
        rwa [inner_e₁_right] at h
      have hx0' : x 0 = r := hx0
      change ⟪x - r • e₀, w⟫ = 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [e₀, hw1, hx0']
  obtain ⟨x, hx⟩ := K.nonempty
  have hnonneg : -K.innerSupportFun (-e₀) ≤ K.innerSupportFun e₀ := by
    have h1 := K.inner_le_innerSupportFun e₀ hx
    have h2 := K.inner_le_innerSupportFun (-e₀) hx
    rw [inner_neg_right] at h2; linarith
  rw [measureReal_def,
    ← orthE1Equiv.symm.measurePreserving.measure_preimage_equiv
      (f := orthE1Equiv.symm.toMeasurableEquiv)]
  change (volume (orthE1Equiv.symm ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ e₁)ᗮ.starProjection '' (K : Set E2)) : Set (ℝ ∙ e₁)ᗮ))).toReal = _
  rw [hpre, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Projection area of `planarCounterA hp` onto $e_1^\perp$ equals $2$. -/
theorem projArea_planarCounterA {p : ℝ} (hp : 1 ≤ p) :
    (planarCounterA hp).projArea (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 2 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  change (planarCounterA hp).projArea e₁ = 2
  rw [projArea_e₁_eq_supportFun, innerSupportFun_planarCounterA, innerSupportFun_planarCounterA]
  simp [e₀, Real.zero_rpow hp_pos.ne', Real.one_rpow]; norm_num

/-- Projection area of `planarCounterB hp t` onto $e_1^\perp$ equals $2 \cdot 2^{1/p}$. -/
theorem projArea_planarCounterB {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    (planarCounterB hp t).projArea (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      2 * (2 : ℝ) ^ (1 / p) := by
  change (planarCounterB hp t).projArea e₁ = 2 * (2 : ℝ) ^ (1 / p)
  rw [projArea_e₁_eq_supportFun, innerSupportFun_planarCounterB, innerSupportFun_planarCounterB]
  simp [e₀]; ring_nf

/-- Projection area of $A \oplus_p B_t$ onto $e_1^\perp$ equals $2 \cdot 3^{1/p}$. -/
theorem projArea_planarCounterA_lpMinkowskiSum_B {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    ((planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp) (planarCounterB hp t)
      (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp t)).projArea
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      2 * (3 : ℝ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  change ((planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp) (planarCounterB hp t)
    (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp t)).projArea e₁ =
    2 * (3 : ℝ) ^ (1 / p)
  rw [projArea_e₁_eq_supportFun, innerSupportFun_planarCounterA_lpMinkowskiSum_B,
    innerSupportFun_planarCounterA_lpMinkowskiSum_B]
  simp [e₀, Real.zero_rpow hp_pos.ne', Real.one_rpow]; ring_nf

private noncomputable def linMap2x2 (a b c d : ℝ) : E2 →ₗ[ℝ] E2 :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis !![a, b; c, d]

private lemma adjoint_linMap2x2_apply (a b c d : ℝ) (u : E2) :
    LinearMap.adjoint (linMap2x2 a b c d) u =
      WithLp.toLp 2 ![a * u 0 + c * u 1, b * u 0 + d * u 1] := by
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  have hadj : ∀ j : Fin 2,
      (LinearMap.adjoint (linMap2x2 a b c d) u) j = ⟪u, linMap2x2 a b c d (b₂ j)⟫ := fun j ↦ by
    have h1 := LinearMap.adjoint_inner_right (linMap2x2 a b c d) (b₂ j) u
    rw [real_inner_comm] at h1
    have h2 : ⟪LinearMap.adjoint (linMap2x2 a b c d) u, b₂ j⟫ =
        (LinearMap.adjoint (linMap2x2 a b c d) u) j := by
      simp [b₂, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    rwa [h2, real_inner_comm] at h1
  have hcol : ∀ j : Fin 2, linMap2x2 a b c d (b₂ j) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) i j) := fun j ↦ by
    ext i
    have hbasis : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr (b₂ j) = Finsupp.single j 1 :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr_self j
    simp only [linMap2x2, Matrix.toLin_apply, hbasis, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Finsupp.single_apply]
    fin_cases j <;> fin_cases i <;> simp
  ext j; fin_cases j <;> simp [hadj, hcol, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, mul_comm]

private lemma volume_real_eq_mul_of_innerSupportFun (a b c d : ℝ) (K L : ConvexBody E2)
    (h : ∀ u : E2, L.innerSupportFun u =
      K.innerSupportFun (WithLp.toLp 2 ![a * u 0 + c * u 1, b * u 0 + d * u 1])) :
    volume.real (L : Set E2) = |a * d - b * c| * volume.real (K : Set E2) := by
  have hbody : L = K.map (linMap2x2 a b c d).toContinuousLinearMap :=
    eq_of_innerSupportFun_eq_e2 fun u ↦ by
      rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, ConvexBody.coe_map,
        ← Convex.supportFun_def, ← Convex.supportFun_def]
      change Convex.supportFun (L : Set E2) u =
        Convex.supportFun ((linMap2x2 a b c d) '' (K : Set E2)) u
      rw [Convex.supportFun_image_linearMap, Convex.supportFun_eq_innerSupportFun,
        Convex.supportFun_eq_innerSupportFun, h u, adjoint_linMap2x2_apply]
  rw [hbody, ConvexBody.coe_map, measureReal_def]
  change (volume ((linMap2x2 a b c d) '' (K : Set E2))).toReal = _
  rw [Measure.addHaar_image_linearMap volume (linMap2x2 a b c d) (K : Set E2),
    linMap2x2, LinearMap.det_toLin, Matrix.det_fin_two]
  simp [ENNReal.toReal_mul, measureReal_def]

/-- `planarCounterA hp` has strictly positive 2-dimensional volume. -/
theorem volume_real_planarCounterA_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < volume.real ((planarCounterA hp : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hball : Metric.closedBall (0 : E2) (1 / 2) ⊆ (planarCounterA hp : Set E2) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [Convex.mem_iff_forall_inner_le_supportFun
      (planarCounterA hp).isClosed (planarCounterA hp).convex (planarCounterA hp).nonempty
      (planarCounterA hp).isCompact.isBounded]
    intro u
    rw [Convex.supportFun_eq_innerSupportFun, innerSupportFun_planarCounterA]
    have hx0 : |x 0| ≤ 1 / 2 := by
      have h := PiLp.norm_apply_le x (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith
    have hx1 : |x 1| ≤ 1 / 2 := by
      have h := PiLp.norm_apply_le x (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith
    have hinner : ⟪x, u⟫ ≤ max |u 0| |u 1| := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial]
      calc u 0 * x 0 + u 1 * x 1 ≤ |u 0| * |x 0| + |u 1| * |x 1| :=
            add_le_add ((le_abs_self _).trans_eq (abs_mul _ _))
              ((le_abs_self _).trans_eq (abs_mul _ _))
        _ ≤ max |u 0| |u 1| * (1 / 2) + max |u 0| |u 1| * (1 / 2) :=
            add_le_add (mul_le_mul (le_max_left _ _) hx0 (abs_nonneg _) (by positivity))
              (mul_le_mul (le_max_right _ _) hx1 (abs_nonneg _) (by positivity))
        _ = max |u 0| |u 1| := by ring
    refine hinner.trans (max_le ?_ ?_)
    · calc |u 0| = (|u 0| ^ p) ^ (1 / p) := (rpow_inv_rpow (abs_nonneg _) hp_pos).symm
        _ ≤ (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_nonneg (abs_nonneg (u 1)) p])
              (by positivity)
    · calc |u 1| = (|u 1| ^ p) ^ (1 / p) := (rpow_inv_rpow (abs_nonneg _) hp_pos).symm
        _ ≤ (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_nonneg (abs_nonneg (u 0)) p])
              (by positivity)
  have hpos : 0 < volume (Metric.closedBall (0 : E2) (1 / 2)) :=
    Metric.measure_closedBall_pos volume 0 (by positivity)
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono hball)).ne'
    (planarCounterA hp).isCompact.measure_lt_top.ne

/-- Volume of `planarCounterB hp t` for $t \ge 0$:
$\mathrm{vol}_2(B_t) = t \cdot \mathrm{vol}_2(A)$. -/
theorem volume_real_planarCounterB {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((planarCounterB hp t : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      t * volume.real ((planarCounterA hp : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [volume_real_eq_mul_of_innerSupportFun 1 1 0 t (planarCounterA hp) (planarCounterB hp t)
      fun u ↦ by
        rw [innerSupportFun_planarCounterB, innerSupportFun_planarCounterA]
        simp [one_mul, zero_mul, add_zero],
    show |(1 : ℝ) * t - 1 * 0| = t by simp [abs_of_nonneg ht]]

/-- Volume of $A \oplus_p B_0$: $\mathrm{vol}_2(A \oplus_p B_0) = 3^{1/p} \mathrm{vol}_2(A)$. -/
theorem volume_real_planarCounterA_lpMinkowskiSum_B_zero {p : ℝ} (hp : 1 ≤ p) :
    volume.real (((planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp)
        (planarCounterB hp 0) (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp 0) :
      ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      (3 : ℝ) ^ (1 / p) * volume.real ((planarCounterA hp : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h3pos : 0 ≤ (3 : ℝ) ^ (1 / p) := by positivity
  rw [volume_real_eq_mul_of_innerSupportFun ((3 : ℝ) ^ (1 / p)) 0 0 1 (planarCounterA hp)
      ((planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp)
        (planarCounterB hp 0) (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp 0))
      fun u ↦ by
        rw [innerSupportFun_planarCounterA_lpMinkowskiSum_B, innerSupportFun_planarCounterA]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, add_zero, zero_add, one_mul, abs_mul, abs_of_nonneg h3pos,
          Real.mul_rpow h3pos (abs_nonneg _), rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 3) hp_pos]
        ring_nf,
    show |(3 : ℝ) ^ (1 / p) * 1 - 0 * 0| = (3 : ℝ) ^ (1 / p) by
      simp [one_div, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ p⁻¹)]]

/-- Area-preserving shear identity: $\mathrm{vol}_2(K_t) = \mathrm{vol}_2(A \oplus_p B_t)$ for all
$t \ge 0$. -/
theorem volume_real_planarCounterK {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (_ht : 0 ≤ t) :
    volume.real ((planarCounterK hp t : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (((planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp)
        (planarCounterB hp t) (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp t) :
      ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [volume_real_eq_mul_of_innerSupportFun 1 0 (-(t / 3)) 1
      ((planarCounterA hp).lpMinkowskiSum (one_le_ennrealOfReal hp)
        (planarCounterB hp t) (zero_mem_planarCounterA hp) (zero_mem_planarCounterB hp t))
      (planarCounterK hp t) fun u ↦ by
        rw [innerSupportFun_planarCounterK, innerSupportFun_planarCounterA_lpMinkowskiSum_B]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zero_mul, zero_add]
        ring_nf,
    show |(1 : ℝ) * 1 - 0 * -(t / 3)| = 1 by norm_num, one_mul]

end Papers.arxiv_2608_24081

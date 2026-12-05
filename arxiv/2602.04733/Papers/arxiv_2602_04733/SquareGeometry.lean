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

public import PaperLib.Analysis.Complex.HyperbolicDomain
public import PaperLib.Analysis.Complex.TriangularRatioMetric
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Geometry and Triangular Ratio Metric of the Open Square

This module defines the open square `openSquare = (-1, 1)^2` in `ℂ`, its four closed boundary
sides `sideAD`, `sideAB`, `sideBC`, `sideCD`, its Euclidean boundary distance, the side-reflection
functions `D1`, `D2`, `D3`, `D4`, the exact `min` formula for `Metric.triangularBoundarySum`,
and the half-plane lower bound `s_K ≤ tanh (ρ_K / 2)`.

## Main declarations

* `openSquare`, `closure_openSquare`, `frontier_openSquare`, `isHyperbolicDomain_openSquare`,
  `dist_openSquare_compl`: geometric and hyperbolic setup for `(-1, 1)^2`.
* `D1`, `D2`, `D3`, `D4`, `triangularBoundarySum_openSquare_eq_min`,
  `triangularRatioDist_le_tanh_hyperbolic_openSquare`: exact triangular boundary sum via side
  reflections and the half-plane lower bound `s_K ≤ tanh (ρ_K / 2)`.

## Source correspondence

Formalizes the square geometry, triangular ratio metric reflection formula, and the lower
bound `s_K ≤ tanh (ρ_K / 2)` (eq. (1) left inequality and eqs. (5)–(8) method) from
`arXiv:2602.04733v2` (`Kushaeva_Nasyrov_25_05_2026arx.tex`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### 1. The Open Square, Boundary Sides, and Boundary Distance -/

/-- The open square `K = (-1, 1) × (-1, 1) ⊆ ℂ` (open interior of `[-1, 1]^2`). -/
def openSquare : Set ℂ := Set.Ioo (-1 : ℝ) 1 ×ℂ Set.Ioo (-1 : ℝ) 1

theorem openSquare_def : openSquare = Set.Ioo (-1 : ℝ) 1 ×ℂ Set.Ioo (-1 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_openSquare {z : ℂ} :
    z ∈ openSquare ↔ (-1 < z.re ∧ z.re < 1) ∧ (-1 < z.im ∧ z.im < 1) := Iff.rfl

theorem mem_openSquare_iff_abs {z : ℂ} : z ∈ openSquare ↔ |z.re| < 1 ∧ |z.im| < 1 := by
  simp only [mem_openSquare, abs_lt]

theorem zero_mem_openSquare : (0 : ℂ) ∈ openSquare := by simp

theorem isOpen_openSquare : IsOpen openSquare := isOpen_Ioo.reProdIm isOpen_Ioo

theorem convex_openSquare : Convex ℝ openSquare := by
  intro x hx y hy a b ha hb hab
  rw [mem_openSquare] at hx hy ⊢
  have h1 := convex_Ioo (-1 : ℝ) 1 hx.1 hy.1 ha hb hab
  have h2 := convex_Ioo (-1 : ℝ) 1 hx.2 hy.2 ha hb hab
  simpa [real_smul] using And.intro h1 h2

theorem isConnected_openSquare : IsConnected openSquare :=
  convex_openSquare.isConnected ⟨0, zero_mem_openSquare⟩

theorem isSimplyConnected_openSquare : IsSimplyConnected openSquare :=
  convex_openSquare.isSimplyConnected ⟨0, zero_mem_openSquare⟩

theorem isBounded_openSquare : Bornology.IsBounded openSquare := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨2, fun z hz ↦ ?_⟩
  rw [mem_closedBall_zero_iff]; rw [mem_openSquare_iff_abs] at hz
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 2 := by linarith

theorem openSquare_ne_univ : openSquare ≠ Set.univ := by
  intro h; have h2 : (2 : ℂ) ∈ openSquare := h ▸ mem_univ _
  rw [mem_openSquare] at h2; norm_num at h2

theorem closure_openSquare : closure openSquare = Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1 := by
  rw [openSquare_def, Complex.closure_reProdIm, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

theorem mem_closure_openSquare_iff_abs {z : ℂ} :
    z ∈ closure openSquare ↔ |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  rw [closure_openSquare]; simp only [Complex.mem_reProdIm, mem_Icc, abs_le]

/-- The closed bottom side `AD = [-1, 1] × {-1}` of `openSquare`. -/
def sideAD : Set ℂ := Set.Icc (-1 : ℝ) 1 ×ℂ {(-1 : ℝ)}

/-- The closed left side `AB = {-1} × [-1, 1]` of `openSquare`. -/
def sideAB : Set ℂ := {(-1 : ℝ)} ×ℂ Set.Icc (-1 : ℝ) 1

/-- The closed top side `BC = [-1, 1] × {1}` of `openSquare`. -/
def sideBC : Set ℂ := Set.Icc (-1 : ℝ) 1 ×ℂ {(1 : ℝ)}

/-- The closed right side `CD = {1} × [-1, 1]` of `openSquare`. -/
def sideCD : Set ℂ := {(1 : ℝ)} ×ℂ Set.Icc (-1 : ℝ) 1

theorem mem_sideAD {z : ℂ} : z ∈ sideAD ↔ (-1 ≤ z.re ∧ z.re ≤ 1) ∧ z.im = -1 := by
  simp [sideAD, Complex.mem_reProdIm]
theorem mem_sideAB {z : ℂ} : z ∈ sideAB ↔ z.re = -1 ∧ (-1 ≤ z.im ∧ z.im ≤ 1) := by
  simp [sideAB, Complex.mem_reProdIm]
theorem mem_sideBC {z : ℂ} : z ∈ sideBC ↔ (-1 ≤ z.re ∧ z.re ≤ 1) ∧ z.im = 1 := by
  simp [sideBC, Complex.mem_reProdIm]
theorem mem_sideCD {z : ℂ} : z ∈ sideCD ↔ z.re = 1 ∧ (-1 ≤ z.im ∧ z.im ≤ 1) := by
  simp [sideCD, Complex.mem_reProdIm]

theorem mem_frontier_openSquare {z : ℂ} :
    z ∈ frontier openSquare ↔ (|z.re| ≤ 1 ∧ |z.im| ≤ 1) ∧ (|z.re| = 1 ∨ |z.im| = 1) := by
  rw [frontier, isOpen_openSquare.interior_eq, Set.mem_sdiff, mem_closure_openSquare_iff_abs,
    mem_openSquare_iff_abs]
  refine ⟨fun ⟨⟨hre, him⟩, hnot⟩ ↦ ⟨⟨hre, him⟩, by
      by_contra hlt; push Not at hlt
      exact hnot ⟨lt_of_le_of_ne hre hlt.1, lt_of_le_of_ne him hlt.2⟩⟩,
    fun ⟨⟨hre, him⟩, heq⟩ ↦ ⟨⟨hre, him⟩,
      fun hm ↦ by rcases heq with h | h <;> linarith [hm.1, hm.2]⟩⟩

theorem frontier_openSquare : frontier openSquare = sideAD ∪ sideAB ∪ sideBC ∪ sideCD := by
  ext z; rw [mem_frontier_openSquare]
  simp only [mem_union, mem_sideAD, mem_sideAB, mem_sideBC, mem_sideCD, abs_le]
  constructor
  · rintro ⟨⟨hre, him⟩, hr | hi⟩
    · rcases abs_eq (zero_le_one' ℝ) |>.mp hr with h1 | h1
      · exact Or.inr ⟨h1, him⟩
      · exact Or.inl (Or.inl (Or.inr ⟨h1, him⟩))
    · rcases abs_eq (zero_le_one' ℝ) |>.mp hi with h1 | h1
      · exact Or.inl (Or.inr ⟨hre, h1⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hre, h1⟩))
  · rintro (((⟨hre, hi⟩ | ⟨hr, him⟩) | ⟨hre, hi⟩) | ⟨hr, him⟩)
    · exact ⟨⟨hre, by norm_num [hi]⟩, Or.inr (by norm_num [hi])⟩
    · exact ⟨⟨by norm_num [hr], him⟩, Or.inl (by norm_num [hr])⟩
    · exact ⟨⟨hre, by norm_num [hi]⟩, Or.inr (by norm_num [hi])⟩
    · exact ⟨⟨by norm_num [hr], him⟩, Or.inl (by norm_num [hr])⟩

theorem sideAD_subset_frontier_openSquare : sideAD ⊆ frontier openSquare := by
  rw [frontier_openSquare]
  exact subset_union_left.trans (subset_union_left.trans subset_union_left)
theorem sideAB_subset_frontier_openSquare : sideAB ⊆ frontier openSquare := by
  rw [frontier_openSquare]
  exact subset_union_right.trans (subset_union_left.trans subset_union_left)
theorem sideBC_subset_frontier_openSquare : sideBC ⊆ frontier openSquare := by
  rw [frontier_openSquare]; exact subset_union_right.trans subset_union_left
theorem sideCD_subset_frontier_openSquare : sideCD ⊆ frontier openSquare := by
  rw [frontier_openSquare]; exact subset_union_right
theorem frontier_openSquare_nonempty : (frontier openSquare).Nonempty :=
  ⟨1, sideCD_subset_frontier_openSquare (mem_sideCD.mpr ⟨rfl, by norm_num⟩)⟩

theorem neg_mem_openSquare {z : ℂ} (hz : z ∈ openSquare) : -z ∈ openSquare := by
  rw [mem_openSquare_iff_abs] at hz ⊢; simpa using hz
theorem I_mul_mem_openSquare {z : ℂ} (hz : z ∈ openSquare) : I * z ∈ openSquare := by
  rw [mem_openSquare_iff_abs] at hz ⊢; simpa [mul_re, mul_im] using ⟨hz.2, hz.1⟩
theorem conj_mem_openSquare {z : ℂ} (hz : z ∈ openSquare) : conj z ∈ openSquare := by
  rw [mem_openSquare_iff_abs] at hz ⊢; simpa using hz
theorem neg_mem_closure_openSquare {z : ℂ} (hz : z ∈ closure openSquare) :
    -z ∈ closure openSquare := by
  rw [mem_closure_openSquare_iff_abs] at hz ⊢; simpa using hz
theorem I_mul_mem_closure_openSquare {z : ℂ} (hz : z ∈ closure openSquare) :
    I * z ∈ closure openSquare := by
  rw [mem_closure_openSquare_iff_abs] at hz ⊢; simpa [mul_re, mul_im] using ⟨hz.2, hz.1⟩

theorem openSquare_neg : (-·) '' openSquare = openSquare := by
  ext z; exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ neg_mem_openSquare hw,
    fun hz ↦ ⟨-z, neg_mem_openSquare hz, neg_neg z⟩⟩
theorem openSquare_I_mul : (I * ·) '' openSquare = openSquare := by
  ext z
  refine ⟨fun ⟨_, hw, h⟩ ↦ h ▸ I_mul_mem_openSquare hw,
    fun hz ↦ ⟨-I * z, ?_, by simp [← mul_assoc]⟩⟩
  rw [show -I * z = -(I * z) by ring]; exact neg_mem_openSquare (I_mul_mem_openSquare hz)
theorem openSquare_conj : (starRingEnd ℂ) '' openSquare = openSquare := by
  ext z; exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ conj_mem_openSquare hw,
    fun hz ↦ ⟨conj z, conj_mem_openSquare hz, Complex.conj_conj z⟩⟩

theorem isHyperbolicDomain_openSquare : Complex.IsHyperbolicDomain openSquare := by
  refine Complex.isHyperbolicDomain_of_disjoint_ball isOpen_openSquare isConnected_openSquare
    (w₀ := (4 : ℂ)) (δ := 1) one_pos ?_
  rw [Set.disjoint_left]; intro z hz hball
  rw [mem_openSquare] at hz; rw [mem_ball, dist_eq_norm] at hball
  have h1 : |(z - (4 : ℂ)).re| ≤ ‖z - (4 : ℂ)‖ := Complex.abs_re_le_norm _
  rw [show (z - (4 : ℂ)).re = z.re - 4 by simp] at h1
  linarith [abs_le.mp (h1.trans hball.le), hz.1.2]

theorem isHyperbolicOpen_openSquare : Complex.IsHyperbolicOpen openSquare :=
  isHyperbolicDomain_openSquare.isHyperbolicOpen

private lemma dist_real_boundary_sign (a : ℝ) (ha : |a| < 1) :
    |(if 0 ≤ a then (1 : ℝ) else -1)| = 1 ∧ |a - (if 0 ≤ a then 1 else -1)| = 1 - |a| := by
  split_ifs with h0
  · refine ⟨abs_one, ?_⟩
    rw [abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (by linarith [abs_lt.mp ha])]
  · have h0' : a < 0 := not_le.mp h0
    refine ⟨by norm_num, ?_⟩
    rw [abs_of_neg h0', sub_neg_eq_add, abs_of_nonneg (by linarith [abs_lt.mp ha])]; ring

private lemma exists_frontier_dist_eq_min {x : ℂ} (hx : x ∈ openSquare) :
    ∃ z ∈ frontier openSquare, dist x z = min (1 - |x.re|) (1 - |x.im|) := by
  rw [mem_openSquare_iff_abs] at hx
  let x1 : ℝ := if 0 ≤ x.re then 1 else -1; let z1 : ℂ := x1 + x.im * I
  have hx1 := dist_real_boundary_sign x.re hx.1
  have hz1_fr : z1 ∈ frontier openSquare := by
    rw [mem_frontier_openSquare]; have hre1 : |z1.re| = 1 := by simpa [z1] using hx1.1
    exact ⟨⟨hre1.le, by simpa [z1] using hx.2.le⟩, Or.inl hre1⟩
  have hd1 : dist x z1 = 1 - |x.re| := by
    have hs : x - z1 = ((x.re - x1 : ℝ) : ℂ) := Complex.ext (by simp [z1]) (by simp [z1])
    rw [dist_eq_norm, hs, Complex.norm_real, Real.norm_eq_abs]; exact hx1.2
  let y2 : ℝ := if 0 ≤ x.im then 1 else -1; let z2 : ℂ := x.re + y2 * I
  have hy2 := dist_real_boundary_sign x.im hx.2
  have hz2_fr : z2 ∈ frontier openSquare := by
    rw [mem_frontier_openSquare]; have him2 : |z2.im| = 1 := by simpa [z2] using hy2.1
    exact ⟨⟨by simpa [z2] using hx.1.le, him2.le⟩, Or.inr him2⟩
  have hd2 : dist x z2 = 1 - |x.im| := by
    have hs : x - z2 = ((x.im - y2 : ℝ) : ℂ) * I := Complex.ext (by simp [z2]) (by simp [z2])
    rw [dist_eq_norm, hs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hy2.2
  rcases le_total (1 - |x.re|) (1 - |x.im|) with h | h
  · exact ⟨z1, hz1_fr, hd1.trans (min_eq_left h).symm⟩
  · exact ⟨z2, hz2_fr, hd2.trans (min_eq_right h).symm⟩

theorem dist_openSquare_compl {x : ℂ} (hx : x ∈ openSquare) :
    Metric.infDist x openSquareᶜ = min (1 - |x.re|) (1 - |x.im|) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz_fr, hdz⟩ := exists_frontier_dist_eq_min hx
    have hz_c : z ∈ openSquareᶜ := by
      rw [frontier, isOpen_openSquare.interior_eq] at hz_fr; exact hz_fr.2
    exact (Metric.infDist_le_dist_of_mem hz_c).trans_eq hdz
  · refine (Metric.le_infDist ⟨1, fun h1 ↦ by simp at h1⟩).mpr fun w hw ↦ ?_
    rw [mem_compl_iff, mem_openSquare_iff_abs, not_and_or, not_lt, not_lt] at hw; rw [dist_eq_norm]
    rcases hw with hre | him
    · calc min (1 - |x.re|) (1 - |x.im|) ≤ 1 - |x.re| := min_le_left _ _
        _ ≤ |w.re| - |x.re| := by linarith
        _ ≤ |w.re - x.re| := abs_sub_abs_le_abs_sub w.re x.re
        _ ≤ ‖w - x‖ := by simpa using Complex.abs_re_le_norm (w - x)
        _ = ‖x - w‖ := norm_sub_rev _ _
    · calc min (1 - |x.re|) (1 - |x.im|) ≤ 1 - |x.im| := min_le_right _ _
        _ ≤ |w.im| - |x.im| := by linarith
        _ ≤ |w.im - x.im| := abs_sub_abs_le_abs_sub w.im x.im
        _ ≤ ‖w - x‖ := by simpa using Complex.abs_im_le_norm (w - x)
        _ = ‖x - w‖ := norm_sub_rev _ _

theorem infDist_frontier_openSquare {x : ℂ} (hx : x ∈ openSquare) :
    Metric.infDist x (frontier openSquare) = min (1 - |x.re|) (1 - |x.im|) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz_fr, hdz⟩ := exists_frontier_dist_eq_min hx
    exact (Metric.infDist_le_dist_of_mem hz_fr).trans_eq hdz
  · rw [← dist_openSquare_compl hx]
    exact Metric.infDist_le_infDist_of_subset
      (fun z hz ↦ by rw [frontier, isOpen_openSquare.interior_eq] at hz; exact hz.2)
      frontier_openSquare_nonempty

/-! ### 2. Side Reflections, Exact Triangular Boundary Sum, and `s_K ≤ tanh (ρ_K / 2)` -/

/-- Reflection distance `|x - conj y + 2i|` across the bottom side `AD`. -/
noncomputable def D1 (x y : ℂ) : ℝ := ‖x - conj y + 2 * I‖

/-- Reflection distance `|x + conj y + 2|` across the left side `AB`. -/
noncomputable def D2 (x y : ℂ) : ℝ := ‖x + conj y + 2‖

/-- Reflection distance `|x - conj y - 2i|` across the top side `BC`. -/
noncomputable def D3 (x y : ℂ) : ℝ := ‖x - conj y - 2 * I‖

/-- Reflection distance `|x + conj y - 2|` across the right side `CD`. -/
noncomputable def D4 (x y : ℂ) : ℝ := ‖x + conj y - 2‖

theorem D1_def (x y : ℂ) : D1 x y = ‖x - conj y + 2 * I‖ := rfl
theorem D2_def (x y : ℂ) : D2 x y = ‖x + conj y + 2‖ := rfl
theorem D3_def (x y : ℂ) : D3 x y = ‖x - conj y - 2 * I‖ := rfl
theorem D4_def (x y : ℂ) : D4 x y = ‖x + conj y - 2‖ := rfl

private lemma D2_eq_D1 (x y : ℂ) : D2 x y = D1 (I * x) (I * y) := by
  rw [D1_def, D2_def, map_mul, conj_I,
    show I * x - (-I * conj y) + 2 * I = I * (x + conj y + 2) by ring, norm_mul, norm_I, one_mul]
private lemma D3_eq_D1 (x y : ℂ) : D3 x y = D1 (-x) (-y) := by
  rw [D1_def, D3_def, map_neg, show -x - -conj y + 2 * I = -(x - conj y - 2 * I) by ring,
    norm_neg]
private lemma D4_eq_D1 (x y : ℂ) : D4 x y = D1 (-I * x) (-I * y) := by
  rw [D1_def, D4_def, map_mul, map_neg, conj_I,
    show -I * x - (-(-I) * conj y) + 2 * I = -I * (x + conj y - 2) by ring, norm_mul, norm_neg,
    norm_I, one_mul]
private lemma dist_mul_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) (u v : ℂ) :
    dist (a * u) (a * v) = dist u v := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul, dist_eq_norm]

theorem D1_le_dist_add_of_mem_sideAD {x y z : ℂ} (hz : z ∈ sideAD) :
    D1 x y ≤ dist x z + dist z y := by
  have hzc : conj z = z + 2 * I :=
    Complex.ext (by simp) (by simp [(mem_sideAD.mp hz).2]; norm_num)
  have hdz : dist z y = dist z (conj y - 2 * I) := by
    rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (z - y), map_sub, hzc]; congr 1; ring
  rw [hdz, D1_def, show x - conj y + 2 * I = x - (conj y - 2 * I) by ring, ← dist_eq_norm]
  exact dist_triangle x z (conj y - 2 * I)

theorem D2_le_dist_add_of_mem_sideAB {x y z : ℂ} (hz : z ∈ sideAB) :
    D2 x y ≤ dist x z + dist z y := by
  rw [mem_sideAB] at hz
  have hz' : I * z ∈ sideAD :=
    mem_sideAD.mpr ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [hz.1]⟩
  rw [D2_eq_D1, ← dist_mul_of_norm_eq_one norm_I x z, ← dist_mul_of_norm_eq_one norm_I z y]
  exact D1_le_dist_add_of_mem_sideAD hz'

theorem D3_le_dist_add_of_mem_sideBC {x y z : ℂ} (hz : z ∈ sideBC) :
    D3 x y ≤ dist x z + dist z y := by
  rw [mem_sideBC] at hz
  have hz' : -z ∈ sideAD :=
    mem_sideAD.mpr ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [hz.2]⟩
  have hd := D1_le_dist_add_of_mem_sideAD (x := -x) (y := -y) hz'
  simpa only [D3_eq_D1, dist_eq_norm, show -x - -z = -(x - z) by ring,
    show -z - -y = -(z - y) by ring, norm_neg] using hd

theorem D4_le_dist_add_of_mem_sideCD {x y z : ℂ} (hz : z ∈ sideCD) :
    D4 x y ≤ dist x z + dist z y := by
  rw [mem_sideCD] at hz
  have hz' : -I * z ∈ sideAD :=
    mem_sideAD.mpr ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [hz.1]⟩
  rw [D4_eq_D1, ← dist_mul_of_norm_eq_one (by simp : ‖-I‖ = 1) x z,
    ← dist_mul_of_norm_eq_one (by simp : ‖-I‖ = 1) z y]
  exact D1_le_dist_add_of_mem_sideAD hz'

theorem exists_mem_sideAD_dist_add_eq {x y : ℂ} (hx : x ∈ closure openSquare)
    (hy : y ∈ closure openSquare) : ∃ z ∈ sideAD, dist x z + dist z y = D1 x y := by
  rw [mem_closure_openSquare_iff_abs] at hx hy
  rcases abs_le.mp hx.1 with ⟨hx_re1, hx_re2⟩; rcases abs_le.mp hx.2 with ⟨hx_im1, hx_im2⟩
  rcases abs_le.mp hy.1 with ⟨hy_re1, hy_re2⟩; rcases abs_le.mp hy.2 with ⟨hy_im1, hy_im2⟩
  by_cases h0 : x.im + y.im + 2 = 0
  · refine ⟨x, mem_sideAD.mpr ⟨⟨hx_re1, hx_re2⟩, by linarith⟩, ?_⟩
    have hyc : conj y - 2 * I = y :=
      Complex.ext (by simp) (by simp [show y.im = -1 by linarith]; norm_num)
    rw [dist_self, zero_add, dist_eq_norm, D1_def,
      show x - conj y + 2 * I = x - (conj y - 2 * I) by ring, hyc]
  · have hpos : 0 < x.im + y.im + 2 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    set t : ℝ := (x.im + 1) / (x.im + y.im + 2)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    set yStar : ℂ := conj y - 2 * I; set z : ℂ := (1 - t) • x + t • yStar
    have hzim : z.im = -1 := by
      have hz_eq : z.im = (1 - t) * x.im + t * (-y.im - 2) := by simp [z, yStar, real_smul]
      rw [hz_eq]; dsimp only [t]; field_simp [hpos.ne']; ring
    have hzre : -1 ≤ z.re ∧ z.re ≤ 1 := by
      have hz_eq : z.re = (1 - t) * x.re + t * y.re := by simp [z, yStar, real_smul]
      rw [hz_eq]; constructor <;> nlinarith
    have hdz : dist z y = dist z yStar := by
      have hzc : conj z = z + 2 * I := Complex.ext (by simp) (by simp [hzim]; norm_num)
      rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (z - y), map_sub, hzc]
      congr 1; simp only [yStar]; ring
    refine ⟨z, mem_sideAD.mpr ⟨hzre, hzim⟩, ?_⟩
    rw [D1_def, show x - conj y + 2 * I = x - yStar by simp only [yStar]; ring, ← dist_eq_norm]
    have h1 : x - z = (t : ℂ) * (x - yStar) := by simp only [z, real_smul]; push_cast; ring
    have h2 : z - yStar = ((1 - t : ℝ) : ℂ) * (x - yStar) := by
      simp only [z, real_smul]; push_cast; ring
    rw [hdz, dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg (sub_nonneg.mpr ht1), ← add_mul]
    ring

theorem exists_mem_sideAB_dist_add_eq {x y : ℂ} (hx : x ∈ closure openSquare)
    (hy : y ∈ closure openSquare) : ∃ z ∈ sideAB, dist x z + dist z y = D2 x y := by
  obtain ⟨w, hw, hd⟩ := exists_mem_sideAD_dist_add_eq
    (I_mul_mem_closure_openSquare hx) (I_mul_mem_closure_openSquare hy)
  rw [mem_sideAD] at hw
  refine ⟨-I * w, mem_sideAB.mpr ⟨by simp [hw.2], ⟨by simp; linarith, by simp; linarith⟩⟩, ?_⟩
  rw [D2_eq_D1, ← hd, ← dist_mul_of_norm_eq_one norm_I x (-I * w),
    ← dist_mul_of_norm_eq_one norm_I (-I * w) y]; simp [← mul_assoc]

theorem exists_mem_sideBC_dist_add_eq {x y : ℂ} (hx : x ∈ closure openSquare)
    (hy : y ∈ closure openSquare) : ∃ z ∈ sideBC, dist x z + dist z y = D3 x y := by
  obtain ⟨w, hw, hd⟩ := exists_mem_sideAD_dist_add_eq
    (neg_mem_closure_openSquare hx) (neg_mem_closure_openSquare hy)
  rw [mem_sideAD] at hw
  refine ⟨-w, mem_sideBC.mpr ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [hw.2]⟩, ?_⟩
  rw [D3_eq_D1, ← hd, ← dist_mul_of_norm_eq_one (by simp : ‖(-1 : ℂ)‖ = 1) x (-w),
    ← dist_mul_of_norm_eq_one (by simp : ‖(-1 : ℂ)‖ = 1) (-w) y]; simp

theorem exists_mem_sideCD_dist_add_eq {x y : ℂ} (hx : x ∈ closure openSquare)
    (hy : y ∈ closure openSquare) : ∃ z ∈ sideCD, dist x z + dist z y = D4 x y := by
  have hcl : ∀ u ∈ closure openSquare, -I * u ∈ closure openSquare := fun u hu ↦ by
    rw [show -I * u = -(I * u) by ring]
    exact neg_mem_closure_openSquare (I_mul_mem_closure_openSquare hu)
  obtain ⟨w, hw, hd⟩ := exists_mem_sideAD_dist_add_eq (hcl x hx) (hcl y hy)
  rw [mem_sideAD] at hw
  refine ⟨I * w, mem_sideCD.mpr ⟨by simp [hw.2], ⟨by simp; linarith, by simp; linarith⟩⟩, ?_⟩
  rw [D4_eq_D1, ← hd, ← dist_mul_of_norm_eq_one (by simp : ‖-I‖ = 1) x (I * w),
    ← dist_mul_of_norm_eq_one (by simp : ‖-I‖ = 1) (I * w) y]; simp [← mul_assoc]

theorem triangularBoundarySum_openSquare_eq_min_of_mem_closure {x y : ℂ}
    (hx : x ∈ closure openSquare) (hy : y ∈ closure openSquare) :
    Metric.triangularBoundarySum openSquare x y =
      min (min (D1 x y) (D2 x y)) (min (D3 x y) (D4 x y)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z1, hz1, hd1⟩ := exists_mem_sideAD_dist_add_eq hx hy
    obtain ⟨z2, hz2, hd2⟩ := exists_mem_sideAB_dist_add_eq hx hy
    obtain ⟨z3, hz3, hd3⟩ := exists_mem_sideBC_dist_add_eq hx hy
    obtain ⟨z4, hz4, hd4⟩ := exists_mem_sideCD_dist_add_eq hx hy
    exact le_min (le_min ((Metric.triangularBoundarySum_le_dist_add
        (sideAD_subset_frontier_openSquare hz1) x y).trans_eq hd1)
      ((Metric.triangularBoundarySum_le_dist_add
        (sideAB_subset_frontier_openSquare hz2) x y).trans_eq hd2))
      (le_min ((Metric.triangularBoundarySum_le_dist_add
        (sideBC_subset_frontier_openSquare hz3) x y).trans_eq hd3)
      ((Metric.triangularBoundarySum_le_dist_add
        (sideCD_subset_frontier_openSquare hz4) x y).trans_eq hd4))
  · refine (Metric.le_triangularBoundarySum_iff frontier_openSquare_nonempty).mpr fun z hz ↦ ?_
    rw [frontier_openSquare] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (D1_le_dist_add_of_mem_sideAD hz))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (D2_le_dist_add_of_mem_sideAB hz))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (D3_le_dist_add_of_mem_sideBC hz))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (D4_le_dist_add_of_mem_sideCD hz))

theorem triangularBoundarySum_openSquare_eq_min {x y : ℂ} (hx : x ∈ openSquare)
    (hy : y ∈ openSquare) :
    Metric.triangularBoundarySum openSquare x y =
      min (min (D1 x y) (D2 x y)) (min (D3 x y) (D4 x y)) :=
  triangularBoundarySum_openSquare_eq_min_of_mem_closure (subset_closure hx) (subset_closure hy)

private lemma isHyperbolicOpen_affine_upperHalfPlane {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Complex.IsHyperbolicOpen ((fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet) := by
  let H := (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet
  have hH_open : IsOpen H := by
    let ψ : ℂ → ℂ := fun w ↦ (w - b) / a
    have heq : H = ψ ⁻¹' UpperHalfPlane.upperHalfPlaneSet := by
      ext w; exact ⟨fun ⟨_, hz, h⟩ ↦ by subst h; simpa [ψ, ha] using hz,
        fun hw ↦ ⟨ψ w, hw, by simp [ψ, mul_div_cancel₀ _ ha]⟩⟩
    rw [heq]; exact (isOpen_lt continuous_const Complex.continuous_im).preimage (by fun_prop)
  have hdisj : Disjoint H (Metric.ball (a * (-I) + b) (‖a‖ / 2)) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hball
    rw [Metric.mem_ball, dist_eq_norm, show a * w + b - (a * (-I) + b) = a * (w + I) by ring,
      norm_mul] at hball
    have hw_im : 0 < w.im := hw
    have hnorm : 1 < ‖w + I‖ :=
      (by simp [abs_of_pos (by linarith : 0 < w.im + 1)]; linarith : 1 < |(w + I).im|).trans_le
        (Complex.abs_im_le_norm _)
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    nlinarith
  exact Complex.isHyperbolicOpen_of_disjoint_ball hH_open (half_pos (norm_pos_iff.mpr ha)) hdisj

private lemma triangularRatioDist_le_tanh_of_halfPlane {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hsub : openSquare ⊆ (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet)
    (hden : ‖(x - b) / a - conj ((y - b) / a)‖ =
      Metric.triangularBoundarySum openSquare x y / ‖a‖) :
    Metric.triangularRatioDist openSquare x y ≤
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) := by
  let H := (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet
  have hH_hyp := isHyperbolicOpen_affine_upperHalfPlane ha b
  have hxH : x ∈ H := hsub hx; have hyH : y ∈ H := hsub hy
  let u : ℂ := (x - b) / a; let v : ℂ := (y - b) / a
  have hu : u ∈ UpperHalfPlane.upperHalfPlaneSet := by
    rcases hxH with ⟨u', hu', hux⟩; simpa [u, ← hux, mul_div_cancel_left₀ _ ha] using hu'
  have hv : v ∈ UpperHalfPlane.upperHalfPlaneSet := by
    rcases hyH with ⟨v', hv', hvy⟩; simpa [v, ← hvy, mul_div_cancel_left₀ _ ha] using hv'
  have hux : a * u + b = x := by simp [u, mul_div_cancel₀ _ ha]
  have hvy : a * v + b = y := by simp [v, mul_div_cancel₀ _ ha]
  have hsH : Metric.triangularRatioDist H x y = Metric.triangularRatioDist openSquare x y := by
    rw [← hux, ← hvy, Complex.triangularRatioDist_affine _ ha b u v,
      Complex.triangularRatioDist_upperHalfPlaneSet (le_of_lt hu) (le_of_lt hv),
      Metric.triangularRatioDist_def, dist_eq_norm, hden,
      show u - v = (x - y) / a by simp only [u, v]; ring, norm_div,
      div_div_div_cancel_right₀ (norm_pos_iff.mpr ha).ne', ← hux, ← hvy]
  have hrho_le := Complex.domainHyperbolicDist_le_of_subset hH_hyp isOpen_openSquare hsub x y
  have htop : Complex.domainHyperbolicDist openSquare x y ≠ ⊤ :=
    (Complex.domainHyperbolicDist_ne_top_iff isHyperbolicOpen_openSquare).mpr
      ⟨hx, (isConnected_openSquare.isPreconnected.connectedComponentIn hx).symm ▸ hy⟩
  have htoReal := ENNReal.toReal_mono htop hrho_le
  rw [← hsH, Complex.triangularRatioDist_eq_tanh_domainHyperbolicDist_affine_upperHalfPlane ha b
    hxH hyH]
  exact Real.tanh_strictMono.monotone (by linarith)

/-- **Hyperbolic lower bound on the open square**: `s_K(x, y) ≤ tanh (ρ_K(x, y) / 2)` for all
`x, y ∈ openSquare`. -/
theorem triangularRatioDist_le_tanh_hyperbolic_openSquare {x y : ℂ}
    (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    Metric.triangularRatioDist openSquare x y ≤
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) := by
  have hsum := triangularBoundarySum_openSquare_eq_min hx hy
  rcases min_cases (min (D1 x y) (D2 x y)) (min (D3 x y) (D4 x y)) with ⟨hm1, _⟩ | ⟨hm1, _⟩
  · rcases min_cases (D1 x y) (D2 x y) with ⟨hm2, _⟩ | ⟨hm2, _⟩
    · refine triangularRatioDist_le_tanh_of_halfPlane one_ne_zero (-I) hx hy ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        exact ⟨z + I, by simpa [UpperHalfPlane.upperHalfPlaneSet] using
          (by linarith [hz.2.1] : 0 < z.im + 1), by ring⟩
      · rw [hsum, hm1, hm2, D1_def, norm_one]
        simp only [div_one, map_sub, map_neg, conj_I]; congr 1; ring
    · refine triangularRatioDist_le_tanh_of_halfPlane (neg_ne_zero.mpr I_ne_zero) (-1) hx hy ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        refine ⟨I * (z + 1), by simpa [UpperHalfPlane.upperHalfPlaneSet] using
          (by linarith [hz.1.1] : 0 < z.re + 1), by
          calc -I * (I * (z + 1)) + -1 = -(I * I) * (z + 1) - 1 := by ring
            _ = z := by rw [I_mul_I]; ring⟩
      · have h1 : (x - (-1)) / (-I) - conj ((y - (-1)) / (-I)) = I * (x + conj y + 2) := by
          have hinv : (-I)⁻¹ = I := by simp [inv_neg]
          simp only [div_eq_mul_inv, hinv, map_mul, map_sub, map_neg, conj_I, map_one]; ring
        rw [h1, norm_mul, norm_I, one_mul, hsum, hm1, hm2, D2_def, norm_neg, norm_I, div_one]
  · rcases min_cases (D3 x y) (D4 x y) with ⟨hm2, _⟩ | ⟨hm2, _⟩
    · refine triangularRatioDist_le_tanh_of_halfPlane (neg_ne_zero.mpr one_ne_zero) I hx hy ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        exact ⟨-z + I,
          by simpa [UpperHalfPlane.upperHalfPlaneSet] using sub_pos.mpr hz.2.2, by ring⟩
      · have h1 : (x - I) / (-1) - conj ((y - I) / (-1)) = -(x - conj y - 2 * I) := by simp; ring
        rw [h1, norm_neg, hsum, hm1, hm2, D3_def, norm_neg, norm_one, div_one]
    · refine triangularRatioDist_le_tanh_of_halfPlane I_ne_zero 1 hx hy ?_ ?_
      · intro z hz; rw [mem_openSquare] at hz
        refine ⟨-I * (z - 1), by simpa [UpperHalfPlane.upperHalfPlaneSet] using sub_pos.mpr hz.1.2,
          by calc I * (-I * (z - 1)) + 1 = -(I * I) * (z - 1) + 1 := by ring
            _ = z := by rw [I_mul_I]; ring⟩
      · have h1 : (x - 1) / I - conj ((y - 1) / I) = -I * (x + conj y - 2) := by
          simp only [div_eq_mul_inv, inv_I, map_mul, map_sub, map_neg, conj_I, map_one]; ring
        rw [h1, norm_mul, norm_neg, norm_I, one_mul, hsum, hm1, hm2, D4_def, div_one]

end Papers.arxiv_2602_04733

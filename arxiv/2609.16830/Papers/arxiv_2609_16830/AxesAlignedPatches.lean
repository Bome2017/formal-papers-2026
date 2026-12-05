module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarthak Sourav Dash, Abhinav Jha,
   "Bilinearity Preserving Algebraic Flux Correction", arXiv:2609.16830,
   https://arxiv.org/abs/2609.16830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16830.Defs
public import Papers.arxiv_2609_16830.BilinearConvexity
public import Papers.arxiv_2609_16830.AfcBjk
public import Papers.arxiv_2609_16830.ExactRepresentation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axis-Aligned 4-Quad and 8-Hex Patches, Graded Grids, and End-to-End BJK(`Q_1`) Integration

Formalization of Section 3.2.2 (`sec:axesaligned`), graded-grid eccentricity formulas (§4.1.1,
§4.4.2), and an end-to-end joint integration theorem for Section 4.2.1 (`u = 10 x y` on an
axis-aligned 4-Quad mesh with BJK(`Q_1`)) of
`Bilinearity_Preserving.tex` (`arXiv:2609.16830`, 2026-09-15).
All results depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `\label{lem:extrema}`: `extrema_q1Space2D_rect`, `extrema_q1Space2D_quad4Nodes`.
* `\label{lem:explicit_weight_2D}` (`\label{alpha_f}`–`\label{alpha_l}`): `quad4Corners`,
  `quad4Nodes`, `quad4Weights`, `quad4Weights_pos`, `quad4Weights_sum`,
  `quad4Weights_liftBilinear2D_sum`, `quad4Weights_unique`, `inf_quad4Weights_eq`.
* `\label{Thm:Explicit_bound}` / `\label{thm:mu4quad}` (`\label{eq:geom_param}`):
  `mu4Quad_bound`, `quad4Nodes_satisfiesBilinearMuBound`, `quad4Nodes_uniform_mu3`.
* 8-Hex lemma & `\label{Rem:3D}` (`\label{eq:3DFormula}`): `hex8Corners`, `hex8Weights`,
  `hex8Weights_unique`, `inf_hex8Weights_eq`, `extrema_q1Space3D_box`,
  `mu8Hex_satisfiesTrilinearMuBound`, `hex8_uniform_mu7`.
* Sharpness example (L1486–1527): `sharpnessPoly`, `sharpnessExample_eq`, `sharpness_mu_optimal`.
* Graded grids (§4.1.1, §4.4.2 L2019–2024): `gradedCoord`,
  `graded_boundary_linearEccentricity`, `graded_boundary_mu`, `graded_corner_mu`,
  `graded_interior_linearEccentricity_lt_half`.
* End-to-end BJK(`Q_1`) test (§4.2.1 `u = 10xy`): `twoByTwoIntegration_theorem`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16830

open scoped InnerProductSpace

/-! ### 1. Extrema of `Q_1` Functions on Axis-Aligned Rectangles and Boxes (`lem:extrema`) -/

section PatchExtrema

private lemma affine_interval_bounds (u v lo hi t : ℝ) (hlo : lo ≤ t) (ht : t ≤ hi) :
    min (u + v * lo) (u + v * hi) ≤ u + v * t ∧
      u + v * t ≤ max (u + v * lo) (u + v * hi) := by
  rcases le_total 0 v with hv | hv
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- Closed axis-aligned rectangle `[-c, a] × [-d, b]` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectPatch2D (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-c) a ∧ x 1 ∈ Set.Icc (-d) b}

/-- Definitional unfolding of `rectPatch2D`. -/
theorem rectPatch2D_def (a b c d : ℝ) :
    rectPatch2D a b c d =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-c) a ∧ x 1 ∈ Set.Icc (-d) b} := by rfl

@[simp, grind =]
theorem mem_rectPatch2D_iff {a b c d : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectPatch2D a b c d ↔ x 0 ∈ Set.Icc (-c) a ∧ x 1 ∈ Set.Icc (-d) b := by rfl

/-- Four corner vertices `V₁ = (a, b)`, `V₂ = (-c, b)`, `V₃ = (-c, -d)`, `V₄ = (a, -d)` of an
axis-aligned 4-Quad patch around the origin. -/
def quad4Corners (a b c d : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![-c, b],
    WithLp.toLp 2 ![-c, -d], WithLp.toLp 2 ![a, -d]]

/-- Definitional unfolding of `quad4Corners`. -/
theorem quad4Corners_def (a b c d : ℝ) :
    quad4Corners a b c d =
      ![WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![-c, b],
        WithLp.toLp 2 ![-c, -d], WithLp.toLp 2 ![a, -d]] := by rfl

/-- All 8 surrounding nodes of the 4-Quad patch (`V₁..V₄` followed by `(a, 0), (0, b), (-c, 0),
(0, -d)`). -/
def quad4Nodes (a b c d : ℝ) : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![-c, b],
    WithLp.toLp 2 ![-c, -d], WithLp.toLp 2 ![a, -d],
    WithLp.toLp 2 ![a, 0], WithLp.toLp 2 ![0, b],
    WithLp.toLp 2 ![-c, 0], WithLp.toLp 2 ![0, -d]]

/-- Definitional unfolding of `quad4Nodes`. -/
theorem quad4Nodes_def (a b c d : ℝ) :
    quad4Nodes a b c d =
      ![WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![-c, b],
        WithLp.toLp 2 ![-c, -d], WithLp.toLp 2 ![a, -d],
        WithLp.toLp 2 ![a, 0], WithLp.toLp 2 ![0, b],
        WithLp.toLp 2 ![-c, 0], WithLp.toLp 2 ![0, -d]] := by rfl

@[simp]
theorem quad4Nodes_castAdd (a b c d : ℝ) (k : Fin 4) :
    quad4Nodes a b c d (Fin.castAdd 4 k) = quad4Corners a b c d k := by
  rw [quad4Nodes_def, quad4Corners_def]; fin_cases k <;> rfl

theorem quad4Corners_mem_rectPatch2D {a b c d : ℝ} (hac : -c ≤ a) (hbd : -d ≤ b)
    (k : Fin 4) : quad4Corners a b c d k ∈ rectPatch2D a b c d := by
  rw [mem_rectPatch2D_iff, quad4Corners_def]
  fin_cases k <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

theorem quad4Nodes_mem_rectPatch2D {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (j : Fin 8) : quad4Nodes a b c d j ∈ rectPatch2D a b c d := by
  rw [mem_rectPatch2D_iff, quad4Nodes_def]
  fin_cases j <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

/-- **Lemma (`lem:extrema`, 2D)**: for any `p ∈ q1Space2D` on `[-c, a] × [-d, b]`, every value
`p x` lies between the corner minimum and corner maximum, and both extrema are attained at one of
`V₁..V₄`. -/
theorem extrema_q1Space2D_rect {a b c d : ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ q1Space2D) :
    (∀ x ∈ rectPatch2D a b c d,
      patchMin Finset.univ Finset.univ_nonempty (fun k ↦ p (quad4Corners a b c d k)) ≤ p x ∧
        p x ≤
          patchMax Finset.univ Finset.univ_nonempty (fun k ↦ p (quad4Corners a b c d k))) ∧
      (∃ k : Fin 4,
        p (quad4Corners a b c d k) =
          patchMin Finset.univ Finset.univ_nonempty (fun j ↦ p (quad4Corners a b c d j))) ∧
      (∃ k : Fin 4,
        p (quad4Corners a b c d k) =
          patchMax Finset.univ Finset.univ_nonempty (fun j ↦ p (quad4Corners a b c d j))) := by
  obtain ⟨α, β, γ, δ, hpeq⟩ := mem_q1Space2D_iff.mp hp
  let m := patchMin Finset.univ Finset.univ_nonempty (fun k ↦ p (quad4Corners a b c d k))
  let M := patchMax Finset.univ Finset.univ_nonempty (fun k ↦ p (quad4Corners a b c d k))
  have hm : ∀ k : Fin 4, m ≤ p (quad4Corners a b c d k) := fun k ↦
    patchMin_le_apply Finset.univ_nonempty _ (Finset.mem_univ k)
  have hM : ∀ k : Fin 4, p (quad4Corners a b c d k) ≤ M := fun k ↦
    apply_le_patchMax Finset.univ_nonempty (fun j ↦ p (quad4Corners a b c d j))
      (Finset.mem_univ k)
  have hedge : ∀ (sx : Bool) {y : ℝ}, y ∈ Set.Icc (-d) b →
      m ≤ p (WithLp.toLp 2 ![if sx then a else -c, y]) ∧
        p (WithLp.toLp 2 ![if sx then a else -c, y]) ≤ M := by
    intro sx y hy
    let x₀ := if sx then a else -c
    have hlin : ∀ t : ℝ, p (WithLp.toLp 2 ![x₀, t]) =
        (α + β * x₀) + (γ + δ * x₀) * t := fun t ↦ by rw [hpeq]; simp; ring
    have hb := affine_interval_bounds (α + β * x₀) (γ + δ * x₀) (-d) b y hy.1 hy.2
    rw [← hlin y, ← hlin (-d), ← hlin b] at hb
    cases sx
    · have h2 : quad4Corners a b c d 2 = WithLp.toLp 2 ![-c, -d] := rfl
      have h1 : quad4Corners a b c d 1 = WithLp.toLp 2 ![-c, b] := rfl
      exact ⟨(le_min (h2 ▸ hm 2) (h1 ▸ hm 1)).trans hb.1,
        hb.2.trans (max_le (h2 ▸ hM 2) (h1 ▸ hM 1))⟩
    · have h3 : quad4Corners a b c d 3 = WithLp.toLp 2 ![a, -d] := rfl
      have h0 : quad4Corners a b c d 0 = WithLp.toLp 2 ![a, b] := rfl
      exact ⟨(le_min (h3 ▸ hm 3) (h0 ▸ hm 0)).trans hb.1,
        hb.2.trans (max_le (h3 ▸ hM 3) (h0 ▸ hM 0))⟩
  have hbound : ∀ x ∈ rectPatch2D a b c d, m ≤ p x ∧ p x ≤ M := by
    intro x hx; rw [mem_rectPatch2D_iff] at hx
    have hx_eq : p x = (α + γ * x 1) + (β + δ * x 1) * x 0 := by rw [hpeq x]; ring
    have hxc : p (WithLp.toLp 2 ![-c, x 1]) = (α + γ * x 1) + (β + δ * x 1) * (-c) := by
      rw [hpeq]; simp; ring
    have hxa : p (WithLp.toLp 2 ![a, x 1]) = (α + γ * x 1) + (β + δ * x 1) * a := by
      rw [hpeq]; simp; ring
    have hb1 := affine_interval_bounds (α + γ * x 1) (β + δ * x 1) (-c) a (x 0) hx.1.1 hx.1.2
    rw [← hx_eq, ← hxc, ← hxa] at hb1
    exact ⟨(le_min (hedge false hx.2).1 (hedge true hx.2).1).trans hb1.1,
      hb1.2.trans (max_le (hedge false hx.2).2 (hedge true hx.2).2)⟩
  obtain ⟨kmin, _, hmin⟩ :=
    exists_mem_eq_patchMin Finset.univ_nonempty (fun j ↦ p (quad4Corners a b c d j))
  obtain ⟨kmax, _, hmax⟩ :=
    exists_mem_eq_patchMax Finset.univ_nonempty (fun j ↦ p (quad4Corners a b c d j))
  exact ⟨hbound, ⟨kmin, hmin⟩, ⟨kmax, hmax⟩⟩

/-- On a 4-Quad patch `(0 ≤ a, b, c, d)` shifted by `x₀`, both the patch minimum and patch maximum
of `p ∈ q1Space2D` over the 8 surrounding nodes `quad4Nodes` are attained at one of the 4 corner
nodes `Fin.castAdd 4 k`. -/
theorem extrema_q1Space2D_quad4Nodes {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (x₀ : EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ q1Space2D) :
    (∃ k : Fin 4,
      p (x₀ + quad4Nodes a b c d (Fin.castAdd 4 k)) =
        patchMin Finset.univ Finset.univ_nonempty
          (fun j ↦ p (x₀ + quad4Nodes a b c d j))) ∧
      (∃ k : Fin 4,
        p (x₀ + quad4Nodes a b c d (Fin.castAdd 4 k)) =
          patchMax Finset.univ Finset.univ_nonempty
            (fun j ↦ p (x₀ + quad4Nodes a b c d j))) := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p (x₀ + z)
  have hq_mem : q ∈ q1Space2D := by
    obtain ⟨α, β, γ, δ, hpeq⟩ := mem_q1Space2D_iff.mp hp
    rw [mem_q1Space2D_iff]
    refine ⟨α + β * x₀ 0 + γ * x₀ 1 + δ * (x₀ 0 * x₀ 1),
      β + δ * x₀ 1, γ + δ * x₀ 0, δ, fun z ↦ ?_⟩
    dsimp [q]; rw [hpeq (x₀ + z)]; simp only [PiLp.add_apply]; ring
  have hrect := (extrema_q1Space2D_rect (a := a) (b := b) (c := c) (d := d) hq_mem).1
  have hmin_eq :
      patchMin Finset.univ Finset.univ_nonempty (fun j ↦ p (x₀ + quad4Nodes a b c d j)) =
        patchMin Finset.univ Finset.univ_nonempty (fun k ↦ q (quad4Corners a b c d k)) := by
    apply le_antisymm
    · rw [le_patchMin_iff]; intro k _
      simpa [q] using patchMin_le_apply Finset.univ_nonempty
        (fun j ↦ p (x₀ + quad4Nodes a b c d j)) (Finset.mem_univ (Fin.castAdd 4 k))
    · rw [le_patchMin_iff]; intro j _
      exact (hrect (quad4Nodes a b c d j) (quad4Nodes_mem_rectPatch2D ha hb hc hd j)).1
  have hmax_eq :
      patchMax Finset.univ Finset.univ_nonempty (fun j ↦ p (x₀ + quad4Nodes a b c d j)) =
        patchMax Finset.univ Finset.univ_nonempty (fun k ↦ q (quad4Corners a b c d k)) := by
    apply le_antisymm
    · rw [patchMax_le_iff]; intro j _
      exact (hrect (quad4Nodes a b c d j) (quad4Nodes_mem_rectPatch2D ha hb hc hd j)).2
    · rw [patchMax_le_iff]; intro k _
      simpa [q] using apply_le_patchMax Finset.univ_nonempty
        (fun j ↦ p (x₀ + quad4Nodes a b c d j)) (Finset.mem_univ (Fin.castAdd 4 k))
  obtain ⟨kmin, hkmin⟩ :=
    exists_mem_eq_patchMin Finset.univ_nonempty (fun k ↦ q (quad4Corners a b c d k))
  obtain ⟨kmax, hkmax⟩ :=
    exists_mem_eq_patchMax Finset.univ_nonempty (fun k ↦ q (quad4Corners a b c d k))
  exact ⟨⟨kmin, by simpa [q, hmin_eq] using hkmin⟩, ⟨kmax, by simpa [q, hmax_eq] using hkmax⟩⟩

/-- Closed axis-aligned parallelepiped `[-c, a] × [-d, b] × [-f, e]` in `ℝ^3`. -/
def boxPatch3D (a b c d e f : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Icc (-c) a ∧ x 1 ∈ Set.Icc (-d) b ∧ x 2 ∈ Set.Icc (-f) e}

/-- Definitional unfolding of `boxPatch3D`. -/
theorem boxPatch3D_def (a b c d e f : ℝ) :
    boxPatch3D a b c d e f =
      {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Set.Icc (-c) a ∧ x 1 ∈ Set.Icc (-d) b ∧ x 2 ∈ Set.Icc (-f) e} := by rfl

@[simp, grind =]
theorem mem_boxPatch3D_iff {a b c d e f : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ boxPatch3D a b c d e f ↔
      x 0 ∈ Set.Icc (-c) a ∧ x 1 ∈ Set.Icc (-d) b ∧ x 2 ∈ Set.Icc (-f) e := by rfl

/-- Eight corner vertices of the axis-aligned parallelepiped `[-c, a] × [-d, b] × [-f, e]`. -/
def hex8Corners (a b c d e f : ℝ) : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![a, b, e], WithLp.toLp 2 ![-c, b, e],
    WithLp.toLp 2 ![-c, -d, e], WithLp.toLp 2 ![a, -d, e],
    WithLp.toLp 2 ![a, b, -f], WithLp.toLp 2 ![-c, b, -f],
    WithLp.toLp 2 ![-c, -d, -f], WithLp.toLp 2 ![a, -d, -f]]

/-- Definitional unfolding of `hex8Corners`. -/
theorem hex8Corners_def (a b c d e f : ℝ) :
    hex8Corners a b c d e f =
      ![WithLp.toLp 2 ![a, b, e], WithLp.toLp 2 ![-c, b, e],
        WithLp.toLp 2 ![-c, -d, e], WithLp.toLp 2 ![a, -d, e],
        WithLp.toLp 2 ![a, b, -f], WithLp.toLp 2 ![-c, b, -f],
        WithLp.toLp 2 ![-c, -d, -f], WithLp.toLp 2 ![a, -d, -f]] := by rfl

theorem hex8Corners_mem_boxPatch3D {a b c d e f : ℝ} (hac : -c ≤ a) (hbd : -d ≤ b)
    (hfe : -f ≤ e) (k : Fin 8) : hex8Corners a b c d e f k ∈ boxPatch3D a b c d e f := by
  rw [mem_boxPatch3D_iff, hex8Corners_def]
  fin_cases k <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

/-- **Lemma (`lem:extrema_3D`)**: for any `p ∈ q1Space3D` on `[-c, a] × [-d, b] × [-f, e]`, every
value `p x` lies between the minimum and maximum over `hex8Corners a b c d e f`, and both extrema
are attained at corners. -/
theorem extrema_q1Space3D_box {a b c d e f : ℝ} {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : p ∈ q1Space3D) :
    (∀ x ∈ boxPatch3D a b c d e f,
      patchMin Finset.univ Finset.univ_nonempty (fun k ↦ p (hex8Corners a b c d e f k)) ≤ p x ∧
        p x ≤
          patchMax Finset.univ Finset.univ_nonempty (fun k ↦ p (hex8Corners a b c d e f k))) ∧
      (∃ k : Fin 8,
        p (hex8Corners a b c d e f k) =
          patchMin Finset.univ Finset.univ_nonempty (fun j ↦ p (hex8Corners a b c d e f j))) ∧
      (∃ k : Fin 8,
        p (hex8Corners a b c d e f k) =
          patchMax Finset.univ Finset.univ_nonempty (fun j ↦ p (hex8Corners a b c d e f j))) := by
  obtain ⟨α, bx, by_, bz, cxy, cxz, cyz, dxyz, hpeq⟩ := mem_q1Space3D_iff.mp hp
  let m := patchMin Finset.univ Finset.univ_nonempty (fun k ↦ p (hex8Corners a b c d e f k))
  let M := patchMax Finset.univ Finset.univ_nonempty (fun k ↦ p (hex8Corners a b c d e f k))
  let cPt (sx sy sz : Bool) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![if sx then a else -c, if sy then b else -d, if sz then e else -f]
  have hcPt : ∀ sx sy sz : Bool, m ≤ p (cPt sx sy sz) ∧ p (cPt sx sy sz) ≤ M := by
    intro sx sy sz
    obtain ⟨k, hk⟩ : ∃ k : Fin 8, hex8Corners a b c d e f k = cPt sx sy sz := by
      cases sx <;> cases sy <;> cases sz <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
    rw [← hk]
    exact ⟨patchMin_le_apply Finset.univ_nonempty _ (Finset.mem_univ k),
      apply_le_patchMax Finset.univ_nonempty (fun j ↦ p (hex8Corners a b c d e f j))
        (Finset.mem_univ k)⟩
  have hz_edge : ∀ (sx sy : Bool) (z : ℝ), z ∈ Set.Icc (-f) e →
      m ≤ p (WithLp.toLp 2 ![if sx then a else -c, if sy then b else -d, z]) ∧
        p (WithLp.toLp 2 ![if sx then a else -c, if sy then b else -d, z]) ≤ M := by
    intro sx sy z hz
    let x₀ := if sx then a else -c
    let y₀ := if sy then b else -d
    have hlin : ∀ t : ℝ, p (WithLp.toLp 2 ![x₀, y₀, t]) =
        (α + bx * x₀ + by_ * y₀ + cxy * (x₀ * y₀)) +
          (bz + cxz * x₀ + cyz * y₀ + dxyz * (x₀ * y₀)) * t := fun t ↦ by
      rw [hpeq]; simp [q1Poly3D_apply]; ring
    have hb := affine_interval_bounds (α + bx * x₀ + by_ * y₀ + cxy * (x₀ * y₀))
      (bz + cxz * x₀ + cyz * y₀ + dxyz * (x₀ * y₀)) (-f) e z hz.1 hz.2
    rw [← hlin z, ← hlin (-f), ← hlin e] at hb
    exact ⟨(le_min (hcPt sx sy false).1 (hcPt sx sy true).1).trans hb.1,
      hb.2.trans (max_le (hcPt sx sy false).2 (hcPt sx sy true).2)⟩
  have hy_face : ∀ (sx : Bool) (y z : ℝ), y ∈ Set.Icc (-d) b → z ∈ Set.Icc (-f) e →
      m ≤ p (WithLp.toLp 2 ![if sx then a else -c, y, z]) ∧
        p (WithLp.toLp 2 ![if sx then a else -c, y, z]) ≤ M := by
    intro sx y z hy hz
    let x₀ := if sx then a else -c
    have hlin : ∀ t : ℝ, p (WithLp.toLp 2 ![x₀, t, z]) =
        (α + bx * x₀ + bz * z + cxz * (x₀ * z)) +
          (by_ + cxy * x₀ + cyz * z + dxyz * (x₀ * z)) * t := fun t ↦ by
      rw [hpeq]; simp [q1Poly3D_apply]; ring
    have hb := affine_interval_bounds (α + bx * x₀ + bz * z + cxz * (x₀ * z))
      (by_ + cxy * x₀ + cyz * z + dxyz * (x₀ * z)) (-d) b y hy.1 hy.2
    rw [← hlin y, ← hlin (-d), ← hlin b] at hb
    exact ⟨(le_min (hz_edge sx false z hz).1 (hz_edge sx true z hz).1).trans hb.1,
      hb.2.trans (max_le (hz_edge sx false z hz).2 (hz_edge sx true z hz).2)⟩
  have hbound : ∀ x ∈ boxPatch3D a b c d e f, m ≤ p x ∧ p x ≤ M := by
    intro x hx; rw [mem_boxPatch3D_iff] at hx
    have hlin : ∀ s : ℝ, p (WithLp.toLp 2 ![s, x 1, x 2]) =
        (α + by_ * x 1 + bz * x 2 + cyz * (x 1 * x 2)) +
          (bx + cxy * x 1 + cxz * x 2 + dxyz * (x 1 * x 2)) * s := fun s ↦ by
      rw [hpeq]; simp [q1Poly3D_apply]; ring
    have hb := affine_interval_bounds (α + by_ * x 1 + bz * x 2 + cyz * (x 1 * x 2))
      (bx + cxy * x 1 + cxz * x 2 + dxyz * (x 1 * x 2)) (-c) a (x 0) hx.1.1 hx.1.2
    rw [← hlin (x 0), ← hlin (-c), ← hlin a] at hb
    rw [show x = WithLp.toLp 2 ![x 0, x 1, x 2] by ext i; fin_cases i <;> rfl]
    exact ⟨(le_min (hy_face false (x 1) (x 2) hx.2.1 hx.2.2).1
        (hy_face true (x 1) (x 2) hx.2.1 hx.2.2).1).trans hb.1,
      hb.2.trans (max_le (hy_face false (x 1) (x 2) hx.2.1 hx.2.2).2
        (hy_face true (x 1) (x 2) hx.2.1 hx.2.2).2)⟩
  obtain ⟨kmin, _, hmin⟩ :=
    exists_mem_eq_patchMin Finset.univ_nonempty (fun j ↦ p (hex8Corners a b c d e f j))
  obtain ⟨kmax, _, hmax⟩ :=
    exists_mem_eq_patchMax Finset.univ_nonempty (fun j ↦ p (hex8Corners a b c d e f j))
  exact ⟨hbound, ⟨kmin, hmin⟩, ⟨kmax, hmax⟩⟩

end PatchExtrema

/-! ### 2. 2D Explicit Weights (`lem:explicit_weight_2D`) and `Thm:Explicit_bound` -/

section ExplicitBound2D

/-- Barycentric corner weights `α₁..α₄` (`alpha_f`–`alpha_l`) for a 4-Quad patch around the
origin with half-widths `a, b, c, d`. -/
def quad4Weights (a b c d : ℝ) : Fin 4 → ℝ :=
  ![c * d / ((a + c) * (b + d)), a * d / ((a + c) * (b + d)),
    a * b / ((a + c) * (b + d)), c * b / ((a + c) * (b + d))]

/-- Definitional unfolding of `quad4Weights`. -/
theorem quad4Weights_def (a b c d : ℝ) :
    quad4Weights a b c d =
      ![c * d / ((a + c) * (b + d)), a * d / ((a + c) * (b + d)),
        a * b / ((a + c) * (b + d)), c * b / ((a + c) * (b + d))] := by rfl

theorem quad4Weights_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (k : Fin 4) : 0 < quad4Weights a b c d k := by
  rw [quad4Weights_def]; fin_cases k <;> dsimp <;> positivity

theorem quad4Weights_sum {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∑ k : Fin 4, quad4Weights a b c d k = 1 := by
  have hac : a + c ≠ 0 := by linarith
  have hbd : b + d ≠ 0 := by linarith
  rw [quad4Weights_def, Fin.sum_univ_four]; dsimp; field_simp; ring

theorem quad4Weights_liftBilinear2D_sum {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    ∑ k : Fin 4, quad4Weights a b c d k • liftBilinear2D 0 (quad4Corners a b c d k) = 0 := by
  have hac : a + c ≠ 0 := by linarith
  have hbd : b + d ≠ 0 := by linarith
  rw [Fin.sum_univ_four, quad4Weights_def, quad4Corners_def]
  ext i
  fin_cases i <;>
    · simp [liftBilinear2D_apply_zero, liftBilinear2D_apply_one, liftBilinear2D_apply_two]
      field_simp; ring

/-- **Uniqueness in `lem:explicit_weight_2D`**: `quad4Weights a b c d` are the unique affine
weights of `0 ∈ ℝ^3` on the lifted corners `quad4Corners a b c d`. -/
theorem quad4Weights_unique {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {β : Fin 4 → ℝ} (hβ1 : ∑ k : Fin 4, β k = 1)
    (hβ0 : ∑ k : Fin 4, β k • liftBilinear2D 0 (quad4Corners a b c d k) = 0) :
    β = quad4Weights a b c d := by
  have hac : a + c ≠ 0 := by linarith
  have hbd : b + d ≠ 0 := by linarith
  have hden : (a + c) * (b + d) ≠ 0 := mul_ne_zero hac hbd
  have e0 : β 0 + β 1 + β 2 + β 3 = 1 := by simpa [Fin.sum_univ_four] using hβ1
  have hc0 := congrFun (congrArg WithLp.ofLp hβ0) 0
  have hc1 := congrFun (congrArg WithLp.ofLp hβ0) 1
  have hc2 := congrFun (congrArg WithLp.ofLp hβ0) 2
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    liftBilinear2D_apply_zero, liftBilinear2D_apply_one, liftBilinear2D_apply_two,
    PiLp.zero_apply, sub_zero, quad4Corners_def] at hc0 hc1 hc2
  dsimp at hc0 hc1 hc2
  have e1 : a * β 0 - c * β 1 - c * β 2 + a * β 3 = 0 := by linarith
  have e2 : b * β 0 + b * β 1 - d * β 2 - d * β 3 = 0 := by linarith
  have e3 : a * b * β 0 - c * b * β 1 + c * d * β 2 - a * d * β 3 = 0 := by linarith
  ext k; rw [quad4Weights_def]; fin_cases k <;> dsimp <;> rw [eq_div_iff hden]
  · linear_combination (c * d) * e0 + d * e1 + c * e2 + e3
  · linear_combination (a * d) * e0 - d * e1 + a * e2 - e3
  · linear_combination (a * b) * e0 - b * e1 - a * e2 + e3
  · linear_combination (c * b) * e0 + b * e1 - c * e2 - e3

/-- Minimum weight identity: `min_k (quad4Weights a b c d k) = R_x * R_y`. -/
theorem inf_quad4Weights_eq {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty (quad4Weights a b c d) =
      linearEccentricity a c * linearEccentricity b d := by
  rw [linearEccentricity_def, linearEccentricity_def, div_mul_div_comm]
  have hden : 0 < (a + c) * (b + d) := mul_pos (add_pos ha hc) (add_pos hb hd)
  apply le_antisymm
  · rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
    · exact (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))).trans
        (by rw [min_eq_left hac, min_eq_left hbd, quad4Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))).trans
        (by rw [min_eq_left hac, min_eq_right hdb, quad4Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (3 : Fin 4))).trans
        (by rw [min_eq_right hca, min_eq_left hbd, quad4Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans
        (by rw [min_eq_right hca, min_eq_right hdb, quad4Weights_def]; simp)
  · rw [Finset.le_inf'_iff]; intro k _
    have hmy_nn : 0 ≤ min b d := le_min hb.le hd.le
    rw [quad4Weights_def]
    fin_cases k <;> dsimp <;>
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ hmy_nn (by positivity)) hden.le <;>
      first | exact min_le_left _ _ | exact min_le_right _ _

private lemma liftBilinear2D_add_left (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    liftBilinear2D x₀ (x₀ + y) = liftBilinear2D 0 y := by
  ext i; fin_cases i <;> simp [liftBilinear2D_apply_zero, liftBilinear2D_apply_one,
    liftBilinear2D_apply_two]

/-- **Theorem (`Thm:Explicit_bound` / `thm:mu4quad`, `eq:geom_param`)**:
on a shifted 4-Quad patch `(x₀ + quad4Nodes a b c d ·)` with `0 < a, b, c, d`, the explicit
parameter `μ = 1 / (R_x * R_y) - 1` satisfies `SatisfiesBilinearMuBound` and is strictly
positive, and the patch is strictly bilinearly convex and `Q_1`-spanning (hence satisfies
`SatisfiesStrictBMP`). -/
theorem quad4Nodes_satisfiesBilinearMuBound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let x : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun j ↦ x₀ + quad4Nodes a b c d j
    let μ : ℝ := 1 / (linearEccentricity a c * linearEccentricity b d) - 1
    0 < μ ∧ SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty x x₀ μ := by
  intro x μ
  let α : Fin 8 → ℝ := fun j ↦ if h : j.1 < 4 then quad4Weights a b c d ⟨j.1, h⟩ else 0
  let T : Finset (Fin 8) := {0, 1, 2, 3}
  have hT : T.Nonempty := by simp [T]
  have hT_mem : ∀ j : Fin 8, j ∈ T ↔ j ∈ (Finset.univ : Finset (Fin 8)) ∧ 0 < α j := fun j ↦ by
    fin_cases j <;> simp [T, α, quad4Weights_pos ha hb hc hd]
  have hα_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 8)), 0 ≤ α j := fun j _ ↦ by
    fin_cases j <;> simp [α, (quad4Weights_pos ha hb hc hd _).le]
  have hα_sum : ∑ j : Fin 8, α j = 1 := by
    rw [Fin.sum_univ_eight]
    simpa [α, Fin.sum_univ_four] using quad4Weights_sum ha hb hc hd
  have hα_zero : ∑ j : Fin 8, α j • liftBilinear2D x₀ (x j) = 0 := by
    have h4 : ∑ k : Fin 4, quad4Weights a b c d k •
        liftBilinear2D x₀ (x (Fin.castAdd 4 k)) = 0 := by
      simpa [x, quad4Nodes_castAdd, liftBilinear2D_add_left] using
        quad4Weights_liftBilinear2D_sum ha hb hc hd
    rw [Fin.sum_univ_eight]; simpa [α, Fin.sum_univ_four] using h4
  have hmin : ∀ p ∈ q1Space2D,
      ∃ k ∈ T, p (x k) = patchMin Finset.univ Finset.univ_nonempty (fun j ↦ p (x j)) := by
    intro p hp
    obtain ⟨k, hk⟩ := (extrema_q1Space2D_quad4Nodes ha.le hb.le hc.le hd.le x₀ hp).1
    exact ⟨Fin.castAdd 4 k, by fin_cases k <;> simp [T], hk⟩
  have hinf_eq : T.inf' hT α = linearEccentricity a c * linearEccentricity b d := by
    rw [← inf_quad4Weights_eq ha hb hc hd]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro k _
      exact (Finset.inf'_le α (by fin_cases k <;> decide : Fin.castAdd 4 k ∈ T)).trans_eq
        (by fin_cases k <;> rfl)
    · rw [Finset.le_inf'_iff]; intro j hj
      have hj4 : j.1 < 4 := by fin_cases j <;> simp_all [T]
      exact (Finset.inf'_le (quad4Weights a b c d) (Finset.mem_univ ⟨j.1, hj4⟩)).trans_eq
        (by simp [α, hj4])
  obtain ⟨_, hmu⟩ := mu_bound_of_bilinearlyConvex_of_min_in_support Finset.univ_nonempty hT
    hα_nonneg hα_sum hα_zero hT_mem hmin
  rw [hinf_eq] at hmu
  have hprod_pos : 0 < linearEccentricity a c * linearEccentricity b d :=
    mul_pos (linearEccentricity_pos ha hc) (linearEccentricity_pos hb hd)
  have hprod_le : linearEccentricity a c * linearEccentricity b d ≤ 1 / 4 := by
    nlinarith [linearEccentricity_pos ha hc, linearEccentricity_pos hb hd,
      linearEccentricity_le_half ha hc, linearEccentricity_le_half hb hd]
  exact ⟨by dsimp [μ]; rw [sub_pos, lt_div_iff₀ hprod_pos]; linarith, hmu⟩

/-- Explicit inequality form of `Thm:Explicit_bound` (`eq:geom_param`) on a shifted 4-Quad
patch. -/
theorem mu4Quad_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ q1Space2D) :
    let x : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun j ↦ x₀ + quad4Nodes a b c d j
    p x₀ - patchMin Finset.univ Finset.univ_nonempty (fun j ↦ p (x j)) ≤
      (1 / (linearEccentricity a c * linearEccentricity b d) - 1) *
        (patchMax Finset.univ Finset.univ_nonempty (fun j ↦ p (x j)) - p x₀) := by
  intro x
  have hbound := (quad4Nodes_satisfiesBilinearMuBound ha hb hc hd x₀).2
  have hle_max : ∀ q ∈ q1Space2D,
      q x₀ ≤ patchMax Finset.univ Finset.univ_nonempty (fun j ↦ q (x j)) := by
    intro q hq; by_contra hlt; push Not at hlt
    have hq_bound := (satisfiesBilinearMuBound_def _ _ _ _ _).mp hbound q hq
    have hmin_lt : patchMin Finset.univ Finset.univ_nonempty (fun j ↦ q (x j)) < q x₀ :=
      (patchMin_le_patchMax Finset.univ_nonempty _).trans_lt hlt
    rw [max_eq_left hlt.le, min_eq_right hmin_lt.le, sub_self, mul_zero] at hq_bound; linarith
  have hmax_p := hle_max p hp
  have hmin_p : patchMin Finset.univ Finset.univ_nonempty (fun j ↦ p (x j)) ≤ p x₀ := by
    have hneg : -p x₀ ≤ patchMax Finset.univ Finset.univ_nonempty (fun j ↦ -p (x j)) :=
      hle_max (-p) (Submodule.neg_mem q1Space2D hp)
    rw [patchMax_neg] at hneg; linarith
  have hp_bound := (satisfiesBilinearMuBound_def _ _ _ _ _).mp hbound p hp
  rwa [min_eq_right hmin_p, max_eq_right hmax_p] at hp_bound

/-- Uniform 4-Quad patch corollary: when `a = c` and `b = d`, `R_x = R_y = 1 / 2` and `μ = 3`
satisfies `SatisfiesBilinearMuBound`. -/
theorem quad4Nodes_uniform_mu3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty
      (fun j ↦ x₀ + quad4Nodes a b a b j) x₀ 3 := by
  have h := (quad4Nodes_satisfiesBilinearMuBound ha hb ha hb x₀).2
  rwa [linearEccentricity_self ha, linearEccentricity_self hb,
    show (1 : ℝ) / ((1 / 2) * (1 / 2)) - 1 = 3 by norm_num] at h

/-- Every shifted 4-Quad patch `(0 < a, b, c, d)` is strictly bilinearly convex, `Q_1`-spanning,
and satisfies `SatisfiesStrictBMP`. -/
theorem quad4Nodes_strictlyBilinearlyConvex_and_strictBMP {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let x : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun j ↦ x₀ + quad4Nodes a b c d j
    IsStrictlyBilinearlyConvex Finset.univ x x₀ ∧
      IsQ1Spanning Finset.univ x x₀ ∧
      SatisfiesStrictBMP Finset.univ Finset.univ_nonempty x x₀ := by
  intro x
  obtain ⟨hμ_pos, hmu⟩ := quad4Nodes_satisfiesBilinearMuBound ha hb hc hd x₀
  have hsbc : IsStrictlyBilinearlyConvex Finset.univ x x₀ :=
    (exists_mu_iff_isStrictlyBilinearlyConvex Finset.univ_nonempty).mp ⟨_, hμ_pos, hmu⟩
  have hspan : IsQ1Spanning Finset.univ x x₀ := by
    rw [isQ1Spanning_iff_forall_q1]; intro p hp hconst
    obtain ⟨b₀, c₀, d₀, hcent⟩ := exists_coeff_of_mem_q1Space2D_centered hp x₀
    have h4' := hcent (x 4); have h5' := hcent (x 5); have h0' := hcent (x 0)
    rw [hconst 4 (Finset.mem_univ _)] at h4'; rw [hconst 5 (Finset.mem_univ _)] at h5'
    rw [hconst 0 (Finset.mem_univ _)] at h0'
    simp only [x, quad4Nodes_def, PiLp.add_apply, add_sub_cancel_left] at h4' h5' h0'
    dsimp at h4' h5' h0'
    have hb0 : b₀ = 0 := (mul_eq_zero.mp (by linarith : b₀ * a = 0)).resolve_right ha.ne'
    have hc0 : c₀ = 0 := (mul_eq_zero.mp (by linarith : c₀ * b = 0)).resolve_right hb.ne'
    have hd0 : d₀ = 0 :=
      (mul_eq_zero.mp (by rw [hb0, hc0] at h0'; linarith : d₀ * (a * b) = 0)).resolve_right
        (mul_pos ha hb).ne'
    exact (q1Space2D_const_iff_of_centered hcent).mpr ⟨hb0, hc0, hd0⟩
  exact ⟨hsbc, hspan, (satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_and_isQ1Spanning
    Finset.univ_nonempty).mpr ⟨hsbc, hspan⟩⟩

end ExplicitBound2D

/-! ### 3. 3D 8-Hex Lemma and `Rem:3D` (`eq:3DFormula`) -/

section ExplicitBound3D

/-- Volume-ratio weights for the 8 corners `hex8Corners a b c d e f` in `ℝ^7`. -/
def hex8Weights (a b c d e f : ℝ) : Fin 8 → ℝ :=
  ![c * d * f / ((a + c) * (b + d) * (e + f)), a * d * f / ((a + c) * (b + d) * (e + f)),
    a * b * f / ((a + c) * (b + d) * (e + f)), c * b * f / ((a + c) * (b + d) * (e + f)),
    c * d * e / ((a + c) * (b + d) * (e + f)), a * d * e / ((a + c) * (b + d) * (e + f)),
    a * b * e / ((a + c) * (b + d) * (e + f)), c * b * e / ((a + c) * (b + d) * (e + f))]

/-- Definitional unfolding of `hex8Weights`. -/
theorem hex8Weights_def (a b c d e f : ℝ) :
    hex8Weights a b c d e f =
      ![c * d * f / ((a + c) * (b + d) * (e + f)), a * d * f / ((a + c) * (b + d) * (e + f)),
        a * b * f / ((a + c) * (b + d) * (e + f)), c * b * f / ((a + c) * (b + d) * (e + f)),
        c * d * e / ((a + c) * (b + d) * (e + f)), a * d * e / ((a + c) * (b + d) * (e + f)),
        a * b * e / ((a + c) * (b + d) * (e + f)),
        c * b * e / ((a + c) * (b + d) * (e + f))] := by rfl

theorem hex8Weights_pos {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (k : Fin 8) :
    0 < hex8Weights a b c d e f k := by
  rw [hex8Weights_def]; fin_cases k <;> dsimp <;> positivity

theorem hex8Weights_sum {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∑ k : Fin 8, hex8Weights a b c d e f k = 1 := by
  have hac : a + c ≠ 0 := by linarith
  have hbd : b + d ≠ 0 := by linarith
  have hef : e + f ≠ 0 := by linarith
  rw [Fin.sum_univ_eight, hex8Weights_def]; dsimp; field_simp; ring

theorem hex8Weights_liftTrilinear3D_sum {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∑ k : Fin 8,
      hex8Weights a b c d e f k • liftTrilinear3D 0 (hex8Corners a b c d e f k) = 0 := by
  have hac : a + c ≠ 0 := by linarith
  have hbd : b + d ≠ 0 := by linarith
  have hef : e + f ≠ 0 := by linarith
  rw [Fin.sum_univ_eight, hex8Weights_def, hex8Corners_def]
  ext i
  fin_cases i <;>
    · simp [liftTrilinear3D_apply_zero, liftTrilinear3D_apply_one, liftTrilinear3D_apply_two,
        liftTrilinear3D_apply_three, liftTrilinear3D_apply_four, liftTrilinear3D_apply_five,
        liftTrilinear3D_apply_six]
      field_simp; ring

private lemma inner_liftTrilinear3D_eq (v : EuclideanSpace ℝ (Fin 7))
    (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, liftTrilinear3D x₀ x⟫_ℝ =
      v 0 * (x 0 - x₀ 0) + v 1 * (x 1 - x₀ 1) + v 2 * (x 2 - x₀ 2) +
        v 3 * ((x 0 - x₀ 0) * (x 1 - x₀ 1)) + v 4 * ((x 0 - x₀ 0) * (x 2 - x₀ 2)) +
        v 5 * ((x 1 - x₀ 1) * (x 2 - x₀ 2)) +
        v 6 * ((x 0 - x₀ 0) * (x 1 - x₀ 1) * (x 2 - x₀ 2)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [RCLike.inner_apply, conj_trivial, liftTrilinear3D_apply_zero,
    liftTrilinear3D_apply_one, liftTrilinear3D_apply_two, liftTrilinear3D_apply_three,
    liftTrilinear3D_apply_four, liftTrilinear3D_apply_five, liftTrilinear3D_apply_six]
  ring

private lemma sum_weights_q1Space3D_eq {ι : Type*} {S : Finset ι}
    {x : ι → EuclideanSpace ℝ (Fin 3)} {x₀ : EuclideanSpace ℝ (Fin 3)} {α : ι → ℝ}
    (hα1 : ∑ j ∈ S, α j = 1) (hα0 : ∑ j ∈ S, α j • liftTrilinear3D x₀ (x j) = 0)
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : p ∈ q1Space3D) :
    ∑ j ∈ S, α j * p (x j) = p x₀ := by
  obtain ⟨bx, by_, bz, cxy, cxz, cyz, dxyz, hcent⟩ :=
    exists_coeff_of_mem_q1Space3D_centered hp x₀
  let v : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![bx, by_, bz, cxy, cxz, cyz, dxyz]
  have hv0 : v 0 = bx := rfl; have hv1 : v 1 = by_ := rfl; have hv2 : v 2 = bz := rfl
  have hv3 : v 3 = cxy := rfl; have hv4 : v 4 = cxz := rfl; have hv5 : v 5 = cyz := rfl
  have hv6 : v 6 = dxyz := rfl
  have hp_eq : ∀ z, p z = p x₀ + ⟪v, liftTrilinear3D x₀ z⟫_ℝ := fun z ↦ by
    rw [inner_liftTrilinear3D_eq, hcent z, hv0, hv1, hv2, hv3, hv4, hv5, hv6]; ring
  have hinner0 : ∑ j ∈ S, α j * ⟪v, liftTrilinear3D x₀ (x j)⟫_ℝ = 0 := by
    have h : ⟪v, ∑ j ∈ S, α j • liftTrilinear3D x₀ (x j)⟫_ℝ = 0 := by
      rw [hα0, inner_zero_right]
    simpa [inner_sum, inner_smul_right] using h
  calc ∑ j ∈ S, α j * p (x j)
      = ∑ j ∈ S, (α j * p x₀ + α j * ⟪v, liftTrilinear3D x₀ (x j)⟫_ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hp_eq (x j), mul_add]
    _ = (∑ j ∈ S, α j) * p x₀ + ∑ j ∈ S, α j * ⟪v, liftTrilinear3D x₀ (x j)⟫_ℝ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = p x₀ := by rw [hα1, hinner0, one_mul, add_zero]

private lemma prod_affine3_mem_q1Space3D (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (a₀ + a₁ * x 0) * (b₀ + b₁ * x 1) * (c₀ + c₁ * x 2)) ∈ q1Space3D := by
  rw [mem_q1Space3D_iff]
  refine ⟨a₀ * b₀ * c₀, a₁ * b₀ * c₀, a₀ * b₁ * c₀, a₀ * b₀ * c₁,
    a₁ * b₁ * c₀, a₁ * b₀ * c₁, a₀ * b₁ * c₁, a₁ * b₁ * c₁, fun x ↦ ?_⟩
  simp only [q1Poly3D_apply]; ring

/-- **Uniqueness of the 3D `8 × 8` linear system**: `hex8Weights a b c d e f` are the unique
affine weights of `0 ∈ ℝ^7` on the lifted corners `hex8Corners a b c d e f`. -/
theorem hex8Weights_unique {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) {β : Fin 8 → ℝ}
    (hβ1 : ∑ k : Fin 8, β k = 1)
    (hβ0 : ∑ k : Fin 8, β k • liftTrilinear3D 0 (hex8Corners a b c d e f k) = 0) :
    β = hex8Weights a b c d e f := by
  have hden : (a + c) * (b + d) * (e + f) ≠ 0 := by positivity
  let sx : Fin 8 → Bool := ![true, false, false, true, true, false, false, true]
  let sy : Fin 8 → Bool := ![true, true, false, false, true, true, false, false]
  let sz : Fin 8 → Bool := ![true, true, true, true, false, false, false, false]
  have hcx : ∀ k : Fin 8, hex8Corners a b c d e f k 0 = if sx k then a else -c := fun k ↦ by
    fin_cases k <;> rfl
  have hcy : ∀ k : Fin 8, hex8Corners a b c d e f k 1 = if sy k then b else -d := fun k ↦ by
    fin_cases k <;> rfl
  have hcz : ∀ k : Fin 8, hex8Corners a b c d e f k 2 = if sz k then e else -f := fun k ↦ by
    fin_cases k <;> rfl
  have h1d : ∀ (u v : ℝ) (s₁ s₂ : Bool),
      (if s₁ then v else u) + (if s₁ then (1 : ℝ) else -1) * (if s₂ then u else -v) =
        if s₁ = s₂ then u + v else 0 := fun u v s₁ s₂ ↦ by
    cases s₁ <;> cases s₂ <;> simp; ring
  let lag : Fin 8 → EuclideanSpace ℝ (Fin 3) → ℝ := fun m x ↦
    ((if sx m then c else a) + (if sx m then (1 : ℝ) else -1) * x 0) *
      ((if sy m then d else b) + (if sy m then (1 : ℝ) else -1) * x 1) *
      ((if sz m then f else e) + (if sz m then (1 : ℝ) else -1) * x 2)
  have hlag_mem : ∀ m : Fin 8, lag m ∈ q1Space3D := fun _ ↦ prod_affine3_mem_q1Space3D _ _ _ _ _ _
  have hkey_inj : ∀ k m : Fin 8, (sx m = sx k ∧ sy m = sy k ∧ sz m = sz k) ↔ k = m := by
    intro k m; fin_cases k <;> fin_cases m <;> decide
  have hlag_diag : ∀ m k : Fin 8, lag m (hex8Corners a b c d e f k) =
      if k = m then (a + c) * (b + d) * (e + f) else 0 := by
    intro m k; dsimp only [lag]
    rw [hcx k, hcy k, hcz k, h1d a c (sx m) (sx k), h1d b d (sy m) (sy k),
      h1d e f (sz m) (sz k)]
    by_cases hkm : k = m
    · have hbits := (hkey_inj k m).mpr hkm
      simp [hkm, hbits.1, hbits.2.1, hbits.2.2]
    · have hnot : ¬ (sx m = sx k ∧ sy m = sy k ∧ sz m = sz k) := fun h ↦
        hkm ((hkey_inj k m).mp h)
      simp only [hkm, ↓reduceIte]
      by_cases hx : sx m = sx k <;> by_cases hy : sy m = sy k <;> simp_all
  ext m
  have hmul : β m * ((a + c) * (b + d) * (e + f)) = lag m 0 := by
    have hm := sum_weights_q1Space3D_eq hβ1 hβ0 (hlag_mem m)
    simpa [hlag_diag m] using hm
  fin_cases m <;> rw [hex8Weights_def] <;>
    · dsimp [lag, sx, sy, sz] at hmul ⊢; rw [eq_div_iff hden]; linarith

/-- Minimum weight identity in 3D: `min_k (hex8Weights a b c d e f k) = R_x * R_y * R_z`. -/
theorem inf_hex8Weights_eq {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    (Finset.univ : Finset (Fin 8)).inf' Finset.univ_nonempty (hex8Weights a b c d e f) =
      linearEccentricity a c * linearEccentricity b d * linearEccentricity e f := by
  rw [linearEccentricity_def, linearEccentricity_def, linearEccentricity_def,
    div_mul_div_comm, div_mul_div_comm]
  have hden : 0 < (a + c) * (b + d) * (e + f) := by positivity
  apply le_antisymm
  · rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb <;>
        rcases le_total e f with hef | hfe
    · exact (Finset.inf'_le _ (Finset.mem_univ (6 : Fin 8))).trans
        (by rw [min_eq_left hac, min_eq_left hbd, min_eq_left hef, hex8Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 8))).trans
        (by rw [min_eq_left hac, min_eq_left hbd, min_eq_right hfe, hex8Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (5 : Fin 8))).trans
        (by rw [min_eq_left hac, min_eq_right hdb, min_eq_left hef, hex8Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 8))).trans
        (by rw [min_eq_left hac, min_eq_right hdb, min_eq_right hfe, hex8Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (7 : Fin 8))).trans
        (by rw [min_eq_right hca, min_eq_left hbd, min_eq_left hef, hex8Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (3 : Fin 8))).trans
        (by rw [min_eq_right hca, min_eq_left hbd, min_eq_right hfe, hex8Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (4 : Fin 8))).trans
        (by rw [min_eq_right hca, min_eq_right hdb, min_eq_left hef, hex8Weights_def]; simp)
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 8))).trans
        (by rw [min_eq_right hca, min_eq_right hdb, min_eq_right hfe, hex8Weights_def]; simp)
  · rw [Finset.le_inf'_iff]; intro k _
    have hmy_nn : 0 ≤ min b d := le_min hb.le hd.le
    have hmz_nn : 0 ≤ min e f := le_min he.le hf.le
    rw [hex8Weights_def]
    fin_cases k <;> dsimp <;>
      refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul ?_ ?_ hmy_nn (by positivity))
        ?_ hmz_nn (by positivity)) hden.le <;>
      first | exact min_le_left _ _ | exact min_le_right _ _

/-- **3D `general_formula` for trilinearly convex patches**: if nonnegative weights `α` summing to
`1` represent `0 ∈ ℝ^7` and every `p ∈ q1Space3D` attains its patch minimum over `S` inside
the positive support `T`, then `μ = 1 / (min_{j ∈ T} α_j) - 1 ≥ 0` satisfies
`SatisfiesTrilinearMuBound S i x μ`. -/
theorem mu_bound_of_trilinearlyConvex_of_min_in_support {ι : Type*} [DecidableEq ι]
    {S T : Finset ι} (hS : S.Nonempty) (hT : T.Nonempty) (i : ι)
    {x : ι → EuclideanSpace ℝ (Fin 3)} {α : ι → ℝ}
    (hα_nonneg : ∀ j ∈ S, 0 ≤ α j) (hα_sum : ∑ j ∈ S, α j = 1)
    (hα_zero : ∑ j ∈ S, α j • liftTrilinear3D (x i) (x j) = 0)
    (hT_mem : ∀ j, j ∈ T ↔ j ∈ S ∧ 0 < α j)
    (hmin : ∀ p ∈ q1Space3D,
      ∃ k ∈ T, p (x k) = patchMin S hS (fun j ↦ p (x j))) :
    0 ≤ 1 / T.inf' hT α - 1 ∧
      SatisfiesTrilinearMuBound S i x (1 / T.inf' hT α - 1) := by
  classical
  have hT_sub : T ⊆ S := fun j hj ↦ ((hT_mem j).mp hj).1
  have hα_T_pos : ∀ j ∈ T, 0 < α j := fun j hj ↦ ((hT_mem j).mp hj).2
  have hinf_pos : 0 < T.inf' hT α := (Finset.lt_inf'_iff hT).mpr hα_T_pos
  have hinf_le_one : T.inf' hT α ≤ 1 := by
    obtain ⟨j₀, hj₀⟩ := hT
    exact (Finset.inf'_le α hj₀).trans
      ((Finset.single_le_sum hα_nonneg (hT_sub hj₀)).trans hα_sum.le)
  refine ⟨by rw [sub_nonneg, le_div_iff₀ hinf_pos, one_mul]; exact hinf_le_one, ?_⟩
  rw [satisfiesTrilinearMuBound_def]; intro p hp
  have hsum_p : ∑ j ∈ S, α j * p (x j) = p (x i) := sum_weights_q1Space3D_eq hα_sum hα_zero hp
  have hp_min_le : patchMin S hS (fun j ↦ p (x j)) ≤ p (x i) := by
    have hle : (∑ j ∈ S, α j) * patchMin S hS (fun j ↦ p (x j)) ≤ ∑ j ∈ S, α j * p (x j) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (patchMin_le_apply hS _ hj) (hα_nonneg j hj)
    rw [hα_sum, one_mul, hsum_p] at hle; exact hle
  have hp_le_max : p (x i) ≤ patchMax S hS (fun j ↦ p (x j)) := by
    have hge : ∑ j ∈ S, α j * p (x j) ≤ (∑ j ∈ S, α j) * patchMax S hS (fun j ↦ p (x j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (apply_le_patchMax hS (fun r ↦ p (x r)) hj) (hα_nonneg j hj)
    rw [hα_sum, one_mul, hsum_p] at hge; exact hge
  rw [closedPatchMin_eq_patchMin_of_le hS i hp_min_le,
    closedPatchMax_eq_patchMax_of_le hS i hp_le_max]
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ p z - p (x i)
  have hq_mem : q ∈ q1Space3D := Submodule.sub_mem q1Space3D hp (const_mem_q1Space3D (p (x i)))
  have hsum_q : ∑ j ∈ S, α j * q (x j) = 0 := by
    rw [sum_weights_q1Space3D_eq hα_sum hα_zero hq_mem]; exact sub_self (p (x i))
  obtain ⟨k, hkT, hk_eq⟩ := hmin p hp
  have hkS : k ∈ S := hT_sub hkT
  have hαk_pos : 0 < α k := hα_T_pos k hkT
  let M : ℝ := patchMax S hS (fun j ↦ p (x j)) - p (x i)
  have hM_nonneg : 0 ≤ M := sub_nonneg.mpr hp_le_max
  have hsum_split : α k * q (x k) + ∑ j ∈ S.erase k, α j * q (x j) = 0 := by
    rw [← hsum_q]; exact Finset.add_sum_erase S (fun j ↦ α j * q (x j)) hkS
  have hsum_erase : ∑ j ∈ S.erase k, α j = 1 - α k := by
    have hadd := Finset.add_sum_erase S α hkS; linarith
  have herase_le : ∑ j ∈ S.erase k, α j * q (x j) ≤ (1 - α k) * M := by
    calc ∑ j ∈ S.erase k, α j * q (x j)
        ≤ ∑ j ∈ S.erase k, α j * M := Finset.sum_le_sum fun j hj ↦ by
          have hjS := Finset.mem_of_mem_erase hj
          exact mul_le_mul_of_nonneg_left
            (sub_le_sub_right (apply_le_patchMax hS (fun r ↦ p (x r)) hjS) _) (hα_nonneg j hjS)
      _ = (∑ j ∈ S.erase k, α j) * M := (Finset.sum_mul _ _ _).symm
      _ = (1 - α k) * M := by rw [hsum_erase]
  have hdiv_k : -q (x k) ≤ (1 / α k - 1) * M := by
    have h1 : -q (x k) ≤ ((1 - α k) / α k) * M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hαk_pos]; linarith
    rwa [show (1 - α k) / α k = 1 / α k - 1 by field_simp [hαk_pos.ne']] at h1
  have hrecip_le : 1 / α k - 1 ≤ 1 / T.inf' hT α - 1 :=
    sub_le_sub_right (one_div_le_one_div_of_le hinf_pos (Finset.inf'_le α hkT)) 1
  have hbound : -q (x k) ≤ (1 / T.inf' hT α - 1) * M :=
    hdiv_k.trans (mul_le_mul_of_nonneg_right hrecip_le hM_nonneg)
  rwa [show -q (x k) = p (x i) - patchMin S hS (fun j ↦ p (x j)) by dsimp [q]; rw [hk_eq]; ring]
    at hbound

private lemma liftTrilinear3D_add_left (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    liftTrilinear3D x₀ (x₀ + y) = liftTrilinear3D 0 y := by
  ext i; fin_cases i <;> simp [liftTrilinear3D_apply_zero, liftTrilinear3D_apply_one,
    liftTrilinear3D_apply_two, liftTrilinear3D_apply_three, liftTrilinear3D_apply_four,
    liftTrilinear3D_apply_five, liftTrilinear3D_apply_six]

/-- **Remark (`Rem:3D`, `eq:3DFormula`)**: on any 3D axis-aligned stencil `(S, x)` around node
`i` whose shifted coordinates `x j - x i` lie in `[-c, a] × [-d, b] × [-f, e]` (`0 < a..f`) and
which contains the 8 corners `x i + hex8Corners a b c d e f k` (e.g. either the 8 corners or the
full 26-node 8-Hex stencil), `μ = 1 / (R_x * R_y * R_z) - 1 > 0` satisfies
`SatisfiesTrilinearMuBound S i x μ`. -/
theorem mu8Hex_satisfiesTrilinearMuBound {ι : Type*} [DecidableEq ι]
    {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    {S : Finset ι} (i : ι) (x : ι → EuclideanSpace ℝ (Fin 3))
    (h_box : ∀ j ∈ S, x j - x i ∈ boxPatch3D a b c d e f)
    (cornerIdx : Fin 8 → ι)
    (h_mem : ∀ k : Fin 8, cornerIdx k ∈ S)
    (h_inj : Function.Injective cornerIdx)
    (h_eq : ∀ k : Fin 8, x (cornerIdx k) = x i + hex8Corners a b c d e f k) :
    let μ : ℝ :=
      1 / (linearEccentricity a c * linearEccentricity b d * linearEccentricity e f) - 1
    0 < μ ∧ SatisfiesTrilinearMuBound S i x μ := by
  intro μ; classical
  let T : Finset ι := Finset.univ.image cornerIdx
  have hT : T.Nonempty := ⟨cornerIdx 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hS : S.Nonempty := ⟨cornerIdx 0, h_mem 0⟩
  let invCorner : ι → Fin 8 := fun j ↦ if h : ∃ k : Fin 8, cornerIdx k = j then h.choose else 0
  have hinv_eq : ∀ k : Fin 8, invCorner (cornerIdx k) = k := fun k ↦ by
    dsimp [invCorner]; split_ifs with h
    · exact h_inj h.choose_spec
    · exact absurd ⟨k, rfl⟩ h
  let α : ι → ℝ := fun j ↦ if j ∈ T then hex8Weights a b c d e f (invCorner j) else 0
  have hT_mem : ∀ j, j ∈ T ↔ j ∈ S ∧ 0 < α j := fun j ↦ by
    constructor
    · intro hjT; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hjT
      exact ⟨h_mem k, by simpa [α, hjT, hinv_eq k] using hex8Weights_pos ha hb hc hd he hf k⟩
    · rintro ⟨_, hαj⟩; by_contra hjT; simp [α, hjT] at hαj
  have hT_sub : T ⊆ S := fun j hjT ↦ ((hT_mem j).mp hjT).1
  have hα_nonneg : ∀ j ∈ S, 0 ≤ α j := fun j _ ↦ by
    by_cases hj : j ∈ T <;> simp [α, hj, (hex8Weights_pos ha hb hc hd he hf _).le]
  have hα_sum : ∑ j ∈ S, α j = 1 := by
    rw [← Finset.sum_subset hT_sub (fun j _ hjT ↦ by simp [α, hjT])]
    calc ∑ j ∈ T, α j = ∑ k : Fin 8, α (cornerIdx k) :=
            Finset.sum_image (f := α) (s := Finset.univ) fun _ _ _ _ h ↦ h_inj h
      _ = ∑ k : Fin 8, hex8Weights a b c d e f k := Finset.sum_congr rfl fun k _ ↦ by
            have hkT : cornerIdx k ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ k)
            simp [α, hkT, hinv_eq k]
      _ = 1 := hex8Weights_sum ha hb hc hd he hf
  have hα_zero : ∑ j ∈ S, α j • liftTrilinear3D (x i) (x j) = 0 := by
    rw [← Finset.sum_subset hT_sub (fun j _ hjT ↦ by simp [α, hjT])]
    calc ∑ j ∈ T, α j • liftTrilinear3D (x i) (x j)
        = ∑ k : Fin 8, α (cornerIdx k) • liftTrilinear3D (x i) (x (cornerIdx k)) :=
            Finset.sum_image (f := fun j ↦ α j • liftTrilinear3D (x i) (x j))
              (s := Finset.univ) fun _ _ _ _ h ↦ h_inj h
      _ = ∑ k : Fin 8, hex8Weights a b c d e f k •
            liftTrilinear3D 0 (hex8Corners a b c d e f k) := Finset.sum_congr rfl fun k _ ↦ by
            have hkT : cornerIdx k ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ k)
            simp [α, hkT, hinv_eq k, h_eq k, liftTrilinear3D_add_left]
      _ = 0 := hex8Weights_liftTrilinear3D_sum ha hb hc hd he hf
  have hmin : ∀ p ∈ q1Space3D,
      ∃ m ∈ T, p (x m) = patchMin S hS (fun j ↦ p (x j)) := by
    intro p hp; let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ p (x i + z)
    have hq_mem : q ∈ q1Space3D := by
      obtain ⟨a0, bx, by_, bz, cxy, cxz, cyz, dxyz, hpeq⟩ := mem_q1Space3D_iff.mp hp
      rw [mem_q1Space3D_iff]
      refine ⟨a0 + bx * x i 0 + by_ * x i 1 + bz * x i 2 + cxy * (x i 0 * x i 1) +
          cxz * (x i 0 * x i 2) + cyz * (x i 1 * x i 2) + dxyz * (x i 0 * x i 1 * x i 2),
        bx + cxy * x i 1 + cxz * x i 2 + dxyz * (x i 1 * x i 2),
        by_ + cxy * x i 0 + cyz * x i 2 + dxyz * (x i 0 * x i 2),
        bz + cxz * x i 0 + cyz * x i 1 + dxyz * (x i 0 * x i 1),
        cxy + dxyz * x i 2, cxz + dxyz * x i 1, cyz + dxyz * x i 0, dxyz, fun z ↦ ?_⟩
      dsimp [q]; rw [hpeq (x i + z)]; simp only [q1Poly3D_apply, PiLp.add_apply]; ring
    have hbox :=
      (extrema_q1Space3D_box (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) hq_mem).1
    obtain ⟨kmin, _, hkmin⟩ :=
      exists_mem_eq_patchMin Finset.univ_nonempty (fun k ↦ q (hex8Corners a b c d e f k))
    have hmin_eq :
        patchMin S hS (fun j ↦ p (x j)) =
          patchMin Finset.univ Finset.univ_nonempty (fun k ↦ q (hex8Corners a b c d e f k)) := by
      apply le_antisymm
      · rw [le_patchMin_iff]; intro k _
        simpa [q, h_eq k] using patchMin_le_apply hS (fun j ↦ p (x j)) (h_mem k)
      · rw [le_patchMin_iff]; intro j hj
        simpa [q, add_sub_cancel] using (hbox (x j - x i) (h_box j hj)).1
    refine ⟨cornerIdx kmin, Finset.mem_image_of_mem _ (Finset.mem_univ kmin), ?_⟩
    rw [hmin_eq, ← hkmin]; simp [q, h_eq kmin]
  have hinf_eq : T.inf' hT α =
      linearEccentricity a c * linearEccentricity b d * linearEccentricity e f := by
    rw [← inf_hex8Weights_eq ha hb hc hd he hf]; apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro k _
      have hkT : cornerIdx k ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ k)
      exact (Finset.inf'_le α hkT).trans_eq (by simp [α, hkT, hinv_eq k])
    · rw [Finset.le_inf'_iff]; intro j hjT; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hjT
      exact (Finset.inf'_le (hex8Weights a b c d e f) (Finset.mem_univ k)).trans_eq
        (by simp [α, hjT, hinv_eq k])
  obtain ⟨_, hmu⟩ := mu_bound_of_trilinearlyConvex_of_min_in_support hS hT i
    hα_nonneg hα_sum hα_zero hT_mem hmin
  rw [hinf_eq] at hmu
  have hprod_pos : 0 < linearEccentricity a c * linearEccentricity b d * linearEccentricity e f :=
    mul_pos (mul_pos (linearEccentricity_pos ha hc) (linearEccentricity_pos hb hd))
      (linearEccentricity_pos he hf)
  have hprod_le :
      linearEccentricity a c * linearEccentricity b d * linearEccentricity e f ≤ 1 / 8 := by
    have hxy : linearEccentricity a c * linearEccentricity b d ≤ 1 / 4 := by
      nlinarith [linearEccentricity_pos ha hc, linearEccentricity_pos hb hd,
        linearEccentricity_le_half ha hc, linearEccentricity_le_half hb hd]
    nlinarith [linearEccentricity_pos he hf, linearEccentricity_le_half he hf]
  exact ⟨by dsimp [μ]; rw [sub_pos, lt_div_iff₀ hprod_pos]; linarith, hmu⟩

/-- Uniform 3D 8-Hex corollary (`Rem:3D`): when `a = c`, `b = d`, and `e = f`, `μ = 7`
satisfies `SatisfiesTrilinearMuBound`. -/
theorem hex8_uniform_mu7 {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let S : Finset (Fin 9) := {1, 2, 3, 4, 5, 6, 7, 8}
    let x : Fin 9 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ if j = 0 then x₀ else x₀ + hex8Corners a b a b e e ⟨j.1 - 1, by omega⟩
    SatisfiesTrilinearMuBound S 0 x 7 := by
  intro S x
  let cornerIdx : Fin 8 → Fin 9 := fun k ↦ ⟨k.1 + 1, by omega⟩
  have hbox : ∀ j ∈ S, x j - x 0 ∈ boxPatch3D a b a b e e := fun j hj ↦ by
    have hjne : j ≠ 0 := by fin_cases j <;> simp_all [S]
    dsimp [x]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjne), add_sub_cancel_left]
    exact hex8Corners_mem_boxPatch3D (by linarith) (by linarith) (by linarith) _
  have h := (mu8Hex_satisfiesTrilinearMuBound ha hb ha hb he he (0 : Fin 9) x hbox cornerIdx
    (fun k ↦ by fin_cases k <;> decide)
    (fun k₁ k₂ h ↦ by ext; have := congrArg Fin.val h; dsimp [cornerIdx] at this; omega)
    (fun k ↦ by
      have hne : cornerIdx k ≠ 0 := by fin_cases k <;> decide
      dsimp [x]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; rfl)).2
  rwa [linearEccentricity_self ha, linearEccentricity_self hb, linearEccentricity_self he,
    show (1 : ℝ) / ((1 / 2) * (1 / 2) * (1 / 2)) - 1 = 7 by norm_num] at h

end ExplicitBound3D

/-! ### 4. Sharpness Example on `[-1, 1]^2` (L1486–1527) -/

section SharpnessExample

/-- Sharpness witness polynomial `p(x, y) = x + y - x y` in `q1Space2D`. -/
def sharpnessPoly : EuclideanSpace ℝ (Fin 2) → ℝ := q1Poly2D 0 1 1 (-1)

/-- Definitional unfolding of `sharpnessPoly`. -/
theorem sharpnessPoly_def : sharpnessPoly = q1Poly2D 0 1 1 (-1) := by rfl

@[simp, grind =]
theorem sharpnessPoly_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sharpnessPoly x = x 0 + x 1 - x 0 * x 1 := by
  rw [sharpnessPoly_def, q1Poly2D_apply]; ring

/-- **Sharpness example (`L1486–1527`)**: on `[-1, 1]^2` (`a = b = c = d = 1`),
`sharpnessPoly(x, y) = x + y - x y` satisfies `p(0) = 0`, `p^{min} = -3`, `p^{max} = 1`,
`μ = 1 / (R_x R_y) - 1 = 3`, and attains equality `p(0) - p^{min} = 3 = 3 * (p^{max} - p(0))`. -/
theorem sharpnessExample_eq :
    sharpnessPoly ∈ q1Space2D ∧
      sharpnessPoly 0 = 0 ∧
      patchMin Finset.univ Finset.univ_nonempty
          (fun j ↦ sharpnessPoly (quad4Nodes 1 1 1 1 j)) = -3 ∧
      patchMax Finset.univ Finset.univ_nonempty
          (fun j ↦ sharpnessPoly (quad4Nodes 1 1 1 1 j)) = 1 ∧
      1 / (linearEccentricity 1 1 * linearEccentricity 1 1) - 1 = 3 ∧
      sharpnessPoly 0 -
          patchMin Finset.univ Finset.univ_nonempty
            (fun j ↦ sharpnessPoly (quad4Nodes 1 1 1 1 j)) =
        3 * (patchMax Finset.univ Finset.univ_nonempty
          (fun j ↦ sharpnessPoly (quad4Nodes 1 1 1 1 j)) - sharpnessPoly 0) := by
  have hmem : sharpnessPoly ∈ q1Space2D := q1Poly2D_mem_q1Space2D 0 1 1 (-1)
  have h0 : sharpnessPoly 0 = 0 := by simp
  have hmin : patchMin Finset.univ Finset.univ_nonempty
      (fun j ↦ sharpnessPoly (quad4Nodes 1 1 1 1 j)) = -3 := by
    apply le_antisymm
    · refine (patchMin_le_apply Finset.univ_nonempty _ (Finset.mem_univ (2 : Fin 8))).trans_eq ?_
      simp [quad4Nodes_def]; norm_num
    · rw [le_patchMin_iff]; intro j _
      fin_cases j <;> simp [quad4Nodes_def] <;> norm_num
  have hmax : patchMax Finset.univ Finset.univ_nonempty
      (fun j ↦ sharpnessPoly (quad4Nodes 1 1 1 1 j)) = 1 := by
    apply le_antisymm
    · rw [patchMax_le_iff]; intro j _
      fin_cases j <;> simp [quad4Nodes_def]
      norm_num
    · refine le_trans ?_ (apply_le_patchMax Finset.univ_nonempty
        (fun j ↦ sharpnessPoly (quad4Nodes 1 1 1 1 j)) (Finset.mem_univ (0 : Fin 8)))
      simp [quad4Nodes_def]
  have hmu : 1 / (linearEccentricity 1 1 * linearEccentricity 1 1) - 1 = 3 := by
    rw [linearEccentricity_self zero_lt_one]; norm_num
  exact ⟨hmem, h0, hmin, hmax, hmu, by rw [h0, hmin, hmax]; norm_num⟩

/-- **Optimality of `μ = 3` (`L1525`)**: on `[-1, 1]^2`, `SatisfiesBilinearMuBound` holds for
parameter `μ` if and only if `3 ≤ μ`. -/
theorem sharpness_mu_optimal (μ : ℝ) :
    SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty (quad4Nodes 1 1 1 1) 0 μ ↔
      3 ≤ μ := by
  constructor
  · intro h
    obtain ⟨hmem, h0, hmin, hmax, _, _⟩ := sharpnessExample_eq
    have hp := (satisfiesBilinearMuBound_def _ _ _ _ _).mp h sharpnessPoly hmem
    rw [h0, hmin, hmax] at hp; norm_num at hp; exact hp
  · intro hμ
    have h3 : SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty
        (quad4Nodes 1 1 1 1) 0 3 := by
      simpa using quad4Nodes_uniform_mu3 zero_lt_one zero_lt_one 0
    exact h3.mono Finset.univ_nonempty hμ

end SharpnessExample

/-! ### 5. Graded-Grid Eccentricity Formulas (§4.1.1 and §4.4.2) -/

section GradedGridEccentricity

/-- Graded 1D coordinate `x_k = (k / n) ^ p` on `[0, 1]` (§4.1.1). -/
def gradedCoord (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := ((k : ℝ) / (n : ℝ)) ^ p

/-- Definitional unfolding of `gradedCoord`. -/
theorem gradedCoord_def (n : ℕ) (p : ℝ) (k : ℕ) :
    gradedCoord n p k = ((k : ℝ) / (n : ℝ)) ^ p := by rfl

@[simp, grind =]
theorem gradedCoord_apply (n : ℕ) (p : ℝ) (k : ℕ) :
    gradedCoord n p k = ((k : ℝ) / (n : ℝ)) ^ p := by rfl

/-- **Boundary graded-grid eccentricity (§4.1.1, §4.4.2)**: at `k = 1` on `x_k = (k / n)^p`
(`2 ≤ n`, `1 ≤ p`), `a = x₂ - x₁`, `c = x₁ - x₀` satisfy `0 < c ≤ a` and
`linearEccentricity a c = (2 : ℝ) ^ (-p)`. -/
theorem graded_boundary_linearEccentricity {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 ≤ p) :
    let a := gradedCoord n p 2 - gradedCoord n p 1
    let c := gradedCoord n p 1 - gradedCoord n p 0
    0 < a ∧ 0 < c ∧ c ≤ a ∧ linearEccentricity a c = (2 : ℝ) ^ (-p) := by
  intro a c
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have hx0 : gradedCoord n p 0 = 0 := by simp [gradedCoord_apply, Real.zero_rpow hp_pos.ne']
  have hx1_pos : 0 < gradedCoord n p 1 := by
    rw [gradedCoord_apply, Nat.cast_one]
    exact Real.rpow_pos_of_pos (div_pos zero_lt_one hn_pos) p
  have hx2 : gradedCoord n p 2 = (2 : ℝ) ^ p * gradedCoord n p 1 := by
    simp only [gradedCoord_apply, Nat.cast_ofNat, Nat.cast_one]
    rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  have hc : 0 < c := by dsimp [c]; linarith [hx0, hx1_pos]
  have hca : c ≤ a := by dsimp [a, c]; rw [hx0, hx2]; nlinarith [h2p, hx1_pos]
  refine ⟨lt_of_lt_of_le hc hca, hc, hca, ?_⟩
  rw [linearEccentricity_def, min_eq_right hca,
    show a + c = (2 : ℝ) ^ p * gradedCoord n p 1 by dsimp [a, c]; rw [hx2, hx0]; ring,
    show c = gradedCoord n p 1 by dsimp [c]; rw [hx0]; ring,
    Real.rpow_neg (by norm_num)]
  field_simp [hx1_pos.ne']

/-- **Graded-boundary parameter formula (§4.4.2 L2019–2024)**: along the graded boundary `k = 1`
(`2 ≤ n`, `1 ≤ p`) paired with a uniform transverse step `b > 0` (`R_y = 1 / 2`),
`μ = 1 / (R_x * R_y) - 1 = 2 ^ (p + 1) - 1` and `SatisfiesBilinearMuBound` holds. -/
theorem graded_boundary_mu {n : ℕ} {p b : ℝ} (hn : 2 ≤ n) (hp : 1 ≤ p) (hb : 0 < b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let a := gradedCoord n p 2 - gradedCoord n p 1
    let c := gradedCoord n p 1 - gradedCoord n p 0
    1 / (linearEccentricity a c * linearEccentricity b b) - 1 = (2 : ℝ) ^ (p + 1) - 1 ∧
      SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty
        (fun j ↦ x₀ + quad4Nodes a b c b j) x₀ ((2 : ℝ) ^ (p + 1) - 1) := by
  intro a c
  obtain ⟨ha, hc, _, hRx⟩ := graded_boundary_linearEccentricity hn hp
  have hμ :
      1 / (linearEccentricity a c * linearEccentricity b b) - 1 = (2 : ℝ) ^ (p + 1) - 1 := by
    rw [hRx, linearEccentricity_self hb, Real.rpow_neg (by norm_num),
      Real.rpow_add (by norm_num), Real.rpow_one]
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    field_simp
  have h := (quad4Nodes_satisfiesBilinearMuBound ha hb hc hb x₀).2
  exact ⟨hμ, by rwa [hμ] at h⟩

/-- **Graded-corner parameter formula (§4.4.2 L2019–2024)**: at the corner `(1, 1)` of a doubly
graded grid (`2 ≤ n`, `1 ≤ p`), `μ = 1 / (R_x * R_y) - 1 = 2 ^ (2 * p) - 1`. -/
theorem graded_corner_mu {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let a := gradedCoord n p 2 - gradedCoord n p 1
    let c := gradedCoord n p 1 - gradedCoord n p 0
    1 / (linearEccentricity a c * linearEccentricity a c) - 1 = (2 : ℝ) ^ (2 * p) - 1 ∧
      SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty
        (fun j ↦ x₀ + quad4Nodes a a c c j) x₀ ((2 : ℝ) ^ (2 * p) - 1) := by
  intro a c
  obtain ⟨ha, hc, _, hRx⟩ := graded_boundary_linearEccentricity hn hp
  have hμ :
      1 / (linearEccentricity a c * linearEccentricity a c) - 1 = (2 : ℝ) ^ (2 * p) - 1 := by
    rw [hRx, Real.rpow_neg (by norm_num), show (2 : ℝ) * p = p + p by ring,
      Real.rpow_add (by norm_num)]
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    field_simp
  have h := (quad4Nodes_satisfiesBilinearMuBound ha ha hc hc x₀).2
  exact ⟨hμ, by rwa [hμ] at h⟩

/-- **Interior graded-grid eccentricity (§4.1.1)**: for `1 < p` and any interior index
`1 ≤ k < n`, `R_x = linearEccentricity (x_{k+1} - x_k) (x_k - x_{k-1}) < 1 / 2`. -/
theorem graded_interior_linearEccentricity_lt_half {n k : ℕ} {p : ℝ} (hp : 1 < p)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    let a := gradedCoord n p (k + 1) - gradedCoord n p k
    let c := gradedCoord n p k - gradedCoord n p (k - 1)
    0 < a ∧ 0 < c ∧ c < a ∧ linearEccentricity a c < 1 / 2 := by
  intro a c
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  let x : ℝ := ((k - 1 : ℕ) : ℝ) / (n : ℝ)
  let z : ℝ := (k : ℝ) / (n : ℝ)
  let y : ℝ := ((k + 1 : ℕ) : ℝ) / (n : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hz_nn : 0 ≤ z := by positivity
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
  have hk_add : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hxz : x < z := by
    dsimp [x, z]; rw [hk_sub]; exact div_lt_div_of_pos_right (by linarith) hn_pos
  have hzy : z < y := by
    dsimp [z, y]; rw [hk_add]; exact div_lt_div_of_pos_right (by linarith) hn_pos
  have hxc : 0 < c := sub_pos.mpr (Real.rpow_lt_rpow hx_nn hxz hp_pos)
  have hxa : 0 < a := sub_pos.mpr (Real.rpow_lt_rpow hz_nn hzy hp_pos)
  have hmid : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = z := by
    dsimp [x, y, z]; rw [hk_sub, hk_add]; field_simp; ring
  have hconv := (strictConvexOn_rpow hp).2 hx_nn (by positivity : 0 ≤ y) (hxz.trans hzy).ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  change ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ^ p <
    (1 / 2 : ℝ) * x ^ p + (1 / 2 : ℝ) * y ^ p at hconv
  rw [hmid] at hconv
  have hca : c < a := by dsimp [a, c, gradedCoord]; linarith
  refine ⟨hxa, hxc, hca, ?_⟩
  rw [linearEccentricity_def, min_eq_right hca.le,
    div_lt_div_iff₀ (add_pos hxa hxc) (by norm_num)]
  linarith

end GradedGridEccentricity

/-! ### 6. End-to-End Joint Integration Theorem (§4.2.1 `u = 10xy` on 4-Quad Mesh) -/

section TwoByTwoIntegration

/-- Nine nodes of the `2 × 2` uniform `Q_1` mesh on `[0, 1]^2`: node `0 = (1/2, 1/2)` is the
unique interior node, `1..4` are the corners, and `5..8` are the edge midpoints. -/
def twoByTwoNode : Fin 9 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1 / 2],
    WithLp.toLp 2 ![1 / 2, 1], WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![1 / 2, 0]]

/-- Definitional unfolding of `twoByTwoNode`. -/
theorem twoByTwoNode_def :
    twoByTwoNode =
      ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1 / 2],
        WithLp.toLp 2 ![1 / 2, 1], WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![1 / 2, 0]] := by rfl

/-- Surrounding-node stencil `S_i = Finset.univ.erase i` on the 9-node `2 × 2` grid. -/
def twoByTwoStencil (i : Fin 9) : Finset (Fin 9) := Finset.univ.erase i

/-- Definitional unfolding of `twoByTwoStencil`. -/
theorem twoByTwoStencil_def (i : Fin 9) : twoByTwoStencil i = Finset.univ.erase i := by rfl

/-- Four axis-aligned `AffineQuadMap` elements partitioning `[0, 1]^2`. -/
def twoByTwoMesh : Fin 4 → AffineQuadMap :=
  ![⟨3 / 4, 3 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩,
    ⟨1 / 4, 3 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩,
    ⟨1 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩,
    ⟨3 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩]

/-- Definitional unfolding of `twoByTwoMesh`. -/
theorem twoByTwoMesh_def :
    twoByTwoMesh =
      ![⟨3 / 4, 3 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩,
        ⟨1 / 4, 3 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩,
        ⟨1 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩,
        ⟨3 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4, by norm_num⟩] := by rfl

/-- Exact `Q_1` Galerkin stiffness matrix for `-10⁻⁷ Δu + (y, x)·∇u = f` on `twoByTwoMesh`. -/
def twoByTwoCdrMatrix : Matrix (Fin 9) (Fin 9) ℝ :=
  let k0 : Fin 9 → ℝ := ![8 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3]
  let c0 : Fin 9 → ℝ := ![0, 1 / 16, -1 / 48, -1 / 48, -1 / 48, 1 / 12, 1 / 12, -1 / 12, -1 / 12]
  Matrix.of fun i j ↦
    if i = 0 then (1 / 10000000 : ℝ) * k0 j + c0 j
    else if j = 0 then (1 / 10000000 : ℝ) * k0 i - c0 i
    else if i = j then 1 else 0

/-- Definitional unfolding of `twoByTwoCdrMatrix`. -/
theorem twoByTwoCdrMatrix_def :
    twoByTwoCdrMatrix =
      let k0 : Fin 9 → ℝ :=
        ![8 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3]
      let c0 : Fin 9 → ℝ :=
        ![0, 1 / 16, -1 / 48, -1 / 48, -1 / 48, 1 / 12, 1 / 12, -1 / 12, -1 / 12]
      Matrix.of fun i j ↦
        if i = 0 then (1 / 10000000 : ℝ) * k0 j + c0 j
        else if j = 0 then (1 / 10000000 : ℝ) * k0 i - c0 i
        else if i = j then 1 else 0 := by rfl

/-- Discrete bilinear form realizing `twoByTwoCdrMatrix` on `EuclideanSpace ℝ (Fin 9)`. -/
def twoByTwoBilin :
    EuclideanSpace ℝ (Fin 9) →ₗ[ℝ] EuclideanSpace ℝ (Fin 9) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ i : Fin 9, ∑ j : Fin 9, v i * twoByTwoCdrMatrix i j * u j)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])
    (fun _ _ _ ↦ by simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])

/-- Definitional unfolding of `twoByTwoBilin`. -/
theorem twoByTwoBilin_def (u v : EuclideanSpace ℝ (Fin 9)) :
    twoByTwoBilin u v = ∑ i : Fin 9, ∑ j : Fin 9, v i * twoByTwoCdrMatrix i j * u j := by rfl

/-- Standard nodal basis `Φ i = e_i` on `EuclideanSpace ℝ (Fin 9)`. -/
def twoByTwoBasis (i : Fin 9) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

/-- Definitional unfolding of `twoByTwoBasis`. -/
theorem twoByTwoBasis_def (i : Fin 9) :
    twoByTwoBasis i = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by rfl

@[simp]
private lemma twoByTwoBasis_apply (i j : Fin 9) :
    twoByTwoBasis i j = if j = i then 1 else 0 := by
  rw [twoByTwoBasis_def, PiLp.toLp_apply, Pi.single_apply]

/-- Exact CDR forcing functional `L(v) = (35 / 24) * v 0` for `u = 10 x y`. -/
def twoByTwoForcing : EuclideanSpace ℝ (Fin 9) →ₗ[ℝ] ℝ where
  toFun v := (35 / 24 : ℝ) * v 0
  map_add' _ _ := by simp only [PiLp.add_apply]; ring
  map_smul' _ _ := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional unfolding of `twoByTwoForcing`. -/
theorem twoByTwoForcing_def (v : EuclideanSpace ℝ (Fin 9)) :
    twoByTwoForcing v = (35 / 24 : ℝ) * v 0 := by rfl

private lemma twoByTwoNode_shift (k : Fin 8) :
    twoByTwoNode ⟨k.1 + 1, by omega⟩ =
      twoByTwoNode 0 + quad4Nodes (1 / 2) (1 / 2) (1 / 2) (1 / 2) k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [twoByTwoNode_def, quad4Nodes_def] <;> norm_num

private lemma twoByTwoStencil_zero_image :
    twoByTwoStencil 0 = Finset.univ.image (fun k : Fin 8 ↦ (⟨k.1 + 1, by omega⟩ : Fin 9)) := by
  decide

private lemma twoByTwoCdrMatrix_row0 (j : Fin 9) :
    twoByTwoCdrMatrix 0 j =
      (1 / 10000000 : ℝ) * (![8 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3,
        -1 / 3] : Fin 9 → ℝ) j +
      (![0, 1 / 16, -1 / 48, -1 / 48, -1 / 48, 1 / 12, 1 / 12, -1 / 12,
        -1 / 12] : Fin 9 → ℝ) j := by rw [twoByTwoCdrMatrix_def]; rfl

private lemma twoByTwoCdrMatrix_col0 {i : Fin 9} (hi : i ≠ 0) :
    twoByTwoCdrMatrix i 0 =
      (1 / 10000000 : ℝ) * (![8 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3, -1 / 3,
        -1 / 3] : Fin 9 → ℝ) i -
      (![0, 1 / 16, -1 / 48, -1 / 48, -1 / 48, 1 / 12, 1 / 12, -1 / 12,
        -1 / 12] : Fin 9 → ℝ) i := by rw [twoByTwoCdrMatrix_def]; simp [hi]

private lemma twoByTwoDiffusion_vals :
    bjkDiffusion twoByTwoCdrMatrix {0} 0 1 = -(1 / 16 - 1 / 30000000) ∧
      bjkDiffusion twoByTwoCdrMatrix {0} 0 5 = -(1 / 12 - 1 / 30000000) ∧
      bjkDiffusion twoByTwoCdrMatrix {0} 0 6 = -(1 / 12 - 1 / 30000000) ∧
      bjkDiffusion twoByTwoCdrMatrix {0} 0 2 = 0 ∧ bjkDiffusion twoByTwoCdrMatrix {0} 0 3 = 0 ∧
      bjkDiffusion twoByTwoCdrMatrix {0} 0 4 = 0 ∧ bjkDiffusion twoByTwoCdrMatrix {0} 0 7 = 0 ∧
      bjkDiffusion twoByTwoCdrMatrix {0} 0 8 = 0 := by
  have hmod0 : ∀ j : Fin 9, bjkModMatrix twoByTwoCdrMatrix {0} 0 j = twoByTwoCdrMatrix 0 j :=
    fun _ ↦ bjkModMatrix_of_mem_left (Finset.mem_singleton_self 0)
  have hmod_pos : ∀ r ∈ ({1, 5, 6} : Finset (Fin 9)),
      bjkModMatrix twoByTwoCdrMatrix {0} r 0 = twoByTwoCdrMatrix r 0 := fun r hr ↦ by
    rw [bjkModMatrix_apply]; refine ite_eq_right_iff.mpr fun ⟨_, _, hneg⟩ ↦ ?_
    exfalso; fin_cases r <;> simp at hr <;> rw [twoByTwoCdrMatrix_row0] at hneg <;>
      norm_num at hneg
  have hmod_neg : ∀ r ∈ ({2, 3, 4, 7, 8} : Finset (Fin 9)),
      bjkModMatrix twoByTwoCdrMatrix {0} r 0 = 0 := fun r hr ↦ by
    rw [bjkModMatrix_apply]; refine ite_eq_left_iff.mpr fun hnot ↦ ?_
    exfalso; apply hnot; refine ⟨Finset.mem_singleton_self 0, ?_, ?_⟩
    · fin_cases r <;> simp_all
    · fin_cases r <;> simp at hr <;> rw [twoByTwoCdrMatrix_row0] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [bjkDiffusion_of_ne _ _ (by decide), hmod0]
  all_goals first
    | (rw [hmod_pos _ (by decide), twoByTwoCdrMatrix_row0, twoByTwoCdrMatrix_col0 (by decide)]
       norm_num [max_eq_left])
    | (rw [hmod_neg _ (by decide), twoByTwoCdrMatrix_row0]; norm_num)

/-- **End-to-end joint integration theorem (§4.2.1)**: on the `2 × 2` uniform axis-aligned
4-Quad mesh of `[0, 1]^2` for `-10⁻⁷ Δu + (y, x)·∇u = f` with exact solution `u(x, y) = 10 x y`,
jointly:
1. `twoByTwoCdrMatrix` has positive off-diagonal entries (violating the Z-matrix property);
2. the interior patch `(twoByTwoStencil 0, twoByTwoNode, twoByTwoNode 0)` satisfies
   `SatisfiesStrictBMP`, `IsStrictlyBilinearlyConvex`, `IsQ1Spanning`, and
   `SatisfiesBilinearMuBound ... 3`;
3. `q1Poly2D 0 0 0 10 ∈ IsInMappedAffineSpace twoByTwoMesh`;
4. BJK(`Q_1`) with `μ = 3` satisfies both `SatisfiesNonstrictDMP` and `SatisfiesStrictDMP`;
5. BJK(`Q_1`) annihilates every artificial diffusion coefficient `b_{ij}(u) = 0`;
6. `uVec` is the unique Dirichlet Galerkin solution and satisfies `IsAfcSolution` for BJK(`Q_1`);
7. standard symmetric BJK (`μ = 1`) strictly triggers (`b_{0,1}(u) < 0`) and fails `IsAfcSolution`
   at `uVec`. -/
theorem twoByTwoIntegration_theorem :
    let interior : Finset (Fin 9) := {0}
    let uSol : EuclideanSpace ℝ (Fin 2) → ℝ := q1Poly2D 0 0 0 10
    let uVec : Fin 9 → ℝ := fun k ↦ uSol (twoByTwoNode k)
    let μQ1 : Fin 9 → ℝ := fun _ ↦ 3
    let μ1 : Fin 9 → ℝ := fun _ ↦ 1
    let g : Fin 9 → ℝ := fun i ↦ twoByTwoForcing (twoByTwoBasis i)
    (0 < twoByTwoCdrMatrix 0 1 ∧ 0 < twoByTwoCdrMatrix 0 5 ∧ 0 < twoByTwoCdrMatrix 0 6) ∧
      (SatisfiesStrictBMP (twoByTwoStencil 0) (by decide) twoByTwoNode (twoByTwoNode 0) ∧
        IsStrictlyBilinearlyConvex (twoByTwoStencil 0) twoByTwoNode (twoByTwoNode 0) ∧
        IsQ1Spanning (twoByTwoStencil 0) twoByTwoNode (twoByTwoNode 0) ∧
        SatisfiesBilinearMuBound (twoByTwoStencil 0) (by decide) twoByTwoNode
          (twoByTwoNode 0) 3) ∧
      IsInMappedAffineSpace twoByTwoMesh uSol ∧
      SatisfiesNonstrictDMP interior twoByTwoStencil twoByTwoCdrMatrix
        (fun v ↦ Matrix.of (bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μQ1 v)) ∧
      SatisfiesStrictDMP interior twoByTwoStencil twoByTwoCdrMatrix
        (fun v ↦ Matrix.of (bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μQ1 v)) ∧
      (∀ i j : Fin 9, bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μQ1 uVec i j = 0) ∧
      (∃! u : Fin 9 → ℝ,
        (∀ i ∈ interior,
          ∑ j : Fin 9, Matrix.galerkinStiffness twoByTwoBilin twoByTwoBasis i j * u j = g i) ∧
        (∀ i ∉ interior, u i = uVec i)) ∧
      IsAfcSolution interior twoByTwoCdrMatrix
        (fun v ↦ Matrix.of (bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μQ1 v))
        g uVec uVec ∧
      bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 1 < 0 ∧
      ¬ IsAfcSolution interior twoByTwoCdrMatrix
        (fun v ↦ Matrix.of (bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μ1 v))
        g uVec uVec := by
  intro interior uSol uVec μQ1 μ1 g
  have hnonZ : 0 < twoByTwoCdrMatrix 0 1 ∧ 0 < twoByTwoCdrMatrix 0 5 ∧
      0 < twoByTwoCdrMatrix 0 6 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [twoByTwoCdrMatrix_row0] <;> norm_num
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hsbc4, hspan4, _⟩ :=
    quad4Nodes_strictlyBilinearlyConvex_and_strictBMP hhalf hhalf hhalf hhalf (twoByTwoNode 0)
  have hmu4 := quad4Nodes_uniform_mu3 hhalf hhalf (twoByTwoNode 0)
  let e : Fin 8 → Fin 9 := fun k ↦ ⟨k.1 + 1, by omega⟩
  have he_inj : Function.Injective e := fun k₁ k₂ h ↦ by
    ext; have := congrArg Fin.val h; dsimp [e] at this; omega
  have himg_lift :
      (fun j ↦ liftBilinear2D (twoByTwoNode 0) (twoByTwoNode j)) ''
          (twoByTwoStencil 0 : Set (Fin 9)) =
        (fun k ↦ liftBilinear2D (twoByTwoNode 0)
          (twoByTwoNode 0 + quad4Nodes (1 / 2) (1 / 2) (1 / 2) (1 / 2) k)) '' Set.univ := by
    rw [twoByTwoStencil_zero_image, Finset.coe_image, Finset.coe_univ, Set.image_image]
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, twoByTwoNode_shift]
  have hsbc : IsStrictlyBilinearlyConvex (twoByTwoStencil 0) twoByTwoNode (twoByTwoNode 0) := by
    rw [isStrictlyBilinearlyConvex_def] at hsbc4 ⊢; obtain ⟨α, hα_pos, hα_sum, hα_zero⟩ := hsbc4
    refine ⟨fun j ↦ if j = 0 then 0 else α ⟨j.1 - 1, by omega⟩, fun j hj ↦ ?_, ?_, ?_⟩
    · have hj0 : j ≠ 0 := by fin_cases j <;> simp_all [twoByTwoStencil_def]
      simpa [hj0] using hα_pos ⟨j.1 - 1, by omega⟩ (Finset.mem_univ _)
    · rw [twoByTwoStencil_zero_image, Finset.sum_image (fun x _ y _ h ↦ he_inj h)]
      simpa [e] using hα_sum
    · rw [twoByTwoStencil_zero_image, Finset.sum_image (fun x _ y _ h ↦ he_inj h)]
      simpa [e, twoByTwoNode_shift] using hα_zero
  have hspan : IsQ1Spanning (twoByTwoStencil 0) twoByTwoNode (twoByTwoNode 0) := by
    rw [isQ1Spanning_def] at hspan4 ⊢; rw [himg_lift, ← Finset.coe_univ]; exact hspan4
  have hstrict :
      SatisfiesStrictBMP (twoByTwoStencil 0) (by decide) twoByTwoNode (twoByTwoNode 0) :=
    (satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_and_isQ1Spanning (by decide)).mpr
      ⟨hsbc, hspan⟩
  have hmu3 : SatisfiesBilinearMuBound (twoByTwoStencil 0) (by decide) twoByTwoNode
      (twoByTwoNode 0) 3 := by
    rw [satisfiesBilinearMuBound_def]; intro p hp
    simpa [patchMin_def, patchMax_def, twoByTwoStencil_zero_image, Finset.inf'_image,
      Finset.sup'_image, Function.comp_def, twoByTwoNode_shift] using
      (satisfiesBilinearMuBound_def _ _ _ _ _).mp hmu4 p hp
  have hrep : IsInMappedAffineSpace twoByTwoMesh uSol := by
    refine (mem_mappedAffineSpace_q1_iff twoByTwoMesh 0 0 0 (by norm_num)).mpr fun elem ↦ ?_
    rw [AffineQuadMap.isAxisAligned_def, twoByTwoMesh_def]; left
    fin_cases elem <;> exact ⟨rfl, rfl⟩
  have hS_not_mem : ∀ i ∈ interior, i ∉ twoByTwoStencil i := fun i _ ↦ by
    rw [twoByTwoStencil_def]; exact Finset.notMem_erase i Finset.univ
  have hndmp :=
    bjk_satisfiesNonstrictDMP twoByTwoCdrMatrix interior twoByTwoStencil μQ1 hS_not_mem
  have hsdmp := bjk_satisfiesStrictDMP twoByTwoCdrMatrix interior twoByTwoStencil μQ1 hS_not_mem
  have hblp : ∀ i j : Fin 9,
      bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μQ1 uVec i j = 0 :=
    bjk_bilinearity_preserving twoByTwoCdrMatrix interior twoByTwoStencil twoByTwoNode μQ1 uVec
      hS_not_mem (fun i hi ↦ by
        have hi0 : i = 0 := Finset.mem_singleton.mp (by simpa [interior] using hi)
        subst hi0; exact ⟨by decide, hmu3⟩)
      (q1Poly2D_mem_q1Space2D 0 0 0 10) (fun _ ↦ rfl)
  have huVec_vals : uVec 0 = 5 / 2 ∧ uVec 1 = 10 ∧ uVec 2 = 0 ∧ uVec 3 = 0 ∧ uVec 4 = 0 ∧
      uVec 5 = 5 ∧ uVec 6 = 5 ∧ uVec 7 = 0 ∧ uVec 8 = 0 := by
    dsimp [uVec, uSol]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [twoByTwoNode_def, q1Poly2D_apply] <;> norm_num
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩ := huVec_vals
  have hrow0_eq : ∑ j : Fin 9, twoByTwoCdrMatrix 0 j * uVec j = g 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; dsimp
    simp only [twoByTwoCdrMatrix_row0, g, twoByTwoForcing_def, twoByTwoBasis_apply, ↓reduceIte,
      mul_one, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
    norm_num
  have hgal_uniq : ∃! u : Fin 9 → ℝ,
      (∀ i ∈ interior,
        ∑ j : Fin 9, Matrix.galerkinStiffness twoByTwoBilin twoByTwoBasis i j * u j = g i) ∧
      (∀ i ∉ interior, u i = uVec i) := by
    have hint_mem : ∀ i : {i : Fin 9 // i ∈ interior}, i = ⟨0, Finset.mem_singleton_self 0⟩ :=
      fun i ↦ Subtype.ext (Finset.mem_singleton.mp i.2)
    have hli :
        LinearIndependent ℝ (fun i : {i : Fin 9 // i ∈ interior} ↦ twoByTwoBasis i.1) := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hc0 := congrFun (congrArg WithLp.ofLp hc) 0
      rw [Finset.sum_eq_single ⟨0, Finset.mem_singleton_self 0⟩
        (fun b _ hb ↦ absurd (hint_mem b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)] at hc0
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, twoByTwoBasis_apply, ↓reduceIte,
        mul_one] at hc0
      rw [hint_mem i]; exact hc0
    have hcoer : ∀ w ∈ Submodule.span ℝ
        (Set.range (fun i : {i : Fin 9 // i ∈ interior} ↦ twoByTwoBasis i.1)),
        (8 / 30000000 : ℝ) * ‖w‖ ^ 2 ≤ twoByTwoBilin w w := by
      intro w hw; rw [Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c, rfl⟩ := hw
      rw [Finset.sum_eq_single ⟨0, Finset.mem_singleton_self 0⟩
        (fun b _ hb ↦ absurd (hint_mem b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
      let t : ℝ := c ⟨0, Finset.mem_singleton_self 0⟩
      have hnorm : ‖t • twoByTwoBasis 0‖ ^ 2 = t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, PiLp.inner_apply]
        simp [twoByTwoBasis_apply]; ring
      have h00 : twoByTwoBilin (twoByTwoBasis 0) (twoByTwoBasis 0) = twoByTwoCdrMatrix 0 0 := by
        rw [twoByTwoBilin_def]; simp
      have hA00 : twoByTwoCdrMatrix 0 0 = 8 / 30000000 := by
        rw [twoByTwoCdrMatrix_row0]; norm_num
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h00, hA00]
      rw [hnorm]; ring_nf; rfl
    exact existsUnique_dirichlet_galerkin_system interior hli (by norm_num) hcoer
      twoByTwoForcing uVec
  have hafc_q1 : IsAfcSolution interior twoByTwoCdrMatrix
      (fun v ↦ Matrix.of (bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μQ1 v))
      g uVec uVec := by
    rw [isAfcSolution_def]; refine ⟨fun i hi ↦ ?_, fun _ _ ↦ rfl⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp (by simpa [interior] using hi)
    subst hi0; simpa [Matrix.of_apply, hblp 0] using hrow0_eq
  obtain ⟨hd1, hd5, hd6, hd2, hd3, hd4, hd7, hd8⟩ := twoByTwoDiffusion_vals
  have hmin0 : closedPatchMin (twoByTwoStencil 0) 0 uVec = 0 := by
    apply le_antisymm ((closedPatchMin_le_of_mem 0 uVec
      (by decide : (3 : Fin 9) ∈ twoByTwoStencil 0)).trans_eq hu3)
    rw [le_closedPatchMin_iff]; refine ⟨by linarith [hu0], fun j _ ↦ ?_⟩
    fin_cases j <;> dsimp <;> linarith [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
  have hQ0 : bjkQ twoByTwoCdrMatrix interior twoByTwoStencil 0 = -(11 / 48 - 1 / 10000000) := by
    rw [bjkQ_def, twoByTwoStencil_zero_image, Finset.sum_image (fun x _ y _ h ↦ he_inj h),
      Fin.sum_univ_eight]; dsimp [e]; rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]; norm_num
  have hP0 : bjkPMinus twoByTwoCdrMatrix interior twoByTwoStencil uVec 0 =
      -(85 / 96 - 25 / 60000000) := by
    rw [bjkPMinus_def, twoByTwoStencil_zero_image, Finset.sum_image (fun x _ y _ h ↦ he_inj h),
      Fin.sum_univ_eight]; dsimp [e, interior]
    simp only [bjkFlux_def, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8,
      hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]; norm_num
  have hf01 : bjkFlux twoByTwoCdrMatrix interior uVec 0 1 < 0 := by
    rw [bjkFlux_def, hd1, hu0, hu1]; norm_num
  have halpha01 : bjkAlpha twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 1 < 1 := by
    rw [bjkAlpha_def]; refine (min_le_left _ _).trans_lt ?_
    rw [bjkTildeAlpha_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hf01 h), bjkRMinus_def, ite_eq_left_iff.mpr
        (fun h ↦ absurd ⟨Finset.mem_singleton_self 0, by linarith [hP0]⟩ h),
      bjkQMinus_def, hQ0, hmin0, hu0, hP0]; norm_num [μ1]
  have hstab01 : bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 1 < 0 := by
    rw [bjkStabCoeff_of_ne _ _ _ _ _ (by decide), hd1]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr halpha01) (by norm_num)
  have hnot_afc1 : ¬ IsAfcSolution interior twoByTwoCdrMatrix
      (fun v ↦ Matrix.of (bjkStabCoeff twoByTwoCdrMatrix interior twoByTwoStencil μ1 v))
      g uVec uVec := by
    intro hafc
    have hflux0 := ((isAfcSolution_bjk_iff_flux twoByTwoCdrMatrix interior twoByTwoStencil μ1
      g uVec uVec).mp hafc).1 0 (Finset.mem_singleton_self 0)
    rw [hrow0_eq] at hflux0
    have hsum_zero : ∑ j : Fin 9,
        (1 - bjkAlpha twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 j) *
          bjkDiffusion twoByTwoCdrMatrix interior 0 j * (uVec j - uVec 0) = 0 := by linarith
    have hnn : ∀ j ∈ ({5, 6} : Finset (Fin 9)),
        (1 - bjkAlpha twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 j) *
          bjkDiffusion twoByTwoCdrMatrix interior 0 j * (uVec j - uVec 0) ≤ 0 := fun j hj ↦ by
      fin_cases j <;> simp at hj <;> dsimp
      · have :=
          sub_nonneg.mpr (bjkAlpha_le_one twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 5)
        rw [hd5, hu5, hu0]; nlinarith
      · have :=
          sub_nonneg.mpr (bjkAlpha_le_one twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 6)
        rw [hd6, hu6, hu0]; nlinarith
    have hneg1 : (1 - bjkAlpha twoByTwoCdrMatrix interior twoByTwoStencil μ1 uVec 0 1) *
        bjkDiffusion twoByTwoCdrMatrix interior 0 1 * (uVec 1 - uVec 0) < 0 := by
      rw [← bjkStabCoeff_of_ne _ _ _ _ _ (by decide), hu1, hu0]; nlinarith
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight] at hsum_zero; dsimp at hsum_zero
    rw [sub_self, mul_zero, hd2, hd3, hd4, hd7, hd8] at hsum_zero
    have h5 := hnn 5 (by decide); have h6 := hnn 6 (by decide)
    norm_num at hsum_zero; linarith
  exact ⟨hnonZ, ⟨hstrict, hsbc, hspan, hmu3⟩, hrep, hndmp, hsdmp, hblp, hgal_uniq, hafc_q1,
    hstab01, hnot_afc1⟩

end TwoByTwoIntegration

end Papers.arxiv_2609_16830

end

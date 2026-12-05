module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunta Takahashi, Zhi Li, Beni Yoshida, "A
   No-Go Theorem for Order-Two Clifford Electric-Magnetic Duality", arXiv:2610.02097 (v2),
   https://arxiv.org/abs/2610.02097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Tactic.Ring

/-!
# Periodic Square Lattice, Unified Site Metric, CSS Boundary Matrices, and Box Poincaré Lemma

Discrete geometric infrastructure on the $L_x \times L_y$ periodic square lattice for
arXiv:2610.02097v2: torus coordinates/edges (`Coord`, `Edge`, `hEdge`, `vEdge`), unified
half-integer $\ell_1$ metric (`cycDist`, `Site`, `siteFine`, `siteDist`), CSS boundary/coboundary
matrices (`G1`, `G2`), and constructive rectangle exactness (`inEdgeBox`, `inInteriorBox`,
`inPlaqBox`).
-/

public section

namespace Papers.arxiv_2610_02097

open scoped Matrix

/-! ## 1. Torus coordinates and edges -/

/-- Coordinates `(i, j)` on the $L_x \times L_y$ discrete torus. -/
abbrev Coord (Lx Ly : ℕ) : Type := ZMod Lx × ZMod Ly
/-- Directed torus edges (`Sum.inl` horizontal, `Sum.inr` vertical). -/
abbrev Edge (Lx Ly : ℕ) : Type := Coord Lx Ly ⊕ Coord Lx Ly
/-- Horizontal edge emanating rightward from vertex `v`. -/
abbrev hEdge {Lx Ly : ℕ} (v : Coord Lx Ly) : Edge Lx Ly := Sum.inl v
/-- Vertical edge emanating upward from vertex `v`. -/
abbrev vEdge {Lx Ly : ℕ} (v : Coord Lx Ly) : Edge Lx Ly := Sum.inr v

/-! ## 2. Cyclic distance and unified half-integer L1 metric -/

/-- Cyclic Lee distance on `ZMod L`. -/
def cycDist (L : ℕ) (a b : ZMod L) : ℕ := min (a - b).val (b - a).val

/-- Definitional formula for `cycDist`. -/
theorem cycDist_def (L : ℕ) (a b : ZMod L) :
    cycDist L a b = min (a - b).val (b - a).val := by rfl
/-- The cyclic distance from a point to itself is zero. -/
@[simp] theorem cycDist_self (L : ℕ) (a : ZMod L) : cycDist L a a = 0 := by simp [cycDist]
/-- Symmetry of the cyclic distance `cycDist`. -/
theorem cycDist_comm (L : ℕ) (a b : ZMod L) : cycDist L a b = cycDist L b a := by
  simp [cycDist, min_comm]
/-- `cycDist L a b = 0` if and only if `a = b`. -/
theorem cycDist_eq_zero_iff (L : ℕ) (a b : ZMod L) : cycDist L a b = 0 ↔ a = b := by
  rw [cycDist_def, show ∀ m n : ℕ, min m n = 0 ↔ m = 0 ∨ n = 0 from fun _ _ ↦ by omega,
    ZMod.val_eq_zero, ZMod.val_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id Eq.symm, fun h ↦ Or.inl h⟩

private lemma cycDist_le_val_add_val (L : ℕ) (x y : ZMod L) : cycDist L x y ≤ x.val + y.val := by
  rw [cycDist_def]; cases L with
  | zero =>
    exact min_le_of_left_le (by simpa [sub_eq_add_neg, ZMod.val_neg'] using ZMod.val_add_le x (-y))
  | succ n => by_cases h : y.val ≤ x.val <;>
      [exact min_le_of_left_le (by rw [ZMod.val_sub h]; omega);
       exact min_le_of_right_le (by rw [ZMod.val_sub (Nat.le_of_not_ge h)]; omega)]

/-- Triangle inequality for the cyclic distance `cycDist`. -/
theorem cycDist_triangle (L : ℕ) (a b c : ZMod L) :
    cycDist L a c ≤ cycDist L a b + cycDist L b c := by
  have h1 : cycDist L a c ≤ (a - b).val + (b - c).val := min_le_of_left_le
    (by rw [show a - c = (a - b) + (b - c) by ring]; exact ZMod.val_add_le _ _)
  have h2 : cycDist L a c ≤ (b - a).val + (c - b).val := min_le_of_right_le
    (by rw [show c - a = (c - b) + (b - a) by ring]
        exact (ZMod.val_add_le _ _).trans (Nat.add_comm _ _).le)
  have h3 := cycDist_le_val_add_val L (a - b) (c - b)
  have h4 := cycDist_le_val_add_val L (b - a) (b - c)
  simp only [cycDist_def, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left] at h3 h4
  simp only [cycDist_def] at h1 h2 ⊢; omega

/-- Upper bound `cycDist L a b ≤ L / 2` for `NeZero L`. -/
theorem cycDist_le_half (L : ℕ) [NeZero L] (a b : ZMod L) : cycDist L a b ≤ L / 2 := by
  have h := ZMod.neg_val (a - b); rw [cycDist_def, show b - a = -(a - b) by ring]
  split_ifs at h <;> omega

/-- For natural numbers `x ≤ y` with `2 * (y - x) ≤ L`, `cycDist L x y = y - x`. -/
theorem cycDist_natCast (L x y : ℕ) (hxy : x ≤ y) (hL : 2 * (y - x) ≤ L) :
    cycDist L (x : ZMod L) (y : ZMod L) = y - x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy; cases L with
  | zero => simp [show d = 0 by omega]
  | succ n =>
    have hv : (d : ZMod (n + 1)).val = d := ZMod.val_natCast_of_lt (by omega)
    have hn := ZMod.neg_val (d : ZMod (n + 1))
    rw [cycDist_def, show (x : ZMod (n + 1)) - ↑(x + d) = -(d : ZMod (n + 1)) by push_cast; ring,
      show (↑(x + d) : ZMod (n + 1)) - ↑x = (d : ZMod (n + 1)) by push_cast; ring]
    split_ifs at hn with h0 <;> [ (rw [h0, ZMod.val_zero] at hv; simp [← hv]); omega ]

/-- Symmetric form of `cycDist_natCast` for `x ≤ y` with `2 * (y - x) ≤ L`. -/
theorem cycDist_natCast_symm (L x y : ℕ) (hxy : x ≤ y) (hL : 2 * (y - x) ≤ L) :
    cycDist L (y : ZMod L) (x : ZMod L) = y - x := by
  rw [cycDist_comm]; exact cycDist_natCast L x y hxy hL

/-- Doubling the modulus scales `cycDist` of doubled residues by `2`. -/
theorem cycDist_two_mul (L : ℕ) [NeZero L] (a b : ZMod L) :
    cycDist (2 * L) ((2 * a.val : ℕ) : ZMod (2 * L)) ((2 * b.val : ℕ) : ZMod (2 * L)) =
      2 * cycDist L a b := by
  suffices h : ∀ u v : ZMod L, u.val ≤ v.val → cycDist (2 * L)
      ((2 * u.val : ℕ) : ZMod (2 * L)) ((2 * v.val : ℕ) : ZMod (2 * L)) = 2 * cycDist L u v from
    (le_total a.val b.val).elim (h a b) fun hba ↦ by
      rw [cycDist_comm, cycDist_comm L a b]; exact h b a hba
  intro u v huv; have huL := ZMod.val_lt u; have hvL := ZMod.val_lt v
  by_cases heq : u = v; · subst heq; simp
  set x₁ : ZMod (2 * L) := ↑(2 * u.val); set x₂ : ZMod (2 * L) := ↑(2 * v.val)
  have hx1 : x₁.val = 2 * u.val := ZMod.val_natCast_of_lt (by omega)
  have hx2 : x₂.val = 2 * v.val := ZMod.val_natCast_of_lt (by omega)
  have hn1 := ZMod.neg_val (v - u); have hn2 := ZMod.neg_val (x₂ - x₁)
  split_ifs at hn1 with h1; · exact absurd (sub_eq_zero.mp h1).symm heq
  split_ifs at hn2 with h2
  · have := congrArg ZMod.val (sub_eq_zero.mp h2); rw [hx1, hx2] at this
    exact absurd (ZMod.val_injective L (by omega)) heq
  rw [cycDist_def, cycDist_def, show u - v = -(v - u) by ring, show x₁ - x₂ = -(x₂ - x₁) by ring,
    hn1, hn2, ZMod.val_sub huv, ZMod.val_sub (by omega : x₁.val ≤ x₂.val), hx1, hx2]; omega

/-- Sites of the square lattice and its dual: vertices, plaquettes, and edges. -/
inductive Site (Lx Ly : ℕ) : Type
  | vertex (v : Coord Lx Ly) | plaq (p : Coord Lx Ly) | edge (e : Edge Lx Ly)
  deriving DecidableEq

/-- Embedding of vertices, plaquettes, and edges into the refined $2L_x \times 2L_y$ grid. -/
def siteFine {Lx Ly : ℕ} : Site Lx Ly → ZMod (2 * Lx) × ZMod (2 * Ly)
  | .vertex v => (↑(2 * v.1.val), ↑(2 * v.2.val))
  | .plaq p => (↑(2 * p.1.val + 1), ↑(2 * p.2.val + 1))
  | .edge (Sum.inl v) => (↑(2 * v.1.val + 1), ↑(2 * v.2.val))
  | .edge (Sum.inr v) => (↑(2 * v.1.val), ↑(2 * v.2.val + 1))

/-- Definitional formula for `siteFine`. -/
theorem siteFine_def {Lx Ly : ℕ} (s : Site Lx Ly) : siteFine s = match s with
    | .vertex v => (↑(2 * v.1.val), ↑(2 * v.2.val))
    | .plaq p => (↑(2 * p.1.val + 1), ↑(2 * p.2.val + 1))
    | .edge (Sum.inl v) => (↑(2 * v.1.val + 1), ↑(2 * v.2.val))
    | .edge (Sum.inr v) => (↑(2 * v.1.val), ↑(2 * v.2.val + 1)) := by
  cases s with | vertex _ | plaq _ => rfl | edge e => cases e <;> rfl
/-- Evaluation of `siteFine` on a vertex site. -/
@[simp] theorem siteFine_vertex {Lx Ly : ℕ} (v : Coord Lx Ly) : siteFine (Site.vertex v) =
    (((2 * v.1.val : ℕ) : ZMod (2 * Lx)), ((2 * v.2.val : ℕ) : ZMod (2 * Ly))) := by rfl
/-- Evaluation of `siteFine` on a plaquette site. -/
@[simp] theorem siteFine_plaq {Lx Ly : ℕ} (p : Coord Lx Ly) : siteFine (Site.plaq p) =
    (((2 * p.1.val + 1 : ℕ) : ZMod (2 * Lx)), ((2 * p.2.val + 1 : ℕ) : ZMod (2 * Ly))) := by rfl
/-- Evaluation of `siteFine` on a horizontal edge site. -/
@[simp] theorem siteFine_hEdge {Lx Ly : ℕ} (v : Coord Lx Ly) : siteFine (Site.edge (hEdge v)) =
    (((2 * v.1.val + 1 : ℕ) : ZMod (2 * Lx)), ((2 * v.2.val : ℕ) : ZMod (2 * Ly))) := by rfl
/-- Evaluation of `siteFine` on a vertical edge site. -/
@[simp] theorem siteFine_vEdge {Lx Ly : ℕ} (v : Coord Lx Ly) : siteFine (Site.edge (vEdge v)) =
    (((2 * v.1.val : ℕ) : ZMod (2 * Lx)), ((2 * v.2.val + 1 : ℕ) : ZMod (2 * Ly))) := by rfl

private lemma parity_cast_inj {L : ℕ} [NeZero L] (k : ℕ) (hk : k ≤ 1) {a b : ZMod L}
    (h : ((2 * a.val + k : ℕ) : ZMod (2 * L)) = ((2 * b.val + k : ℕ) : ZMod (2 * L))) :
    a = b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have := ZMod.val_lt a; omega),
    ZMod.val_natCast_of_lt (by have := ZMod.val_lt b; omega)] at hv
  exact ZMod.val_injective L (by omega)
private lemma even_cast_ne_odd_cast {L : ℕ} [NeZero L] (a b : ZMod L) :
    ((2 * a.val : ℕ) : ZMod (2 * L)) ≠ ((2 * b.val + 1 : ℕ) : ZMod (2 * L)) := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by have := ZMod.val_lt a; omega),
    ZMod.val_natCast_of_lt (by have := ZMod.val_lt b; omega)] at hv; omega

/-- Injectivity of `siteFine` for nonzero lattice dimensions `Lx` and `Ly`. -/
theorem siteFine_injective {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    Function.Injective (siteFine (Lx := Lx) (Ly := Ly)) := by
  intro s₁ s₂ h
  rcases s₁ with v₁ | p₁ | (e₁ | e₁) <;> rcases s₂ with v₂ | p₂ | (e₂ | e₂) <;>
    simp only [siteFine_vertex, siteFine_plaq, siteFine_hEdge, siteFine_vEdge,
      Prod.mk.injEq] at h <;>
    first
    | exact congrArg Site.vertex (Prod.ext (parity_cast_inj 0 (by omega) h.1)
        (parity_cast_inj 0 (by omega) h.2))
    | exact congrArg Site.plaq (Prod.ext (parity_cast_inj 1 (by omega) h.1)
        (parity_cast_inj 1 (by omega) h.2))
    | exact congrArg (Site.edge ∘ hEdge) (Prod.ext (parity_cast_inj 1 (by omega) h.1)
        (parity_cast_inj 0 (by omega) h.2))
    | exact congrArg (Site.edge ∘ vEdge) (Prod.ext (parity_cast_inj 0 (by omega) h.1)
        (parity_cast_inj 1 (by omega) h.2))
    | exact absurd h.1 (even_cast_ne_odd_cast _ _)
    | exact absurd h.1.symm (even_cast_ne_odd_cast _ _)
    | exact absurd h.2 (even_cast_ne_odd_cast _ _)
    | exact absurd h.2.symm (even_cast_ne_odd_cast _ _)

/-- Unified half-integer $\ell_1$ metric (scaled by 2) on `Site Lx Ly`. -/
def siteDist {Lx Ly : ℕ} (s₁ s₂ : Site Lx Ly) : ℕ :=
  cycDist (2 * Lx) (siteFine s₁).1 (siteFine s₂).1 +
    cycDist (2 * Ly) (siteFine s₁).2 (siteFine s₂).2

/-- Definitional formula for `siteDist`. -/
theorem siteDist_def {Lx Ly : ℕ} (s₁ s₂ : Site Lx Ly) :
    siteDist s₁ s₂ = cycDist (2 * Lx) (siteFine s₁).1 (siteFine s₂).1 +
      cycDist (2 * Ly) (siteFine s₁).2 (siteFine s₂).2 := by rfl
/-- The distance from any site to itself is zero. -/
@[simp] theorem siteDist_self {Lx Ly : ℕ} (s : Site Lx Ly) : siteDist s s = 0 := by simp [siteDist]
/-- Symmetry of `siteDist`. -/
theorem siteDist_comm {Lx Ly : ℕ} (s₁ s₂ : Site Lx Ly) : siteDist s₁ s₂ = siteDist s₂ s₁ := by
  simp [siteDist, cycDist_comm]
/-- `siteDist s₁ s₂ = 0` if and only if `s₁ = s₂` when `[NeZero Lx] [NeZero Ly]`. -/
theorem siteDist_eq_zero_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (s₁ s₂ : Site Lx Ly) :
    siteDist s₁ s₂ = 0 ↔ s₁ = s₂ := by
  rw [siteDist_def, Nat.add_eq_zero_iff, cycDist_eq_zero_iff, cycDist_eq_zero_iff, ← Prod.ext_iff]
  exact ⟨fun h ↦ siteFine_injective h, fun h ↦ by rw [h]⟩
/-- Triangle inequality for `siteDist`. -/
theorem siteDist_triangle {Lx Ly : ℕ} (s₁ s₂ s₃ : Site Lx Ly) :
    siteDist s₁ s₃ ≤ siteDist s₁ s₂ + siteDist s₂ s₃ := by
  have := cycDist_triangle (2 * Lx) (siteFine s₁).1 (siteFine s₂).1 (siteFine s₃).1
  have := cycDist_triangle (2 * Ly) (siteFine s₁).2 (siteFine s₂).2 (siteFine s₃).2
  simp only [siteDist_def]; omega

private lemma two_mul_zmod_val_cast {L : ℕ} (m : ℕ) :
    ((2 * ((m : ZMod L).val) : ℕ) : ZMod (2 * L)) = ((2 * m : ℕ) : ZMod (2 * L)) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]
private lemma cd_add1 {L : ℕ} [NeZero L] (x : ZMod (2 * L)) : cycDist (2 * L) x (x + 1) = 1 := by
  have hL : 2 ≤ 2 * L := by have := NeZero.pos L; omega
  have h1 : (1 : ZMod (2 * L)).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have hn := ZMod.neg_val (1 : ZMod (2 * L))
  split_ifs at hn with h0; · have := congrArg ZMod.val h0; rw [h1, ZMod.val_zero] at this; omega
  rw [cycDist_def, show (x + 1) - x = 1 by ring, show x - (x + 1) = -1 by ring, hn, h1]; omega
private lemma cd_step {L : ℕ} [NeZero L] (i : ZMod L) : cycDist (2 * L)
    ((2 * i.val : ℕ) : ZMod (2 * L)) ((2 * i.val + 1 : ℕ) : ZMod (2 * L)) = 1 := by
  rw [show ((2 * i.val + 1 : ℕ) : ZMod (2 * L)) = ↑(2 * i.val) + 1 by push_cast; rfl, cd_add1]
private lemma cd_succ {L : ℕ} [NeZero L] (i : ZMod L) : cycDist (2 * L)
    ((2 * i.val + 1 : ℕ) : ZMod (2 * L)) ((2 * (i + 1).val : ℕ) : ZMod (2 * L)) = 1 := by
  rw [show ((2 * (i + 1).val : ℕ) : ZMod (2 * L)) = ↑(2 * i.val + 1) + 1 by
    rw [show i + 1 = ↑(i.val + 1) by push_cast; rw [ZMod.natCast_zmod_val],
      two_mul_zmod_val_cast]; push_cast; ring, cd_add1]
private lemma cd_pred {L : ℕ} [NeZero L] (i : ZMod L) : cycDist (2 * L)
    ((2 * i.val : ℕ) : ZMod (2 * L)) ((2 * (i - 1).val + 1 : ℕ) : ZMod (2 * L)) = 1 := by
  have h := cd_succ (i - 1); rwa [sub_add_cancel, cycDist_comm] at h

/-- Distance between a vertex and its upper-right paired plaquette is `2`. -/
@[simp] theorem siteDist_vertex_plaq {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Coord Lx Ly) :
    siteDist (Site.vertex v) (Site.plaq v) = 2 := by
  simp only [siteDist_def, siteFine_vertex, siteFine_plaq, cd_step]
/-- Distance between vertex `v` and its right horizontal edge `hEdge v` is `1`. -/
@[simp] theorem siteDist_vertex_hEdge {Lx Ly : ℕ} [NeZero Lx] (v : Coord Lx Ly) :
    siteDist (Site.vertex v) (Site.edge (hEdge v)) = 1 := by
  simp only [siteDist_def, siteFine_vertex, siteFine_hEdge, cd_step, cycDist_self]
/-- Distance between vertex `v` and its left horizontal edge `hEdge (v.1 - 1, v.2)` is `1`. -/
@[simp] theorem siteDist_vertex_hEdge_left {Lx Ly : ℕ} [NeZero Lx] (v : Coord Lx Ly) :
    siteDist (Site.vertex v) (Site.edge (hEdge (v.1 - 1, v.2))) = 1 := by
  simp only [siteDist_def, siteFine_vertex, siteFine_hEdge, cd_pred, cycDist_self]
/-- Distance between vertex `v` and its top vertical edge `vEdge v` is `1`. -/
@[simp] theorem siteDist_vertex_vEdge {Lx Ly : ℕ} [NeZero Ly] (v : Coord Lx Ly) :
    siteDist (Site.vertex v) (Site.edge (vEdge v)) = 1 := by
  simp only [siteDist_def, siteFine_vertex, siteFine_vEdge, cycDist_self, cd_step]
/-- Distance between vertex `v` and its bottom vertical edge `vEdge (v.1, v.2 - 1)` is `1`. -/
@[simp] theorem siteDist_vertex_vEdge_down {Lx Ly : ℕ} [NeZero Ly] (v : Coord Lx Ly) :
    siteDist (Site.vertex v) (Site.edge (vEdge (v.1, v.2 - 1))) = 1 := by
  simp only [siteDist_def, siteFine_vertex, siteFine_vEdge, cycDist_self, cd_pred, zero_add]
/-- Distance between plaquette `p` and its bottom edge `hEdge p` is `1`. -/
@[simp] theorem siteDist_plaq_hEdge {Lx Ly : ℕ} [NeZero Ly] (p : Coord Lx Ly) :
    siteDist (Site.plaq p) (Site.edge (hEdge p)) = 1 := by
  simp only [siteDist_def, siteFine_plaq, siteFine_hEdge, cycDist_self, cycDist_comm, cd_step]
/-- Distance between plaquette `p` and its right edge `vEdge (p.1 + 1, p.2)` is `1`. -/
@[simp] theorem siteDist_plaq_vEdge_right {Lx Ly : ℕ} [NeZero Lx] (p : Coord Lx Ly) :
    siteDist (Site.plaq p) (Site.edge (vEdge (p.1 + 1, p.2))) = 1 := by
  simp only [siteDist_def, siteFine_plaq, siteFine_vEdge, cd_succ, cycDist_self]
/-- Distance between plaquette `p` and its top edge `hEdge (p.1, p.2 + 1)` is `1`. -/
@[simp] theorem siteDist_plaq_hEdge_top {Lx Ly : ℕ} [NeZero Ly] (p : Coord Lx Ly) :
    siteDist (Site.plaq p) (Site.edge (hEdge (p.1, p.2 + 1))) = 1 := by
  simp only [siteDist_def, siteFine_plaq, siteFine_hEdge, cycDist_self, cd_succ, zero_add]
/-- Distance between plaquette `p` and its left edge `vEdge p` is `1`. -/
@[simp] theorem siteDist_plaq_vEdge {Lx Ly : ℕ} [NeZero Lx] (p : Coord Lx Ly) :
    siteDist (Site.plaq p) (Site.edge (vEdge p)) = 1 := by
  simp only [siteDist_def, siteFine_plaq, siteFine_vEdge, cycDist_self, cycDist_comm, cd_step]

/-- Distance between two plaquettes equals twice the coarse torus $\ell_1$ distance. -/
theorem siteDist_plaq_plaq {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (p q : Coord Lx Ly) :
    siteDist (Site.plaq p) (Site.plaq q) = 2 * (cycDist Lx p.1 q.1 + cycDist Ly p.2 q.2) := by
  have h (L : ℕ) [NeZero L] (a b : ZMod L) : cycDist (2 * L) ((2 * a.val + 1 : ℕ) : ZMod (2 * L))
      ((2 * b.val + 1 : ℕ) : ZMod (2 * L)) = 2 * cycDist L a b := by
    rw [← cycDist_two_mul L a b, cycDist_def, cycDist_def]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  simp only [siteDist_def, siteFine_plaq, h]; omega

/-- Distance between two vertices equals twice the coarse torus $\ell_1$ distance. -/
theorem siteDist_vertex_vertex {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (u v : Coord Lx Ly) :
    siteDist (Site.vertex u) (Site.vertex v) =
      2 * (cycDist Lx u.1 v.1 + cycDist Ly u.2 v.2) := by
  simp only [siteDist_def, siteFine_vertex, cycDist_two_mul]; omega

private lemma exists_parity_far_from {L : ℕ} [NeZero L] (k : ℕ) (c : ZMod (2 * L)) :
    ∃ x : ZMod L, L - 1 ≤ cycDist (2 * L) ((2 * x.val + k : ℕ) : ZMod (2 * L)) c := by
  set c' := c - k; set m := c'.val; have hc := ZMod.val_lt c'
  set q := if m % 2 = 0 then m / 2 + L / 2 else m / 2 + (L + 1) / 2
  have hq : m ≤ 2 * q ∧ 2 * (2 * q - m) ≤ 2 * L ∧ L - 1 ≤ 2 * q - m := by
    dsimp only [q]; split_ifs <;> omega
  refine ⟨(q : ZMod L), ?_⟩
  rw [show ((2 * (q : ZMod L).val + k : ℕ) : ZMod (2 * L)) = ↑(2 * q) + k by
      rw [Nat.cast_add, two_mul_zmod_val_cast], cycDist_def,
    show (↑(2 * q) + k : ZMod (2 * L)) - c = ↑(2 * q) - c' by ring,
    show c - (↑(2 * q) + k : ZMod (2 * L)) = c' - ↑(2 * q) by ring,
    ← cycDist_def, ← ZMod.natCast_zmod_val c', cycDist_natCast_symm (2 * L) m (2 * q) hq.1 hq.2.1]
  exact hq.2.2

/-- When `R + 1 < Lx ∨ R + 1 < Ly`, every site admits a vertex at `siteDist > R`. -/
theorem exists_vertex_far_from {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (R : ℕ)
    (hR : R + 1 < Lx ∨ R + 1 < Ly) (s : Site Lx Ly) :
    ∃ v : Coord Lx Ly, R < siteDist (Site.vertex v) s := by
  rcases hR with hLx | hLy
  · obtain ⟨v, h⟩ := exists_parity_far_from 0 (siteFine s).1
    exact ⟨(v, 0), by simp only [Nat.add_zero] at h; simp only [siteDist_def, siteFine_vertex]
                      omega⟩
  · obtain ⟨v, h⟩ := exists_parity_far_from 0 (siteFine s).2
    exact ⟨(0, v), by simp only [Nat.add_zero] at h; simp only [siteDist_def, siteFine_vertex]
                      omega⟩

/-- When `R + 1 < Lx ∨ R + 1 < Ly`, every site admits a plaquette at `siteDist > R`. -/
theorem exists_plaq_far_from {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (R : ℕ)
    (hR : R + 1 < Lx ∨ R + 1 < Ly) (s : Site Lx Ly) :
    ∃ p : Coord Lx Ly, R < siteDist (Site.plaq p) s := by
  rcases hR with hLx | hLy
  · obtain ⟨p, h⟩ := exists_parity_far_from 1 (siteFine s).1
    exact ⟨(p, 0), by simp only [siteDist_def, siteFine_plaq]; omega⟩
  · obtain ⟨p, h⟩ := exists_parity_far_from 1 (siteFine s).2
    exact ⟨(0, p), by simp only [siteDist_def, siteFine_plaq]; omega⟩

/-- When `2 * R + 1 < Lx ∨ 2 * R + 1 < Ly`, every site admits a vertex at `siteDist > R`. -/
theorem exists_coord_far_from {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (R : ℕ)
    (hR : 2 * R + 1 < Lx ∨ 2 * R + 1 < Ly) (s : Site Lx Ly) :
    ∃ v : Coord Lx Ly, R < siteDist (Site.vertex v) s :=
  exists_vertex_far_from R (hR.imp (fun h ↦ by omega) (fun h ↦ by omega)) s

/-! ## 3. CSS boundary and coboundary matrices over ZMod N -/

/-- Vertex-to-edge incidence matrix `G1` over `ZMod N`. -/
def G1 (Lx Ly N : ℕ) : Matrix (Edge Lx Ly) (Coord Lx Ly) (ZMod N) :=
  Matrix.of fun e v ↦ match e with
    | Sum.inl u => (if v = u then 1 else 0) - (if v = (u.1 + 1, u.2) then 1 else 0)
    | Sum.inr u => (if v = u then 1 else 0) - (if v = (u.1, u.2 + 1) then 1 else 0)

/-- Definitional formula for `G1`. -/
theorem G1_def (Lx Ly N : ℕ) : G1 Lx Ly N = Matrix.of fun e v ↦ match e with
    | Sum.inl u => (if v = u then 1 else 0) - (if v = (u.1 + 1, u.2) then 1 else 0)
    | Sum.inr u => (if v = u then 1 else 0) - (if v = (u.1, u.2 + 1) then 1 else 0) := by rfl
/-- Entry of `G1` at a horizontal edge. -/
@[simp] theorem G1_hEdge (Lx Ly N : ℕ) (u v : Coord Lx Ly) : G1 Lx Ly N (hEdge u) v =
    (if v = u then 1 else 0) - (if v = (u.1 + 1, u.2) then 1 else 0) := by rfl
/-- Entry of `G1` at a vertical edge. -/
@[simp] theorem G1_vEdge (Lx Ly N : ℕ) (u v : Coord Lx Ly) : G1 Lx Ly N (vEdge u) v =
    (if v = u then 1 else 0) - (if v = (u.1, u.2 + 1) then 1 else 0) := by rfl

/-- Plaquette-to-edge incidence matrix `G2` over `ZMod N`. -/
def G2 (Lx Ly N : ℕ) : Matrix (Edge Lx Ly) (Coord Lx Ly) (ZMod N) :=
  Matrix.of fun e p ↦ match e with
    | Sum.inl u => (if p = u then 1 else 0) - (if p = (u.1, u.2 - 1) then 1 else 0)
    | Sum.inr u => (if p = (u.1 - 1, u.2) then 1 else 0) - (if p = u then 1 else 0)

/-- Definitional formula for `G2`. -/
theorem G2_def (Lx Ly N : ℕ) : G2 Lx Ly N = Matrix.of fun e p ↦ match e with
    | Sum.inl u => (if p = u then 1 else 0) - (if p = (u.1, u.2 - 1) then 1 else 0)
    | Sum.inr u => (if p = (u.1 - 1, u.2) then 1 else 0) - (if p = u then 1 else 0) := by rfl
/-- Entry of `G2` at a horizontal edge. -/
@[simp] theorem G2_hEdge (Lx Ly N : ℕ) (u p : Coord Lx Ly) : G2 Lx Ly N (hEdge u) p =
    (if p = u then 1 else 0) - (if p = (u.1, u.2 - 1) then 1 else 0) := by rfl
/-- Entry of `G2` at a vertical edge. -/
@[simp] theorem G2_vEdge (Lx Ly N : ℕ) (u p : Coord Lx Ly) : G2 Lx Ly N (vEdge u) p =
    (if p = (u.1 - 1, u.2) then 1 else 0) - (if p = u then 1 else 0) := by rfl

/-- Action of `G1 *ᵥ a` on a horizontal edge. -/
@[simp] theorem G1_mulVec_hEdge (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (a : Coord Lx Ly → ZMod N)
    (u : Coord Lx Ly) : (G1 Lx Ly N *ᵥ a) (hEdge u) = a u - a (u.1 + 1, u.2) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
/-- Action of `G1 *ᵥ a` on a vertical edge. -/
@[simp] theorem G1_mulVec_vEdge (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (a : Coord Lx Ly → ZMod N)
    (u : Coord Lx Ly) : (G1 Lx Ly N *ᵥ a) (vEdge u) = a u - a (u.1, u.2 + 1) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
/-- Action of `G2 *ᵥ b` on a horizontal edge. -/
@[simp] theorem G2_mulVec_hEdge (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (b : Coord Lx Ly → ZMod N)
    (u : Coord Lx Ly) : (G2 Lx Ly N *ᵥ b) (hEdge u) = b u - b (u.1, u.2 - 1) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
/-- Action of `G2 *ᵥ b` on a vertical edge. -/
@[simp] theorem G2_mulVec_vEdge (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (b : Coord Lx Ly → ZMod N)
    (u : Coord Lx Ly) : (G2 Lx Ly N *ᵥ b) (vEdge u) = b (u.1 - 1, u.2) - b u := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Action of `(G1 Lx Ly N)ᵀ *ᵥ x` at a vertex `v`. -/
@[simp] theorem G1_transpose_mulVec (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (x : Edge Lx Ly → ZMod N) (v : Coord Lx Ly) : ((G1 Lx Ly N)ᵀ *ᵥ x) v =
      x (hEdge v) - x (hEdge (v.1 - 1, v.2)) + (x (vEdge v) - x (vEdge (v.1, v.2 - 1))) := by
  have hx1 (u) : v = (u.1 + 1, u.2) ↔ (v.1 - 1, v.2) = u := by
    simp only [Prod.ext_iff, sub_eq_iff_eq_add]
  have hy1 (u) : v = (u.1, u.2 + 1) ↔ (v.1, v.2 - 1) = u := by
    simp only [Prod.ext_iff, sub_eq_iff_eq_add]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, G1_hEdge,
    G1_vEdge, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, hx1, hy1,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Action of `(G2 Lx Ly N)ᵀ *ᵥ z` at a plaquette `p`. -/
@[simp] theorem G2_transpose_mulVec (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (z : Edge Lx Ly → ZMod N) (p : Coord Lx Ly) : ((G2 Lx Ly N)ᵀ *ᵥ z) p =
      z (hEdge p) - z (hEdge (p.1, p.2 + 1)) + (z (vEdge (p.1 + 1, p.2)) - z (vEdge p)) := by
  have hy1 (u) : p = (u.1, u.2 - 1) ↔ (p.1, p.2 + 1) = u := by
    simp only [Prod.ext_iff, eq_sub_iff_add_eq]
  have hx1 (u) : p = (u.1 - 1, u.2) ↔ (p.1 + 1, p.2) = u := by
    simp only [Prod.ext_iff, eq_sub_iff_add_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, G2_hEdge,
    G2_vEdge, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, hy1, hx1,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- CSS orthogonality `(G2 Lx Ly N)ᵀ * G1 Lx Ly N = 0`. -/
@[simp] theorem G2_transpose_mul_G1 (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] :
    (G2 Lx Ly N)ᵀ * G1 Lx Ly N = 0 := by
  ext p v; change ((G2 Lx Ly N)ᵀ *ᵥ (fun e ↦ G1 Lx Ly N e v)) p = 0
  rw [G2_transpose_mulVec]; simp only [G1_hEdge, G1_vEdge]; ring
/-- CSS orthogonality `(G1 Lx Ly N)ᵀ * G2 Lx Ly N = 0`. -/
@[simp] theorem G1_transpose_mul_G2 (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] :
    (G1 Lx Ly N)ᵀ * G2 Lx Ly N = 0 := by
  have h := congrArg Matrix.transpose (G2_transpose_mul_G1 Lx Ly N)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
/-- Every constant vertex vector lies in the kernel of `G1`. -/
@[simp] theorem G1_mulVec_const (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (c : ZMod N) :
    G1 Lx Ly N *ᵥ (fun _ ↦ c) = 0 := by ext e; cases e <;> simp
/-- Every constant plaquette vector lies in the kernel of `G2`. -/
@[simp] theorem G2_mulVec_const (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (c : ZMod N) :
    G2 Lx Ly N *ᵥ (fun _ ↦ c) = 0 := by ext e; cases e <;> simp

private lemma eq_const_of_shift {L N : ℕ} [NeZero L] (g : ZMod L → ZMod N)
    (hg : ∀ i, g i = g (i + 1)) (u v : ZMod L) : g u = g v := by
  have hstep (k : ℕ) (i : ZMod L) : g (i + k) = g i := by
    induction k with | zero => simp | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hg, ih]
  rw [← sub_add_cancel v u, add_comm (v - u), ← ZMod.natCast_zmod_val (v - u), hstep]

/-- Any vector in the kernel of `G1` is constant on the torus. -/
theorem eq_const_of_G1_mulVec_eq_zero (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    {a : Coord Lx Ly → ZMod N} (ha : G1 Lx Ly N *ᵥ a = 0) : ∀ u v, a u = a v := fun u v ↦
  (eq_const_of_shift (fun i ↦ a (i, u.2))
    (fun i ↦ by simpa [sub_eq_zero] using congr_fun ha (hEdge (i, u.2))) u.1 v.1).trans
    (eq_const_of_shift (fun j ↦ a (v.1, j))
      (fun j ↦ by simpa [sub_eq_zero] using congr_fun ha (vEdge (v.1, j))) u.2 v.2)

/-- A vector in the kernel of `G1` that vanishes at some vertex is identically zero. -/
theorem eq_zero_of_G1_mulVec_eq_zero_of_exists_zero (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    {a : Coord Lx Ly → ZMod N} (ha : G1 Lx Ly N *ᵥ a = 0) (hz : ∃ v₀, a v₀ = 0) : a = 0 := by
  obtain ⟨v₀, hv₀⟩ := hz; ext v
  rw [eq_const_of_G1_mulVec_eq_zero Lx Ly N ha v v₀, hv₀, Pi.zero_apply]

/-- Any vector in the kernel of `G2` is constant on the torus. -/
theorem eq_const_of_G2_mulVec_eq_zero (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    {b : Coord Lx Ly → ZMod N} (hb : G2 Lx Ly N *ᵥ b = 0) : ∀ p q, b p = b q := fun p q ↦
  (eq_const_of_shift (fun i ↦ b (i, p.2))
    (fun i ↦ by simpa [add_sub_cancel_right, sub_eq_zero] using congr_fun hb (vEdge (i + 1, p.2)))
    p.1 q.1).trans
    (eq_const_of_shift (fun j ↦ b (q.1, j)) (fun j ↦ Eq.symm (by
      simpa [add_sub_cancel_right, sub_eq_zero] using congr_fun hb (hEdge (q.1, j + 1)))) p.2 q.2)

/-- A vector in the kernel of `G2` that vanishes at some plaquette is identically zero. -/
theorem eq_zero_of_G2_mulVec_eq_zero_of_exists_zero (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    {b : Coord Lx Ly → ZMod N} (hb : G2 Lx Ly N *ᵥ b = 0) (hz : ∃ p₀, b p₀ = 0) : b = 0 := by
  obtain ⟨p₀, hp₀⟩ := hz; ext p
  rw [eq_const_of_G2_mulVec_eq_zero Lx Ly N hb p p₀, hp₀, Pi.zero_apply]

/-- Range-1 locality of `G1`: nonzero entries occur only at adjacent edge-vertex pairs. -/
theorem G1_locality (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] {e : Edge Lx Ly} {v : Coord Lx Ly}
    (h : G1 Lx Ly N e v ≠ 0) : siteDist (Site.edge e) (Site.vertex v) ≤ 1 := by
  rw [siteDist_comm]; rcases e with u | u <;> simp only [G1_hEdge, G1_vEdge] at h
  · rcases eq_or_ne v u with rfl | h1; · simp
    rcases eq_or_ne v (u.1 + 1, u.2) with h2 | h2; swap; · simp [h1, h2] at h
    rw [show u = (v.1 - 1, v.2) from Prod.ext (by rw [h2]; ring) (by rw [h2])]; simp
  · rcases eq_or_ne v u with rfl | h1; · simp
    rcases eq_or_ne v (u.1, u.2 + 1) with h2 | h2; swap; · simp [h1, h2] at h
    rw [show u = (v.1, v.2 - 1) from Prod.ext (by rw [h2]) (by rw [h2]; ring)]; simp

/-- Range-1 locality of `G2`: nonzero entries occur only at adjacent edge-plaquette pairs. -/
theorem G2_locality (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] {e : Edge Lx Ly} {p : Coord Lx Ly}
    (h : G2 Lx Ly N e p ≠ 0) : siteDist (Site.edge e) (Site.plaq p) ≤ 1 := by
  rw [siteDist_comm]; rcases e with u | u <;> simp only [G2_hEdge, G2_vEdge] at h
  · rcases eq_or_ne p u with rfl | h1; · simp
    rcases eq_or_ne p (u.1, u.2 - 1) with h2 | h2; swap; · simp [h1, h2] at h
    rw [show u = (p.1, p.2 + 1) from Prod.ext (by rw [h2]) (by rw [h2]; ring)]; simp
  · rcases eq_or_ne p u with rfl | h2; · simp
    rcases eq_or_ne p (u.1 - 1, u.2) with h1 | h1; swap; · simp [h1, h2] at h
    rw [show u = (p.1 + 1, p.2) from Prod.ext (by rw [h1]; ring) (by rw [h1])]; simp

/-! ## 4. Box Poincaré Lemma (constructive rectangle cohomology) -/

/-- Edge support of the closed rectangle `[x₀, x₁] × [y₀, y₁]` on the direct lattice. -/
def inEdgeBox {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) : Edge Lx Ly → Prop
  | Sum.inl v =>
    ∃ a b : ℕ, x₀ ≤ a ∧ a < x₁ ∧ y₀ ≤ b ∧ b ≤ y₁ ∧ v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly)
  | Sum.inr v =>
    ∃ a b : ℕ, x₀ ≤ a ∧ a ≤ x₁ ∧ y₀ ≤ b ∧ b < y₁ ∧ v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly)

/-- Definitional formula for `inEdgeBox`. -/
theorem inEdgeBox_def {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) :
    inEdgeBox (Lx := Lx) (Ly := Ly) x₀ x₁ y₀ y₁ = fun e ↦ match e with
      | Sum.inl v => ∃ a b : ℕ, x₀ ≤ a ∧ a < x₁ ∧ y₀ ≤ b ∧ b ≤ y₁ ∧
          v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly)
      | Sum.inr v => ∃ a b : ℕ, x₀ ≤ a ∧ a ≤ x₁ ∧ y₀ ≤ b ∧ b < y₁ ∧
          v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly) := by funext e; cases e <;> rfl
/-- Evaluation of `inEdgeBox` on a horizontal edge. -/
@[simp] theorem inEdgeBox_hEdge {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (v : Coord Lx Ly) :
    inEdgeBox x₀ x₁ y₀ y₁ (hEdge v) ↔ ∃ a b : ℕ, x₀ ≤ a ∧ a < x₁ ∧ y₀ ≤ b ∧ b ≤ y₁ ∧
      v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly) := by rfl
/-- Evaluation of `inEdgeBox` on a vertical edge. -/
@[simp] theorem inEdgeBox_vEdge {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (v : Coord Lx Ly) :
    inEdgeBox x₀ x₁ y₀ y₁ (vEdge v) ↔ ∃ a b : ℕ, x₀ ≤ a ∧ a ≤ x₁ ∧ y₀ ≤ b ∧ b < y₁ ∧
      v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly) := by rfl

/-- Strictly interior vertices `(x₀, x₁) × (y₀, y₁)` of the rectangle. -/
def inInteriorBox {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (v : Coord Lx Ly) : Prop :=
  ∃ a b : ℕ, x₀ < a ∧ a < x₁ ∧ y₀ < b ∧ b < y₁ ∧ v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly)

/-- Definitional formula for `inInteriorBox`. -/
theorem inInteriorBox_def {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) :
    inInteriorBox (Lx := Lx) (Ly := Ly) x₀ x₁ y₀ y₁ = fun v ↦ ∃ a b : ℕ, x₀ < a ∧ a < x₁ ∧
      y₀ < b ∧ b < y₁ ∧ v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly) := by rfl
/-- Evaluation of `inInteriorBox` at a coordinate `v`. -/
@[simp] theorem inInteriorBox_apply {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (v : Coord Lx Ly) :
    inInteriorBox x₀ x₁ y₀ y₁ v ↔ ∃ a b : ℕ, x₀ < a ∧ a < x₁ ∧ y₀ < b ∧ b < y₁ ∧
      v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly) := by rfl

/-- Plaquettes `[x₀, x₁) × [y₀, y₁)` enclosed by the edge box `[x₀, x₁] × [y₀, y₁]`. -/
def inPlaqBox {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (p : Coord Lx Ly) : Prop :=
  ∃ a b : ℕ, x₀ ≤ a ∧ a < x₁ ∧ y₀ ≤ b ∧ b < y₁ ∧ p.1 = (a : ZMod Lx) ∧ p.2 = (b : ZMod Ly)

/-- Definitional formula for `inPlaqBox`. -/
theorem inPlaqBox_def {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) :
    inPlaqBox (Lx := Lx) (Ly := Ly) x₀ x₁ y₀ y₁ = fun p ↦ ∃ a b : ℕ, x₀ ≤ a ∧ a < x₁ ∧
      y₀ ≤ b ∧ b < y₁ ∧ p.1 = (a : ZMod Lx) ∧ p.2 = (b : ZMod Ly) := by rfl
/-- Evaluation of `inPlaqBox` at a coordinate `p`. -/
@[simp] theorem inPlaqBox_apply {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (p : Coord Lx Ly) :
    inPlaqBox x₀ x₁ y₀ y₁ p ↔ ∃ a b : ℕ, x₀ ≤ a ∧ a < x₁ ∧ y₀ ≤ b ∧ b < y₁ ∧
      p.1 = (a : ZMod Lx) ∧ p.2 = (b : ZMod Ly) := by rfl

private lemma box_coord_iff {Lx Ly : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly) (P Q : ℕ → Prop)
    (hP : ∀ a, P a → a < Lx) (hQ : ∀ b, Q b → b < Ly) (v : Coord Lx Ly) :
    (∃ a b : ℕ, P a ∧ Q b ∧ v.1 = (a : ZMod Lx) ∧ v.2 = (b : ZMod Ly)) ↔
      P v.1.val ∧ Q v.2.val := by
  have : NeZero Lx := ⟨Nat.ne_of_gt hLx⟩; have : NeZero Ly := ⟨Nat.ne_of_gt hLy⟩
  refine ⟨fun ⟨a, b, ha, hb, hv1, hv2⟩ ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ⟨v.1.val, v.2.val, hv1, hv2,
    (ZMod.natCast_zmod_val v.1).symm, (ZMod.natCast_zmod_val v.2).symm⟩⟩
  rw [hv1, hv2, ZMod.val_natCast_of_lt (hP a ha), ZMod.val_natCast_of_lt (hQ b hb)]; exact ⟨ha, hb⟩

/-- Coordinate-value characterization of `inEdgeBox` on horizontal edges. -/
theorem inEdgeBox_hEdge_iff {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ < Lx) (hyL : y₁ < Ly)
    (v : Coord Lx Ly) : inEdgeBox x₀ x₁ y₀ y₁ (hEdge v) ↔
      x₀ ≤ v.1.val ∧ v.1.val < x₁ ∧ y₀ ≤ v.2.val ∧ v.2.val ≤ y₁ := by
  simpa [and_assoc] using box_coord_iff (by omega) (by omega) (fun a ↦ x₀ ≤ a ∧ a < x₁)
    (fun b ↦ y₀ ≤ b ∧ b ≤ y₁) (fun _ h ↦ by omega) (fun _ h ↦ by omega) v
/-- Coordinate-value characterization of `inEdgeBox` on vertical edges. -/
theorem inEdgeBox_vEdge_iff {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ < Lx) (hyL : y₁ < Ly)
    (v : Coord Lx Ly) : inEdgeBox x₀ x₁ y₀ y₁ (vEdge v) ↔
      x₀ ≤ v.1.val ∧ v.1.val ≤ x₁ ∧ y₀ ≤ v.2.val ∧ v.2.val < y₁ := by
  simpa [and_assoc] using box_coord_iff (by omega) (by omega) (fun a ↦ x₀ ≤ a ∧ a ≤ x₁)
    (fun b ↦ y₀ ≤ b ∧ b < y₁) (fun _ h ↦ by omega) (fun _ h ↦ by omega) v
/-- Coordinate-value characterization of `inInteriorBox`. -/
theorem inInteriorBox_iff {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ < Lx) (hyL : y₁ < Ly)
    (v : Coord Lx Ly) : inInteriorBox x₀ x₁ y₀ y₁ v ↔
      x₀ < v.1.val ∧ v.1.val < x₁ ∧ y₀ < v.2.val ∧ v.2.val < y₁ := by
  simpa [and_assoc] using box_coord_iff (by omega) (by omega) (fun a ↦ x₀ < a ∧ a < x₁)
    (fun b ↦ y₀ < b ∧ b < y₁) (fun _ h ↦ by omega) (fun _ h ↦ by omega) v
/-- Coordinate-value characterization of `inPlaqBox`. -/
theorem inPlaqBox_iff {Lx Ly : ℕ} (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ < Lx) (hyL : y₁ < Ly)
    (p : Coord Lx Ly) : inPlaqBox x₀ x₁ y₀ y₁ p ↔
      x₀ ≤ p.1.val ∧ p.1.val < x₁ ∧ y₀ ≤ p.2.val ∧ p.2.val < y₁ := by
  simpa [and_assoc] using box_coord_iff (by omega) (by omega) (fun a ↦ x₀ ≤ a ∧ a < x₁)
    (fun b ↦ y₀ ≤ b ∧ b < y₁) (fun _ h ↦ by omega) (fun _ h ↦ by omega) p

private lemma natCast_eq_natCast_of_lt {L a b : ℕ} (ha : a < L) (hb : b < L)
    (h : (a : ZMod L) = (b : ZMod L)) : a = b := by
  have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
private lemma natCast_sub_one_ne {L x₀ x₁ a : ℕ} (hxL : x₁ + 1 < L) (hx₀a : x₀ ≤ a)
    (ha : a ≤ x₁) : ((x₀ : ZMod L) - 1) ≠ (a : ZMod L) := fun h ↦ by
  have h1 : (x₀ : ZMod L) = ((a + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, Nat.cast_one, ← h, sub_add_cancel]
  have := natCast_eq_natCast_of_lt (by omega) (by omega) h1; omega
private lemma natCast_add_one_ne {L x₁ a : ℕ} (hxL : x₁ + 1 < L) (ha : a ≤ x₁) :
    ((x₁ : ZMod L) + 1) ≠ (a : ZMod L) := fun h ↦ by
  rw [← Nat.cast_one, ← Nat.cast_add] at h
  have := natCast_eq_natCast_of_lt (by omega) (by omega) h; omega
private lemma zmod_val_add_one {L : ℕ} [NeZero L] {x : ZMod L} (hx : x.val + 1 < L) :
    (x + 1).val = x.val + 1 := by
  rw [show x + 1 = ↑(x.val + 1) by push_cast; rw [ZMod.natCast_zmod_val], ZMod.val_natCast_of_lt hx]
private lemma zmod_val_sub_one {L : ℕ} [NeZero L] {x : ZMod L} (hx : 0 < x.val) :
    (x - 1).val = x.val - 1 := by
  rw [show x - 1 = ↑(x.val - 1) by rw [Nat.cast_sub hx, Nat.cast_one, ZMod.natCast_zmod_val],
    ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)]
private lemma box_bdy_edges_zero {Lx Ly N x₀ x₁ y₀ y₁ : ℕ}
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly) {x : Edge Lx Ly → ZMod N}
    (hsupp : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x e = 0) :
    (∀ j, x (hEdge (↑x₀ - 1, j)) = 0) ∧ (∀ j, x (hEdge (↑x₁, j)) = 0) ∧
    (∀ j, x (vEdge (↑x₀ - 1, j)) = 0) ∧ (∀ j, x (vEdge (↑x₁ + 1, j)) = 0) ∧
    (∀ i, x (hEdge (i, ↑y₀ - 1)) = 0) ∧ (∀ i, x (vEdge (i, ↑y₀ - 1)) = 0) ∧
    (∀ i, x (hEdge (i, ↑y₁ + 1)) = 0) ∧ (∀ i, x (vEdge (i, ↑y₁)) = 0) :=
  ⟨fun _ ↦ hsupp _ fun ⟨_, _, h1, h2, _, _, h, _⟩ ↦ natCast_sub_one_ne hxL h1 h2.le h,
   fun _ ↦ hsupp _ fun ⟨_, _, _, h2, _, _, h, _⟩ ↦
     absurd (natCast_eq_natCast_of_lt (by omega) (by omega) h) (by omega),
   fun _ ↦ hsupp _ fun ⟨_, _, h1, h2, _, _, h, _⟩ ↦ natCast_sub_one_ne hxL h1 h2 h,
   fun _ ↦ hsupp _ fun ⟨_, _, _, h2, _, _, h, _⟩ ↦ natCast_add_one_ne hxL h2 h,
   fun _ ↦ hsupp _ fun ⟨_, _, _, _, h1, h2, _, h⟩ ↦ natCast_sub_one_ne hyL h1 h2 h,
   fun _ ↦ hsupp _ fun ⟨_, _, _, _, h1, h2, _, h⟩ ↦ natCast_sub_one_ne hyL h1 h2.le h,
   fun _ ↦ hsupp _ fun ⟨_, _, _, _, _, h2, _, h⟩ ↦ natCast_add_one_ne hyL h2 h,
   fun _ ↦ hsupp _ fun ⟨_, _, _, _, _, h2, _, h⟩ ↦
     absurd (natCast_eq_natCast_of_lt (by omega) (by omega) h) (by omega)⟩
private lemma hEdge_zero_of_outside {Lx Ly N x₀ x₁ y₀ y₁ : ℕ} (hxL : x₁ < Lx) (hyL : y₁ < Ly)
    {f : Edge Lx Ly → ZMod N} (hsupp : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → f e = 0)
    {u : Coord Lx Ly} (hu : ¬ (x₀ ≤ u.1.val ∧ u.1.val < x₁ ∧ y₀ ≤ u.2.val ∧ u.2.val ≤ y₁)) :
    f (hEdge u) = 0 := hsupp _ fun h ↦ hu ((inEdgeBox_hEdge_iff x₀ x₁ y₀ y₁ hxL hyL u).mp h)
private lemma vEdge_zero_of_outside {Lx Ly N x₀ x₁ y₀ y₁ : ℕ} (hxL : x₁ < Lx) (hyL : y₁ < Ly)
    {f : Edge Lx Ly → ZMod N} (hsupp : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → f e = 0)
    {u : Coord Lx Ly} (hu : ¬ (x₀ ≤ u.1.val ∧ u.1.val ≤ x₁ ∧ y₀ ≤ u.2.val ∧ u.2.val < y₁)) :
    f (vEdge u) = 0 := hsupp _ fun h ↦ hu ((inEdgeBox_vEdge_iff x₀ x₁ y₀ y₁ hxL hyL u).mp h)
private lemma zero_of_step_eq {L N : ℕ} [NeZero L] (f : ZMod L → ZMod N) {y₀ : ℕ}
    (h0 : f (y₀ : ZMod L) = 0) (hstep : ∀ m : ℕ, f ↑(y₀ + m + 1) = f ↑(y₀ + m))
    {j : ZMod L} (hj : y₀ ≤ j.val) : f j = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  have hind : ∀ n : ℕ, f ↑(y₀ + n) = 0 := fun n ↦ by
    induction n with | zero => simpa using h0 | succ n ih => rw [← add_assoc, hstep n, ih]
  rw [← ZMod.natCast_zmod_val j, hm]; exact hind m
private lemma sum_G2t_row {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (x : Edge Lx Ly → ZMod N)
    (hclosed : (G2 Lx Ly N)ᵀ *ᵥ x = 0) (x₀ n : ℕ) (b : ZMod Ly) :
    (∑ k ∈ Finset.range n, x (hEdge (↑(x₀ + k), b))) -
      (∑ k ∈ Finset.range n, x (hEdge (↑(x₀ + k), b + 1))) =
      x (vEdge (↑x₀, b)) - x (vEdge (↑(x₀ + n), b)) := by
  have hsum : ∑ k ∈ Finset.range n, ((x (hEdge (↑(x₀ + k), b)) - x (hEdge (↑(x₀ + k), b + 1))) +
      (x (vEdge (↑(x₀ + (k + 1)), b)) - x (vEdge (↑(x₀ + k), b)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hc := congr_fun hclosed (↑(x₀ + k), b); rw [G2_transpose_mulVec, Pi.zero_apply] at hc
      simpa [show (↑(x₀ + (k + 1)) : ZMod Lx) = ↑(x₀ + k) + 1 by push_cast; ring] using hc
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k ↦ x (vEdge (↑(x₀ + k), b)))] at hsum
  simpa [neg_sub] using eq_neg_of_add_eq_zero_left hsum
private lemma sum_G1t_col {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (z : Edge Lx Ly → ZMod N)
    (hclosed : (G1 Lx Ly N)ᵀ *ᵥ z = 0) (x₀ n : ℕ) (b : ZMod Ly) :
    (∑ k ∈ Finset.range (n + 1), z (vEdge (↑(x₀ + k), b))) -
      (∑ k ∈ Finset.range (n + 1), z (vEdge (↑(x₀ + k), b - 1))) =
      z (hEdge (↑x₀ - 1, b)) - z (hEdge (↑(x₀ + n), b)) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), ((z (hEdge (↑(x₀ + k), b)) - z (hEdge (↑(x₀ + k) - 1, b)))
      + (z (vEdge (↑(x₀ + k), b)) - z (vEdge (↑(x₀ + k), b - 1)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simpa [G1_transpose_mulVec] using congr_fun hclosed (↑(x₀ + k), b)
  have htel := Finset.sum_range_sub (fun k ↦ z (hEdge (↑(x₀ + k) - 1, b))) (n + 1)
  simp only [show ∀ k : ℕ, (↑(x₀ + (k + 1)) : ZMod Lx) - 1 = ↑(x₀ + k) by
    intro k; push_cast; ring, Nat.add_zero] at htel
  rw [Finset.sum_add_distrib, htel, Finset.sum_sub_distrib] at hsum
  simpa [neg_sub] using eq_neg_of_add_eq_zero_right hsum

/-- Box Poincaré lemma for `G1`: any `x` in `inEdgeBox x₀ x₁ y₀ y₁` with `(G2 Lx Ly N)ᵀ *ᵥ x = 0`
equals `G1 Lx Ly N *ᵥ r` for some `r` supported in `inInteriorBox x₀ x₁ y₀ y₁`. -/
theorem exists_G1_of_G2t_eq_zero_in_box (Lx Ly N x₀ x₁ y₀ y₁ : ℕ) [NeZero Lx] [NeZero Ly]
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    {x : Edge Lx Ly → ZMod N} (hsupp : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x e = 0)
    (hclosed : (G2 Lx Ly N)ᵀ *ᵥ x = 0) : ∃ r : Coord Lx Ly → ZMod N,
      (∀ v, ¬ inInteriorBox x₀ x₁ y₀ y₁ v → r v = 0) ∧ G1 Lx Ly N *ᵥ r = x := by
  by_cases hx : x₀ ≤ x₁; swap
  · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    ext e; rw [Matrix.mulVec_zero, Pi.zero_apply]
    refine (hsupp e fun h ↦ ?_).symm
    rcases e with v | v <;> obtain ⟨_, _, ha, hb, _⟩ := h <;> omega
  obtain ⟨hx0m1, hx1, hvx0m1, hvx1p1, hhy0m1, hvy0m1, hhy1p1, hvy1⟩ :=
    box_bdy_edges_zero hxL hyL hsupp
  have hv_x0 (j) : x (vEdge (↑x₀, j)) = 0 := by
    simpa [hx0m1, hvx0m1] using congr_fun hclosed (↑x₀ - 1, j)
  have hv_x1 (j) : x (vEdge (↑x₁, j)) = 0 := by
    simpa [hx1, hvx1p1] using congr_fun hclosed (↑x₁, j)
  have hh_y0 (i) : x (hEdge (i, ↑y₀)) = 0 := by
    simpa [hhy0m1, hvy0m1] using congr_fun hclosed (i, ↑y₀ - 1)
  have hh_y1 (i) : x (hEdge (i, ↑y₁)) = 0 := by
    simpa [hhy1p1, hvy1] using congr_fun hclosed (i, ↑y₁)
  let r : Coord Lx Ly → ZMod N := fun v ↦
    - ∑ k ∈ Finset.range (v.1.val - x₀), x (hEdge (↑(x₀ + k), v.2))
  have hr_out (v) (hv : ¬ inInteriorBox x₀ x₁ y₀ y₁ v) : r v = 0 := by
    rcases v with ⟨i, j⟩
    rw [inInteriorBox_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at hv; dsimp only [r] at hv ⊢
    by_cases hi0 : i.val ≤ x₀; · rw [Nat.sub_eq_zero_of_le hi0, Finset.sum_range_zero, neg_zero]
    by_cases hj : j.val ≤ y₀ ∨ y₁ ≤ j.val
    · rw [Finset.sum_eq_zero fun _ _ ↦ ?_, neg_zero]
      rcases hj with h | h <;> rcases eq_or_lt_of_le h with h | h <;> first
        | exact hEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)
        | (rw [← ZMod.natCast_zmod_val j, h]; exact hh_y0 _)
        | (rw [← ZMod.natCast_zmod_val j, ← h]; exact hh_y1 _)
    have hi1 : x₁ ≤ i.val := by omega
    rw [zero_of_step_eq (fun b ↦ ∑ k ∈ Finset.range (i.val - x₀), x (hEdge (↑(x₀ + k), b)))
        (Finset.sum_eq_zero fun _ _ ↦ hh_y0 _) (fun m ↦ ?_) (by omega), neg_zero]
    have hst := sum_G2t_row x hclosed x₀ (i.val - x₀) ↑(y₀ + m)
    have hvi : x (vEdge (↑(x₀ + (i.val - x₀)), ↑(y₀ + m))) = 0 := by
      rw [Nat.add_sub_of_le (by omega), ZMod.natCast_zmod_val]
      rcases eq_or_lt_of_le hi1 with h | h
      · rw [← ZMod.natCast_zmod_val i, ← h]; exact hv_x1 _
      · exact vEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)
    rw [hv_x0, hvi, sub_self, sub_eq_zero] at hst
    rw [show (↑(y₀ + m + 1) : ZMod Ly) = ↑(y₀ + m) + 1 by push_cast; ring, ← hst]
  refine ⟨r, hr_out, ?_⟩
  ext e; rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · rw [G1_mulVec_hEdge]
    by_cases hi0 : i.val < x₀
    · have hi1 := zmod_val_add_one (x := i) (by omega)
      simp only [r, Nat.sub_eq_zero_of_le hi0.le, hi1, Nat.sub_eq_zero_of_le hi0,
        Finset.sum_range_zero, neg_zero, sub_self]
      exact (hEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)).symm
    · by_cases hiL : i.val + 1 < Lx
      · have hi1 := zmod_val_add_one (x := i) hiL; dsimp only [r]
        rw [hi1, show i.val + 1 - x₀ = (i.val - x₀) + 1 by omega, Finset.sum_range_succ,
          Nat.add_sub_of_le (by omega), ZMod.natCast_zmod_val]; ring
      · have hip : i + 1 = 0 := by
          rw [show i + 1 = ↑(i.val + 1) by push_cast; rw [ZMod.natCast_zmod_val],
            show i.val + 1 = Lx by have := ZMod.val_lt i; omega, ZMod.natCast_self]
        rw [hr_out (i, j) (by rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)]; dsimp; omega),
          hip, show r (0, j) = 0 by simp [r], sub_self]
        exact (hEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)).symm
  · rw [G1_mulVec_vEdge]
    by_cases hi0 : i.val ≤ x₀
    · simp only [r, Nat.sub_eq_zero_of_le hi0, Finset.sum_range_zero, neg_zero, sub_self]
      rcases eq_or_lt_of_le hi0 with h | h
      · rw [← ZMod.natCast_zmod_val i, h]; exact (hv_x0 j).symm
      · exact (vEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)).symm
    · have hst := sum_G2t_row x hclosed x₀ (i.val - x₀) j
      rw [hv_x0, Nat.add_sub_of_le (by omega), ZMod.natCast_zmod_val, zero_sub] at hst
      dsimp only [r]
      rw [show ∀ a b : ZMod N, -a - -b = -(a - b) from fun _ _ ↦ by ring, hst, neg_neg]

/-- Box Poincaré lemma for `G2`: any `z` in `inEdgeBox x₀ x₁ y₀ y₁` with `(G1 Lx Ly N)ᵀ *ᵥ z = 0`
equals `G2 Lx Ly N *ᵥ s` for some `s` supported in `inPlaqBox x₀ x₁ y₀ y₁`. -/
theorem exists_G2_of_G1t_eq_zero_in_box (Lx Ly N x₀ x₁ y₀ y₁ : ℕ) [NeZero Lx] [NeZero Ly]
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    {z : Edge Lx Ly → ZMod N} (hsupp : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → z e = 0)
    (hclosed : (G1 Lx Ly N)ᵀ *ᵥ z = 0) : ∃ s : Coord Lx Ly → ZMod N,
      (∀ p, ¬ inPlaqBox x₀ x₁ y₀ y₁ p → s p = 0) ∧ G2 Lx Ly N *ᵥ s = z := by
  obtain ⟨hh_x0m1, hh_x1, _, _, _, hv_y0m1, _, hv_y1⟩ := box_bdy_edges_zero hxL hyL hsupp
  let s : Coord Lx Ly → ZMod N := fun p ↦
    if x₀ ≤ p.1.val then - ∑ k ∈ Finset.range (p.1.val - x₀ + 1), z (vEdge (↑(x₀ + k), p.2)) else 0
  have hs_out (p) (hp : ¬ inPlaqBox x₀ x₁ y₀ y₁ p) : s p = 0 := by
    rcases p with ⟨i, j⟩
    by_cases hx0 : x₀ ≤ i.val; swap; · simp only [s, hx0, ite_false]
    rw [inPlaqBox_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at hp; dsimp only at hp
    suffices h : ∑ k ∈ Finset.range (i.val - x₀ + 1), z (vEdge (↑(x₀ + k), j)) = 0 by
      simp only [s, hx0, ite_true, h, neg_zero]
    by_cases hj : j.val < y₀ ∨ y₁ ≤ j.val
    · refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rcases hj with h | h
      · exact vEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)
      · rcases eq_or_lt_of_le h with h | h
        · rw [← ZMod.natCast_zmod_val j, ← h]; exact hv_y1 _
        · exact vEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)
    have hi1 : x₁ ≤ i.val := by omega
    have hh_i (b : ZMod Ly) : z (hEdge (i, b)) = 0 := by
      rcases eq_or_lt_of_le hi1 with h | h
      · rw [← ZMod.natCast_zmod_val i, ← h]; exact hh_x1 _
      · exact hEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)
    refine zero_of_step_eq (fun b ↦ ∑ k ∈ Finset.range (i.val - x₀ + 1), z (vEdge (↑(x₀ + k), b)))
        (y₀ := y₀) ?_ (fun m ↦ ?_) (by omega)
    · have hst := sum_G1t_col z hclosed x₀ (i.val - x₀) ↑y₀
      rw [Nat.add_sub_of_le hx0, ZMod.natCast_zmod_val, hh_x0m1, hh_i, sub_self,
        Finset.sum_eq_zero fun k _ ↦ hv_y0m1 _, sub_zero] at hst; exact hst
    · have hst := sum_G1t_col z hclosed x₀ (i.val - x₀) ↑(y₀ + m + 1)
      rw [Nat.add_sub_of_le hx0, ZMod.natCast_zmod_val, hh_x0m1, hh_i, sub_self,
        show (↑(y₀ + m + 1) : ZMod Ly) - 1 = ↑(y₀ + m) by push_cast; ring, sub_eq_zero] at hst
      exact hst
  refine ⟨s, hs_out, ?_⟩
  have hs_pred_zero {i : ZMod Lx} {j : ZMod Ly} (hi : i.val ≤ x₀) : s (i - 1, j) = 0 := by
    apply hs_out; rw [inPlaqBox_iff _ _ _ _ (by omega) (by omega)]; dsimp only
    by_cases hi0 : i.val = 0
    · have h1v : (1 : ZMod Lx).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
      have hn := ZMod.neg_val (1 : ZMod Lx)
      split_ifs at hn with h1
      · have := congrArg ZMod.val h1; rw [h1v, ZMod.val_zero] at this; omega
      · rw [(ZMod.val_eq_zero i).mp hi0, zero_sub, hn, h1v]; omega
    · rw [zmod_val_sub_one (Nat.pos_of_ne_zero hi0)]; omega
  ext e; rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · rw [G2_mulVec_hEdge]
    by_cases hx0 : x₀ ≤ i.val
    · have hst := sum_G1t_col z hclosed x₀ (i.val - x₀) j
      rw [hh_x0m1, Nat.add_sub_of_le hx0, ZMod.natCast_zmod_val, zero_sub] at hst
      simp only [s, hx0, ite_true]
      rw [show ∀ a b : ZMod N, -a - -b = -(a - b) from fun _ _ ↦ by ring, hst, neg_neg]
    · simp only [s, hx0, ite_false, sub_self]
      exact (hEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)).symm
  · rw [G2_mulVec_vEdge]
    by_cases hi0 : i.val < x₀
    · rw [hs_pred_zero hi0.le]; simp only [s, show ¬ x₀ ≤ i.val by omega, ite_false, sub_self]
      exact (vEdge_zero_of_outside (by omega) (by omega) hsupp (by dsimp; omega)).symm
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hi0) with h | h
      · rw [hs_pred_zero h.symm.le, zero_sub]; dsimp only [s]
        rw [ite_eq_left_iff.mpr (by omega), neg_neg, h, Nat.sub_self, zero_add,
          Finset.sum_range_one, add_zero, ZMod.natCast_zmod_val]
      · have hiv := zmod_val_sub_one (x := i) (by omega)
        simp only [s, h.le, ite_true, hiv, show x₀ ≤ i.val - 1 by omega]
        rw [show i.val - 1 - x₀ + 1 = i.val - x₀ by omega,
          show i.val - x₀ + 1 = (i.val - x₀) + 1 by omega, Finset.sum_range_succ,
          Nat.add_sub_of_le h.le, ZMod.natCast_zmod_val]; ring

/-- Uniqueness for `G1` inside a box: any vector in `inInteriorBox x₀ x₁ y₀ y₁`
(with `x₁ + 1 < Lx`, `y₁ + 1 < Ly`) in `ker G1` is zero. -/
theorem eq_zero_of_G1_mulVec_eq_zero_in_box (Lx Ly N x₀ x₁ y₀ y₁ : ℕ) [NeZero Lx] [NeZero Ly]
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly) {r : Coord Lx Ly → ZMod N}
    (hsupp : ∀ v, ¬ inInteriorBox x₀ x₁ y₀ y₁ v → r v = 0) (hker : G1 Lx Ly N *ᵥ r = 0) :
    r = 0 :=
  eq_zero_of_G1_mulVec_eq_zero_of_exists_zero Lx Ly N hker ⟨(↑x₁, 0), hsupp _ <| by
    rw [inInteriorBox_iff x₀ x₁ y₀ y₁ (by omega) (by omega)]
    simp [ZMod.val_natCast_of_lt (by omega : x₁ < Lx)]⟩

/-- Uniqueness for `G2` inside a box: any vector in `inPlaqBox x₀ x₁ y₀ y₁`
(with `x₁ + 1 < Lx`, `y₁ + 1 < Ly`) in `ker G2` is zero. -/
theorem eq_zero_of_G2_mulVec_eq_zero_in_box (Lx Ly N x₀ x₁ y₀ y₁ : ℕ) [NeZero Lx] [NeZero Ly]
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly) {s : Coord Lx Ly → ZMod N}
    (hsupp : ∀ p, ¬ inPlaqBox x₀ x₁ y₀ y₁ p → s p = 0) (hker : G2 Lx Ly N *ᵥ s = 0) :
    s = 0 :=
  eq_zero_of_G2_mulVec_eq_zero_of_exists_zero Lx Ly N hker ⟨(↑x₁, 0), hsupp _ <| by
    rw [inPlaqBox_iff x₀ x₁ y₀ y₁ (by omega) (by omega)]
    simp [ZMod.val_natCast_of_lt (by omega : x₁ < Lx)]⟩

end Papers.arxiv_2610_02097

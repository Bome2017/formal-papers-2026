module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosemary U. Adejoh, Andreas Jakoby, Sneha
   Mohanty, Christian Schindelhauer, "The 2D Ray Tracing Problem using ABCD Lenses and Mirrors
   is Turing Complete", arXiv:2606.24218, https://arxiv.org/abs/2606.24218. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24218.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2D ABCD Paraxial Ray Optics: Edge Gadgets and Half-Mirror Reflection Geometry

This module establishes the exact 2D optical physics underlying Section 6.2 of Adejoh, Jakoby,
Mohanty, and Schindelhauer (`arXiv:2606.24218`, `062-LensScape.tex`):

- Exact transfer formulas (`applyPrimitives_{wire,mult,switch,shiftUp,shiftDown,ofRedOp}`) for
  all five grid-span-8 edge gadgets built from `T_1` thin lenses, positive free space, and
  4-mirror periscopes.
- Case-1 counterexample (`counterexample_shift_periscope_middle`) showing that placing the
  asymmetric shift periscope inside the middle `S_3` segment of `M_wire` (as drawn in
  `fig/cs-edge-ops.pdf`) perturbs both `y` and `θ`, confirming the repaired placement in `S_2`.
- Exact 2D half-mirror intersection criterion (`halfMirror_hit_iff`, `halfMirror_hit_unique`),
  Householder reflection identity (`halfMirror_reflection_exact`), and even-reflection frame
  preservation (`reflectMirror_twice_normalSign`, `reflectMirror_posOne_negOne_dir`,
  `reflectMirror_negOne_posOne_dir`).
-/

namespace Papers.arxiv_2606_24218

public section

/-! ## Section 1: Exact 2D Optical Physics & Edge Gadget Lemmas -/

/-- Map a primitive reduced flowchart operation to its corresponding length-8 optical edge gadget
(`062-LensScape.tex:54-71`). -/
def EdgeGadget.ofRedOp (ε : ℚ) : RedOp → EdgeGadget
  | .shiftUp => .shiftUp ε
  | .shiftDown => .shiftDown ε
  | .mult => .mult
  | .switch => .switch

@[simp] lemma EdgeGadget.ofRedOp_shiftUp (ε : ℚ) :
    EdgeGadget.ofRedOp ε .shiftUp = .shiftUp ε := by rfl
@[simp] lemma EdgeGadget.ofRedOp_shiftDown (ε : ℚ) :
    EdgeGadget.ofRedOp ε .shiftDown = .shiftDown ε := by rfl
@[simp] lemma EdgeGadget.ofRedOp_mult (ε : ℚ) : EdgeGadget.ofRedOp ε .mult = .mult := by rfl
@[simp] lemma EdgeGadget.ofRedOp_switch (ε : ℚ) :
    EdgeGadget.ofRedOp ε .switch = .switch := by rfl

private lemma applyPrimitives_seven (p₁ p₃ p₅ p₇ : OpticalPrimitive) (r : ParaxialRay2D) :
    applyPrimitives [p₁, .thinLens 1, p₃, .thinLens 1, p₅, .thinLens 1, p₇] r =
      p₇.apply ((p₅.apply ((p₃.apply ((p₁.apply r).refractThinLens 1)).refractThinLens
        1)).refractThinLens 1) := by
  simp only [applyPrimitives_cons, applyPrimitives_nil, OpticalPrimitive.apply_thinLens]

/-- Exact transfer formula of the length-8 wire gadget: advances `origin` by `8 • dir.vec` and
preserves `dir`, `normalSign`, `y`, and `θ`. -/
theorem applyPrimitives_wire (r : ParaxialRay2D) :
    applyPrimitives EdgeGadget.wire.primitives r =
      ⟨(r.origin.1 + 8 * r.dir.vec.1, r.origin.2 + 8 * r.dir.vec.2),
        r.dir, r.normalSign, r.y, r.θ⟩ := by
  rcases r with ⟨⟨x₀, y₀⟩, d, sg, y, θ⟩
  simp only [EdgeGadget.primitives_wire, applyPrimitives_seven, OpticalPrimitive.apply_freeSpace,
    OpticalPrimitive.apply_periscope, ParaxialRay2D.propagateFreeSpace_eq,
    ParaxialRay2D.refractThinLens_eq, ParaxialRay2D.propagatePeriscope_eq]
  ext <;> dsimp <;> ring

/-- Exact transfer formula of the length-8 multiplication gadget: advances `origin` by
`8 • dir.vec` and maps `(y, θ)` to `(2 * y, θ / 2)`. -/
theorem applyPrimitives_mult (r : ParaxialRay2D) :
    applyPrimitives EdgeGadget.mult.primitives r =
      ⟨(r.origin.1 + 8 * r.dir.vec.1, r.origin.2 + 8 * r.dir.vec.2),
        r.dir, r.normalSign, 2 * r.y, r.θ / 2⟩ := by
  rcases r with ⟨⟨x₀, y₀⟩, d, sg, y, θ⟩
  simp only [EdgeGadget.primitives_mult, applyPrimitives_seven, OpticalPrimitive.apply_freeSpace,
    OpticalPrimitive.apply_periscope, ParaxialRay2D.propagateFreeSpace_eq,
    ParaxialRay2D.refractThinLens_eq, ParaxialRay2D.propagatePeriscope_eq]
  ext <;> dsimp <;> ring

/-- Exact transfer formula of the length-8 switch gadget: advances `origin` by `8 • dir.vec` and
maps `(y, θ)` to `(θ, -y)`. -/
theorem applyPrimitives_switch (r : ParaxialRay2D) :
    applyPrimitives EdgeGadget.switch.primitives r =
      ⟨(r.origin.1 + 8 * r.dir.vec.1, r.origin.2 + 8 * r.dir.vec.2),
        r.dir, r.normalSign, r.θ, -r.y⟩ := by
  rcases r with ⟨⟨x₀, y₀⟩, d, sg, y, θ⟩
  simp only [EdgeGadget.primitives_switch, applyPrimitives_seven, OpticalPrimitive.apply_freeSpace,
    OpticalPrimitive.apply_periscope, ParaxialRay2D.propagateFreeSpace_eq,
    ParaxialRay2D.refractThinLens_eq, ParaxialRay2D.propagatePeriscope_eq]
  ext <;> dsimp <;> ring

/-- Exact transfer formula of the length-8 upward shift gadget: advances `origin` by `8 • dir.vec`
and maps `(y, θ)` to `(y + ε, θ)`. -/
theorem applyPrimitives_shiftUp (ε : ℚ) (r : ParaxialRay2D) :
    applyPrimitives (EdgeGadget.shiftUp ε).primitives r =
      ⟨(r.origin.1 + 8 * r.dir.vec.1, r.origin.2 + 8 * r.dir.vec.2),
        r.dir, r.normalSign, r.y + ε, r.θ⟩ := by
  rcases r with ⟨⟨x₀, y₀⟩, d, sg, y, θ⟩
  simp only [EdgeGadget.primitives_shiftUp, applyPrimitives_seven, OpticalPrimitive.apply_freeSpace,
    OpticalPrimitive.apply_periscope, ParaxialRay2D.propagateFreeSpace_eq,
    ParaxialRay2D.refractThinLens_eq, ParaxialRay2D.propagatePeriscope_eq]
  ext <;> dsimp <;> ring

/-- Exact transfer formula of the length-8 downward shift gadget: advances `origin` by `8 • dir.vec`
and maps `(y, θ)` to `(y - ε, θ)`. -/
theorem applyPrimitives_shiftDown (ε : ℚ) (r : ParaxialRay2D) :
    applyPrimitives (EdgeGadget.shiftDown ε).primitives r =
      ⟨(r.origin.1 + 8 * r.dir.vec.1, r.origin.2 + 8 * r.dir.vec.2),
        r.dir, r.normalSign, r.y - ε, r.θ⟩ := by
  rcases r with ⟨⟨x₀, y₀⟩, d, sg, y, θ⟩
  simp only [EdgeGadget.primitives_shiftDown, applyPrimitives_seven,
    OpticalPrimitive.apply_freeSpace, OpticalPrimitive.apply_periscope,
    ParaxialRay2D.propagateFreeSpace_eq, ParaxialRay2D.refractThinLens_eq,
    ParaxialRay2D.propagatePeriscope_eq]
  ext <;> dsimp <;> ring

/-- Unified transfer formula for `EdgeGadget.ofRedOp ε op`. -/
theorem applyPrimitives_ofRedOp (ε : ℚ) (op : RedOp) (r : ParaxialRay2D) :
    applyPrimitives (EdgeGadget.ofRedOp ε op).primitives r =
      ⟨(r.origin.1 + 8 * r.dir.vec.1, r.origin.2 + 8 * r.dir.vec.2),
        r.dir, r.normalSign, (op.applyScaled ε (r.y, r.θ)).1, (op.applyScaled ε (r.y, r.θ)).2⟩ := by
  cases op with
  | shiftUp =>
    simp only [EdgeGadget.ofRedOp_shiftUp, RedOp.applyScaled_shiftUp]
    exact applyPrimitives_shiftUp ε r
  | shiftDown =>
    simp only [EdgeGadget.ofRedOp_shiftDown, RedOp.applyScaled_shiftDown]
    exact applyPrimitives_shiftDown ε r
  | mult =>
    simp only [EdgeGadget.ofRedOp_mult, RedOp.applyScaled_mult]; exact applyPrimitives_mult r
  | switch =>
    simp only [EdgeGadget.ofRedOp_switch, RedOp.applyScaled_switch]; exact applyPrimitives_switch r

/-- The middle-periscope wire assembly depicted in `fig/cs-edge-ops.pdf`, where an asymmetric
periscope of shift `ε` is placed in the middle `S_3` segment rather than the initial `S_2` segment.
-/
def middlePeriscopeWire (ε : ℚ) : List OpticalPrimitive :=
  [ .freeSpace 2, .thinLens 1, .periscope 2 3 ε, .thinLens 1,
    .freeSpace 3, .thinLens 1, .freeSpace 1 ]

/-- Exact transfer of `middlePeriscopeWire ε`: placing the asymmetric periscope in the middle `S_3`
segment produces `(y - ε, θ + ε)` instead of `(y + ε, θ)`. -/
theorem applyPrimitives_middlePeriscopeWire (ε : ℚ) (r : ParaxialRay2D) :
    applyPrimitives (middlePeriscopeWire ε) r =
      ⟨(r.origin.1 + 8 * r.dir.vec.1, r.origin.2 + 8 * r.dir.vec.2),
        r.dir, r.normalSign, r.y - ε, r.θ + ε⟩ := by
  rcases r with ⟨⟨x₀, y₀⟩, d, sg, y, θ⟩
  simp only [middlePeriscopeWire, applyPrimitives_seven, OpticalPrimitive.apply_freeSpace,
    OpticalPrimitive.apply_periscope, ParaxialRay2D.propagateFreeSpace_eq,
    ParaxialRay2D.refractThinLens_eq, ParaxialRay2D.propagatePeriscope_eq]
  ext <;> dsimp <;> ring

/-- Case-1 counterexample to the middle-periscope shift placement in `fig/cs-edge-ops.pdf`: on a
ray with `y = 0, θ = 0` and `ε = 1 / 100`, `middlePeriscopeWire (1 / 100)` yields
`(y', θ') = (-1 / 100, 1 / 100) ≠ (1 / 100, 0)`. -/
theorem counterexample_shift_periscope_middle (orig : ℚ × ℚ) (d : CardinalDir) (sg : Bool) :
    let r : ParaxialRay2D := ⟨orig, d, sg, 0, 0⟩
    let r' := applyPrimitives (middlePeriscopeWire (1 / 100)) r
    (r'.y, r'.θ) = (-1 / 100, 1 / 100) ∧ (r'.y, r'.θ) ≠ (1 / 100, 0) := by
  intro r r'
  have hr' : r' = ⟨(orig.1 + 8 * d.vec.1, orig.2 + 8 * d.vec.2), d, sg,
      0 - (1 / 100 : ℚ), 0 + (1 / 100 : ℚ)⟩ :=
    applyPrimitives_middlePeriscopeWire (1 / 100) r
  have hy : r'.y = -1 / 100 := by rw [hr']; norm_num
  have hθ : r'.θ = 1 / 100 := by rw [hr']; norm_num
  refine ⟨Prod.ext hy hθ, fun h => ?_⟩
  have h1 : r'.y = 1 / 100 := congrArg Prod.fst h
  linarith

/-! ## Section 2: Exact 2D Half-Mirror Intersection & Even-Reflection Geometry -/

/-- A paraxial ray `Y(X) = y + θ * X` (`X ≥ 0`) with `|θ| < 1` and `y ≠ ε` intersects the
45-degree half-mirror `{(X, ε - X) | X ≥ 0}` if and only if `y < ε` (`fig/cs-node-ops.pdf`). -/
theorem halfMirror_hit_iff (y θ ε : ℚ) (hθ : |θ| < 1) (hne : y ≠ ε) :
    (∃ X : ℚ, 0 ≤ X ∧ y + θ * X = ε - X) ↔ y < ε := by
  have hpos : 0 < 1 + θ := by linarith [(abs_lt.mp hθ).1]
  constructor
  · rintro ⟨X, hX, hEq⟩
    have hmul : 0 ≤ (1 + θ) * X := mul_nonneg (le_of_lt hpos) hX
    exact lt_of_le_of_ne (by linarith) hne
  · intro hy
    refine ⟨(ε - y) / (1 + θ), div_nonneg (by linarith) (le_of_lt hpos), ?_⟩
    have hmul : (1 + θ) * ((ε - y) / (1 + θ)) = ε - y := mul_div_cancel₀ _ (ne_of_gt hpos)
    linarith

/-- When `y < ε` and `|θ| < 1`, the half-mirror intersection occurs at the unique positive
coordinate `X = (ε - y) / (1 + θ) > 0`. -/
theorem halfMirror_hit_unique (y θ ε : ℚ) (hθ : |θ| < 1) (hy : y < ε) :
    0 < (ε - y) / (1 + θ) ∧
      ∀ X : ℚ, (0 ≤ X ∧ y + θ * X = ε - X) ↔ X = (ε - y) / (1 + θ) := by
  have hpos : 0 < 1 + θ := by linarith [(abs_lt.mp hθ).1]
  have hne0 : (1 + θ) ≠ 0 := ne_of_gt hpos
  have hXpos : 0 < (ε - y) / (1 + θ) := div_pos (by linarith) hpos
  refine ⟨hXpos, fun X => ⟨fun ⟨_, hEq⟩ => (eq_div_iff hne0).mpr (by linarith [hEq]), ?_⟩⟩
  rintro rfl
  have hmul : (1 + θ) * ((ε - y) / (1 + θ)) = ε - y := mul_div_cancel₀ _ hne0
  exact ⟨le_of_lt hXpos, by linarith⟩

/-- Householder reflection `(X, Y) ↦ (ε - Y, ε - X)` across the 45-degree mirror line `X + Y = ε`
fixes the intersection point `(X_*, ε - X_*)` and maps the incoming ray `(X, y + θ * X)` onto the
orthogonal reflected ray with identical height offset `y` and angle `θ` relative to the reflected
frame `(e' = (0, -1), n' = (-1, 0))` anchored at `(ε, ε)`. -/
theorem halfMirror_reflection_exact (y θ ε X : ℚ) :
    let refl : ℚ × ℚ → ℚ × ℚ := fun p => (ε - p.2, ε - p.1)
    refl (X, y + θ * X) =
      (ε + X * CardinalDir.south.vec.1 + (y + θ * X) * (-CardinalDir.south.leftNormal.1),
       ε + X * CardinalDir.south.vec.2 + (y + θ * X) * (-CardinalDir.south.leftNormal.2)) ∧
      (y + θ * X = ε - X → refl (X, y + θ * X) = (X, y + θ * X)) := by
  intro refl; refine ⟨?_, fun h => by ext <;> dsimp [refl] <;> linarith⟩
  change (ε - (y + θ * X), ε - X) =
    (ε + X * 0 + (y + θ * X) * (-1), ε + X * (-1) + (y + θ * X) * (-0))
  ext <;> ring

/-- Any two successive 45-degree mirror reflections preserve the transverse frame sign
`normalSign`. -/
theorem reflectMirror_twice_normalSign (s₁ s₂ : MirrorSlope) (r : ParaxialRay2D) :
    ((r.reflectMirror s₁).reflectMirror s₂).normalSign = r.normalSign := by
  simp [ParaxialRay2D.reflectMirror_eq]

/-- Reflecting across `posOne` followed by `negOne` reverses North/South (via East/West) and
preserves `normalSign`, `y`, and `θ`. -/
theorem reflectMirror_posOne_negOne_dir (r : ParaxialRay2D) :
    ((r.reflectMirror .posOne).reflectMirror .negOne).normalSign = r.normalSign ∧
      ((r.reflectMirror .posOne).reflectMirror .negOne).y = r.y ∧
      ((r.reflectMirror .posOne).reflectMirror .negOne).θ = r.θ ∧
      (r.dir = .south → ((r.reflectMirror .posOne).reflectMirror .negOne).dir = .north) ∧
      (r.dir = .north → ((r.reflectMirror .posOne).reflectMirror .negOne).dir = .south) :=
  ⟨by simp, by simp, by simp,
   fun h => by simp only [ParaxialRay2D.reflectMirror_eq, h]; rfl,
   fun h => by simp only [ParaxialRay2D.reflectMirror_eq, h]; rfl⟩

/-- Reflecting across `negOne` followed by `posOne` reverses North/South (via West/East) and
preserves `normalSign`, `y`, and `θ`. -/
theorem reflectMirror_negOne_posOne_dir (r : ParaxialRay2D) :
    ((r.reflectMirror .negOne).reflectMirror .posOne).normalSign = r.normalSign ∧
      ((r.reflectMirror .negOne).reflectMirror .posOne).y = r.y ∧
      ((r.reflectMirror .negOne).reflectMirror .posOne).θ = r.θ ∧
      (r.dir = .south → ((r.reflectMirror .negOne).reflectMirror .posOne).dir = .north) ∧
      (r.dir = .north → ((r.reflectMirror .negOne).reflectMirror .posOne).dir = .south) :=
  ⟨by simp, by simp, by simp,
   fun h => by simp only [ParaxialRay2D.reflectMirror_eq, h]; rfl,
   fun h => by simp only [ParaxialRay2D.reflectMirror_eq, h]; rfl⟩

end

end Papers.arxiv_2606_24218

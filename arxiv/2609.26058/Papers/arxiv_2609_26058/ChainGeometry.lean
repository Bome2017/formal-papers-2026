module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.PolygonCriterion
public import Papers.arxiv_2609_26058.SideAssignment
public import Papers.arxiv_2609_26058.ProjectiveHolonomy
public import PaperLib.Geometry.Polygon.Convex.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.Convex.FanDissection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Chain Geometry and Composite Projectivity

Chain vertex geometry, center-avoidance conditions, and the composite chain projectivity
`chainProj` needed for Lemma `lem:chain-holonomy` (`arXiv:2609.26058`, Section 3.2):

* **Chain geometry**: `chainVertex`, `chainLambda`, `chainTargetLine`, `chainTarget`,
  `chainVertex_injective`, `chainVertex_areaForm_pos`, `complex_areaForm_explicit`,
  `areaForm_cyclic`, `areaForm_swap_pts`, `finrank_chainLambda`,
  `finrank_chainTargetLine`, and non-incidence lemmas (`contact_not_mem_chainLambda`,
  `contact_not_mem_exposingLine`, `contact_not_mem_prev_exposingLine`,
  `chainEnd_not_mem_exposingLine`, `chainEnd_not_mem_chainTargetLine`).
* **Composite chain projectivity**: `chainLineAt`, `chainProjTo`, and `chainProj`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise RealInnerProductSpace
open Matrix Set

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 1: Chain Vertices, Orientation, and Non-Incidence -/

section ChainGeometry

/-- Consecutive vertex `X_i` along a polygon chain starting at `k₀` in direction `ε ∈ {1, -1}`. -/
@[expose] def chainVertex {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N) (ε : ℤ)
    {ℓ : ℕ} (i : Fin (ℓ + 2)) : ℂ :=
  poly (k₀ + finOfInt N (ε * (i.1 : ℤ)))

/-- Definitional unfolding of `chainVertex`. -/
theorem chainVertex_def {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N) (ε : ℤ)
    {ℓ : ℕ} (i : Fin (ℓ + 2)) :
    chainVertex poly k₀ ε i = poly (k₀ + finOfInt N (ε * (i.1 : ℤ))) :=
  rfl

/-- The initial side line `Λ₁ = aff(X₀, X₁)` of a polygon chain. -/
@[expose] noncomputable def chainLambda {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N)
    (ε : ℤ) (ℓ : ℕ) : AffineSubspace ℝ ℂ :=
  affineSpan ℝ ({chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2)),
    chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))} : Set ℂ)

/-- Definitional unfolding of `chainLambda`. -/
theorem chainLambda_def {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N) (ε : ℤ)
    (ℓ : ℕ) :
    chainLambda poly k₀ ε ℓ =
      affineSpan ℝ ({chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2)),
        chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))} : Set ℂ) :=
  rfl

/-- The target contact line `K = aff(C_ℓ, C_{ℓ+1})`. -/
@[expose] noncomputable def chainTargetLine {ℓ : ℕ} (C : Fin (ℓ + 2) → ℂ) :
    AffineSubspace ℝ ℂ :=
  affineSpan ℝ ({C ⟨ℓ, by omega⟩, C ⟨ℓ + 1, by omega⟩} : Set ℂ)

/-- Definitional unfolding of `chainTargetLine`. -/
theorem chainTargetLine_def {ℓ : ℕ} (C : Fin (ℓ + 2) → ℂ) :
    chainTargetLine C = affineSpan ℝ ({C ⟨ℓ, by omega⟩, C ⟨ℓ + 1, by omega⟩} : Set ℂ) :=
  rfl

/-- Affine parametrization `Y(t) = (1 - t) C_{ℓ+1} + t C_ℓ` of the target contact line `K`. -/
@[expose] noncomputable def chainTarget {ℓ : ℕ} (C : Fin (ℓ + 2) → ℂ) (t : ℝ) : ℂ :=
  AffineMap.lineMap (C ⟨ℓ + 1, by omega⟩) (C ⟨ℓ, by omega⟩) t

/-- Definitional unfolding of `chainTarget`. -/
theorem chainTarget_def {ℓ : ℕ} (C : Fin (ℓ + 2) → ℂ) (t : ℝ) :
    chainTarget C t = AffineMap.lineMap (C ⟨ℓ + 1, by omega⟩) (C ⟨ℓ, by omega⟩) t :=
  rfl

/-- `chainTarget C 0 = C (ℓ + 1)`. -/
@[simp]
theorem chainTarget_zero {ℓ : ℕ} (C : Fin (ℓ + 2) → ℂ) :
    chainTarget C 0 = C ⟨ℓ + 1, by omega⟩ := by
  simp [chainTarget_def]

/-- `chainTarget C 1 = C ℓ`. -/
@[simp]
theorem chainTarget_one {ℓ : ℕ} (C : Fin (ℓ + 2) → ℂ) :
    chainTarget C 1 = C ⟨ℓ, by omega⟩ := by
  simp [chainTarget_def]

private lemma chainIdx_injective {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Function.Injective (fun i : Fin (ℓ + 2) ↦ k₀ + finOfInt N (ε * (i.1 : ℤ))) := by
  intro i j hij
  have hfin : finOfInt N (ε * (i.1 : ℤ)) = finOfInt N (ε * (j.1 : ℤ)) := add_left_cancel hij
  have hzero : finOfInt N (ε * ((i.1 : ℤ) - (j.1 : ℤ))) = 0 := by
    rw [mul_sub, finOfInt_sub, hfin, sub_self]
  have hneg : finOfInt N (-1 * ((i.1 : ℤ) - (j.1 : ℤ))) = 0 →
      finOfInt N ((i.1 : ℤ) - (j.1 : ℤ)) = 0 := fun h ↦ by
    have h1 := congrArg (· + finOfInt N ((i.1 : ℤ) - (j.1 : ℤ))) h
    rw [← finOfInt_add, show -1 * ((i.1 : ℤ) - (j.1 : ℤ)) + ((i.1 : ℤ) - (j.1 : ℤ)) = 0 by ring,
      finOfInt_zero, zero_add] at h1
    exact h1.symm
  have hpos : finOfInt N ((i.1 : ℤ) - (j.1 : ℤ)) = 0 := by
    rcases hε with rfl | rfl
    · simpa using hzero
    · exact hneg hzero
  have hpos_val : (((i.1 : ℤ) - (j.1 : ℤ)) % (N : ℤ)).toNat = 0 := by
    have hval := congrArg Fin.val hpos
    simp only [finOfInt_val, Fin.val_zero] at hval
    exact hval
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
  have hmod : ((i.1 : ℤ) - (j.1 : ℤ)) % (N : ℤ) = 0 := by
    have hnn := Int.emod_nonneg ((i.1 : ℤ) - (j.1 : ℤ)) hNpos.ne'
    omega
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hi := i.isLt
  have hj := j.isLt
  have hlt1 : (i.1 : ℤ) - (j.1 : ℤ) < (N : ℤ) := by omega
  have hlt2 : -(N : ℤ) < (i.1 : ℤ) - (j.1 : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  exact Fin.ext (by omega)

/-- The vertices of a chain of length `ℓ + 2 ≤ N` in a strictly convex `N`-gon are distinct. -/
theorem chainVertex_injective {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Function.Injective (chainVertex poly k₀ ε (ℓ := ℓ)) :=
  hpoly.injective.comp (chainIdx_injective hN k₀ hε)

private lemma rotate_iterate_apply {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (r : ℕ) (j : Fin N) :
    (Polygon.rotate^[r] poly) j = poly (j + Fin.ofNat N r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih, finRotate_apply]
    congr 1
    rw [show (1 : Fin N) = Fin.ofNat N 1 from rfl, ← finOfInt_natCast, ← finOfInt_natCast,
      ← finOfInt_natCast, add_assoc, ← finOfInt_add, ← Nat.cast_add, Nat.add_comm 1 r]

private lemma rotate_iterate_isStrictlyPosConvex {N : ℕ} {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (r : ℕ) :
    (Polygon.rotate^[r] poly).IsStrictlyPosConvex Complex.orientation := by
  induction r with
  | zero => exact hpoly
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (Polygon.isStrictlyPosConvex_rotate_iff Complex.orientation _).mpr ih

/-- Explicit real coordinate formula for `Complex.orientation.areaForm`. -/
theorem complex_areaForm_explicit (z w : ℂ) :
    Complex.orientation.areaForm z w = z.re * w.im - z.im * w.re := by
  rw [Complex.areaForm]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Cyclic vertex permutation identity for `Complex.orientation.areaForm`. -/
theorem areaForm_cyclic (a b c : ℂ) :
    Complex.orientation.areaForm (b - a) (c - a) =
      Complex.orientation.areaForm (c - b) (a - b) := by
  simp only [complex_areaForm_explicit, Complex.sub_re, Complex.sub_im]; ring

/-- Swapping the first and last points negates `Complex.orientation.areaForm`. -/
theorem areaForm_swap_pts (a b c : ℂ) :
    Complex.orientation.areaForm (b - c) (a - c) =
      -Complex.orientation.areaForm (b - a) (c - a) := by
  simp only [complex_areaForm_explicit, Complex.sub_re, Complex.sub_im]; ring

/-- Any strictly increasing triple of vertices along the chain is positively oriented for `ε = 1`
and negatively oriented for `ε = -1`. -/
theorem chainVertex_areaForm_pos {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {a b c : Fin (ℓ + 2)} (hab : a < b) (hbc : b < c) :
    0 < (ε : ℝ) * Complex.orientation.areaForm
      (chainVertex poly k₀ ε b - chainVertex poly k₀ ε a)
      (chainVertex poly k₀ ε c - chainVertex poly k₀ ε a) := by
  have h3 : 3 ≤ N := hpoly.three_le
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hshift : ∀ r u v : Fin (m + 3), 0 < u.1 → u < v →
      0 < Complex.orientation.areaForm (poly (u + r) - poly r) (poly (v + r) - poly r) := by
    intro r u v hu huv
    have hrot := rotate_iterate_isStrictlyPosConvex hpoly r.1
    have hpos := hrot.areaForm_vsub_zero_pos hu huv
    simpa [rotate_iterate_apply, vsub_eq_sub, Fin.ofNat_eq_cast] using hpos
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul, chainVertex_def]
    let r : Fin (m + 3) := k₀ + finOfInt (m + 3) (a.1 : ℤ)
    let u : Fin (m + 3) := ⟨b.1 - a.1, by omega⟩
    let v : Fin (m + 3) := ⟨c.1 - a.1, by omega⟩
    have hu : 0 < u.1 := by dsimp [u]; omega
    have huv : u < v := by rw [Fin.lt_def]; dsimp [u, v]; omega
    have hu_int : u = finOfInt (m + 3) ((b.1 : ℤ) - (a.1 : ℤ)) := by
      ext; simp only [u, finOfInt_val]
      rw [← Int.natCast_sub hab.le, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega)]
    have hv_int : v = finOfInt (m + 3) ((c.1 : ℤ) - (a.1 : ℤ)) := by
      ext; simp only [v, finOfInt_val]
      rw [← Int.natCast_sub (hab.trans hbc).le, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega)]
    have h1 : u + r = k₀ + finOfInt (m + 3) (b.1 : ℤ) := by
      rw [hu_int]; dsimp [r]; rw [add_left_comm, ← finOfInt_add]; congr 2; ring
    have h2 : v + r = k₀ + finOfInt (m + 3) (c.1 : ℤ) := by
      rw [hv_int]; dsimp [r]; rw [add_left_comm, ← finOfInt_add]; congr 2; ring
    have hpos := hshift r u v hu huv
    rwa [h1, h2] at hpos
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, chainVertex_def]
    rw [← areaForm_swap_pts]
    let r : Fin (m + 3) := k₀ + finOfInt (m + 3) (-(c.1 : ℤ))
    let u : Fin (m + 3) := ⟨c.1 - b.1, by omega⟩
    let v : Fin (m + 3) := ⟨c.1 - a.1, by omega⟩
    have hu : 0 < u.1 := by dsimp [u]; omega
    have huv : u < v := by rw [Fin.lt_def]; dsimp [u, v]; omega
    have hu_int : u = finOfInt (m + 3) ((c.1 : ℤ) - (b.1 : ℤ)) := by
      ext; simp only [u, finOfInt_val]
      rw [← Int.natCast_sub hbc.le, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega)]
    have hv_int : v = finOfInt (m + 3) ((c.1 : ℤ) - (a.1 : ℤ)) := by
      ext; simp only [v, finOfInt_val]
      rw [← Int.natCast_sub (hab.trans hbc).le, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega)]
    have h1 : u + r = k₀ + finOfInt (m + 3) (-(b.1 : ℤ)) := by
      rw [hu_int]; dsimp [r]; rw [add_left_comm, ← finOfInt_add]; congr 2; ring
    have h2 : v + r = k₀ + finOfInt (m + 3) (-(a.1 : ℤ)) := by
      rw [hv_int]; dsimp [r]; rw [add_left_comm, ← finOfInt_add]; congr 2; ring
    have hpos := hshift r u v hu huv
    rwa [h1, h2] at hpos

private lemma finrank_affineSpan_pair_of_ne {a b : ℂ} (hab : a ≠ b) :
    Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℂ)).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Collinearity on `aff(a, b)` kills `Complex.orientation.areaForm (b - a) (z - a)`. -/
theorem areaForm_eq_zero_of_mem_affineSpan_pair {a b z : ℂ}
    (hz : z ∈ affineSpan ℝ ({a, b} : Set ℂ)) :
    Complex.orientation.areaForm (b - a) (z - a) = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module, show (1 - t) • a + t • b - a = t • (b - a) by module,
    map_smul, Complex.orientation.areaForm_apply_self, smul_zero]

/-- Any contact `C i` on `(X_{i-1}, X_i)` lies in `poly.hull ℝ`. -/
theorem contact_mem_hull {N ℓ : ℕ} [NeZero N] {poly : Polygon ℂ N} (k₀ : Fin N) (ε : ℤ)
    {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {i : Fin (ℓ + 2)} (hi : 2 ≤ i.1) : C i ∈ poly.hull ℝ :=
  (poly.convex_hull ℝ).segment_subset (poly.apply_mem_hull ℝ _) (poly.apply_mem_hull ℝ _)
    (openSegment_subset_segment ℝ _ _ (hC i hi))

private lemma contact_ne_vertex {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {i : Fin (ℓ + 2)} (hi : 2 ≤ i.1) (j : Fin (ℓ + 2)) :
    C i ≠ chainVertex poly k₀ ε j := by
  intro heq
  have hj_ext : chainVertex poly k₀ ε j ∈ (poly.hull ℝ).extremePoints ℝ := by
    rw [hpoly.extremePoints_hull]; exact ⟨_, rfl⟩
  have hmid : C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
      (chainVertex poly k₀ ε i) := hC i hi
  rw [heq] at hmid
  have h1 := (mem_extremePoints_iff_left.mp hj_ext).2 _ (poly.apply_mem_hull ℝ _) _
    (poly.apply_mem_hull ℝ _) hmid
  rw [openSegment_symm] at hmid
  have h2 := (mem_extremePoints_iff_left.mp hj_ext).2 _ (poly.apply_mem_hull ℝ _) _
    (poly.apply_mem_hull ℝ _) hmid
  have hne : (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)) ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  exact hne (chainVertex_injective hN hpoly k₀ hε (h1.trans h2.symm))

/-- The initial side line `Λ₁` is 1-dimensional. -/
theorem finrank_chainLambda {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Module.finrank ℝ (chainLambda poly k₀ ε ℓ).direction = 1 :=
  finrank_affineSpan_pair_of_ne fun h ↦
    (by simp : (⟨0, by omega⟩ : Fin (ℓ + 2)) ≠ ⟨1, by omega⟩)
      (chainVertex_injective hN hpoly k₀ hε h)

/-- `C_ℓ`, `C_{ℓ+1}`, and `X_{ℓ+1}` are non-collinear. -/
theorem areaForm_targetContacts_ne_zero {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i)) :
    Complex.orientation.areaForm
      (C ⟨ℓ + 1, by omega⟩ - chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)))
      (C ⟨ℓ, by omega⟩ - chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))) ≠ 0 := by
  obtain ⟨a₁, b₁, ha₁, _, hab₁, hCℓ⟩ := hC (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) (by dsimp; omega)
  obtain ⟨a₂, b₂, ha₂, _, hab₂, hCℓ1⟩ := hC (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) (by dsimp; omega)
  have hidx_ℓ : (⟨(⟨ℓ, by omega⟩ : Fin (ℓ + 2)).1 - 1, by omega⟩ : Fin (ℓ + 2)) =
      ⟨ℓ - 1, by omega⟩ := Fin.ext rfl
  have hidx_ℓ1 : (⟨(⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)).1 - 1, by omega⟩ : Fin (ℓ + 2)) =
      ⟨ℓ, by omega⟩ := Fin.ext rfl
  rw [hidx_ℓ] at hCℓ; rw [hidx_ℓ1] at hCℓ1
  have hsub1 : C ⟨ℓ + 1, by omega⟩ -
        chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) =
      a₂ • (chainVertex poly k₀ ε (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))) := by
    rw [← hCℓ1]
    calc a₂ • chainVertex poly k₀ ε (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) +
            b₂ • chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) -
            chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))
        = a₂ • chainVertex poly k₀ ε (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) +
            b₂ • chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) -
            (a₂ + b₂) • chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) := by
          rw [hab₂, one_smul]
      _ = _ := by module
  have hsub2 : C ⟨ℓ, by omega⟩ - chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) =
      a₁ • (chainVertex poly k₀ ε (⟨ℓ - 1, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))) +
      b₁ • (chainVertex poly k₀ ε (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))) := by
    rw [← hCℓ]
    calc a₁ • chainVertex poly k₀ ε (⟨ℓ - 1, by omega⟩ : Fin (ℓ + 2)) +
            b₁ • chainVertex poly k₀ ε (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) -
            chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2))
        = a₁ • chainVertex poly k₀ ε (⟨ℓ - 1, by omega⟩ : Fin (ℓ + 2)) +
            b₁ • chainVertex poly k₀ ε (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) -
            (a₁ + b₁) • chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) := by
          rw [hab₁, one_smul]
      _ = _ := by module
  rw [hsub1, hsub2]
  simp only [LinearMap.smul_apply, smul_eq_mul, map_add, map_smul,
    Complex.orientation.areaForm_apply_self, mul_zero, add_zero]
  rw [areaForm_swap_pts]
  have hpos := chainVertex_areaForm_pos hN hpoly k₀ hε
    (a := (⟨ℓ - 1, by omega⟩ : Fin (ℓ + 2))) (b := ⟨ℓ, by omega⟩) (c := ⟨ℓ + 1, by omega⟩)
    (by rw [Fin.lt_def]; dsimp; omega) (by rw [Fin.lt_def]; dsimp; omega)
  have hnz : Complex.orientation.areaForm
      (chainVertex poly k₀ ε (⟨ℓ, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨ℓ - 1, by omega⟩ : Fin (ℓ + 2)))
      (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨ℓ - 1, by omega⟩ : Fin (ℓ + 2))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  exact mul_ne_zero ha₁.ne' (mul_ne_zero ha₂.ne' (neg_ne_zero.mpr hnz))

/-- The target contact line `K = aff(C_ℓ, C_{ℓ+1})` is 1-dimensional. -/
theorem finrank_chainTargetLine {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i)) :
    Module.finrank ℝ (chainTargetLine C).direction = 1 := by
  refine finrank_affineSpan_pair_of_ne fun heq ↦ ?_
  have hnz := areaForm_targetContacts_ne_zero hℓ hN hpoly k₀ hε hC
  rw [heq, Complex.orientation.areaForm_apply_self] at hnz
  exact hnz rfl

/-- `C 2 ∉ Λ₁`. -/
theorem contact_not_mem_chainLambda {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i)) :
    C ⟨2, by omega⟩ ∉ chainLambda poly k₀ ε ℓ := by
  intro hmem
  have h0 := areaForm_eq_zero_of_mem_affineSpan_pair hmem
  obtain ⟨a, b, _, hb, hab, hC2⟩ := hC (⟨2, by omega⟩ : Fin (ℓ + 2)) (by dsimp; omega)
  have hidx2 : (⟨(⟨2, by omega⟩ : Fin (ℓ + 2)).1 - 1, by omega⟩ : Fin (ℓ + 2)) =
      ⟨1, by omega⟩ := Fin.ext rfl
  rw [hidx2] at hC2
  have hsub : C ⟨2, by omega⟩ - chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2)) =
      a • (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) +
      b • (chainVertex poly k₀ ε (⟨2, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) := by
    rw [← hC2]
    calc a • chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2)) +
            b • chainVertex poly k₀ ε (⟨2, by omega⟩ : Fin (ℓ + 2)) -
            chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))
        = a • chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2)) +
            b • chainVertex poly k₀ ε (⟨2, by omega⟩ : Fin (ℓ + 2)) -
            (a + b) • chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2)) := by rw [hab, one_smul]
      _ = _ := by module
  rw [hsub, map_add, map_smul, map_smul, Complex.orientation.areaForm_apply_self, smul_zero,
    zero_add, smul_eq_mul] at h0
  have hpos := chainVertex_areaForm_pos hN hpoly k₀ hε
    (a := (⟨0, by omega⟩ : Fin (ℓ + 2))) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
    (by rw [Fin.lt_def]; simp) (by rw [Fin.lt_def]; simp)
  have hnz : Complex.orientation.areaForm
      (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2)))
      (chainVertex poly k₀ ε (⟨2, by omega⟩ : Fin (ℓ + 2)) -
        chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) ≠ 0 := by
    intro h; rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  exact mul_ne_zero hb.ne' hnz h0

/-- For `2 ≤ i ≤ ℓ`, `C i ∉ L i`. -/
theorem contact_not_mem_exposingLine {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    {i : Fin (ℓ + 2)} (hi2 : 2 ≤ i.1) (hiℓ : i.1 ≤ ℓ) : C i ∉ L i :=
  fun hmem ↦ contact_ne_vertex hN hpoly k₀ hε hC hi2 i
    ((hL i hi2 hiℓ).eq_of_mem hmem (contact_mem_hull k₀ ε hC hi2))

/-- For `3 ≤ i ≤ ℓ`, `C i ∉ L (i - 1)`. -/
theorem contact_not_mem_prev_exposingLine {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    {i : Fin (ℓ + 2)} (hi3 : 3 ≤ i.1) (hiℓ : i.1 ≤ ℓ) :
    C i ∉ L ⟨i.1 - 1, by omega⟩ :=
  fun hmem ↦ contact_ne_vertex hN hpoly k₀ hε hC (by omega) ⟨i.1 - 1, by omega⟩
    ((hL ⟨i.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).eq_of_mem hmem
      (contact_mem_hull k₀ ε hC (by omega)))

/-- `X (ℓ + 1) ∉ L ℓ`. -/
theorem chainEnd_not_mem_exposingLine {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i)) :
    chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) ∉ L ⟨ℓ, by omega⟩ := by
  intro hmem
  have heq := (hL ⟨ℓ, by omega⟩ (by dsimp; omega) (by dsimp; omega)).eq_of_mem hmem
    (poly.apply_mem_hull ℝ _)
  have hinj := chainVertex_injective hN hpoly k₀ hε heq
  have := congrArg Fin.val hinj; dsimp at this; omega

/-- `X (ℓ + 1) ∉ K`. -/
theorem chainEnd_not_mem_chainTargetLine {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i)) :
    chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) ∉ chainTargetLine C := by
  intro hmem
  have h0 := areaForm_eq_zero_of_mem_affineSpan_pair hmem
  have hnz := areaForm_targetContacts_ne_zero hℓ hN hpoly k₀ hε hC
  rw [areaForm_swap_pts] at hnz
  exact hnz (by rw [h0, neg_zero])

end ChainGeometry

/-! ### Section 2: Composite Chain Projectivity `chainProj` -/

section ChainProjectivity

/-- Line at chain index `m` (`1 ≤ m ≤ ℓ`): `Λ₁` at `m = 1` and `L_m` at `2 ≤ m ≤ ℓ`. -/
noncomputable def chainLineAt {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N)
    (ε : ℤ) {ℓ : ℕ} (L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ) (m : ℕ) (hm : m ≤ ℓ) :
    AffineSubspace ℝ ℂ :=
  if m ≤ 1 then chainLambda poly k₀ ε ℓ else L ⟨m, by omega⟩

/-- At `m = 1`, `chainLineAt` equals `chainLambda`. -/
theorem chainLineAt_one {N ℓ : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N) (ε : ℤ)
    (L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ) (h1 : 1 ≤ ℓ) :
    chainLineAt poly k₀ ε L 1 h1 = chainLambda poly k₀ ε ℓ := by
  simp [chainLineAt]

/-- For `m ≤ 1`, `chainLineAt` equals `chainLambda`. -/
theorem chainLineAt_of_le_one {N ℓ : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N) (ε : ℤ)
    (L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ) {m : ℕ} (hm1 : m ≤ 1) (hm : m ≤ ℓ) :
    chainLineAt poly k₀ ε L m hm = chainLambda poly k₀ ε ℓ := by
  simp [chainLineAt, hm1]

/-- For `2 ≤ m ≤ ℓ`, `chainLineAt` equals `L m`. -/
theorem chainLineAt_of_two_le {N ℓ : ℕ} [NeZero N] (poly : Polygon ℂ N) (k₀ : Fin N) (ε : ℤ)
    (L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ) {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ ℓ) :
    chainLineAt poly k₀ ε L m hm = L ⟨m, by omega⟩ := by
  simp [chainLineAt, show ¬m ≤ 1 by omega]

/-- Every `chainLineAt` for `m ≤ ℓ` is 1-dimensional. -/
theorem finrank_chainLineAt {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (m : ℕ) (hm : m ≤ ℓ) :
    Module.finrank ℝ (chainLineAt poly k₀ ε L m hm).direction = 1 := by
  by_cases h1 : m ≤ 1
  · rw [chainLineAt_of_le_one _ _ _ _ h1]
    exact finrank_chainLambda hN hpoly k₀ hε
  · rw [chainLineAt_of_two_le _ _ _ _ (by omega)]
    exact (hL ⟨m, by omega⟩ (by dsimp; omega) hm).isSupportingLine.1

/-- `C (m + 1) ∉ chainLineAt m` for `1 ≤ m` and `m + 1 ≤ ℓ`. -/
theorem contact_not_mem_chainLineAt_prev {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m + 1 ≤ ℓ) :
    C ⟨m + 1, by omega⟩ ∉ chainLineAt poly k₀ ε L m (by omega) := by
  by_cases h1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [chainLineAt_one]
    exact contact_not_mem_chainLambda hℓ hN hpoly k₀ hε hC
  · rw [chainLineAt_of_two_le _ _ _ _ (by omega)]
    exact contact_not_mem_prev_exposingLine hN hpoly k₀ hε hC hL (i := ⟨m + 1, by omega⟩)
      (by dsimp; omega) hm

/-- `C (m + 1) ∉ chainLineAt (m + 1)` for `1 ≤ m` and `m + 1 ≤ ℓ`. -/
theorem contact_not_mem_chainLineAt_curr {N ℓ : ℕ} [NeZero N] (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m + 1 ≤ ℓ) :
    C ⟨m + 1, by omega⟩ ∉ chainLineAt poly k₀ ε L (m + 1) hm := by
  rw [chainLineAt_of_two_le _ _ _ _ (by omega)]
  exact contact_not_mem_exposingLine hN hpoly k₀ hε hC hL (i := ⟨m + 1, by omega⟩)
    (by dsimp; omega) hm

/-- Prefix chain projectivity `projLine Λ₁ ≃ₗ[ℝ] projLine (chainLineAt m)` (`1 ≤ m ≤ ℓ`). -/
@[expose] noncomputable def chainProjTo {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i)) :
    (m : ℕ) → 1 ≤ m → (hm : m ≤ ℓ) →
      projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainLineAt poly k₀ ε L m hm)
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, hm =>
      LinearEquiv.ofEq (projLine (chainLambda poly k₀ ε ℓ))
        (projLine (chainLineAt poly k₀ ε L 1 hm)) (by rw [chainLineAt_one])
  | m + 2, _, hm =>
      (chainProjTo hℓ hN hpoly k₀ hε hC hL (m + 1) (by omega) (by omega)).trans
        (projMap (finrank_chainLineAt hN hpoly k₀ hε hL (m + 1) (by omega))
          (finrank_chainLineAt hN hpoly k₀ hε hL (m + 2) hm)
          (C ⟨m + 2, by omega⟩)
          (contact_not_mem_chainLineAt_prev hℓ hN hpoly k₀ hε hC hL (m + 1) (by omega) hm)
          (contact_not_mem_chainLineAt_curr hN hpoly k₀ hε hC hL (m + 1) (by omega) hm))

/-- At `m = 1`, `chainProjTo` preserves ambient coordinates in `Fin 3 → ℝ`. -/
@[simp]
theorem chainProjTo_one_coe {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (h1 : 1 ≤ ℓ) (v : projLine (chainLambda poly k₀ ε ℓ)) :
    (chainProjTo hℓ hN hpoly k₀ hε hC hL 1 le_rfl h1 v).1 = v.1 :=
  rfl

/-- `IsFiniteProjPoint` depends only on the ambient vector `v.1 : Fin 3 → ℝ`. -/
theorem isFiniteProjPoint_congr_coe {A B : AffineSubspace ℝ ℂ}
    {v : projLine A} {w : projLine B} (h : v.1 = w.1) {z : ℂ} :
    IsFiniteProjPoint v z ↔ IsFiniteProjPoint w z := by
  simp only [isFiniteProjPoint_def, h]

/-- The composite chain projectivity `Π : projLine Λ₁ ≃ₗ[ℝ] projLine K` obtained by projecting
successively through `C_2, ..., C_ℓ` onto `L_2, ..., L_ℓ` and finally through `X_{ℓ+1}` onto `K`. -/
@[expose] noncomputable def chainProj {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i)) :
    projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C) :=
  (chainProjTo hℓ hN hpoly k₀ hε hC hL ℓ (by omega) le_rfl).trans
    (projMap (finrank_chainLineAt hN hpoly k₀ hε hL ℓ le_rfl)
      (finrank_chainTargetLine hℓ hN hpoly k₀ hε hC)
      (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)))
      (by
        rw [chainLineAt_of_two_le _ _ _ _ hℓ]
        exact chainEnd_not_mem_exposingLine hℓ hN hpoly k₀ hε hL)
      (chainEnd_not_mem_chainTargetLine hℓ hN hpoly k₀ hε hC))

/-- If `c ∈ openSegment ℝ a b`, then `b ∈ aff(c, a)`. -/
theorem right_mem_affineSpan_of_mem_openSegment {a b c : ℂ}
    (hc : c ∈ openSegment ℝ a b) : b ∈ affineSpan ℝ ({c, a} : Set ℂ) := by
  obtain ⟨u, v, _, hv, huv, hcab⟩ := hc
  have hcb : b = AffineMap.lineMap c a (-u / v) := by
    rw [AffineMap.lineMap_apply_module, ← hcab]
    have h1 : 1 - (-u / v) = 1 / v := by field_simp [hv.ne']; linarith
    have h2 : (1 / v) * u + -u / v = 0 := by field_simp [hv.ne']; ring
    have h3 : (1 / v) * v = 1 := by field_simp [hv.ne']
    rw [h1, smul_add, smul_smul, smul_smul, add_right_comm, ← add_smul, h2, h3,
      zero_smul, one_smul, zero_add]
  exact hcb ▸ AffineMap.lineMap_mem_affineSpan_pair _ c a

/-- If `c ∈ openSegment ℝ a b`, then `c ∈ aff(b, a)`. -/
theorem mem_affineSpan_of_mem_openSegment_swap {a b c : ℂ}
    (hc : c ∈ openSegment ℝ a b) : c ∈ affineSpan ℝ ({b, a} : Set ℂ) := by
  have hc' : c ∈ segment ℝ b a := segment_symm ℝ a b ▸ openSegment_subset_segment ℝ a b hc
  exact (affineSpan ℝ ({b, a} : Set ℂ)).convex.segment_subset
    (left_mem_affineSpan_pair ℝ b a) (right_mem_affineSpan_pair ℝ b a) hc'

/-- Along the forward chain, `chainProjTo m` sends `X₁` to `X_m`. -/
theorem chainProjTo_apply_X1 {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ ℓ)
    (hX1 : homogLift (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))) ∈
      projLine (chainLambda poly k₀ ε ℓ)) :
    IsFiniteProjPoint (chainProjTo hℓ hN hpoly k₀ hε hC hL m hm1 hm
      ⟨homogLift (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))), hX1⟩)
      (chainVertex poly k₀ ε (⟨m, by omega⟩ : Fin (ℓ + 2))) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [isFiniteProjPoint_congr_coe (chainProjTo_one_coe hℓ hN hpoly k₀ hε hC hL hm _)]
      exact isFiniteProjPoint_homogLift _ _
    | succ m' =>
      have ih' := ih (by omega) (by omega) hX1
      dsimp [chainProjTo]
      refine ih'.projMap_collinear (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 1) (by omega))
        (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 2) hm) _ _ ?_ ?_
      · rw [chainLineAt_of_two_le _ _ _ _ (by omega)]
        exact (hL ⟨m' + 2, by omega⟩ (by dsimp; omega) hm).mem_line
      · exact right_mem_affineSpan_of_mem_openSegment
          (hC (⟨m' + 2, by omega⟩ : Fin (ℓ + 2)) (by dsimp; omega))

end ChainProjectivity

end Papers.arxiv_2609_26058

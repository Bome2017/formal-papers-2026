module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2603_16308.SimplexFrame

import Mathlib.Data.Fin.VecNotation

/-!
# Two-Dimensional Affine Spatial Logic (`M²`)

Formalizes Section 3 ("Two dimensions", `main.tex:205-236`) of Adam Trybus,
*"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`), including:

* `IsCoordFrame2D`: Definition `def:crf` (`main.tex:207-211`) of a two-dimensional coordinate
  frame (three pairwise non-parallel, non-coincident lines with three distinct intersection
  vertices `O`, `I`, `J`).
* `concurrent_lines_same_intersection`: Witness clarifying why non-concurrency (distinctness of
  `O`, `I`, `J`) is required in `def:crf`.
* `pratt_affine_complete_tuple_two`: Theorem `thm:ian` (`main.tex:231-233`, Pratt 1999), proving
  unconditionally under standard Lean axioms that every `k`-tuple in `M²` satisfies an
  `L_{conv, ≤}`-formula `φ` such that any two `k`-tuples satisfying `φ` are affine-equivalent.
-/

public section

namespace Papers.arxiv_2603_16308

open FirstOrder FirstOrder.Language Set Matrix

section CoordFrame2D

/-- Three lines `l, m, n` in `ℝ²` form a coordinate frame (`def:crf`, `main.tex:207-211`) if each
is a 1-dimensional affine subspace and their pairwise intersections are three distinct points
`O = l ∩ m`, `I = l ∩ n`, `J = m ∩ n`. -/
def IsCoordFrame2D (l m n : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ l.direction = 1 ∧
  Module.finrank ℝ m.direction = 1 ∧
  Module.finrank ℝ n.direction = 1 ∧
  ∃ O I J : EuclideanSpace ℝ (Fin 2),
    (l : Set _) ∩ (m : Set _) = {O} ∧
    (l : Set _) ∩ (n : Set _) = {I} ∧
    (m : Set _) ∩ (n : Set _) = {J} ∧
    O ≠ I ∧ O ≠ J ∧ I ≠ J

/-- Witness clarifying `def:crf` (`main.tex:207-211`): three pairwise non-parallel, non-coincident
lines `{x = 0}`, `{y = 0}`, `{x + y = 0}` in `ℝ²` intersect pairwise at the single point `(0, 0)`
and therefore fail distinctness of `O, I, J` (do not form a non-degenerate coordinate frame). -/
theorem concurrent_lines_same_intersection :
    let l : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0}
    let m : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
    let n : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 + p 1 = 0}
    l ∩ m = {0} ∧ l ∩ n = {0} ∧ m ∩ n = {0} := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
    · rintro rfl; simp
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩
      have hp1 : p 1 = 0 := by linarith
      ext i; fin_cases i <;> simp [h0, hp1]
    · rintro rfl; simp
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h01⟩
      have hp0 : p 0 = 0 := by linarith
      ext i; fin_cases i <;> simp [hp0, h1]
    · rintro rfl; simp

/-- Non-degenerate intended-domain witness for `IsCoordFrame2D`: the standard coordinate axes
`{x = 0}`, `{y = 0}`, and unit diagonal `{x + y = 1}` in `ℝ²`. -/
theorem exists_isCoordFrame2D_witness :
    ∃ l m n : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), IsCoordFrame2D l m n := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineSubspace.mk' 0 (Submodule.span ℝ {e₁})
  let m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineSubspace.mk' 0 (Submodule.span ℝ {e₀})
  let n : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineSubspace.mk' e₀ (Submodule.span ℝ {e₁ - e₀})
  have he₀ : e₀ ≠ 0 := fun h => by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h; simp [e₀] at this
  have he₁ : e₁ ≠ 0 := fun h => by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h; simp [e₁] at this
  have he₁₀ : e₁ - e₀ ≠ 0 := fun h => by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h; simp [e₀, e₁] at this
  have hmem_l : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ (l : Set _) ↔ p 0 = 0 := by
    intro p
    change p ∈ AffineSubspace.mk' 0 (Submodule.span ℝ {e₁}) ↔ p 0 = 0
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩; simp [e₁]
    · intro hp0
      refine ⟨p 1, ?_⟩
      ext i; fin_cases i <;> simp [e₁, hp0]
  have hmem_m : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ (m : Set _) ↔ p 1 = 0 := by
    intro p
    change p ∈ AffineSubspace.mk' 0 (Submodule.span ℝ {e₀}) ↔ p 1 = 0
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩; simp [e₀]
    · intro hp1
      refine ⟨p 0, ?_⟩
      ext i; fin_cases i <;> simp [e₀, hp1]
  have hmem_n : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ (n : Set _) ↔ p 0 + p 1 = 1 := by
    intro p
    change p ∈ AffineSubspace.mk' e₀ (Submodule.span ℝ {e₁ - e₀}) ↔ p 0 + p 1 = 1
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) ht
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) ht
      simp [e₀, e₁] at h0 h1
      linarith
    · intro hsum
      refine ⟨p 1, ?_⟩
      ext i; fin_cases i
      · simp [e₀, e₁]; linarith
      · simp [e₀, e₁]
  refine ⟨l, m, n, ?_, ?_, ?_, 0, e₁, e₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Module.finrank ℝ (AffineSubspace.mk' 0 (Submodule.span ℝ {e₁})).direction = 1
    rw [AffineSubspace.direction_mk', finrank_span_singleton he₁]
  · change Module.finrank ℝ (AffineSubspace.mk' 0 (Submodule.span ℝ {e₀})).direction = 1
    rw [AffineSubspace.direction_mk', finrank_span_singleton he₀]
  · change Module.finrank ℝ (AffineSubspace.mk' e₀ (Submodule.span ℝ {e₁ - e₀})).direction = 1
    rw [AffineSubspace.direction_mk', finrank_span_singleton he₁₀]
  · ext p; simp only [mem_inter_iff, hmem_l, hmem_m, mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
    · rintro rfl; simp
  · ext p; simp only [mem_inter_iff, hmem_l, hmem_n, mem_singleton_iff]
    constructor
    · rintro ⟨h0, hsum⟩; ext i; fin_cases i <;> simp [e₁, h0]; linarith
    · rintro rfl; simp [e₁]
  · ext p; simp only [mem_inter_iff, hmem_m, hmem_n, mem_singleton_iff]
    constructor
    · rintro ⟨h1, hsum⟩; ext i; fin_cases i <;> simp [e₀, h1]; linarith
    · rintro rfl; simp [e₀]
  · exact he₁.symm
  · exact he₀.symm
  · exact fun h => he₁₀ (sub_eq_zero.mpr h)

end CoordFrame2D

section TwoDimArithmetic

/-- Standard 2D oriented simplex frame: `f 0 = {x > 0}`, `f 1 = {y > 0}`, `f 2 = {x + y < 1}`. -/
def stdFrame2 : Fin 3 → ROQ 2 :=
  stdSimplexFrame 2 (by decide)

theorem isOrientedSimplex_stdFrame2 : IsOrientedSimplex stdFrame2 :=
  isOrientedSimplex_stdSimplexFrame (by decide)

private theorem ratDot2_apply (a : Fin 2 → ℚ) (p : EuclideanSpace ℝ (Fin 2)) :
    ratDot a p = (a 0 : ℝ) * p 0 + (a 1 : ℝ) * p 1 := by
  rw [ratDot_eq_sum, Fin.sum_univ_two]

/-- Helper constructing a rational open half-plane `{p | c < a₀ p₀ + a₁ p₁}` in `ROQ 2`. -/
def halfPlane2 (a₀ a₁ c : ℚ) (h : ![a₀, a₁] ≠ 0) : ROQ 2 :=
  ROQ.rationalHalfSpace ![a₀, a₁] h c

/-- Auxiliary predicate: two rational half-planes have parallel or coincident bounding lines. -/
def ParallelOrSame2D (h₁ h₂ : ROQ 2) : Prop :=
  ROQ.IsRationalHalfSpace h₁ ∧ ROQ.IsRationalHalfSpace h₂ ∧
    (IsParallelHalfSpaces h₁ h₂ ∨ h₁ = h₂ ∨ h₁ = h₂ᶜ)

/-- First-order definability of `ParallelOrSame2D` in `M²`. -/
theorem spatialDef_parallelOrSame2D {α : Type*} (i j : α) :
    SpatialDef 2 (fun v : α → ROQ 2 => ParallelOrSame2D (v i) (v j)) := by
  have heq_c : SpatialDef 2 (fun v : α → ROQ 2 => v i = (v j)ᶜ) :=
    spatialDef_eq_compl i j
  exact (spatialDef_isRationalHalfSpace i).and ((spatialDef_isRationalHalfSpace j).and
    ((spatialDef_isParallelHalfSpaces i j).or ((spatialDef_eq i j).or heq_c)))

private theorem stdFrame2_zero :
    stdFrame2 0 =
      ROQ.rationalHalfSpace ![1, 0] (by intro h; have := congrFun h 0; simp at this) 0 := by
  apply SetLike.coe_injective
  have h0 : stdFrame2 0 = stdSimplexFrame 2 (by decide) (0 : Fin 2).castSucc := rfl
  rw [h0, stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
  ext p
  simp [mem_rationalHalfSpaceSet_iff, ratDot2_apply]

private theorem stdFrame2_one :
    stdFrame2 1 =
      ROQ.rationalHalfSpace ![0, 1] (by intro h; have := congrFun h 1; simp at this) 0 := by
  apply SetLike.coe_injective
  have h1 : stdFrame2 1 = stdSimplexFrame 2 (by decide) (1 : Fin 2).castSucc := rfl
  rw [h1, stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
  ext p
  simp [mem_rationalHalfSpaceSet_iff, ratDot2_apply]

private theorem stdFrame2_two :
    stdFrame2 2 =
      ROQ.rationalHalfSpace ![-1, -1]
        (by intro h; have := congrFun h 0; simp at this) (-1) := by
  apply SetLike.coe_injective
  have h2 : stdFrame2 2 = stdSimplexFrame 2 (by decide) (Fin.last 2) := rfl
  rw [h2, stdSimplexFrame_last, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
  ext p
  simp [mem_rationalHalfSpaceSet_iff, ratDot2_apply]

/-- A rational half-plane `h` crosses the `x`-axis (`{y = 0}`) at `(q, 0)` iff its normal has
`a 0 ≠ 0` and `c / a 0 = q`. -/
private theorem isNCorner_axis2_iff (a : Fin 2 → ℚ) (ha : a ≠ 0) (c : ℚ) :
    IsNCorner ![ROQ.rationalHalfSpace a ha c, stdFrame2 1] ↔ a 0 ≠ 0 := by
  rw [stdFrame2_one]
  let aVec : Fin 2 → (Fin 2 → ℚ) := ![a, ![0, 1] ]
  have haVec : ∀ i : Fin 2, aVec i ≠ 0 := fun i => by
    fin_cases i
    · exact ha
    · intro h; have := congrFun h 1; simp [aVec] at this
  let cVec : Fin 2 → ℚ := ![c, 0]
  have hfun : ![ROQ.rationalHalfSpace a ha c,
      ROQ.rationalHalfSpace ![0, 1] (by intro h; have := congrFun h 1; simp at this) 0] =
      fun i : Fin 2 => ROQ.rationalHalfSpace (aVec i) (haVec i) (cVec i) := by
    funext i; fin_cases i <;> rfl
  rw [hfun, isNCorner_iff_det_ne_zero haVec cVec]
  have hdet : (Matrix.of aVec).det = a 0 := by
    rw [Matrix.det_fin_two]
    simp [aVec]
  rw [hdet]

/-- Evaluating the unique corner point of two rational half-planes in `ℝ²`. -/
private theorem pointOnBoundary2_iff {a₁ a₂ b : Fin 2 → ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) (c₁ c₂ d : ℚ)
    (hcor : IsNCorner ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂])
    (p : Fin 2 → ℚ)
    (hp1 : a₁ 0 * p 0 + a₁ 1 * p 1 = c₁)
    (hp2 : a₂ 0 * p 0 + a₂ 1 * p 1 = c₂) :
    PointOnBoundary ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂]
      (ROQ.rationalHalfSpace b hb d) ↔
      b 0 * p 0 + b 1 * p 1 = d := by
  let aVec : Fin 2 → (Fin 2 → ℚ) := ![a₁, a₂]
  have haVec : ∀ i : Fin 2, aVec i ≠ 0 := fun i => by fin_cases i <;> assumption
  let cVec : Fin 2 → ℚ := ![c₁, c₂]
  have hfun : ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂] =
      fun i : Fin 2 => ROQ.rationalHalfSpace (aVec i) (haVec i) (cVec i) := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hcor ⊢
  have hdet : (Matrix.of aVec).det ≠ 0 := (isNCorner_iff_det_ne_zero haVec cVec).mp hcor
  have hAp : (Matrix.of aVec).mulVec p = cVec := by
    funext i; fin_cases i <;>
      simp [aVec, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp1, hp2]
  have hp_eq : (Matrix.of aVec)⁻¹.mulVec cVec = p := by
    rw [← hAp, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (Matrix.of aVec) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [pointOnBoundary_iff_mem_frontier haVec cVec hcor hb d, hp_eq, ratDot_ratPoint,
    Fin.sum_univ_two]
  exact_mod_cast Iff.rfl

private theorem pointInHalfSpace2_iff {a₁ a₂ b : Fin 2 → ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) (c₁ c₂ d : ℚ)
    (hcor : IsNCorner ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂])
    (p : Fin 2 → ℚ)
    (hp1 : a₁ 0 * p 0 + a₁ 1 * p 1 = c₁)
    (hp2 : a₂ 0 * p 0 + a₂ 1 * p 1 = c₂) :
    PointInHalfSpace ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂]
      (ROQ.rationalHalfSpace b hb d) ↔
      d < b 0 * p 0 + b 1 * p 1 := by
  let aVec : Fin 2 → (Fin 2 → ℚ) := ![a₁, a₂]
  have haVec : ∀ i : Fin 2, aVec i ≠ 0 := fun i => by fin_cases i <;> assumption
  let cVec : Fin 2 → ℚ := ![c₁, c₂]
  have hfun : ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂] =
      fun i : Fin 2 => ROQ.rationalHalfSpace (aVec i) (haVec i) (cVec i) := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hcor ⊢
  have hdet : (Matrix.of aVec).det ≠ 0 := (isNCorner_iff_det_ne_zero haVec cVec).mp hcor
  have hAp : (Matrix.of aVec).mulVec p = cVec := by
    funext i; fin_cases i <;>
      simp [aVec, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp1, hp2]
  have hp_eq : (Matrix.of aVec)⁻¹.mulVec cVec = p := by
    rw [← hAp, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (Matrix.of aVec) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [pointInHalfSpace_iff_mem haVec cVec hcor hb d, hp_eq, ROQ.coe_rationalHalfSpace]
  simp only [mem_rationalHalfSpaceSet_iff, ratDot_ratPoint, Fin.sum_univ_two]
  exact_mod_cast Iff.rfl

/-- First-order definable 2D segment addition relation on the `x`-axis of a 2D frame `f`:
`x(hA) + x(hB) = x(hC)`. -/
def AddRel2D (f : Fin 3 → ROQ 2) (hA hB hC : ROQ 2) : Prop :=
  IsOrientedSimplex f ∧
  IsNCorner ![hA, f 1] ∧ IsNCorner ![hB, f 1] ∧ IsNCorner ![hC, f 1] ∧
  ∃ m lA lB lC : ROQ 2,
    IsParallelHalfSpaces m (f 1) ∧
    ParallelOrSame2D lA (f 0) ∧ PointOnBoundary ![hA, f 1] lA ∧
    ROQ.IsRationalHalfSpace lB ∧ PointOnBoundary ![hB, f 1] lB ∧ PointOnBoundary ![f 0, m] lB ∧
    ParallelOrSame2D lC lB ∧ PointOnBoundary ![hC, f 1] lC ∧ PointOnBoundary ![lA, m] lC

/-- First-order definable 2D segment multiplication relation on the `x`-axis of a 2D frame `f`:
`x(hA) * x(hB) = x(hC)`. -/
def MulRel2D (f : Fin 3 → ROQ 2) (hA hB hC : ROQ 2) : Prop :=
  IsOrientedSimplex f ∧
  IsNCorner ![hA, f 1] ∧ IsNCorner ![hB, f 1] ∧ IsNCorner ![hC, f 1] ∧
  ∃ lA lB lC : ROQ 2,
    ParallelOrSame2D lA (f 2) ∧ PointOnBoundary ![hA, f 1] lA ∧
    ROQ.IsRationalHalfSpace lB ∧ PointOnBoundary ![hB, f 1] lB ∧ PointOnBoundary ![f 0, f 2] lB ∧
    ParallelOrSame2D lC lB ∧ PointOnBoundary ![hC, f 1] lC ∧ PointOnBoundary ![lA, f 0] lC

theorem spatialDef_addRel2D {α : Type*} (fIdx : Fin 3 → α) (iA iB iC : α) :
    SpatialDef 2 (fun v : α → ROQ 2 =>
      AddRel2D (fun k => v (fIdx k)) (v iA) (v iB) (v iC)) := by
  let Pbody : ((α ⊕ Fin 4) → ROQ 2) → Prop := fun w =>
    IsParallelHalfSpaces (w (Sum.inr 0)) (w (Sum.inl (fIdx 1))) ∧
    ParallelOrSame2D (w (Sum.inr 1)) (w (Sum.inl (fIdx 0))) ∧
    PointOnBoundary ![w (Sum.inl iA), w (Sum.inl (fIdx 1))] (w (Sum.inr 1)) ∧
    ROQ.IsRationalHalfSpace (w (Sum.inr 2)) ∧
    PointOnBoundary ![w (Sum.inl iB), w (Sum.inl (fIdx 1))] (w (Sum.inr 2)) ∧
    PointOnBoundary ![w (Sum.inl (fIdx 0)), w (Sum.inr 0)] (w (Sum.inr 2)) ∧
    ParallelOrSame2D (w (Sum.inr 3)) (w (Sum.inr 2)) ∧
    PointOnBoundary ![w (Sum.inl iC), w (Sum.inl (fIdx 1))] (w (Sum.inr 3)) ∧
    PointOnBoundary ![w (Sum.inr 1), w (Sum.inr 0)] (w (Sum.inr 3))
  have hbody : SpatialDef 2 Pbody := by
    have h1 := spatialDef_isParallelHalfSpaces (n := 2) (Sum.inr (0 : Fin 4)) (Sum.inl (fIdx 1))
    have h2 := spatialDef_parallelOrSame2D (Sum.inr (1 : Fin 4)) (Sum.inl (fIdx 0))
    have h3 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl iA, Sum.inl (fIdx 1)]
      (Sum.inr (1 : Fin 4))
    have h4 := spatialDef_isRationalHalfSpace (n := 2) (Sum.inr (2 : Fin 4) : α ⊕ Fin 4)
    have h5 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl iB, Sum.inl (fIdx 1)]
      (Sum.inr (2 : Fin 4))
    have h6 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl (fIdx 0), Sum.inr (0 : Fin 4)]
      (Sum.inr (2 : Fin 4))
    have h7 := spatialDef_parallelOrSame2D (Sum.inr (3 : Fin 4) : α ⊕ Fin 4) (Sum.inr (2 : Fin 4))
    have h8 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl iC, Sum.inl (fIdx 1)]
      (Sum.inr (3 : Fin 4))
    have h9 := spatialDef_pointOnBoundary (n := 2)
      ![(Sum.inr (1 : Fin 4) : α ⊕ Fin 4), Sum.inr (0 : Fin 4)] (Sum.inr (3 : Fin 4))
    refine spatialDef_congr
      (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and h9)))))))) (fun w => ?_)
    have hvec : ∀ (x y : α ⊕ Fin 4), (fun k : Fin 2 => w (![x, y] k)) = ![w x, w y] := by
      intro x y; funext k; fin_cases k <;> rfl
    simp only [Pbody, hvec]
  have hex : SpatialDef 2 (fun v : α → ROQ 2 =>
      ∃ m lA lB lC : ROQ 2,
        IsParallelHalfSpaces m (v (fIdx 1)) ∧
        ParallelOrSame2D lA (v (fIdx 0)) ∧ PointOnBoundary ![v iA, v (fIdx 1)] lA ∧
        ROQ.IsRationalHalfSpace lB ∧ PointOnBoundary ![v iB, v (fIdx 1)] lB ∧
        PointOnBoundary ![v (fIdx 0), m] lB ∧ ParallelOrSame2D lC lB ∧
        PointOnBoundary ![v iC, v (fIdx 1)] lC ∧ PointOnBoundary ![lA, m] lC) := by
    refine spatialDef_congr hbody.exists_tuple (fun v => ?_)
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u 0, u 1, u 2, u 3, hu⟩
    · rintro ⟨m, lA, lB, lC, hm⟩
      exact ⟨![m, lA, lB, lC], hm⟩
  have hcorA : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iA, v (fIdx 1)]) :=
    spatialDef_congr (spatialDef_isNCorner (n := 2) ![iA, fIdx 1]) (fun v => by
      have : (fun k : Fin 2 => v (![iA, fIdx 1] k)) = ![v iA, v (fIdx 1)] := by
        funext k; fin_cases k <;> rfl
      rw [this])
  have hcorB : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iB, v (fIdx 1)]) :=
    spatialDef_congr (spatialDef_isNCorner (n := 2) ![iB, fIdx 1]) (fun v => by
      have : (fun k : Fin 2 => v (![iB, fIdx 1] k)) = ![v iB, v (fIdx 1)] := by
        funext k; fin_cases k <;> rfl
      rw [this])
  have hcorC : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iC, v (fIdx 1)]) :=
    spatialDef_congr (spatialDef_isNCorner (n := 2) ![iC, fIdx 1]) (fun v => by
      have : (fun k : Fin 2 => v (![iC, fIdx 1] k)) = ![v iC, v (fIdx 1)] := by
        funext k; fin_cases k <;> rfl
      rw [this])
  exact (spatialDef_isOrientedSimplex fIdx).and (hcorA.and (hcorB.and (hcorC.and hex)))

theorem spatialDef_mulRel2D {α : Type*} (fIdx : Fin 3 → α) (iA iB iC : α) :
    SpatialDef 2 (fun v : α → ROQ 2 =>
      MulRel2D (fun k => v (fIdx k)) (v iA) (v iB) (v iC)) := by
  let Pbody : ((α ⊕ Fin 3) → ROQ 2) → Prop := fun w =>
    ParallelOrSame2D (w (Sum.inr 0)) (w (Sum.inl (fIdx 2))) ∧
    PointOnBoundary ![w (Sum.inl iA), w (Sum.inl (fIdx 1))] (w (Sum.inr 0)) ∧
    ROQ.IsRationalHalfSpace (w (Sum.inr 1)) ∧
    PointOnBoundary ![w (Sum.inl iB), w (Sum.inl (fIdx 1))] (w (Sum.inr 1)) ∧
    PointOnBoundary ![w (Sum.inl (fIdx 0)), w (Sum.inl (fIdx 2))] (w (Sum.inr 1)) ∧
    ParallelOrSame2D (w (Sum.inr 2)) (w (Sum.inr 1)) ∧
    PointOnBoundary ![w (Sum.inl iC), w (Sum.inl (fIdx 1))] (w (Sum.inr 2)) ∧
    PointOnBoundary ![w (Sum.inr 0), w (Sum.inl (fIdx 0))] (w (Sum.inr 2))
  have hbody : SpatialDef 2 Pbody := by
    have h1 := spatialDef_parallelOrSame2D (Sum.inr (0 : Fin 3)) (Sum.inl (fIdx 2))
    have h2 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl iA, Sum.inl (fIdx 1)]
      (Sum.inr (0 : Fin 3))
    have h3 := spatialDef_isRationalHalfSpace (n := 2) (Sum.inr (1 : Fin 3) : α ⊕ Fin 3)
    have h4 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl iB, Sum.inl (fIdx 1)]
      (Sum.inr (1 : Fin 3))
    have h5 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl (fIdx 0), Sum.inl (fIdx 2)]
      (Sum.inr (1 : Fin 3))
    have h6 := spatialDef_parallelOrSame2D (Sum.inr (2 : Fin 3) : α ⊕ Fin 3) (Sum.inr (1 : Fin 3))
    have h7 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl iC, Sum.inl (fIdx 1)]
      (Sum.inr (2 : Fin 3))
    have h8 := spatialDef_pointOnBoundary (n := 2) ![Sum.inr (0 : Fin 3), Sum.inl (fIdx 0)]
      (Sum.inr (2 : Fin 3))
    refine spatialDef_congr
      (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and h8))))))) (fun w => ?_)
    have hvec : ∀ (x y : α ⊕ Fin 3), (fun k : Fin 2 => w (![x, y] k)) = ![w x, w y] := by
      intro x y; funext k; fin_cases k <;> rfl
    simp only [Pbody, hvec]
  have hex : SpatialDef 2 (fun v : α → ROQ 2 =>
      ∃ lA lB lC : ROQ 2,
        ParallelOrSame2D lA (v (fIdx 2)) ∧ PointOnBoundary ![v iA, v (fIdx 1)] lA ∧
        ROQ.IsRationalHalfSpace lB ∧ PointOnBoundary ![v iB, v (fIdx 1)] lB ∧
        PointOnBoundary ![v (fIdx 0), v (fIdx 2)] lB ∧ ParallelOrSame2D lC lB ∧
        PointOnBoundary ![v iC, v (fIdx 1)] lC ∧ PointOnBoundary ![lA, v (fIdx 0)] lC) := by
    refine spatialDef_congr hbody.exists_tuple (fun v => ?_)
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, u 2, hu⟩
    · rintro ⟨lA, lB, lC, hl⟩; exact ⟨![lA, lB, lC], hl⟩
  have hcorA : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iA, v (fIdx 1)]) :=
    spatialDef_congr (spatialDef_isNCorner (n := 2) ![iA, fIdx 1]) (fun v => by
      have : (fun k : Fin 2 => v (![iA, fIdx 1] k)) = ![v iA, v (fIdx 1)] := by
        funext k; fin_cases k <;> rfl
      rw [this])
  have hcorB : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iB, v (fIdx 1)]) :=
    spatialDef_congr (spatialDef_isNCorner (n := 2) ![iB, fIdx 1]) (fun v => by
      have : (fun k : Fin 2 => v (![iB, fIdx 1] k)) = ![v iB, v (fIdx 1)] := by
        funext k; fin_cases k <;> rfl
      rw [this])
  have hcorC : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iC, v (fIdx 1)]) :=
    spatialDef_congr (spatialDef_isNCorner (n := 2) ![iC, fIdx 1]) (fun v => by
      have : (fun k : Fin 2 => v (![iC, fIdx 1] k)) = ![v iC, v (fIdx 1)] := by
        funext k; fin_cases k <;> rfl
      rw [this])
  exact (spatialDef_isOrientedSimplex fIdx).and (hcorA.and (hcorB.and (hcorC.and hex)))

/-- Semantics of `AddRel2D` on the standard 2D frame: `xA + xB = xC`. -/
theorem addRel2D_stdFrame2_iff
    {aA aB aC : Fin 2 → ℚ} (haA : aA ≠ 0) (haB : aB ≠ 0) (haC : aC ≠ 0)
    (cA cB cC : ℚ) (hA0 : aA 0 ≠ 0) (hB0 : aB 0 ≠ 0) (hC0 : aC 0 ≠ 0) :
    AddRel2D stdFrame2
      (ROQ.rationalHalfSpace aA haA cA)
      (ROQ.rationalHalfSpace aB haB cB)
      (ROQ.rationalHalfSpace aC haC cC) ↔
      cA / aA 0 + cB / aB 0 = cC / aC 0 := by
  let xA : ℚ := cA / aA 0
  let xB : ℚ := cB / aB 0
  let xC : ℚ := cC / aC 0
  have hcorA : IsNCorner ![ROQ.rationalHalfSpace aA haA cA, stdFrame2 1] :=
    (isNCorner_axis2_iff aA haA cA).mpr hA0
  have hcorB : IsNCorner ![ROQ.rationalHalfSpace aB haB cB, stdFrame2 1] :=
    (isNCorner_axis2_iff aB haB cB).mpr hB0
  have hcorC : IsNCorner ![ROQ.rationalHalfSpace aC haC cC, stdFrame2 1] :=
    (isNCorner_axis2_iff aC haC cC).mpr hC0
  have hne0 : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  constructor
  · rintro ⟨_, _, _, _, m, lA, lB, lC, hm_par, hlA_par, hlA_pt, hlB_hs, hlB_ptB, hlB_ptJ,
      hlC_par, hlC_ptC, hlC_ptM⟩
    obtain ⟨am, ham, cm, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp
      ((isParallelHalfSpaces_mem_iff _ _).mp hm_par).1
    obtain ⟨aLA, haLA, cLA, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hlA_par.1
    obtain ⟨aLB, haLB, cLB, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hlB_hs
    obtain ⟨aLC, haLC, cLC, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hlC_par.1
    -- `m` is parallel to `y = 0`, so `am = qm • ![0, 1]` with `k := cm / (am 1) ≠ 0`.
    rw [stdFrame2_one, isParallelHalfSpaces_iff ham hne1 cm 0] at hm_par
    obtain ⟨qm, hqm, hqm_eq, hcm_ne⟩ := hm_par
    have ham0 : am 0 = 0 := by
      have h0 : (0 : ℚ) = qm * am 0 := congrFun hqm_eq 0
      exact mul_left_cancel₀ hqm (by linarith)
    have ham1 : am 1 ≠ 0 := by
      intro h0
      have := congrFun hqm_eq 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, h0, mul_zero] at this
      norm_num at this
    let k : ℚ := cm / am 1
    have hk_ne : k ≠ 0 := by
      intro hk0
      have hcm0 : cm = 0 := by
        have := div_eq_zero_iff.mp hk0
        exact this.resolve_right ham1
      apply hcm_ne
      simp [hcm0]
    -- `lA` is parallel or equal to `x = 0` and passes through `(xA, 0)`,
    -- so `aLA 1 = 0`, `cLA = aLA 0 * xA`.
    have hlA_prop : ∃ qA : ℚ, qA ≠ 0 ∧ ![1, 0] = qA • aLA := by
      rw [stdFrame2_zero] at hlA_par
      exact (parallelOrSameBoundary_iff haLA hne0 cLA 0).mp hlA_par.2.2
    obtain ⟨qA, hqA, hqA_eq⟩ := hlA_prop
    have haLA1 : aLA 1 = 0 := by
      have h1 : (0 : ℚ) = qA * aLA 1 := congrFun hqA_eq 1
      exact mul_left_cancel₀ hqA (by linarith)
    have haLA0 : aLA 0 ≠ 0 := by
      intro h0
      have := congrFun hqA_eq 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, h0, mul_zero] at this
      norm_num at this
    rw [stdFrame2_one] at hlA_pt
    have hptA := (pointOnBoundary2_iff haA hne1 haLA cA 0 cLA
      (by rwa [← stdFrame2_one]) ![xA, 0]
      (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp)).mp hlA_pt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hptA
    -- `lB` passes through `(xB, 0)` and `(0, k)`.
    rw [stdFrame2_one] at hlB_ptB
    have hptB := (pointOnBoundary2_iff haB hne1 haLB cB 0 cLB
      (by rwa [← stdFrame2_one]) ![xB, 0]
      (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp)).mp hlB_ptB
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hptB
    have hcorJ : IsNCorner ![ROQ.rationalHalfSpace ![1, 0] hne0 0,
        ROQ.rationalHalfSpace am ham cm] := by
      let aV : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], am]
      have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
      have hfn : ![ROQ.rationalHalfSpace ![1, 0] hne0 0, ROQ.rationalHalfSpace am ham cm] =
          fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, cm] i) := by
        funext i; fin_cases i <;> rfl
      rw [hfn, isNCorner_iff_det_ne_zero haV ![0, cm], Matrix.det_fin_two]
      simp [aV, ham1]
    rw [stdFrame2_zero] at hlB_ptJ
    have hptJ := (pointOnBoundary2_iff hne0 ham haLB 0 cm cLB hcorJ ![0, k]
      (by simp) (by simp [ham0, k, mul_div_cancel₀ _ ham1])).mp hlB_ptJ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hptJ
    -- `lC` is parallel/same to `lB`, passes through `(xC, 0)` and `(xA, k)`.
    have hlC_prop : ∃ qC : ℚ, qC ≠ 0 ∧ aLB = qC • aLC :=
      (parallelOrSameBoundary_iff haLC haLB cLC cLB).mp hlC_par.2.2
    obtain ⟨qC, hqC, hqC_eq⟩ := hlC_prop
    rw [stdFrame2_one] at hlC_ptC
    have hptC := (pointOnBoundary2_iff haC hne1 haLC cC 0 cLC
      (by rwa [← stdFrame2_one]) ![xC, 0]
      (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp)).mp hlC_ptC
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hptC
    have hcorM : IsNCorner ![ROQ.rationalHalfSpace aLA haLA cLA,
        ROQ.rationalHalfSpace am ham cm] := by
      let aV : Fin 2 → (Fin 2 → ℚ) := ![aLA, am]
      have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
      have hfn : ![ROQ.rationalHalfSpace aLA haLA cLA, ROQ.rationalHalfSpace am ham cm] =
          fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![cLA, cm] i) := by
        funext i; fin_cases i <;> rfl
      rw [hfn, isNCorner_iff_det_ne_zero haV ![cLA, cm], Matrix.det_fin_two]
      simp [aV, ham0, haLA0, ham1]
    have hptM := (pointOnBoundary2_iff haLA ham haLC cLA cm cLC hcorM ![xA, k]
      (by simp [haLA1, hptA]) (by simp [ham0, k, mul_div_cancel₀ _ ham1])).mp hlC_ptM
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hptM
    -- Now `aLB 0 ≠ 0`: otherwise `cLB = 0` from `hptB`, hence `aLB 1 = 0`, contradicting `haLB`.
    have haLB0 : aLB 0 ≠ 0 := by
      intro h0
      have hc0 : cLB = 0 := by rw [h0, zero_mul] at hptB; exact hptB.symm
      have ha1 : aLB 1 = 0 := by
        rw [hc0] at hptJ
        exact (mul_eq_zero.mp hptJ).resolve_right hk_ne
      apply haLB; funext i; fin_cases i <;> assumption
    have haLB_eq0 : aLB 0 = qC * aLC 0 := congrFun hqC_eq 0
    have haLB_eq1 : aLB 1 = qC * aLC 1 := congrFun hqC_eq 1
    have h1 : aLB 0 * xC = qC * cLC := by rw [haLB_eq0, mul_assoc, hptC]
    have h2 : aLB 0 * xA + aLB 1 * k = qC * cLC := by
      rw [haLB_eq0, haLB_eq1]
      linear_combination qC * hptM
    have h3 : aLB 1 * k = aLB 0 * xB := by linarith
    have h4 : aLB 0 * (xA + xB) = aLB 0 * xC := by linarith
    exact mul_left_cancel₀ haLB0 h4
  · intro heq
    refine ⟨isOrientedSimplex_stdFrame2, hcorA, hcorB, hcorC, ?_⟩
    have hm_ne : (![0, 1] : Fin 2 → ℚ) ≠ 0 := hne1
    have hlA_ne : (![1, 0] : Fin 2 → ℚ) ≠ 0 := hne0
    have hlB_ne : (![1, xB] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    let m : ROQ 2 := ROQ.rationalHalfSpace ![0, 1] hm_ne 1
    let lA : ROQ 2 := ROQ.rationalHalfSpace ![1, 0] hlA_ne xA
    let lB : ROQ 2 := ROQ.rationalHalfSpace ![1, xB] hlB_ne xB
    let lC : ROQ 2 := ROQ.rationalHalfSpace ![1, xB] hlB_ne xC
    refine ⟨m, lA, lB, lC, ?_, ?_, ?_, ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [stdFrame2_one, isParallelHalfSpaces_iff hm_ne hne1 1 0]
      exact ⟨1, one_ne_zero, by simp, by norm_num⟩
    · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
        ((isOrientedSimplex_iff stdFrame2).mp isOrientedSimplex_stdFrame2).1 0, ?_⟩
      rw [stdFrame2_zero, parallelOrSameBoundary_iff hlA_ne hne0 xA 0]
      exact ⟨1, one_ne_zero, by simp⟩
    · rw [stdFrame2_one]
      exact (pointOnBoundary2_iff haA hne1 hlA_ne cA 0 xA (by rwa [← stdFrame2_one]) ![xA, 0]
        (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp)).mpr (by simp)
    · rw [stdFrame2_one]
      exact (pointOnBoundary2_iff haB hne1 hlB_ne cB 0 xB (by rwa [← stdFrame2_one]) ![xB, 0]
        (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp)).mpr (by simp)
    · rw [stdFrame2_zero]
      have hcorJ : IsNCorner ![ROQ.rationalHalfSpace ![1, 0] hne0 0, m] := by
        let aV : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![0, 1] ]
        have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
        have hfn : ![ROQ.rationalHalfSpace ![1, 0] hne0 0, m] =
            fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, 1] i) := by
          funext i; fin_cases i <;> rfl
        rw [hfn, isNCorner_iff_det_ne_zero haV ![0, 1], Matrix.det_fin_two]; norm_num [aV]
      exact (pointOnBoundary2_iff hne0 hm_ne hlB_ne 0 1 xB hcorJ ![0, 1]
        (by simp) (by simp)).mpr (by simp)
    · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
        ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _, ?_⟩
      rw [parallelOrSameBoundary_iff hlB_ne hlB_ne xC xB]
      exact ⟨1, one_ne_zero, by simp⟩
    · rw [stdFrame2_one]
      exact (pointOnBoundary2_iff haC hne1 hlB_ne cC 0 xC (by rwa [← stdFrame2_one]) ![xC, 0]
        (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp)).mpr (by simp)
    · have hcorM : IsNCorner ![lA, m] := by
        let aV : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![0, 1] ]
        have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
        have hfn : ![lA, m] = fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![xA, 1] i) := by
          funext i; fin_cases i <;> rfl
        rw [hfn, isNCorner_iff_det_ne_zero haV ![xA, 1], Matrix.det_fin_two]; norm_num [aV]
      exact (pointOnBoundary2_iff hlA_ne hm_ne hlB_ne xA 1 xC hcorM ![xA, 1]
        (by simp) (by simp)).mpr (by simpa [xA, xB, xC] using heq)

/-- Semantics of `MulRel2D` on the standard 2D frame: `xA * xB = xC`. -/
theorem mulRel2D_stdFrame2_iff
    {aA aB aC : Fin 2 → ℚ} (haA : aA ≠ 0) (haB : aB ≠ 0) (haC : aC ≠ 0)
    (cA cB cC : ℚ) (hA0 : aA 0 ≠ 0) (hB0 : aB 0 ≠ 0) (hC0 : aC 0 ≠ 0) :
    MulRel2D stdFrame2
      (ROQ.rationalHalfSpace aA haA cA)
      (ROQ.rationalHalfSpace aB haB cB)
      (ROQ.rationalHalfSpace aC haC cC) ↔
      (cA / aA 0) * (cB / aB 0) = cC / aC 0 := by
  let xA : ℚ := cA / aA 0
  let xB : ℚ := cB / aB 0
  let xC : ℚ := cC / aC 0
  have hcorA : IsNCorner ![ROQ.rationalHalfSpace aA haA cA, stdFrame2 1] :=
    (isNCorner_axis2_iff aA haA cA).mpr hA0
  have hcorB : IsNCorner ![ROQ.rationalHalfSpace aB haB cB, stdFrame2 1] :=
    (isNCorner_axis2_iff aB haB cB).mpr hB0
  have hcorC : IsNCorner ![ROQ.rationalHalfSpace aC haC cC, stdFrame2 1] :=
    (isNCorner_axis2_iff aC haC cC).mpr hC0
  have hne0 : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![-1, -1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hcor02 : IsNCorner ![ROQ.rationalHalfSpace ![1, 0] hne0 0,
      ROQ.rationalHalfSpace ![-1, -1] hne2 (-1)] := by
    let aV : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![-1, -1] ]
    have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
    have hfn : ![ROQ.rationalHalfSpace ![1, 0] hne0 0, ROQ.rationalHalfSpace ![-1, -1] hne2 (-1)] =
        fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, -1] i) := by
      funext i; fin_cases i <;> rfl
    rw [hfn, isNCorner_iff_det_ne_zero haV ![0, -1], Matrix.det_fin_two]; norm_num [aV]
  constructor
  · rintro ⟨_, _, _, _, lA, lB, lC, hlA_par, hlA_pt, hlB_hs, hlB_ptB, hlB_ptJ,
      hlC_par, hlC_ptC, hlC_ptM⟩
    obtain ⟨aLA, haLA, cLA, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hlA_par.1
    obtain ⟨aLB, haLB, cLB, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hlB_hs
    obtain ⟨aLC, haLC, cLC, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hlC_par.1
    have hlA_prop : ∃ qA : ℚ, qA ≠ 0 ∧ ![-1, -1] = qA • aLA := by
      rw [stdFrame2_two] at hlA_par
      exact (parallelOrSameBoundary_iff haLA hne2 cLA (-1)).mp hlA_par.2.2
    obtain ⟨qA, hqA, hqA_eq⟩ := hlA_prop
    have haLA_eq : aLA 0 = aLA 1 := by
      have h0 := congrFun hqA_eq 0
      have h1 := congrFun hqA_eq 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact mul_left_cancel₀ hqA (by linarith)
    have haLA0 : aLA 0 ≠ 0 := by
      intro h0
      have := congrFun hqA_eq 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, h0, mul_zero] at this
      norm_num at this
    rw [stdFrame2_one] at hlA_pt
    have hptA := (pointOnBoundary2_iff haA hne1 haLA cA 0 cLA
      (by rwa [← stdFrame2_one]) ![xA, 0] (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp)).mp hlA_pt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hptA
    rw [stdFrame2_one] at hlB_ptB
    have hptB := (pointOnBoundary2_iff haB hne1 haLB cB 0 cLB
      (by rwa [← stdFrame2_one]) ![xB, 0]
      (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp)).mp hlB_ptB
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hptB
    rw [stdFrame2_zero, stdFrame2_two] at hlB_ptJ
    have hptJ := (pointOnBoundary2_iff hne0 hne2 haLB 0 (-1) cLB hcor02 ![0, 1]
      (by simp) (by simp)).mp hlB_ptJ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one] at hptJ
    have hlC_prop : ∃ qC : ℚ, qC ≠ 0 ∧ aLB = qC • aLC :=
      (parallelOrSameBoundary_iff haLC haLB cLC cLB).mp hlC_par.2.2
    obtain ⟨qC, hqC, hqC_eq⟩ := hlC_prop
    rw [stdFrame2_one] at hlC_ptC
    have hptC := (pointOnBoundary2_iff haC hne1 haLC cC 0 cLC
      (by rwa [← stdFrame2_one]) ![xC, 0]
      (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp)).mp hlC_ptC
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hptC
    have hcorM : IsNCorner ![ROQ.rationalHalfSpace aLA haLA cLA,
        ROQ.rationalHalfSpace ![1, 0] hne0 0] := by
      let aV : Fin 2 → (Fin 2 → ℚ) := ![aLA, ![1, 0] ]
      have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
      have hfn : ![ROQ.rationalHalfSpace aLA haLA cLA, ROQ.rationalHalfSpace ![1, 0] hne0 0] =
          fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![cLA, 0] i) := by
        funext i; fin_cases i <;> rfl
      rw [hfn, isNCorner_iff_det_ne_zero haV ![cLA, 0], Matrix.det_fin_two]
      simp [aV, ← haLA_eq, haLA0]
    rw [stdFrame2_zero] at hlC_ptM
    have hptM := (pointOnBoundary2_iff haLA hne0 haLC cLA 0 cLC hcorM ![0, xA]
      (by simp [← haLA_eq, hptA]) (by simp)).mp hlC_ptM
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hptM
    have haLB0 : aLB 0 ≠ 0 := by
      intro h0
      have hc0 : cLB = 0 := by rw [h0, zero_mul] at hptB; exact hptB.symm
      have ha1 : aLB 1 = 0 := by rw [hptJ, hc0]
      apply haLB; funext i; fin_cases i <;> assumption
    have haLB_eq0 : aLB 0 = qC * aLC 0 := congrFun hqC_eq 0
    have haLB_eq1 : aLB 1 = qC * aLC 1 := congrFun hqC_eq 1
    have h1 : aLB 0 * xC = qC * cLC := by rw [haLB_eq0, mul_assoc, hptC]
    have h2 : aLB 1 * xA = qC * cLC := by rw [haLB_eq1, mul_assoc, hptM]
    have h3 : aLB 1 = aLB 0 * xB := by linarith
    have h4 : aLB 0 * (xA * xB) = aLB 0 * xC := by
      calc aLB 0 * (xA * xB) = (aLB 0 * xB) * xA := by ring
        _ = aLB 1 * xA := by rw [← h3]
        _ = aLB 0 * xC := by linarith
    exact mul_left_cancel₀ haLB0 h4
  · intro heq
    refine ⟨isOrientedSimplex_stdFrame2, hcorA, hcorB, hcorC, ?_⟩
    have hlA_ne : (![1, 1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    have hlB_ne : (![1, xB] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    let lA : ROQ 2 := ROQ.rationalHalfSpace ![1, 1] hlA_ne xA
    let lB : ROQ 2 := ROQ.rationalHalfSpace ![1, xB] hlB_ne xB
    let lC : ROQ 2 := ROQ.rationalHalfSpace ![1, xB] hlB_ne xC
    refine ⟨lA, lB, lC, ?_, ?_, ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
      ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
        ((isOrientedSimplex_iff stdFrame2).mp isOrientedSimplex_stdFrame2).1 2, ?_⟩
      rw [stdFrame2_two, parallelOrSameBoundary_iff hlA_ne hne2 xA (-1)]
      exact ⟨-1, by norm_num, by funext i; fin_cases i <;> simp⟩
    · rw [stdFrame2_one]
      exact (pointOnBoundary2_iff haA hne1 hlA_ne cA 0 xA (by rwa [← stdFrame2_one]) ![xA, 0]
        (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp)).mpr (by simp)
    · rw [stdFrame2_one]
      exact (pointOnBoundary2_iff haB hne1 hlB_ne cB 0 xB (by rwa [← stdFrame2_one]) ![xB, 0]
        (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp)).mpr (by simp)
    · rw [stdFrame2_zero, stdFrame2_two]
      exact (pointOnBoundary2_iff hne0 hne2 hlB_ne 0 (-1) xB hcor02 ![0, 1]
        (by simp) (by simp)).mpr (by simp)
    · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
        ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _, ?_⟩
      rw [parallelOrSameBoundary_iff hlB_ne hlB_ne xC xB]
      exact ⟨1, one_ne_zero, by simp⟩
    · rw [stdFrame2_one]
      exact (pointOnBoundary2_iff haC hne1 hlB_ne cC 0 xC (by rwa [← stdFrame2_one]) ![xC, 0]
        (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp)).mpr (by simp)
    · rw [stdFrame2_zero]
      have hcorM : IsNCorner ![lA, ROQ.rationalHalfSpace ![1, 0] hne0 0] := by
        let aV : Fin 2 → (Fin 2 → ℚ) := ![![1, 1], ![1, 0] ]
        have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
        have hfn : ![lA, ROQ.rationalHalfSpace ![1, 0] hne0 0] =
            fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![xA, 0] i) := by
          funext i; fin_cases i <;> rfl
        rw [hfn, isNCorner_iff_det_ne_zero haV ![xA, 0], Matrix.det_fin_two]; norm_num [aV]
      exact (pointOnBoundary2_iff hlA_ne hne0 hlB_ne xA 0 xC hcorM ![0, xA]
        (by simp) (by simp)).mpr (by simpa [xA, xB, xC, mul_comm] using heq)

/-- Natural-number axis point predicate on a 2D frame `f`: `h` crosses the `x`-axis at `(k, 0)`. -/
def NatAxis2D : ℕ → (Fin 3 → ROQ 2) → ROQ 2 → Prop
  | 0, f, h => IsOrientedSimplex f ∧ IsNCorner ![h, f 1] ∧ PointOnBoundary ![f 0, f 1] h
  | 1, f, h => IsOrientedSimplex f ∧ IsNCorner ![h, f 1] ∧ PointOnBoundary ![f 2, f 1] h
  | k + 2, f, h => ∃ hPrev : ROQ 2, NatAxis2D (k + 1) f hPrev ∧ AddRel2D f hPrev (f 2) h

/-- Integer axis point predicate on a 2D frame `f`: `h` crosses the `x`-axis at `(z, 0)`. -/
def IntAxis2D (z : ℤ) (f : Fin 3 → ROQ 2) (h : ROQ 2) : Prop :=
  if 0 ≤ z then NatAxis2D z.toNat f h
  else ∃ hPos : ROQ 2, NatAxis2D (-z).toNat f hPos ∧ AddRel2D f h hPos (f 0)

/-- Rational axis point predicate on a 2D frame `f`: `h` crosses the `x`-axis at `(q, 0)`. -/
def RatAxis2D (q : ℚ) (f : Fin 3 → ROQ 2) (h : ROQ 2) : Prop :=
  ∃ hNum hDen : ROQ 2,
    IntAxis2D q.num f hNum ∧ NatAxis2D q.den f hDen ∧ MulRel2D f hDen h hNum

theorem spatialDef_natAxis2D (k : ℕ) {α : Type*} (fIdx : Fin 3 → α) (iH : α) :
    SpatialDef 2 (fun v : α → ROQ 2 => NatAxis2D k (fun j => v (fIdx j)) (v iH)) := by
  induction k generalizing α with
  | zero =>
    have hcor : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iH, v (fIdx 1)]) :=
      spatialDef_congr (spatialDef_isNCorner (n := 2) ![iH, fIdx 1]) (fun v => by
        have : (fun j : Fin 2 => v (![iH, fIdx 1] j)) = ![v iH, v (fIdx 1)] := by
          funext j; fin_cases j <;> rfl
        rw [this])
    have hpt : SpatialDef 2 (fun v : α → ROQ 2 =>
        PointOnBoundary ![v (fIdx 0), v (fIdx 1)] (v iH)) :=
      spatialDef_congr (spatialDef_pointOnBoundary (n := 2) ![fIdx 0, fIdx 1] iH) (fun v => by
        have : (fun j : Fin 2 => v (![fIdx 0, fIdx 1] j)) = ![v (fIdx 0), v (fIdx 1)] := by
          funext j; fin_cases j <;> rfl
        rw [this])
    exact (spatialDef_isOrientedSimplex fIdx).and (hcor.and hpt)
  | succ k ih =>
    cases k with
    | zero =>
      have hcor : SpatialDef 2 (fun v : α → ROQ 2 => IsNCorner ![v iH, v (fIdx 1)]) :=
        spatialDef_congr (spatialDef_isNCorner (n := 2) ![iH, fIdx 1]) (fun v => by
          have : (fun j : Fin 2 => v (![iH, fIdx 1] j)) = ![v iH, v (fIdx 1)] := by
            funext j; fin_cases j <;> rfl
          rw [this])
      have hpt : SpatialDef 2 (fun v : α → ROQ 2 =>
          PointOnBoundary ![v (fIdx 2), v (fIdx 1)] (v iH)) :=
        spatialDef_congr (spatialDef_pointOnBoundary (n := 2) ![fIdx 2, fIdx 1] iH) (fun v => by
          have : (fun j : Fin 2 => v (![fIdx 2, fIdx 1] j)) = ![v (fIdx 2), v (fIdx 1)] := by
            funext j; fin_cases j <;> rfl
          rw [this])
      exact (spatialDef_isOrientedSimplex fIdx).and (hcor.and hpt)
    | succ k' =>
      have hprev := ih (fun j => some (fIdx j)) none
      have hadd := spatialDef_addRel2D (fun j => some (fIdx j)) none (some (fIdx 2)) (some iH)
      exact spatialDef_congr (hprev.and hadd).exists_var (fun v => by
        simp only [NatAxis2D, Option.elim'_some, Option.elim'_none])

theorem spatialDef_intAxis2D (z : ℤ) {α : Type*} (fIdx : Fin 3 → α) (iH : α) :
    SpatialDef 2 (fun v : α → ROQ 2 => IntAxis2D z (fun j => v (fIdx j)) (v iH)) := by
  unfold IntAxis2D
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    exact spatialDef_natAxis2D z.toNat fIdx iH
  · simp only [hz, ↓reduceIte]
    have hpos := spatialDef_natAxis2D (-z).toNat (fun j => some (fIdx j)) none
    have hadd := spatialDef_addRel2D (fun j => some (fIdx j)) (some iH) none (some (fIdx 0))
    exact spatialDef_congr (hpos.and hadd).exists_var (fun v => by
      simp only [Option.elim'_some, Option.elim'_none])

theorem spatialDef_ratAxis2D (q : ℚ) {α : Type*} (fIdx : Fin 3 → α) (iH : α) :
    SpatialDef 2 (fun v : α → ROQ 2 => RatAxis2D q (fun j => v (fIdx j)) (v iH)) := by
  let Pbody : ((α ⊕ Fin 2) → ROQ 2) → Prop := fun w =>
    IntAxis2D q.num (fun j => w (Sum.inl (fIdx j))) (w (Sum.inr 0)) ∧
    NatAxis2D q.den (fun j => w (Sum.inl (fIdx j))) (w (Sum.inr 1)) ∧
    MulRel2D (fun j => w (Sum.inl (fIdx j))) (w (Sum.inr 1)) (w (Sum.inl iH)) (w (Sum.inr 0))
  have hbody : SpatialDef 2 Pbody :=
    (spatialDef_intAxis2D q.num (fun j => Sum.inl (fIdx j)) (Sum.inr (0 : Fin 2))).and
      ((spatialDef_natAxis2D q.den (fun j => Sum.inl (fIdx j)) (Sum.inr (1 : Fin 2))).and
        (spatialDef_mulRel2D (fun j => Sum.inl (fIdx j)) (Sum.inr (1 : Fin 2))
          (Sum.inl iH) (Sum.inr (0 : Fin 2))))
  refine spatialDef_congr hbody.exists_tuple (fun v => ?_)
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, hu⟩
  · rintro ⟨hN, hD, h⟩; exact ⟨![hN, hD], h⟩

theorem natAxis2D_stdFrame2_iff (k : ℕ) (h : ROQ 2) :
    NatAxis2D k stdFrame2 h ↔
      ∃ (a : Fin 2 → ℚ) (ha : a ≠ 0) (c : ℚ),
        h = ROQ.rationalHalfSpace a ha c ∧ a 0 ≠ 0 ∧ c / a 0 = (k : ℚ) := by
  have hne0 : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![-1, -1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hcor01 : IsNCorner ![ROQ.rationalHalfSpace ![1, 0] hne0 0,
      ROQ.rationalHalfSpace ![0, 1] hne1 0] := by
    have h := ((isOrientedSimplex_iff stdFrame2).mp isOrientedSimplex_stdFrame2).2.1 2
    have hfn : (fun j : Fin 2 => stdFrame2 ((2 : Fin 3).succAbove j)) =
        ![ROQ.rationalHalfSpace ![1, 0] hne0 0, ROQ.rationalHalfSpace ![0, 1] hne1 0] := by
      funext j; fin_cases j
      · exact stdFrame2_zero
      · exact stdFrame2_one
    rwa [hfn] at h
  induction k generalizing h with
  | zero =>
    constructor
    · rintro ⟨_, hcor, hpt⟩
      obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (((isNCorner_iff _).mp hcor).1 0)
      have ha0 : a 0 ≠ 0 := (isNCorner_axis2_iff a ha c).mp hcor
      rw [stdFrame2_zero, stdFrame2_one] at hpt
      have h0 := (pointOnBoundary2_iff hne0 hne1 ha 0 0 c hcor01 ![0, 0]
        (by simp) (by simp)).mp hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h0
      exact ⟨a, ha, c, rfl, ha0, by simp [← h0]⟩
    · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
      have hc0 : c = 0 := by
        have := (div_eq_iff ha0).mp hdiv
        simpa using this
      refine ⟨isOrientedSimplex_stdFrame2, (isNCorner_axis2_iff a ha c).mpr ha0, ?_⟩
      rw [stdFrame2_zero, stdFrame2_one]
      exact (pointOnBoundary2_iff hne0 hne1 ha 0 0 c hcor01 ![0, 0]
        (by simp) (by simp)).mpr (by simp [hc0])
  | succ k ih =>
    cases k with
    | zero =>
      constructor
      · rintro ⟨_, hcor, hpt⟩
        obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (((isNCorner_iff _).mp hcor).1 0)
        have ha0 : a 0 ≠ 0 := (isNCorner_axis2_iff a ha c).mp hcor
        rw [stdFrame2_two, stdFrame2_one] at hpt
        have hcor21 : IsNCorner ![ROQ.rationalHalfSpace ![-1, -1] hne2 (-1),
            ROQ.rationalHalfSpace ![0, 1] hne1 0] := by
          let aV : Fin 2 → (Fin 2 → ℚ) := ![![-1, -1], ![0, 1] ]
          have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
          have hfn : ![ROQ.rationalHalfSpace ![-1, -1] hne2 (-1),
              ROQ.rationalHalfSpace ![0, 1] hne1 0] =
              fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![-1, 0] i) := by
            funext i; fin_cases i <;> rfl
          rw [hfn, isNCorner_iff_det_ne_zero haV ![-1, 0], Matrix.det_fin_two]; norm_num [aV]
        have h1 := (pointOnBoundary2_iff hne2 hne1 ha (-1) 0 c hcor21 ![1, 0]
          (by simp) (by simp)).mp hpt
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h1
        exact ⟨a, ha, c, rfl, ha0, by rw [← h1, div_self ha0]; norm_num⟩
      · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
        have hc1 : c = a 0 := by
          have := (div_eq_iff ha0).mp hdiv
          simpa using this
        refine ⟨isOrientedSimplex_stdFrame2, (isNCorner_axis2_iff a ha c).mpr ha0, ?_⟩
        rw [stdFrame2_two, stdFrame2_one]
        have hcor21 : IsNCorner ![ROQ.rationalHalfSpace ![-1, -1] hne2 (-1),
            ROQ.rationalHalfSpace ![0, 1] hne1 0] := by
          let aV : Fin 2 → (Fin 2 → ℚ) := ![![-1, -1], ![0, 1] ]
          have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
          have hfn : ![ROQ.rationalHalfSpace ![-1, -1] hne2 (-1),
              ROQ.rationalHalfSpace ![0, 1] hne1 0] =
              fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![-1, 0] i) := by
            funext i; fin_cases i <;> rfl
          rw [hfn, isNCorner_iff_det_ne_zero haV ![-1, 0], Matrix.det_fin_two]; norm_num [aV]
        exact (pointOnBoundary2_iff hne2 hne1 ha (-1) 0 c hcor21 ![1, 0]
          (by simp) (by simp)).mpr (by simp [hc1])
    | succ k' =>
      constructor
      · rintro ⟨hPrev, hprev_nat, hadd⟩
        obtain ⟨aP, haP, cP, rfl, haP0, hdivP⟩ := (ih hPrev).mp hprev_nat
        obtain ⟨a, ha, c, rfl⟩ :=
          ROQ.isRationalHalfSpace_iff.mp (((isNCorner_iff _).mp hadd.2.2.2.1).1 0)
        have ha0 : a 0 ≠ 0 := (isNCorner_axis2_iff a ha c).mp hadd.2.2.2.1
        rw [stdFrame2_two] at hadd
        have hsum := (addRel2D_stdFrame2_iff haP hne2 ha cP (-1) c haP0 (by norm_num) ha0).mp hadd
        refine ⟨a, ha, c, rfl, ha0, ?_⟩
        push_cast at hdivP ⊢
        have h1 : (-1 : ℚ) / (-1 : ℚ) = 1 := by norm_num
        simp only [Matrix.cons_val_zero] at hsum
        linarith
      · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
        let hPrev : ROQ 2 := ROQ.rationalHalfSpace ![1, 0] hne0 ((k' + 1 : ℕ) : ℚ)
        refine ⟨hPrev,
          (ih hPrev).mpr ⟨![1, 0], hne0, ((k' + 1 : ℕ) : ℚ), rfl, by norm_num, by simp⟩, ?_⟩
        rw [stdFrame2_two]
        apply (addRel2D_stdFrame2_iff hne0 hne2 ha ((k' + 1 : ℕ) : ℚ) (-1) c
          (by norm_num) (by norm_num) ha0).mpr
        simp only [Matrix.cons_val_zero, div_one]
        push_cast at hdiv ⊢
        linarith

theorem intAxis2D_stdFrame2_iff (z : ℤ) (h : ROQ 2) :
    IntAxis2D z stdFrame2 h ↔
      ∃ (a : Fin 2 → ℚ) (ha : a ≠ 0) (c : ℚ),
        h = ROQ.rationalHalfSpace a ha c ∧ a 0 ≠ 0 ∧ c / a 0 = (z : ℚ) := by
  have hne0 : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  unfold IntAxis2D
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, natAxis2D_stdFrame2_iff]
    have hcast : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
      exact_mod_cast this
    simp only [hcast]
  · simp only [hz, ↓reduceIte]
    have hneg_nonneg : 0 ≤ -z := by omega
    have hcast : (((-z).toNat : ℕ) : ℚ) = -(z : ℚ) := by
      have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg hneg_nonneg
      exact_mod_cast this
    constructor
    · rintro ⟨hPos, hpos_nat, hadd⟩
      obtain ⟨aP, haP, cP, rfl, haP0, hdivP⟩ := (natAxis2D_stdFrame2_iff _ _).mp hpos_nat
      obtain ⟨a, ha, c, rfl⟩ :=
        ROQ.isRationalHalfSpace_iff.mp (((isNCorner_iff _).mp hadd.2.1).1 0)
      have ha0 : a 0 ≠ 0 := (isNCorner_axis2_iff a ha c).mp hadd.2.1
      rw [stdFrame2_zero] at hadd
      have hsum := (addRel2D_stdFrame2_iff ha haP hne0 c cP 0 ha0 haP0 (by norm_num)).mp hadd
      simp only [Matrix.cons_val_zero, zero_div] at hsum
      exact ⟨a, ha, c, rfl, ha0, by linarith⟩
    · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
      let hPos : ROQ 2 := ROQ.rationalHalfSpace ![1, 0] hne0 (((-z).toNat : ℕ) : ℚ)
      refine ⟨hPos,
        (natAxis2D_stdFrame2_iff _ _).mpr ⟨![1, 0], hne0, _, rfl, by norm_num, by simp⟩, ?_⟩
      rw [stdFrame2_zero]
      apply (addRel2D_stdFrame2_iff ha hne0 hne0 c (((-z).toNat : ℕ) : ℚ) 0
        ha0 (by norm_num) (by norm_num)).mpr
      simp only [Matrix.cons_val_zero, div_one]
      linarith

theorem ratAxis2D_stdFrame2_iff (q : ℚ) (h : ROQ 2) :
    RatAxis2D q stdFrame2 h ↔
      ∃ (a : Fin 2 → ℚ) (ha : a ≠ 0) (c : ℚ),
        h = ROQ.rationalHalfSpace a ha c ∧ a 0 ≠ 0 ∧ c / a 0 = q := by
  have hne0 : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hden_ne : (q.den : ℚ) ≠ 0 := hden_pos.ne'
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  constructor
  · rintro ⟨hNum, hDen, hN, hD, hmul⟩
    obtain ⟨aN, haN, cN, rfl, haN0, hdivN⟩ := (intAxis2D_stdFrame2_iff _ _).mp hN
    obtain ⟨aD, haD, cD, rfl, haD0, hdivD⟩ := (natAxis2D_stdFrame2_iff _ _).mp hD
    obtain ⟨a, ha, c, rfl⟩ :=
      ROQ.isRationalHalfSpace_iff.mp (((isNCorner_iff _).mp hmul.2.2.1).1 0)
    have ha0 : a 0 ≠ 0 := (isNCorner_axis2_iff a ha c).mp hmul.2.2.1
    have hprod := (mulRel2D_stdFrame2_iff haD ha haN cD c cN haD0 ha0 haN0).mp hmul
    rw [hdivD, hdivN] at hprod
    refine ⟨a, ha, c, rfl, ha0, ?_⟩
    rw [← hq_eq, eq_div_iff hden_ne, mul_comm]
    exact hprod
  · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
    let hNum : ROQ 2 := ROQ.rationalHalfSpace ![1, 0] hne0 (q.num : ℚ)
    let hDen : ROQ 2 := ROQ.rationalHalfSpace ![1, 0] hne0 (q.den : ℚ)
    refine ⟨hNum, hDen,
      (intAxis2D_stdFrame2_iff _ _).mpr ⟨![1, 0], hne0, _, rfl, by norm_num, by simp⟩,
      (natAxis2D_stdFrame2_iff _ _).mpr ⟨![1, 0], hne0, _, rfl, by norm_num, by simp⟩, ?_⟩
    apply (mulRel2D_stdFrame2_iff hne0 ha hne0 (q.den : ℚ) c (q.num : ℚ)
      (by norm_num) ha0 (by norm_num)).mpr
    simp only [Matrix.cons_val_zero, div_one]
    rw [hdiv]
    have hmul_den := mul_div_cancel₀ (q.num : ℚ) hden_ne
    rwa [hq_eq] at hmul_den

/-- First-order definable predicate fixing a rational half-plane `{x + β y > δ}` (when `pos = true`)
or `{x + β y < δ}` (when `pos = false`) with respect to a 2D oriented frame `f`. -/
def FixHalfPlaneX (β δ : ℚ) (pos : Bool) (f : Fin 3 → ROQ 2) (h : ROQ 2) : Prop :=
  IsOrientedSimplex f ∧ ROQ.IsRationalHalfSpace h ∧
  RatAxis2D δ f h ∧
  (∃ uX uY : ROQ 2,
    ParallelOrSame2D uX (f 0) ∧ RatAxis2D (δ - β) f uX ∧
    ParallelOrSame2D uY (f 1) ∧ PointOnBoundary ![f 0, f 2] uY ∧
    PointOnBoundary ![uX, uY] h) ∧
  (∃ w : ROQ 2,
    RatAxis2D (δ + 1) f w ∧
    if pos then PointInHalfSpace ![w, f 1] h else PointInHalfSpace ![w, f 1] hᶜ)

theorem spatialDef_fixHalfPlaneX (β δ : ℚ) (pos : Bool) {α : Type*}
    (fIdx : Fin 3 → α) (iH : α) :
    SpatialDef 2 (fun v : α → ROQ 2 =>
      FixHalfPlaneX β δ pos (fun k => v (fIdx k)) (v iH)) := by
  let Pu : ((α ⊕ Fin 2) → ROQ 2) → Prop := fun w =>
    ParallelOrSame2D (w (Sum.inr 0)) (w (Sum.inl (fIdx 0))) ∧
    RatAxis2D (δ - β) (fun k => w (Sum.inl (fIdx k))) (w (Sum.inr 0)) ∧
    ParallelOrSame2D (w (Sum.inr 1)) (w (Sum.inl (fIdx 1))) ∧
    PointOnBoundary ![w (Sum.inl (fIdx 0)), w (Sum.inl (fIdx 2))] (w (Sum.inr 1)) ∧
    PointOnBoundary ![w (Sum.inr 0), w (Sum.inr 1)] (w (Sum.inl iH))
  have hPu : SpatialDef 2 Pu := by
    have h1 := spatialDef_parallelOrSame2D (Sum.inr (0 : Fin 2)) (Sum.inl (fIdx 0))
    have h2 := spatialDef_ratAxis2D (δ - β) (fun k => Sum.inl (fIdx k)) (Sum.inr (0 : Fin 2))
    have h3 := spatialDef_parallelOrSame2D (Sum.inr (1 : Fin 2)) (Sum.inl (fIdx 1))
    have h4 := spatialDef_pointOnBoundary (n := 2) ![Sum.inl (fIdx 0), Sum.inl (fIdx 2)]
      (Sum.inr (1 : Fin 2))
    have h5 := spatialDef_pointOnBoundary (n := 2) ![Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)]
      (Sum.inl iH)
    refine spatialDef_congr (h1.and (h2.and (h3.and (h4.and h5)))) (fun w => ?_)
    have hvec : ∀ (x y : α ⊕ Fin 2), (fun k : Fin 2 => w (![x, y] k)) = ![w x, w y] := by
      intro x y; funext k; fin_cases k <;> rfl
    simp only [Pu, hvec]
  have hExU : SpatialDef 2 (fun v : α → ROQ 2 =>
      ∃ uX uY : ROQ 2,
        ParallelOrSame2D uX (v (fIdx 0)) ∧ RatAxis2D (δ - β) (fun k => v (fIdx k)) uX ∧
        ParallelOrSame2D uY (v (fIdx 1)) ∧ PointOnBoundary ![v (fIdx 0), v (fIdx 2)] uY ∧
        PointOnBoundary ![uX, uY] (v iH)) := by
    refine spatialDef_congr hPu.exists_tuple (fun v => ?_)
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, hu⟩
    · rintro ⟨uX, uY, h⟩; exact ⟨![uX, uY], h⟩
  have hExW : SpatialDef 2 (fun v : α → ROQ 2 =>
      ∃ w : ROQ 2, RatAxis2D (δ + 1) (fun k => v (fIdx k)) w ∧
        if pos then PointInHalfSpace ![w, v (fIdx 1)] (v iH)
        else PointInHalfSpace ![w, v (fIdx 1)] (v iH)ᶜ) := by
    have hrat := spatialDef_ratAxis2D (δ + 1) (fun k => some (fIdx k)) none
    cases pos with
    | true =>
      have hpt : SpatialDef 2 (fun w : Option α → ROQ 2 =>
          PointInHalfSpace ![w none, w (some (fIdx 1))] (w (some iH))) :=
        spatialDef_congr (spatialDef_pointInHalfSpace (n := 2) ![none, some (fIdx 1)] (some iH))
          (fun w => by
            have : (fun k : Fin 2 => w (![none, some (fIdx 1)] k)) =
                ![w none, w (some (fIdx 1))] := by
              funext k; fin_cases k <;> rfl
            rw [this])
      exact spatialDef_congr (hrat.and hpt).exists_var (fun v => by simp)
    | false =>
      have hptc : SpatialDef 2 (fun w : Option α → ROQ 2 =>
          PointInHalfSpace ![w none, w (some (fIdx 1))] (w (some iH))ᶜ) := by
        have hbody : SpatialDef 2 (fun u : Option (Option α) → ROQ 2 =>
            u none = (u (some (some iH)))ᶜ ∧
            PointInHalfSpace ![u (some none), u (some (some (fIdx 1)))] (u none)) :=
          (spatialDef_eq_compl none (some (some iH))).and
            (spatialDef_congr (spatialDef_pointInHalfSpace (n := 2)
                ![some none, some (some (fIdx 1))] none) (fun u => by
              have : (fun k : Fin 2 => u (![some none, some (some (fIdx 1))] k)) =
                  ![u (some none), u (some (some (fIdx 1)))] := by
                funext k; fin_cases k <;> rfl
              rw [this]))
        exact spatialDef_congr hbody.exists_var (fun w => by
          simp only [Option.elim'_some, Option.elim'_none]
          constructor
          · rintro ⟨c, hc, hp⟩; rw [← hc]; exact hp
          · intro hp; exact ⟨(w (some iH))ᶜ, rfl, hp⟩)
      exact spatialDef_congr (hrat.and hptc).exists_var (fun v => by simp)
  exact (spatialDef_isOrientedSimplex fIdx).and ((spatialDef_isRationalHalfSpace iH).and
    ((spatialDef_ratAxis2D δ fIdx iH).and (hExU.and hExW)))

theorem fixHalfPlaneX_stdFrame2_iff (β δ : ℚ) (pos : Bool) (h : ROQ 2) :
    FixHalfPlaneX β δ pos stdFrame2 h ↔
      h = ROQ.rationalHalfSpace (if pos then ![1, β] else ![-1, -β])
        (by cases pos <;> intro h0 <;> have := congrFun h0 0 <;> simp at this)
        (if pos then δ else -δ) := by
  have hne0 : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![-1, -1] : Fin 2 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hneT : (if pos then (![1, β] : Fin 2 → ℚ) else ![-1, -β]) ≠ 0 := by
    cases pos <;> intro h0 <;> have := congrFun h0 0 <;> simp at this
  have hcor02 : IsNCorner ![ROQ.rationalHalfSpace ![1, 0] hne0 0,
      ROQ.rationalHalfSpace ![-1, -1] hne2 (-1)] := by
    let aV : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![-1, -1] ]
    have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
    have hfn : ![ROQ.rationalHalfSpace ![1, 0] hne0 0, ROQ.rationalHalfSpace ![-1, -1] hne2 (-1)] =
        fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, -1] i) := by
      funext i; fin_cases i <;> rfl
    rw [hfn, isNCorner_iff_det_ne_zero haV ![0, -1], Matrix.det_fin_two]; norm_num [aV]
  constructor
  · rintro ⟨_, _, hrat, ⟨uX, uY, huX_par, huX_rat, huY_par, huY_pt, hpt_u⟩, ⟨w, hw_rat, hsign⟩⟩
    obtain ⟨a, ha, c, rfl, ha0, hdiv⟩ := (ratAxis2D_stdFrame2_iff δ h).mp hrat
    obtain ⟨aX, haX, cX, rfl, haX0, hdivX⟩ := (ratAxis2D_stdFrame2_iff (δ - β) uX).mp huX_rat
    obtain ⟨aY, haY, cY, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp huY_par.1
    obtain ⟨aW, haW, cW, rfl, haW0, hdivW⟩ := (ratAxis2D_stdFrame2_iff (δ + 1) w).mp hw_rat
    have hc_eq : c = a 0 * δ := by
      have := (div_eq_iff ha0).mp hdiv; linarith
    -- `uX` is `{x = δ - β}` and `uY` is `{y = 1}`.
    have huX_prop : ∃ qX : ℚ, qX ≠ 0 ∧ ![1, 0] = qX • aX := by
      rw [stdFrame2_zero] at huX_par
      exact (parallelOrSameBoundary_iff haX hne0 cX 0).mp huX_par.2.2
    obtain ⟨qX, hqX, hqX_eq⟩ := huX_prop
    have haX1 : aX 1 = 0 := by
      have h1 : (0 : ℚ) = qX * aX 1 := congrFun hqX_eq 1
      exact mul_left_cancel₀ hqX (by linarith)
    have hcX_eq : cX = aX 0 * (δ - β) := by
      have := (div_eq_iff haX0).mp hdivX; linarith
    have huY_prop : ∃ qY : ℚ, qY ≠ 0 ∧ ![0, 1] = qY • aY := by
      rw [stdFrame2_one] at huY_par
      exact (parallelOrSameBoundary_iff haY hne1 cY 0).mp huY_par.2.2
    obtain ⟨qY, hqY, hqY_eq⟩ := huY_prop
    have haY0 : aY 0 = 0 := by
      have h0 : (0 : ℚ) = qY * aY 0 := congrFun hqY_eq 0
      exact mul_left_cancel₀ hqY (by linarith)
    have haY1 : aY 1 ≠ 0 := by
      intro h0; have := congrFun hqY_eq 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, h0, mul_zero] at this
      norm_num at this
    rw [stdFrame2_zero, stdFrame2_two] at huY_pt
    have hcY_eq : aY 1 = cY := by
      have := (pointOnBoundary2_iff hne0 hne2 haY 0 (-1) cY hcor02 ![0, 1]
        (by simp) (by simp)).mp huY_pt
      simpa [haY0] using this
    have hcorXY :
        IsNCorner ![ROQ.rationalHalfSpace aX haX cX, ROQ.rationalHalfSpace aY haY cY] := by
      let aV : Fin 2 → (Fin 2 → ℚ) := ![aX, aY]
      have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
      have hfn : ![ROQ.rationalHalfSpace aX haX cX, ROQ.rationalHalfSpace aY haY cY] =
          fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![cX, cY] i) := by
        funext i; fin_cases i <;> rfl
      rw [hfn, isNCorner_iff_det_ne_zero haV ![cX, cY], Matrix.det_fin_two]
      simp [aV, haX1, haY0, haX0, haY1]
    have hpt1 := (pointOnBoundary2_iff haX haY ha cX cY c hcorXY ![δ - β, 1]
      (by simp [haX1, hcX_eq]) (by simp [haY0, hcY_eq])).mp hpt_u
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hpt1
    have ha1_eq : a 1 = a 0 * β := by linarith
    have hcorW : IsNCorner ![ROQ.rationalHalfSpace aW haW cW,
        ROQ.rationalHalfSpace ![0, 1] hne1 0] := by
      simpa only [stdFrame2_one] using (isNCorner_axis2_iff aW haW cW).mpr haW0
    have hcW_eq : cW = aW 0 * (δ + 1) := by
      have := (div_eq_iff haW0).mp hdivW; linarith
    rw [rationalHalfSpace_eq_iff ha hneT c (if pos then δ else -δ)]
    cases pos with
    | true =>
      simp only [↓reduceIte, stdFrame2_one] at hsign ⊢
      have hpos := (pointInHalfSpace2_iff haW hne1 ha cW 0 c hcorW ![δ + 1, 0]
        (by simp [hcW_eq]) (by simp)).mp hsign
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hpos
      have ha0_pos : 0 < a 0 := by linarith
      refine ⟨(a 0)⁻¹, inv_pos.mpr ha0_pos, ?_, ?_⟩
      · funext i; fin_cases i
        · simp [inv_mul_cancel₀ ha0]
        · simp [ha1_eq, inv_mul_cancel_left₀ ha0]
      · simp [hc_eq, inv_mul_cancel_left₀ ha0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, stdFrame2_one, ROQ.rationalHalfSpace_compl]
        at hsign ⊢
      have hneg := (pointInHalfSpace2_iff haW hne1 (neg_ne_zero.mpr ha) cW 0 (-c) hcorW ![δ + 1, 0]
        (by simp [hcW_eq]) (by simp)).mp hsign
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, mul_zero, add_zero]
        at hneg
      have ha0_neg : a 0 < 0 := by linarith
      refine ⟨-(a 0)⁻¹, by exact neg_pos.mpr (inv_lt_zero.mpr ha0_neg), ?_, ?_⟩
      · funext i; fin_cases i
        · simp [inv_mul_cancel₀ ha0]
        · simp [ha1_eq, inv_mul_cancel_left₀ ha0]
      · simp [hc_eq, inv_mul_cancel_left₀ ha0]
  · rintro rfl
    refine ⟨isOrientedSimplex_stdFrame2, ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
      ?_, ?_, ?_⟩
    · rw [ratAxis2D_stdFrame2_iff]
      refine ⟨_, hneT, _, rfl, ?_, ?_⟩
      · cases pos <;> simp
      · cases pos <;> simp
    · let uX : ROQ 2 := ROQ.rationalHalfSpace ![1, 0] hne0 (δ - β)
      let uY : ROQ 2 := ROQ.rationalHalfSpace ![0, 1] hne1 1
      refine ⟨uX, uY, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
          ((isOrientedSimplex_iff stdFrame2).mp isOrientedSimplex_stdFrame2).1 0, ?_⟩
        rw [stdFrame2_zero, parallelOrSameBoundary_iff hne0 hne0 (δ - β) 0]
        exact ⟨1, one_ne_zero, by simp⟩
      · rw [ratAxis2D_stdFrame2_iff]
        exact ⟨![1, 0], hne0, δ - β, rfl, by norm_num, by simp⟩
      · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
          ((isOrientedSimplex_iff stdFrame2).mp isOrientedSimplex_stdFrame2).1 1, ?_⟩
        rw [stdFrame2_one, parallelOrSameBoundary_iff hne1 hne1 1 0]
        exact ⟨1, one_ne_zero, by simp⟩
      · rw [stdFrame2_zero, stdFrame2_two]
        exact (pointOnBoundary2_iff hne0 hne2 hne1 0 (-1) 1 hcor02 ![0, 1]
          (by simp) (by simp)).mpr (by simp)
      · have hcorXY : IsNCorner ![uX, uY] := by
          let aV : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![0, 1] ]
          have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
          have hfn : ![uX, uY] = fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![δ - β, 1] i) := by
            funext i; fin_cases i <;> rfl
          rw [hfn, isNCorner_iff_det_ne_zero haV ![δ - β, 1], Matrix.det_fin_two]; norm_num [aV]
        exact (pointOnBoundary2_iff hne0 hne1 hneT (δ - β) 1 _ hcorXY ![δ - β, 1]
          (by simp) (by simp)).mpr (by cases pos <;> simp; ring)
    · let w : ROQ 2 := ROQ.rationalHalfSpace ![1, 0] hne0 (δ + 1)
      refine ⟨w, (ratAxis2D_stdFrame2_iff _ _).mpr
        ⟨![1, 0], hne0, δ + 1, rfl, by norm_num, by simp⟩, ?_⟩
      have hcorW : IsNCorner ![w, ROQ.rationalHalfSpace ![0, 1] hne1 0] := by
        simpa only [stdFrame2_one] using
          (isNCorner_axis2_iff ![1, 0] hne0 (δ + 1)).mpr (by norm_num)
      cases pos with
      | true =>
        simp only [↓reduceIte, stdFrame2_one]
        exact (pointInHalfSpace2_iff hne0 hne1 hneT (δ + 1) 0 δ hcorW ![δ + 1, 0]
          (by simp) (by simp)).mpr (by simp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, stdFrame2_one, ROQ.rationalHalfSpace_compl]
        exact (pointInHalfSpace2_iff hne0 hne1 (neg_ne_zero.mpr hneT) (δ + 1) 0 (-(-δ)) hcorW
          ![δ + 1, 0] (by simp) (by simp)).mpr (by simp)

/-- Every rational open half-plane `h : ROQ 2` is uniquely fixed with respect to the standard 2D
frame `stdFrame2` by a parameter-free `L_{conv, ≤}`-formula in 4 variables. -/
theorem exists_fixing_formula_2D (h : ROQ 2) (hh : ROQ.IsRationalHalfSpace h) :
    ∃ ψ : spatialLang.Formula (Fin 3 ⊕ Unit),
      ∀ h' : ROQ 2, ψ.Realize (Sum.elim stdFrame2 (fun _ => h')) ↔ h' = h := by
  obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hh
  by_cases ha0 : a 0 ≠ 0
  · let β : ℚ := a 1 / a 0
    let δ : ℚ := c / a 0
    let pos : Bool := decide (0 < a 0)
    have hdef := spatialDef_fixHalfPlaneX β δ pos (fun k : Fin 3 => Sum.inl k) (Sum.inr ())
    obtain ⟨ψ, hψ⟩ := spatialDef_iff.mp hdef
    refine ⟨ψ, fun h' => ?_⟩
    rw [hψ]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [fixHalfPlaneX_stdFrame2_iff]
    have hnorm : ROQ.rationalHalfSpace a ha c =
        ROQ.rationalHalfSpace (if pos then ![1, β] else ![-1, -β])
          (by cases pos <;> intro h0 <;> have := congrFun h0 0 <;> simp at this)
          (if pos then δ else -δ) := by
      rw [rationalHalfSpace_eq_iff]
      rcases lt_or_gt_of_ne ha0 with hneg | hpos
      · have hp : pos = false := by simp [pos, not_lt.mpr hneg.le]
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        refine ⟨-(a 0)⁻¹, neg_pos.mpr (inv_lt_zero.mpr hneg), ?_, ?_⟩
        · funext i; fin_cases i
          · simp [inv_mul_cancel₀ ha0]
          · simp [β, div_eq_inv_mul]
        · simp [δ, div_eq_inv_mul]
      · have hp : pos = true := by simp [pos, hpos]
        simp only [hp, ↓reduceIte]
        refine ⟨(a 0)⁻¹, inv_pos.mpr hpos, ?_, ?_⟩
        · funext i; fin_cases i
          · simp [inv_mul_cancel₀ ha0]
          · simp [β, div_eq_inv_mul]
        · simp [δ, div_eq_inv_mul]
    rw [hnorm]
  · push Not at ha0
    have ha1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> assumption
    -- Swap the two axes (`f 0 ↔ f 1`) via the rational reflection `(x, y) ↦ (y, x)`.
    let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 0] ]
    have hMM : M * M = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [M]
    let swap : RatAffineEquiv 2 :=
      { mat := M
        invMat := M
        inv_mul := hMM
        mul_inv := hMM
        trans := 0 }
    have hswap_symm : swap.symm = swap := by
      apply RatAffineEquiv.ext
      · exact RatAffineEquiv.symm_mat swap
      · exact RatAffineEquiv.symm_invMat swap
      · rw [RatAffineEquiv.symm_trans]
        change -(M.mulVec 0) = 0
        rw [Matrix.mulVec_zero, neg_zero]
    let perm : Fin 3 → Fin 3 := ![1, 0, 2]
    have hswap_frame : ∀ k : Fin 3, swap.mapROQ (stdFrame2 k) = stdFrame2 (perm k) := by
      intro k
      fin_cases k
      · change swap.mapROQ (stdFrame2 0) = stdFrame2 1
        apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, stdFrame2_zero, stdFrame2_one,
          ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
        ext y
        simp only [mem_image, mem_rationalHalfSpaceSet_iff, ratDot2_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add,
          Rat.cast_zero, Rat.cast_one]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [RatAffineEquiv.toAffineEquiv_apply]
          simp [swap, M, Fin.sum_univ_two, hx]
        · intro hy
          refine ⟨swap.toAffineEquiv.symm y, ?_, AffineEquiv.apply_symm_apply _ y⟩
          rw [RatAffineEquiv.toAffineEquiv_symm_eq, hswap_symm, RatAffineEquiv.toAffineEquiv_apply]
          simp [swap, M, Fin.sum_univ_two, hy]
      · change swap.mapROQ (stdFrame2 1) = stdFrame2 0
        apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, stdFrame2_one, stdFrame2_zero,
          ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
        ext y
        simp only [mem_image, mem_rationalHalfSpaceSet_iff, ratDot2_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add,
          Rat.cast_zero, Rat.cast_one]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [RatAffineEquiv.toAffineEquiv_apply]
          simp [swap, M, Fin.sum_univ_two, hx]
        · intro hy
          refine ⟨swap.toAffineEquiv.symm y, ?_, AffineEquiv.apply_symm_apply _ y⟩
          rw [RatAffineEquiv.toAffineEquiv_symm_eq, hswap_symm, RatAffineEquiv.toAffineEquiv_apply]
          simp [swap, M, Fin.sum_univ_two, hy]
      · change swap.mapROQ (stdFrame2 2) = stdFrame2 2
        apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, stdFrame2_two, ROQ.coe_rationalHalfSpace]
        ext y
        simp only [mem_image, mem_rationalHalfSpaceSet_iff, ratDot2_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_neg, Rat.cast_one]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [RatAffineEquiv.toAffineEquiv_apply, RatAffineEquiv.toAffineEquiv_apply]
          simp only [swap, M, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply, Rat.cast_zero, Rat.cast_one, add_zero, zero_mul,
            one_mul, zero_add]
          linarith
        · intro hy
          refine ⟨swap.toAffineEquiv.symm y, ?_, AffineEquiv.apply_symm_apply _ y⟩
          rw [RatAffineEquiv.toAffineEquiv_symm_eq, hswap_symm,
            RatAffineEquiv.toAffineEquiv_apply, RatAffineEquiv.toAffineEquiv_apply]
          simp only [swap, M, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply, Rat.cast_zero, Rat.cast_one, add_zero, zero_mul,
            one_mul, zero_add]
          linarith
    let δ : ℚ := c / a 1
    let pos : Bool := decide (0 < a 1)
    have hdef := spatialDef_fixHalfPlaneX 0 δ pos (fun k : Fin 3 => Sum.inl (perm k)) (Sum.inr ())
    obtain ⟨ψ, hψ⟩ := spatialDef_iff.mp hdef
    refine ⟨ψ, fun h' => ?_⟩
    rw [hψ]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hrel_iff : FixHalfPlaneX 0 δ pos (fun k => stdFrame2 (perm k)) h' ↔
        FixHalfPlaneX 0 δ pos stdFrame2 (swap.symm.mapROQ h') := by
      have hdef0 := spatialDef_fixHalfPlaneX 0 δ pos (fun k : Fin 3 => Sum.inl k) (Sum.inr ())
      obtain ⟨ψ0, hψ0⟩ := spatialDef_iff.mp hdef0
      have h1 := (hψ0 (Sum.elim (fun k => stdFrame2 (perm k)) (fun _ => h'))).symm
      have h2 := (hψ0 (Sum.elim stdFrame2 (fun _ => swap.symm.mapROQ h'))).symm
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [h1, h2]
      have harg : (fun z : Fin 3 ⊕ Unit =>
          swap.mapROQ (Sum.elim stdFrame2 (fun _ => swap.symm.mapROQ h') z)) =
          Sum.elim (fun k => stdFrame2 (perm k)) (fun _ => h') := by
        funext z; cases z with
        | inl k => simp [hswap_frame k]
        | inr u => simp [RatAffineEquiv.mapROQ_apply_symm]
      have hreal := swap.realize_formula ψ0 (Sum.elim stdFrame2 (fun _ => swap.symm.mapROQ h'))
      rw [harg] at hreal
      exact hreal
    rw [hrel_iff, fixHalfPlaneX_stdFrame2_iff]
    have htarget : swap.symm.mapROQ (ROQ.rationalHalfSpace a ha c) =
        ROQ.rationalHalfSpace (if pos then ![1, 0] else ![-1, -0])
          (by cases pos <;> intro h0 <;> have := congrFun h0 0 <;> simp at this)
          (if pos then δ else -δ) := by
      have hmap_a : swap.symm.mapROQ (ROQ.rationalHalfSpace a ha c) =
          ROQ.rationalHalfSpace ![a 1, 0] (fun h0 => ha1 (by simpa using congrFun h0 0)) c := by
        apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
        ext y
        simp only [mem_image, mem_rationalHalfSpaceSet_iff, ratDot2_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, ha0, Rat.cast_zero, zero_mul, zero_add, add_zero]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hswap_symm, RatAffineEquiv.toAffineEquiv_apply]
          simp [swap, M, Fin.sum_univ_two, hx]
        · intro hy
          refine ⟨swap.toAffineEquiv y, ?_, ?_⟩
          · rw [RatAffineEquiv.toAffineEquiv_apply]
            simp [swap, M, Fin.sum_univ_two, hy]
          · rw [← RatAffineEquiv.toAffineEquiv_symm_eq, AffineEquiv.symm_apply_apply]
      rw [hmap_a, rationalHalfSpace_eq_iff]
      rcases lt_or_gt_of_ne ha1 with hneg | hpos
      · have hp : pos = false := by simp [pos, not_lt.mpr hneg.le]
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        refine ⟨-(a 1)⁻¹, neg_pos.mpr (inv_lt_zero.mpr hneg), ?_, ?_⟩
        · funext i; fin_cases i <;> simp [inv_mul_cancel₀ ha1]
        · simp [δ, div_eq_inv_mul]
      · have hp : pos = true := by simp [pos, hpos]
        simp only [hp, ↓reduceIte]
        refine ⟨(a 1)⁻¹, inv_pos.mpr hpos, ?_, ?_⟩
        · funext i; fin_cases i <;> simp [inv_mul_cancel₀ ha1]
        · simp [δ, div_eq_inv_mul]
    constructor
    · intro hEq
      have h1 : swap.symm.mapROQ h' = swap.symm.mapROQ (ROQ.rationalHalfSpace a ha c) :=
        hEq.trans htarget.symm
      have h2 := congrArg swap.mapROQ h1
      simpa only [RatAffineEquiv.mapROQ_apply_symm] using h2
    · rintro rfl
      exact htarget

/-- Theorem `thm:ian` (`main.tex:231-233`, Pratt 1999): Every `k`-tuple of regions in `M²`
satisfies an `L_{conv, ≤}`-formula `φ` such that any two `k`-tuples satisfying `φ` are
affine-equivalent. -/
theorem pratt_affine_complete_tuple_two {k : ℕ} (r : Fin k → ROQ 2) :
    ∃ φ : spatialLang.Formula (Fin k),
      φ.Realize r ∧
      ∀ r₁ r₂ : Fin k → ROQ 2, φ.Realize r₁ → φ.Realize r₂ → AffineEquivalentTuple r₁ r₂ := by
  obtain ⟨m, hs, ts, hhs, hreq⟩ := ROQ.exists_boolTerms_halfSpaces_tuple r
  choose ψ hψ using fun i : Fin m => exists_fixing_formula_2D (hs i) (hhs i)
  let Pbody : ((Fin k ⊕ (Fin 3 ⊕ Fin m)) → ROQ 2) → Prop := fun w =>
    IsOrientedSimplex (fun j : Fin 3 => w (Sum.inr (Sum.inl j))) ∧
    (∀ i : Fin m, (ψ i).Realize (Sum.elim (fun j : Fin 3 => w (Sum.inr (Sum.inl j)))
      (fun _ => w (Sum.inr (Sum.inr i))))) ∧
    (∀ j : Fin k, w (Sum.inl j) = (ts j).eval (fun i : Fin m => w (Sum.inr (Sum.inr i))))
  have hP1 : SpatialDef 2 (fun w : (Fin k ⊕ (Fin 3 ⊕ Fin m)) → ROQ 2 =>
      IsOrientedSimplex (fun j : Fin 3 => w (Sum.inr (Sum.inl j)))) :=
    spatialDef_isOrientedSimplex (fun j : Fin 3 => Sum.inr (Sum.inl j))
  have hP2 : SpatialDef 2 (fun w : (Fin k ⊕ (Fin 3 ⊕ Fin m)) → ROQ 2 =>
      ∀ i : Fin m, (ψ i).Realize (Sum.elim (fun j : Fin 3 => w (Sum.inr (Sum.inl j)))
        (fun _ => w (Sum.inr (Sum.inr i))))) := by
    refine spatialDef_forall_finite fun i => ?_
    have hψdef : SpatialDef 2 (fun u : Fin 3 ⊕ Unit → ROQ 2 => (ψ i).Realize u) :=
      spatialDef_iff.mpr ⟨ψ i, fun _ => Iff.rfl⟩
    let idx : Fin 3 ⊕ Unit → Fin k ⊕ (Fin 3 ⊕ Fin m) :=
      Sum.elim (fun j => Sum.inr (Sum.inl j)) (fun _ => Sum.inr (Sum.inr i))
    refine spatialDef_congr (hψdef.comp idx) (fun w => ?_)
    have hcomp : (w ∘ idx) = Sum.elim (fun j : Fin 3 => w (Sum.inr (Sum.inl j)))
        (fun _ => w (Sum.inr (Sum.inr i))) := by
      funext z; cases z <;> rfl
    rw [hcomp]
  have hP3 : SpatialDef 2 (fun w : (Fin k ⊕ (Fin 3 ⊕ Fin m)) → ROQ 2 =>
      ∀ j : Fin k, w (Sum.inl j) = (ts j).eval (fun i : Fin m => w (Sum.inr (Sum.inr i)))) := by
    refine spatialDef_forall_finite fun j => ?_
    let idx : Option (Fin m) → Fin k ⊕ (Fin 3 ⊕ Fin m) :=
      Option.elim' (Sum.inl j) (fun i => Sum.inr (Sum.inr i))
    exact spatialDef_congr ((spatialDef_boolTerm_eq (n := 2) (ts j)).comp idx) (fun w => Iff.rfl)
  have hdef : SpatialDef 2 (fun v : Fin k → ROQ 2 =>
      ∃ u : Fin 3 ⊕ Fin m → ROQ 2, Pbody (Sum.elim v u)) :=
    (hP1.and (hP2.and hP3)).exists_tuple
  obtain ⟨φ, hφ⟩ := spatialDef_iff.mp hdef
  have hsat_r : φ.Realize r := by
    rw [hφ]
    refine ⟨Sum.elim stdFrame2 hs, isOrientedSimplex_stdFrame2, ?_, ?_⟩
    · intro i
      simpa using (hψ i (hs i)).mpr rfl
    · intro j
      simpa using hreq j
  have hall_equiv : ∀ r' : Fin k → ROQ 2, φ.Realize r' → AffineEquivalentTuple r r' := by
    intro r' hr'
    rw [hφ] at hr'
    obtain ⟨u, hsimp, hfix, heval⟩ := hr'
    let f : Fin 3 → ROQ 2 := fun j => u (Sum.inl j)
    let gs : Fin m → ROQ 2 := fun i => u (Sum.inr i)
    obtain ⟨τ, hτ, _⟩ := existsUnique_ratAffine_of_isOrientedSimplex (by decide) hsimp
    have hτ' : ∀ j : Fin 3, τ.mapROQ (stdFrame2 j) = f j := hτ
    have hgs : ∀ i : Fin m, gs i = τ.mapROQ (hs i) := by
      intro i
      have hi : (ψ i).Realize (Sum.elim f (fun _ => gs i)) := hfix i
      have harg : (fun z : Fin 3 ⊕ Unit =>
          τ.symm.mapROQ (Sum.elim f (fun _ => gs i) z)) =
          Sum.elim stdFrame2 (fun _ => τ.symm.mapROQ (gs i)) := by
        funext z; cases z with
        | inl j =>
          simp only [Sum.elim_inl, ← hτ' j, RatAffineEquiv.mapROQ_symm_apply]
        | inr _ => rfl
      have hi' : (ψ i).Realize (Sum.elim stdFrame2 (fun _ => τ.symm.mapROQ (gs i))) := by
        rw [← harg, τ.symm.realize_formula]
        exact hi
      have heq_i : τ.symm.mapROQ (gs i) = hs i := (hψ i _).mp hi'
      have := congrArg τ.mapROQ heq_i
      simpa only [RatAffineEquiv.mapROQ_apply_symm] using this
    have hr'eq : r' = fun j => τ.mapROQ (r j) := by
      funext j
      have h1 : r' j = (ts j).eval gs := heval j
      have h2 : gs = fun i => τ.mapROQ (hs i) := funext hgs
      rw [h1, h2, ← τ.mapROQ_boolTerm hs (ts j), ← hreq j]
    rw [hr'eq]
    exact τ.affineEquivalentTuple_mapROQ r
  refine ⟨φ, hsat_r, fun r₁ r₂ hr₁ hr₂ => ?_⟩
  exact affineEquivalentTuple_trans
    (affineEquivalentTuple_symm (hall_equiv r₁ hr₁))
    (hall_equiv r₂ hr₂)

end TwoDimArithmetic

end Papers.arxiv_2603_16308

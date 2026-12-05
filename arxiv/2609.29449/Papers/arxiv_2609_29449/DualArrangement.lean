module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gehrunger, "Linear crossing families
   via dual levels", arXiv:2609.29449, https://arxiv.org/abs/2609.29449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29449.Defs

/-!
# Dual Line Arrangement, Levels, Sweep Rule, and Defect Correspondence

This module formalizes Section 3 of Tim Gehrunger's paper "Linear crossing families via dual
levels" (`arXiv:2609.29449`), working in a generically prepared configuration
(`IsGenericallyPrepared A B`).

## Main declarations

* `Papers.arxiv_2609_29449.redLines`, `Papers.arxiv_2609_29449.blueLines`,
  `Papers.arxiv_2609_29449.allLines`: red, blue, and combined dual line families.
* `Papers.arxiv_2609_29449.allInters`, `Papers.arxiv_2609_29449.rbInters`,
  `Papers.arxiv_2609_29449.rrInters`, `Papers.arxiv_2609_29449.bbInters`: unordered pairs of
  intersecting dual lines, with `interXCoord` and `interYCoord`.
* `Papers.arxiv_2609_29449.eq_side`: algebraic duality relation between `areaForm` and vertical
  dual height differences (`eq:side`).
* `Papers.arxiv_2609_29449.no_three_concurrent`, `Papers.arxiv_2609_29449.interXCoord_injOn`:
  non-concurrency of three dual lines and distinctness of intersection `x`-coordinates.
* `Papers.arxiv_2609_29449.interLevel`, `Papers.arxiv_2609_29449.lowestLines`: level of an
  intersection and the set `L_k(x)` of the `k` lowest lines at `x`.
* `Papers.arxiv_2609_29449.sweep_rule`, `Papers.arxiv_2609_29449.exists_entrance_between`,
  `Papers.arxiv_2609_29449.exists_exit_between`: local swap of ranks `k` and `k + 1` at level
  `k` (`lem:sweep-rule`), interval-constancy, and entrance/exit existence lemmas.
* `Papers.arxiv_2609_29449.IsDefectiveInter`, `Papers.arxiv_2609_29449.defectCount`,
  `Papers.arxiv_2609_29449.defect_correspondence_red`,
  `Papers.arxiv_2609_29449.defect_correspondence_blue`,
  `Papers.arxiv_2609_29449.sum_defectCount`: equivalence between defective same-color
  intersections and avoidance-defect pairs (`lem:defect-correspondence`, `eq:sumT`).
-/

public section

namespace Papers.arxiv_2609_29449

open EuclideanGeometry Convex
open scoped EuclideanGeometry
open PaperLib

/-! ### 1. Point-Line Duality Inverses and Line Families -/

section DualFamilies

/-- Inverse duality sends `dualLine p` back to `p`. -/
@[simp, grind =]
theorem dualPoint_dualLine (p : EuclideanSpace ℝ (Fin 2)) :
    (AffineLine2D.dualLine p).dualPoint = p := by
  ext i; fin_cases i <;> simp

/-- Point-line duality sends `dualPoint L` back to `L`. -/
@[simp, grind =]
theorem dualLine_dualPoint (L : AffineLine2D) :
    AffineLine2D.dualLine L.dualPoint = L := by
  ext <;> simp

/-- Point-to-line duality `AffineLine2D.dualLine` is injective. -/
theorem dualLine_injective : Function.Injective AffineLine2D.dualLine := fun _ _ h ↦ by
  simpa using congrArg AffineLine2D.dualPoint h

/-- Line-to-point duality `AffineLine2D.dualPoint` is injective. -/
theorem dualPoint_injective : Function.Injective AffineLine2D.dualPoint := fun _ _ h ↦ by
  simpa using congrArg AffineLine2D.dualLine h

/-- The red dual line family corresponding to `A`. -/
noncomputable def redLines (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset AffineLine2D :=
  @Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine A

/-- Definitional unfolding of `redLines`. -/
theorem redLines_def (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    redLines A = @Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine A := by rfl

/-- Membership in `redLines A`. -/
@[simp, grind =]
theorem mem_redLines_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineLine2D} :
    L ∈ redLines A ↔ ∃ a ∈ A, AffineLine2D.dualLine a = L := by
  rw [redLines_def]; simp only [Finset.mem_image]

/-- Equivalence between `L ∈ redLines A` and `L.dualPoint ∈ A`. -/
theorem mem_redLines_iff_dualPoint {A : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineLine2D} :
    L ∈ redLines A ↔ L.dualPoint ∈ A := by
  rw [mem_redLines_iff]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (dualPoint_dualLine a).symm ▸ ha,
    fun hL ↦ ⟨L.dualPoint, hL, dualLine_dualPoint L⟩⟩

/-- Cardinality of `redLines A`. -/
@[simp]
theorem card_redLines (A : Finset (EuclideanSpace ℝ (Fin 2))) : (redLines A).card = A.card := by
  refine (Finset.card_bij (fun a _ ↦ AffineLine2D.dualLine a)
    (fun a ha ↦ mem_redLines_iff.mpr ⟨a, ha, rfl⟩)
    (fun _ _ _ _ h ↦ dualLine_injective h)
    (fun L hL ↦ let ⟨a, ha, h⟩ := mem_redLines_iff.mp hL; ⟨a, ha, h⟩)).symm

/-- The blue dual line family corresponding to `B`. -/
noncomputable def blueLines (B : Finset (EuclideanSpace ℝ (Fin 2))) : Finset AffineLine2D :=
  @Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine B

/-- Definitional unfolding of `blueLines`. -/
theorem blueLines_def (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    blueLines B = @Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine B := by rfl

/-- Membership in `blueLines B`. -/
@[simp, grind =]
theorem mem_blueLines_iff {B : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineLine2D} :
    L ∈ blueLines B ↔ ∃ b ∈ B, AffineLine2D.dualLine b = L := by
  rw [blueLines_def]; simp only [Finset.mem_image]

/-- Equivalence between `L ∈ blueLines B` and `L.dualPoint ∈ B`. -/
theorem mem_blueLines_iff_dualPoint {B : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineLine2D} :
    L ∈ blueLines B ↔ L.dualPoint ∈ B := by
  rw [mem_blueLines_iff]
  exact ⟨fun ⟨b, hb, h⟩ ↦ h ▸ (dualPoint_dualLine b).symm ▸ hb,
    fun hL ↦ ⟨L.dualPoint, hL, dualLine_dualPoint L⟩⟩

/-- Cardinality of `blueLines B`. -/
@[simp]
theorem card_blueLines (B : Finset (EuclideanSpace ℝ (Fin 2))) : (blueLines B).card = B.card := by
  refine (Finset.card_bij (fun b _ ↦ AffineLine2D.dualLine b)
    (fun b hb ↦ mem_blueLines_iff.mpr ⟨b, hb, rfl⟩)
    (fun _ _ _ _ h ↦ dualLine_injective h)
    (fun L hL ↦ let ⟨b, hb, h⟩ := mem_blueLines_iff.mp hL; ⟨b, hb, h⟩)).symm

/-- Combined dual line family `redLines A ∪ blueLines B`. -/
noncomputable def allLines (A B : Finset (EuclideanSpace ℝ (Fin 2))) : Finset AffineLine2D :=
  @Finset.biUnion _ _ (Classical.decEq _) ({false, true} : Finset Bool)
    (fun c ↦ cond c (blueLines B) (redLines A))

/-- Definitional unfolding of `allLines`. -/
theorem allLines_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    allLines A B = @Finset.biUnion _ _ (Classical.decEq _) ({false, true} : Finset Bool)
      (fun c ↦ cond c (blueLines B) (redLines A)) := by rfl

/-- Membership in `allLines A B`. -/
@[simp, grind =]
theorem mem_allLines_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineLine2D} :
    L ∈ allLines A B ↔ L ∈ redLines A ∨ L ∈ blueLines B := by
  rw [allLines_def]
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Bool.exists_bool,
    Bool.cond_false, Bool.cond_true]
  tauto

/-- Equivalence between `L ∈ allLines A B` and `L.dualPoint ∈ A ∪ B`. -/
theorem mem_allLines_iff_dualPoint {A B : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineLine2D} :
    L ∈ allLines A B ↔ L.dualPoint ∈ A ∪ B := by
  rw [mem_allLines_iff, Finset.mem_union, mem_redLines_iff_dualPoint, mem_blueLines_iff_dualPoint]

/-- In a generically prepared pair, every red line has strictly negative slope. -/
theorem red_slope_neg {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hprep : IsGenericallyPrepared A B)
    {r : AffineLine2D} (hr : r ∈ redLines A) : r.slope < 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_redLines_iff.mp hr; simpa using hprep.left_neg a ha

/-- In a generically prepared pair, every blue line has strictly positive slope. -/
theorem blue_slope_pos {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hprep : IsGenericallyPrepared A B)
    {b : AffineLine2D} (hb : b ∈ blueLines B) : 0 < b.slope := by
  obtain ⟨p, hp, rfl⟩ := mem_blueLines_iff.mp hb; simpa using hprep.right_pos p hp

/-- In a generically prepared pair, `redLines A` and `blueLines B` are disjoint. -/
theorem disjoint_redLines_blueLines {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) : Disjoint (redLines A) (blueLines B) := by
  rw [Finset.disjoint_left]; intro L hr hb
  linarith [red_slope_neg hprep hr, blue_slope_pos hprep hb]

/-- Cardinality of `allLines A B` when `(A, B)` is generically prepared. -/
theorem card_allLines {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) : (allLines A B).card = A.card + B.card := by
  classical
  have hunion : allLines A B = redLines A ∪ blueLines B := by
    ext L; simp only [mem_allLines_iff, Finset.mem_union]
  rw [hunion, Finset.card_union_of_disjoint (disjoint_redLines_blueLines hprep),
    card_redLines, card_blueLines]

/-- Distinct lines in `allLines A B` have distinct slopes. -/
theorem slope_ne_of_ne {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) (hne : L₁ ≠ L₂) :
    L₁.slope ≠ L₂.slope := fun hs ↦ hne (dualPoint_injective (by
  refine hprep.distinct_fst _ (mem_allLines_iff_dualPoint.mp h₁) _
    (mem_allLines_iff_dualPoint.mp h₂) (by simpa using hs)))

end DualFamilies

/-! ### 2. Dual Intersections, `eq:side`, Non-Concurrency, and Distinct `x`-Coordinates -/

section DualIntersections

/-- Horizontal `x`-coordinate of the intersection of an unordered pair of lines `q`. -/
noncomputable def interXCoord (q : Sym2 AffineLine2D) : ℝ :=
  Sym2.lift ⟨fun L₁ L₂ ↦ L₁.interX L₂, fun L₁ L₂ ↦ by
    dsimp only; simp only [AffineLine2D.interX_def]; rw [← neg_div_neg_eq]; ring_nf⟩ q

/-- Evaluation of `interXCoord` on `s(L₁, L₂)`. -/
@[simp, grind =]
theorem interXCoord_mk (L₁ L₂ : AffineLine2D) :
    interXCoord s(L₁, L₂) = L₁.interX L₂ := by rfl

/-- Vertical height `y`-coordinate of the intersection of an unordered pair of lines `q`. -/
noncomputable def interYCoord (q : Sym2 AffineLine2D) : ℝ :=
  Sym2.lift ⟨fun L₁ L₂ ↦ (L₁.slope * L₂.intercept - L₂.slope * L₁.intercept) /
      (L₁.slope - L₂.slope),
    fun L₁ L₂ ↦ by dsimp only; rw [← neg_div_neg_eq]; ring_nf⟩ q

/-- Evaluation of `interYCoord` on `s(L₁, L₂)` when the slopes are distinct. -/
theorem interYCoord_mk_eq_eval {L₁ L₂ : AffineLine2D} (hs : L₁.slope ≠ L₂.slope) :
    interYCoord s(L₁, L₂) = L₁.eval (L₁.interX L₂) := by
  have hsub : L₁.slope - L₂.slope ≠ 0 := sub_ne_zero.mpr hs
  rw [interYCoord, Sym2.lift_mk]; simp only [AffineLine2D.eval_apply, AffineLine2D.interX_def]
  field_simp; ring

/-- Every line belonging to a non-parallel pair `q` evaluates to `interYCoord q` at
`interXCoord q`. -/
theorem eval_interXCoord_eq_of_mem {q : Sym2 AffineLine2D} {L : AffineLine2D}
    (hL : L ∈ q) (hs : ∀ L₁ ∈ q, ∀ L₂ ∈ q, L₁ ≠ L₂ → L₁.slope ≠ L₂.slope)
    (hdiag : ¬ q.IsDiag) : L.eval (interXCoord q) = interYCoord q := by
  rcases q with ⟨L₁, L₂⟩
  have hne : L₁ ≠ L₂ := Sym2.mk_isDiag_iff.not.mp hdiag
  have hs12 := hs L₁ (Sym2.mem_mk_left _ _) L₂ (Sym2.mem_mk_right _ _) hne
  rw [interXCoord_mk, interYCoord_mk_eq_eval hs12]
  rcases Sym2.mem_iff.mp hL with rfl | rfl
  · rfl
  · exact (AffineLine2D.eval_interX_eq hs12).symm

/-- All dual intersections of distinct lines in `allLines A B`. -/
noncomputable def allInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 AffineLine2D) :=
  @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2)) (allLines A B).offDiag

/-- Definitional unfolding of `allInters`. -/
theorem allInters_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    allInters A B =
      @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2)) (allLines A B).offDiag := by
  rfl

/-- Membership characterization of `allInters`. -/
@[simp, grind =]
theorem mem_allInters_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {q : Sym2 AffineLine2D} :
    q ∈ allInters A B ↔ ∃ L₁ ∈ allLines A B, ∃ L₂ ∈ allLines A B, L₁ ≠ L₂ ∧ q = s(L₁, L₂) := by
  rw [allInters_def]; simp only [Finset.mem_image, Finset.mem_offDiag]
  exact ⟨fun ⟨⟨L₁, L₂⟩, ⟨h₁, h₂, hne⟩, h⟩ ↦ ⟨L₁, h₁, L₂, h₂, hne, h.symm⟩,
    fun ⟨L₁, h₁, L₂, h₂, hne, h⟩ ↦ ⟨(L₁, L₂), ⟨h₁, h₂, hne⟩, h.symm⟩⟩

/-- Every line belonging to `q ∈ allInters A B` belongs to `allLines A B`. -/
theorem mem_allLines_of_mem_allInters {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {q : Sym2 AffineLine2D} (hq : q ∈ allInters A B) {L : AffineLine2D} (hL : L ∈ q) :
    L ∈ allLines A B := by
  obtain ⟨L₁, h₁, L₂, h₂, _, rfl⟩ := mem_allInters_iff.mp hq
  rcases Sym2.mem_iff.mp hL with rfl | rfl <;> assumption

/-- All red-blue intersections `s(r, b)` with `r ∈ redLines A` and `b ∈ blueLines B`. -/
noncomputable def rbInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 AffineLine2D) :=
  @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2)) (redLines A ×ˢ blueLines B)

/-- Definitional unfolding of `rbInters`. -/
theorem rbInters_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    rbInters A B = @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2))
      (redLines A ×ˢ blueLines B) := by rfl

/-- Membership characterization of `rbInters`. -/
@[simp, grind =]
theorem mem_rbInters_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {q : Sym2 AffineLine2D} :
    q ∈ rbInters A B ↔ ∃ r ∈ redLines A, ∃ b ∈ blueLines B, q = s(r, b) := by
  rw [rbInters_def]; simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨r, b, ⟨hr, hb⟩, h⟩ ↦ ⟨r, hr, b, hb, h.symm⟩,
    fun ⟨r, hr, b, hb, h⟩ ↦ ⟨r, b, ⟨hr, hb⟩, h.symm⟩⟩

/-- Every red-blue intersection belongs to `allInters A B`. -/
theorem rbInters_subset_allInters {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) : rbInters A B ⊆ allInters A B := fun _ hq ↦ by
  obtain ⟨r, hr, b, hb, rfl⟩ := mem_rbInters_iff.mp hq
  exact mem_allInters_iff.mpr ⟨r, mem_allLines_iff.mpr (Or.inl hr), b,
    mem_allLines_iff.mpr (Or.inr hb),
    fun heq ↦ Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr (heq ▸ hb), rfl⟩

/-- All red-red intersections `s(r₁, r₂)` with distinct `r₁, r₂ ∈ redLines A`. -/
noncomputable def rrInters (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 AffineLine2D) :=
  @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2)) (redLines A).offDiag

/-- Definitional unfolding of `rrInters`. -/
theorem rrInters_def (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    rrInters A = @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2))
      (redLines A).offDiag := by rfl

/-- Membership characterization of `rrInters`. -/
@[simp, grind =]
theorem mem_rrInters_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {q : Sym2 AffineLine2D} :
    q ∈ rrInters A ↔ ∃ r₁ ∈ redLines A, ∃ r₂ ∈ redLines A, r₁ ≠ r₂ ∧ q = s(r₁, r₂) := by
  rw [rrInters_def]; simp only [Finset.mem_image, Finset.mem_offDiag]
  exact ⟨fun ⟨⟨r₁, r₂⟩, ⟨h₁, h₂, hne⟩, h⟩ ↦ ⟨r₁, h₁, r₂, h₂, hne, h.symm⟩,
    fun ⟨r₁, h₁, r₂, h₂, hne, h⟩ ↦ ⟨(r₁, r₂), ⟨h₁, h₂, hne⟩, h.symm⟩⟩

/-- All blue-blue intersections `s(b₁, b₂)` with distinct `b₁, b₂ ∈ blueLines B`. -/
noncomputable def bbInters (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 AffineLine2D) :=
  @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2)) (blueLines B).offDiag

/-- Definitional unfolding of `bbInters`. -/
theorem bbInters_def (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    bbInters B = @Finset.image _ _ (Classical.decEq _) (fun p ↦ s(p.1, p.2))
      (blueLines B).offDiag := by rfl

/-- Membership characterization of `bbInters`. -/
@[simp, grind =]
theorem mem_bbInters_iff {B : Finset (EuclideanSpace ℝ (Fin 2))} {q : Sym2 AffineLine2D} :
    q ∈ bbInters B ↔ ∃ b₁ ∈ blueLines B, ∃ b₂ ∈ blueLines B, b₁ ≠ b₂ ∧ q = s(b₁, b₂) := by
  rw [bbInters_def]; simp only [Finset.mem_image, Finset.mem_offDiag]
  exact ⟨fun ⟨⟨b₁, b₂⟩, ⟨h₁, h₂, hne⟩, h⟩ ↦ ⟨b₁, h₁, b₂, h₂, hne, h.symm⟩,
    fun ⟨b₁, h₁, b₂, h₂, hne, h⟩ ↦ ⟨(b₁, b₂), ⟨h₁, h₂, hne⟩, h.symm⟩⟩

/-- Every red-red intersection belongs to `allInters A B`. -/
theorem rrInters_subset_allInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    rrInters A ⊆ allInters A B := fun _ hq ↦ by
  obtain ⟨r₁, h₁, r₂, h₂, hne, rfl⟩ := mem_rrInters_iff.mp hq
  exact mem_allInters_iff.mpr ⟨r₁, mem_allLines_iff.mpr (Or.inl h₁), r₂,
    mem_allLines_iff.mpr (Or.inl h₂), hne, rfl⟩

/-- Every blue-blue intersection belongs to `allInters A B`. -/
theorem bbInters_subset_allInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    bbInters B ⊆ allInters A B := fun _ hq ↦ by
  obtain ⟨b₁, h₁, b₂, h₂, hne, rfl⟩ := mem_bbInters_iff.mp hq
  exact mem_allInters_iff.mpr ⟨b₁, mem_allLines_iff.mpr (Or.inr h₁), b₂,
    mem_allLines_iff.mpr (Or.inr h₂), hne, rfl⟩

/-- Pairwise disjointness of `rrInters A` and `bbInters B` under generic preparation. -/
theorem disjoint_rrInters_bbInters {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) : Disjoint (rrInters A) (bbInters B) := by
  rw [Finset.disjoint_left]; intro q hrr hbb
  obtain ⟨r₁, hr₁, _, _, _, rfl⟩ := mem_rrInters_iff.mp hrr
  obtain ⟨b₁, hb₁, b₂, hb₂, _, heq⟩ := mem_bbInters_iff.mp hbb
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₁ hb₁
  · exact Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₁ hb₂

/-- Evaluating any line in `q ∈ allInters A B` at `interXCoord q` yields `interYCoord q`. -/
theorem eval_interXCoord_of_mem_allInters {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {q : Sym2 AffineLine2D} (hq : q ∈ allInters A B)
    {L : AffineLine2D} (hL : L ∈ q) : L.eval (interXCoord q) = interYCoord q := by
  obtain ⟨L₁, h₁, L₂, h₂, hne, rfl⟩ := mem_allInters_iff.mp hq
  refine eval_interXCoord_eq_of_mem hL (fun M₁ hM₁ M₂ hM₂ hMne ↦ ?_)
    (Sym2.mk_isDiag_iff.not.mpr hne)
  rcases Sym2.mem_iff.mp hM₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hM₂ with rfl | rfl
  · exact absurd rfl hMne
  · exact slope_ne_of_ne hprep h₁ h₂ hMne
  · exact slope_ne_of_ne hprep h₂ h₁ hMne
  · exact absurd rfl hMne

/-- Duality side relation (`eq:side`). -/
theorem eq_side {p q z : EuclideanSpace ℝ (Fin 2)} (hs : p 0 ≠ q 0) :
    let s := interXCoord s(AffineLine2D.dualLine p, AffineLine2D.dualLine q)
    let h := interYCoord s(AffineLine2D.dualLine p, AffineLine2D.dualLine q)
    stdPlaneOrientation.areaForm (q -ᵥ p) (z -ᵥ p) =
      (p 0 - q 0) * ((AffineLine2D.dualLine z).eval s - h) := by
  intro s h
  have hs_diff : (AffineLine2D.dualLine p).slope ≠ (AffineLine2D.dualLine q).slope := by
    simpa using hs
  have hs_val : s = ((-q 1) - (-p 1)) / (p 0 - q 0) := by
    simp [s, interXCoord_mk, AffineLine2D.interX_def]
  have hh_val : h = (AffineLine2D.dualLine p).eval s := by
    simpa [h, s] using interYCoord_mk_eq_eval hs_diff
  have hsub : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hs
  rw [hh_val, AffineLine2D.dualLine_eval_eq_sub, AffineLine2D.dualLine_eval_eq_sub, hs_val,
    stdPlaneOrientation_areaForm_apply]
  simp only [vsub_eq_sub, PiLp.sub_apply]; field_simp; ring

/-- No three distinct dual lines in `allLines A B` pass through the same point. -/
theorem no_three_concurrent {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {L₁ L₂ L₃ : AffineLine2D}
    (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) (h₃ : L₃ ∈ allLines A B)
    (h12 : L₁ ≠ L₂) (h13 : L₁ ≠ L₃) (h23 : L₂ ≠ L₃) (x y : ℝ)
    (hx₁ : L₁.eval x = y) (hx₂ : L₂.eval x = y) (hx₃ : L₃.eval x = y) : False := by
  have hnz := areaForm_ne_zero_of_isInGeneralPositionSet hprep.generalPosition
    (mem_allLines_iff_dualPoint.mp h₁) (mem_allLines_iff_dualPoint.mp h₂)
    (mem_allLines_iff_dualPoint.mp h₃)
    (dualPoint_injective.ne h12) (dualPoint_injective.ne h13) (dualPoint_injective.ne h23)
  apply hnz; rw [stdPlaneOrientation_areaForm_apply]
  simp only [vsub_eq_sub, PiLp.sub_apply, AffineLine2D.dualPoint_zero,
    AffineLine2D.dualPoint_one]
  simp only [AffineLine2D.eval_apply] at hx₁ hx₂ hx₃
  have hi₁ : L₁.intercept = y - L₁.slope * x := by linarith
  have hi₂ : L₂.intercept = y - L₂.slope * x := by linarith
  have hi₃ : L₃.intercept = y - L₃.slope * x := by linarith
  rw [hi₁, hi₂, hi₃]; ring

/-- For an intersection `q ∈ allInters A B`, any line `L ∈ allLines A B` not in `q` avoids
`(interXCoord q, interYCoord q)`. -/
theorem eval_ne_interYCoord_of_notMem {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {q : Sym2 AffineLine2D} (hq : q ∈ allInters A B)
    {L : AffineLine2D} (hL : L ∈ allLines A B) (hLq : L ∉ q) :
    L.eval (interXCoord q) ≠ interYCoord q := by
  obtain ⟨L₁, h₁, L₂, h₂, hne, rfl⟩ := mem_allInters_iff.mp hq
  have hL₁ : L ≠ L₁ := fun h ↦ hLq (h ▸ Sym2.mem_mk_left _ _)
  have hL₂ : L ≠ L₂ := fun h ↦ hLq (h ▸ Sym2.mem_mk_right _ _)
  have hq' : s(L₁, L₂) ∈ allInters A B := mem_allInters_iff.mpr ⟨L₁, h₁, L₂, h₂, hne, rfl⟩
  exact fun heq ↦ no_three_concurrent hprep h₁ h₂ hL hne hL₁.symm hL₂.symm _ _
    (eval_interXCoord_of_mem_allInters hprep hq' (Sym2.mem_mk_left _ _))
    (eval_interXCoord_of_mem_allInters hprep hq' (Sym2.mem_mk_right _ _)) heq

/-- Distinct dual intersections in `allInters A B` have distinct horizontal `x`-coordinates. -/
theorem interXCoord_injOn {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) : Set.InjOn interXCoord (allInters A B) := by
  intro q₁ hq₁ q₂ hq₂ hx
  obtain ⟨L₁, h₁, L₂, h₂, h12, rfl⟩ := mem_allInters_iff.mp hq₁
  obtain ⟨L₃, h₃, L₄, h₄, h34, rfl⟩ := mem_allInters_iff.mp hq₂
  set p₁ := L₁.dualPoint; set p₂ := L₂.dualPoint
  set p₃ := L₃.dualPoint; set p₄ := L₄.dualPoint
  have hp12 : p₁ ≠ p₂ := dualPoint_injective.ne h12
  have hp34 : p₃ ≠ p₄ := dualPoint_injective.ne h34
  set s := interXCoord s(L₁, L₂)
  have hev12 : L₁.eval s = L₂.eval s := by
    simpa [s] using AffineLine2D.eval_interX_eq (slope_ne_of_ne hprep h₁ h₂ h12)
  have hev34 : L₃.eval s = L₄.eval s := by
    rw [hx]; simpa using AffineLine2D.eval_interX_eq (slope_ne_of_ne hprep h₃ h₄ h34)
  have h12_eq : p₂ 1 - p₁ 1 = s * (p₂ 0 - p₁ 0) := by
    simp only [p₁, p₂, AffineLine2D.dualPoint_zero, AffineLine2D.dualPoint_one]
    simp only [AffineLine2D.eval_apply] at hev12; linarith
  have h34_eq : p₄ 1 - p₃ 1 = s * (p₄ 0 - p₃ 0) := by
    simp only [p₃, p₄, AffineLine2D.dualPoint_zero, AffineLine2D.dualPoint_one]
    simp only [AffineLine2D.eval_apply] at hev34; linarith
  have hset : ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) = {p₃, p₄} := by
    by_contra hne_set
    exact hprep.nonParallel p₁ (mem_allLines_iff_dualPoint.mp h₁) p₂
      (mem_allLines_iff_dualPoint.mp h₂) p₃ (mem_allLines_iff_dualPoint.mp h₃) p₄
      (mem_allLines_iff_dualPoint.mp h₄) hp12 hp34 hne_set (by rw [h12_eq, h34_eq]; ring)
  have hp₁_mem : p₁ ∈ ({p₃, p₄} : Finset _) := hset ▸ Finset.mem_insert_self p₁ {p₂}
  have hp₂_mem : p₂ ∈ ({p₃, p₄} : Finset _) :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
  rcases Finset.mem_insert.mp hp₁_mem with h13 | h14
  · rcases Finset.mem_insert.mp hp₂_mem with h23 | h24
    · exact absurd (h13.trans h23.symm) hp12
    · rw [Finset.mem_singleton] at h24; rw [dualPoint_injective h13, dualPoint_injective h24]
  · rw [Finset.mem_singleton] at h14
    rcases Finset.mem_insert.mp hp₂_mem with h23 | h24
    · rw [dualPoint_injective h14, dualPoint_injective h23, Sym2.eq_swap]
    · rw [Finset.mem_singleton] at h24; exact absurd (h14.trans h24.symm) hp12

end DualIntersections

/-! ### 3. Levels, `L_k(x)`, Interval Constancy, and the Sweep Rule (`lem:sweep-rule`) -/

section LevelsAndSweep

/-- Lines in `allLines A B` strictly below height `h` at horizontal coordinate `s`. -/
noncomputable def linesBelow (A B : Finset (EuclideanSpace ℝ (Fin 2))) (s h : ℝ) :
    Finset AffineLine2D :=
  @Finset.filter _ (fun L ↦ L.eval s < h) (Classical.decPred _) (allLines A B)

/-- Definitional unfolding of `linesBelow`. -/
theorem linesBelow_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (s h : ℝ) :
    linesBelow A B s h =
      @Finset.filter _ (fun L ↦ L.eval s < h) (Classical.decPred _) (allLines A B) := by rfl

/-- Membership characterization of `linesBelow`. -/
@[simp, grind =]
theorem mem_linesBelow_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {s h : ℝ}
    {L : AffineLine2D} : L ∈ linesBelow A B s h ↔ L ∈ allLines A B ∧ L.eval s < h := by
  rw [linesBelow_def]; simp only [Finset.mem_filter]

/-- The level `k ≥ 1` of an intersection `q` in `allLines A B`. -/
noncomputable def interLevel (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (q : Sym2 AffineLine2D) : ℕ :=
  (linesBelow A B (interXCoord q) (interYCoord q)).card + 1

/-- Definitional unfolding of `interLevel`. -/
theorem interLevel_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (q : Sym2 AffineLine2D) :
    interLevel A B q = (linesBelow A B (interXCoord q) (interYCoord q)).card + 1 := by rfl

/-- Bounds on `interLevel`: for `q ∈ allInters A B` with `A.card = B.card = m ≥ 1`,
`interLevel A B q ∈ Finset.Icc 1 (2 * m - 1)`. -/
theorem interLevel_mem_Icc {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {m : ℕ} (hm : 1 ≤ m) (hA : A.card = m)
    (hB : B.card = m) {q : Sym2 AffineLine2D} (hq : q ∈ allInters A B) :
    interLevel A B q ∈ Finset.Icc 1 (2 * m - 1) := by
  classical
  obtain ⟨L₁, h₁, L₂, h₂, hne, rfl⟩ := mem_allInters_iff.mp hq
  have hsub : linesBelow A B (interXCoord s(L₁, L₂)) (interYCoord s(L₁, L₂)) ⊆
      (allLines A B \ {L₁, L₂}) := fun L hL ↦ by
    rw [mem_linesBelow_iff] at hL
    refine Finset.mem_sdiff.mpr ⟨hL.1, fun hmem ↦ ?_⟩
    have hev := eval_interXCoord_of_mem_allInters hprep
      (mem_allInters_iff.mpr ⟨L₁, h₁, L₂, h₂, hne, rfl⟩)
      (by rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact Sym2.mem_mk_left _ _
          · rw [Finset.mem_singleton.mp hmem']; exact Sym2.mem_mk_right _ _)
    linarith [hL.2]
  have hpair_sub : ({L₁, L₂} : Finset AffineLine2D) ⊆ allLines A B := fun L hL ↦ by
    rcases Finset.mem_insert.mp hL with rfl | hL'
    · exact h₁
    · rw [Finset.mem_singleton.mp hL']; exact h₂
  have hcard_le : (linesBelow A B (interXCoord s(L₁, L₂)) (interYCoord s(L₁, L₂))).card ≤
      2 * m - 2 := by
    calc (linesBelow A B (interXCoord s(L₁, L₂)) (interYCoord s(L₁, L₂))).card
        ≤ (allLines A B \ {L₁, L₂}).card := Finset.card_le_card hsub
      _ = (allLines A B).card - ({L₁, L₂} : Finset AffineLine2D).card :=
          Finset.card_sdiff_of_subset hpair_sub
      _ = (m + m) - 2 := by rw [card_allLines hprep, hA, hB, Finset.card_pair hne]
      _ = 2 * m - 2 := by omega
  rw [Finset.mem_Icc, interLevel_def]; omega

/-- Number of lines in `allLines A B` strictly below `L` at horizontal coordinate `x`. -/
noncomputable def rankAt (A B : Finset (EuclideanSpace ℝ (Fin 2))) (x : ℝ)
    (L : AffineLine2D) : ℕ :=
  (@Finset.filter _ (fun L' ↦ L'.eval x < L.eval x) (Classical.decPred _) (allLines A B)).card

/-- Definitional unfolding of `rankAt`. -/
theorem rankAt_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (x : ℝ) (L : AffineLine2D) :
    rankAt A B x L =
      (@Finset.filter _ (fun L' ↦ L'.eval x < L.eval x) (Classical.decPred _)
        (allLines A B)).card := by rfl

/-- Strict monotonicity of `rankAt` with respect to vertical height at `x`. -/
theorem rankAt_lt_of_eval_lt {A B : Finset (EuclideanSpace ℝ (Fin 2))} (x : ℝ)
    {L₁ L₂ : AffineLine2D} (h₁ : L₁ ∈ allLines A B) (hlt : L₁.eval x < L₂.eval x) :
    rankAt A B x L₁ < rankAt A B x L₂ := by
  classical
  rw [rankAt_def, rankAt_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun L hL ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter] at hL ⊢; exact ⟨hL.1, hL.2.trans hlt⟩
  · have hmem : L₁ ∈ @Finset.filter _ (fun L' ↦ L'.eval x < L₂.eval x) (Classical.decPred _)
        (allLines A B) := by simp only [Finset.mem_filter]; exact ⟨h₁, hlt⟩
    rw [← heq] at hmem; simp only [Finset.mem_filter] at hmem; exact lt_irrefl _ hmem.2

/-- Monotonicity of `rankAt` with respect to vertical height at `x`. -/
theorem rankAt_le_of_eval_le {A B : Finset (EuclideanSpace ℝ (Fin 2))} (x : ℝ)
    {L₁ L₂ : AffineLine2D} (hle : L₁.eval x ≤ L₂.eval x) :
    rankAt A B x L₁ ≤ rankAt A B x L₂ := by
  classical
  rw [rankAt_def, rankAt_def]
  exact Finset.card_le_card fun L hL ↦ by
    simp only [Finset.mem_filter] at hL ⊢; exact ⟨hL.1, hL.2.trans_le hle⟩

/-- The set `L_k(x)` of the `k` lowest lines of `allLines A B` at horizontal coordinate `x`. -/
noncomputable def lowestLines (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (x : ℝ) :
    Finset AffineLine2D :=
  @Finset.filter _ (fun L ↦ rankAt A B x L < k) (Classical.decPred _) (allLines A B)

/-- Definitional unfolding of `lowestLines`. -/
theorem lowestLines_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (x : ℝ) :
    lowestLines A B k x =
      @Finset.filter _ (fun L ↦ rankAt A B x L < k) (Classical.decPred _) (allLines A B) := by rfl

/-- Membership characterization of `lowestLines`. -/
@[simp, grind =]
theorem mem_lowestLines_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {x : ℝ}
    {L : AffineLine2D} : L ∈ lowestLines A B k x ↔ L ∈ allLines A B ∧ rankAt A B x L < k := by
  rw [lowestLines_def]; simp only [Finset.mem_filter]

/-- Downward closure of `lowestLines` with respect to vertical height at `x`. -/
theorem mem_lowestLines_of_eval_le {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {x : ℝ}
    {L₁ L₂ : AffineLine2D} (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ lowestLines A B k x)
    (hle : L₁.eval x ≤ L₂.eval x) : L₁ ∈ lowestLines A B k x := by
  rw [mem_lowestLines_iff] at h₂ ⊢; exact ⟨h₁, (rankAt_le_of_eval_le x hle).trans_lt h₂.2⟩

/-- Upward exclusion from `lowestLines` with respect to vertical height at `x`. -/
theorem notMem_lowestLines_of_eval_le {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {x : ℝ}
    {L₁ L₂ : AffineLine2D} (h₁ : L₁ ∈ allLines A B) (h₁_not : L₁ ∉ lowestLines A B k x)
    (hle : L₁.eval x ≤ L₂.eval x) : L₂ ∉ lowestLines A B k x := fun h₂ ↦
  h₁_not (mem_lowestLines_of_eval_le h₁ h₂ hle)

/-- If `x` is not an `interXCoord`, distinct lines in `allLines A B` have distinct values at
`x`. -/
theorem eval_ne_of_not_interXCoord {A B : Finset (EuclideanSpace ℝ (Fin 2))} {x : ℝ}
    (hx : ∀ q ∈ allInters A B, interXCoord q ≠ x) {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) (hne : L₁ ≠ L₂) :
    L₁.eval x ≠ L₂.eval x := fun hev ↦
  hx s(L₁, L₂) (mem_allInters_iff.mpr ⟨L₁, h₁, L₂, h₂, hne, rfl⟩)
    (by rw [interXCoord_mk]; exact ((AffineLine2D.eval_eq_eval_iff hne x).mp hev).2.symm)

/-- If two distinct lines `L₁ ≠ L₂` do not intersect inside `[x₁, x₂]`, their relative vertical
order is the same at `x₁` and `x₂`. -/
theorem eval_lt_iff_of_notMem_Icc {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) {L₁ L₂ : AffineLine2D}
    (hne : L₁ ≠ L₂) (hno : interXCoord s(L₁, L₂) ∉ Set.Icc x₁ x₂) :
    L₁.eval x₁ < L₂.eval x₁ ↔ L₁.eval x₂ < L₂.eval x₂ := by
  have hdiff_ne : ∀ x ∈ Set.Icc x₁ x₂, L₁.eval x ≠ L₂.eval x := fun x hx hev ↦
    hno (by rw [interXCoord_mk, ← ((AffineLine2D.eval_eq_eval_iff hne x).mp hev).2]; exact hx)
  have h1 := hdiff_ne x₁ (Set.left_mem_Icc.mpr hle)
  have h2 := hdiff_ne x₂ (Set.right_mem_Icc.mpr hle)
  let f : ℝ → ℝ := fun t ↦ L₂.eval t - L₁.eval t
  have hf_cont : Continuous f := by dsimp [f]; simp only [AffineLine2D.eval_apply]; continuity
  constructor <;> intro hlt
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · exact hlt2
    · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hle hf_cont.continuousOn
        ⟨(sub_neg.mpr hgt2).le, (sub_pos.mpr hlt).le⟩
      exact absurd (sub_eq_zero.mp hft).symm (hdiff_ne t ht)
  · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · exact hlt1
    · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hle hf_cont.continuousOn
        ⟨(sub_neg.mpr hgt1).le, (sub_pos.mpr hlt).le⟩
      exact absurd (sub_eq_zero.mp hft).symm (hdiff_ne t ht)

/-- Between two horizontal coordinates `x₁ ≤ x₂` with no intersection in `[x₁, x₂]`, the
relative vertical order of any two lines in `allLines A B` does not change. -/
theorem eval_lt_iff_of_no_inters_Icc {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) (hno : ∀ q ∈ allInters A B, interXCoord q ∉ Set.Icc x₁ x₂)
    {L₁ L₂ : AffineLine2D} (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) :
    L₁.eval x₁ < L₂.eval x₁ ↔ L₁.eval x₂ < L₂.eval x₂ := by
  by_cases heq : L₁ = L₂
  · subst heq; simp
  · exact eval_lt_iff_of_notMem_Icc hle heq
      (hno s(L₁, L₂) (mem_allInters_iff.mpr ⟨L₁, h₁, L₂, h₂, heq, rfl⟩))

/-- Interval constancy: if no intersection lies in `[x₁, x₂]`, then `lowestLines A B k` is
constant on `[x₁, x₂]`. -/
theorem lowestLines_eq_of_no_inters_Icc {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (k : ℕ) {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂)
    (hno : ∀ q ∈ allInters A B, interXCoord q ∉ Set.Icc x₁ x₂) :
    lowestLines A B k x₁ = lowestLines A B k x₂ := by
  classical
  have hrank : ∀ L ∈ allLines A B, rankAt A B x₁ L = rankAt A B x₂ L := fun L hL ↦ by
    rw [rankAt_def, rankAt_def]; congr 1; ext L'; simp only [Finset.mem_filter]
    exact and_congr_right fun hL' ↦ eval_lt_iff_of_no_inters_Icc hle hno hL' hL
  ext L; simp only [mem_lowestLines_iff]
  exact and_congr_right fun hL ↦ by rw [hrank L hL]

private lemma eval_lt_of_slope_lt_before {L₁ L₂ : AffineLine2D} (hs : L₁.slope < L₂.slope)
    {x : ℝ} (hx : x < interXCoord s(L₁, L₂)) : L₂.eval x < L₁.eval x := by
  have hev := AffineLine2D.eval_interX_eq hs.ne
  rw [← interXCoord_mk L₁ L₂] at hev
  have hdiff : L₂.eval x - L₁.eval x =
      (L₂.slope - L₁.slope) * (x - interXCoord s(L₁, L₂)) := by
    simp only [AffineLine2D.eval_apply] at hev ⊢; linarith
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hs) (sub_neg.mpr hx)]

private lemma eval_lt_of_slope_lt_after {L₁ L₂ : AffineLine2D} (hs : L₁.slope < L₂.slope)
    {x : ℝ} (hx : interXCoord s(L₁, L₂) < x) : L₁.eval x < L₂.eval x := by
  have hev := AffineLine2D.eval_interX_eq hs.ne
  rw [← interXCoord_mk L₁ L₂] at hev
  have hdiff : L₂.eval x - L₁.eval x =
      (L₂.slope - L₁.slope) * (x - interXCoord s(L₁, L₂)) := by
    simp only [AffineLine2D.eval_apply] at hev ⊢; linarith
  linarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hx)]

private lemma rankAt_around_isolated {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) (hs : L₁.slope < L₂.slope)
    {xL xR : ℝ} (hxL : xL < interXCoord s(L₁, L₂)) (hxR : interXCoord s(L₁, L₂) < xR)
    (honly : ∀ q' ∈ allInters A B, q' ≠ s(L₁, L₂) → interXCoord q' ∉ Set.Icc xL xR) :
    let q := s(L₁, L₂)
    let c := (linesBelow A B (interXCoord q) (interYCoord q)).card
    rankAt A B xL L₂ = c ∧ rankAt A B xL L₁ = c + 1 ∧
    rankAt A B xR L₁ = c ∧ rankAt A B xR L₂ = c + 1 ∧
    (∀ L ∈ allLines A B, L ∉ q → rankAt A B xL L = rankAt A B xR L) ∧
    (∀ L ∈ allLines A B, L.eval (interXCoord q) < interYCoord q →
      ∀ x ∈ Set.Icc xL xR, L.eval x < L₁.eval x ∧ L.eval x < L₂.eval x) ∧
    (∀ L ∈ allLines A B, interYCoord q < L.eval (interXCoord q) →
      ∀ x ∈ Set.Icc xL xR, L₁.eval x < L.eval x ∧ L₂.eval x < L.eval x) := by
  classical
  intro q c
  have hne : L₁ ≠ L₂ := fun h ↦ hs.ne (congrArg AffineLine2D.slope h)
  have hq : q ∈ allInters A B := mem_allInters_iff.mpr ⟨L₁, h₁, L₂, h₂, hne, rfl⟩
  set s := interXCoord q; set h := interYCoord q
  have hL₁_s : L₁.eval s = h := eval_interXCoord_of_mem_allInters hprep hq (Sym2.mem_mk_left _ _)
  have hL₂_s : L₂.eval s = h := eval_interXCoord_of_mem_allInters hprep hq (Sym2.mem_mk_right _ _)
  have hx_lt : xL < xR := hxL.trans hxR
  have hno_other : ∀ L ∈ allLines A B, L ∉ q → ∀ x ∈ Set.Icc xL xR,
      (L.eval s < h → L.eval x < L₁.eval x ∧ L.eval x < L₂.eval x) ∧
      (h < L.eval s → L₁.eval x < L.eval x ∧ L₂.eval x < L.eval x) := by
    intro L hL hLq x hx
    have hL₁ : L ≠ L₁ := fun e ↦ hLq (e ▸ Sym2.mem_mk_left _ _)
    have hL₂ : L ≠ L₂ := fun e ↦ hLq (e ▸ Sym2.mem_mk_right _ _)
    have hq₁ : s(L, L₁) ≠ q := fun e ↦ by
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hL₁ h1
      · exact hL₂ h1
    have hq₂ : s(L, L₂) ≠ q := fun e ↦ by
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hL₁ h1
      · exact hL₂ h1
    have hno₁ := honly _ (mem_allInters_iff.mpr ⟨L, hL, L₁, h₁, hL₁, rfl⟩) hq₁
    have hno₂ := honly _ (mem_allInters_iff.mpr ⟨L, hL, L₂, h₂, hL₂, rfl⟩) hq₂
    have hs_mem : s ∈ Set.Icc xL xR := ⟨hxL.le, hxR.le⟩
    have hivt : ∀ M, L ≠ M → interXCoord s(L, M) ∉ Set.Icc xL xR →
        (L.eval s < M.eval s → L.eval x < M.eval x) ∧
        (M.eval s < L.eval s → M.eval x < L.eval x) := fun M hMne hnoM ↦ by
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
      · rcases le_total s x with hsx | hxs
        · exact (eval_lt_iff_of_notMem_Icc hsx hMne
            (fun hm ↦ hnoM ⟨hs_mem.1.trans hm.1, hm.2.trans hx.2⟩)).mp hlt
        · exact (eval_lt_iff_of_notMem_Icc hxs hMne
            (fun hm ↦ hnoM ⟨hx.1.trans hm.1, hm.2.trans hs_mem.2⟩)).mpr hlt
      · have hnoM' : interXCoord s(M, L) ∉ Set.Icc xL xR := by rwa [Sym2.eq_swap]
        rcases le_total s x with hsx | hxs
        · exact (eval_lt_iff_of_notMem_Icc hsx hMne.symm
            (fun hm ↦ hnoM' ⟨hs_mem.1.trans hm.1, hm.2.trans hx.2⟩)).mp hgt
        · exact (eval_lt_iff_of_notMem_Icc hxs hMne.symm
            (fun hm ↦ hnoM' ⟨hx.1.trans hm.1, hm.2.trans hs_mem.2⟩)).mpr hgt
    have hi1 := hivt L₁ hL₁ hno₁; have hi2 := hivt L₂ hL₂ hno₂
    rw [hL₁_s] at hi1; rw [hL₂_s] at hi2
    exact ⟨fun hlt ↦ ⟨hi1.1 hlt, hi2.1 hlt⟩, fun hgt ↦ ⟨hi1.2 hgt, hi2.2 hgt⟩⟩
  have hfilt_eq : ∀ {x : ℝ} (hx : x ∈ Set.Icc xL xR) {M : AffineLine2D}
      (hM_eq : M = L₁ ∨ M = L₂) (hlt_other : ∀ L ∈ q, ¬ L.eval x < M.eval x),
      (@Finset.filter _ (fun L ↦ L.eval x < M.eval x) (Classical.decPred _) (allLines A B)) =
        linesBelow A B s h := by
    intro x hx M _ hlt_other
    ext L; simp only [Finset.mem_filter, mem_linesBelow_iff]
    refine and_congr_right fun hL ↦ ?_
    by_cases hLq : L ∈ q
    · exact ⟨fun hlt ↦ absurd hlt (hlt_other L hLq), fun hlt ↦ absurd hlt (by
        rcases Sym2.mem_iff.mp hLq with rfl | rfl <;> linarith [hL₁_s, hL₂_s])⟩
    · constructor
      · intro hlt
        rcases lt_or_gt_of_ne (eval_ne_interYCoord_of_notMem hprep hq hL hLq) with hok | hbad
        · exact hok
        · have hgt := (hno_other L hL hLq x hx).2 hbad
          rcases ‹M = L₁ ∨ M = L₂› with rfl | rfl <;> linarith
      · intro hlt
        have hlt_b := (hno_other L hL hLq x hx).1 hlt
        rcases ‹M = L₁ ∨ M = L₂› with rfl | rfl <;> linarith
  have hfilt_ins : ∀ {x : ℝ} (hx : x ∈ Set.Icc xL xR) {M P : AffineLine2D}
      (hM_eq : M = L₁ ∨ M = L₂) (hP : P ∈ q) (hPM : P.eval x < M.eval x)
      (hMM : ∀ L ∈ q, L ≠ P → ¬ L.eval x < M.eval x),
      (@Finset.filter _ (fun L ↦ L.eval x < M.eval x) (Classical.decPred _) (allLines A B)) =
        insert P (linesBelow A B s h) := by
    intro x hx M P hM_eq hP hPM hMM
    ext L; simp only [Finset.mem_filter, Finset.mem_insert, mem_linesBelow_iff]
    constructor
    · rintro ⟨hL, hlt⟩
      by_cases hLP : L = P
      · exact Or.inl hLP
      · refine Or.inr ⟨hL, ?_⟩
        have hLq : L ∉ q := fun hm ↦ hMM L hm hLP hlt
        rcases lt_or_gt_of_ne (eval_ne_interYCoord_of_notMem hprep hq hL hLq) with hok | hbad
        · exact hok
        · have hgt := (hno_other L hL hLq x hx).2 hbad
          rcases hM_eq with rfl | rfl <;> linarith
    · rintro (rfl | ⟨hL, hlt⟩)
      · exact ⟨mem_allLines_of_mem_allInters hq hP, hPM⟩
      · have hLq : L ∉ q := fun hm ↦ by
          rcases Sym2.mem_iff.mp hm with rfl | rfl <;> linarith [hL₁_s, hL₂_s]
        have hlt_b := (hno_other L hL hLq x hx).1 hlt
        rcases hM_eq with rfl | rfl <;> exact ⟨hL, by linarith⟩
  have hxL_lt : L₂.eval xL < L₁.eval xL := eval_lt_of_slope_lt_before hs hxL
  have hxR_lt : L₁.eval xR < L₂.eval xR := eval_lt_of_slope_lt_after hs hxR
  have hL₁_not : L₁ ∉ linesBelow A B s h := fun hm ↦ by
    rw [mem_linesBelow_iff, hL₁_s] at hm; exact lt_irrefl _ hm.2
  have hL₂_not : L₂ ∉ linesBelow A B s h := fun hm ↦ by
    rw [mem_linesBelow_iff, hL₂_s] at hm; exact lt_irrefl _ hm.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankAt_def, hfilt_eq ⟨le_rfl, hx_lt.le⟩ (Or.inr rfl) fun L hL hlt ↦ by
      rcases Sym2.mem_iff.mp hL with rfl | rfl <;> linarith]
  · rw [rankAt_def, hfilt_ins ⟨le_rfl, hx_lt.le⟩ (Or.inl rfl) (Sym2.mem_mk_right _ _) hxL_lt
      fun L hL hne' hlt ↦ by
        rcases Sym2.mem_iff.mp hL with rfl | rfl
        · exact lt_irrefl _ hlt
        · exact hne' rfl,
      Finset.card_insert_of_notMem hL₂_not]
  · rw [rankAt_def, hfilt_eq ⟨hx_lt.le, le_rfl⟩ (Or.inl rfl) fun L hL hlt ↦ by
      rcases Sym2.mem_iff.mp hL with rfl | rfl <;> linarith]
  · rw [rankAt_def, hfilt_ins ⟨hx_lt.le, le_rfl⟩ (Or.inr rfl) (Sym2.mem_mk_left _ _) hxR_lt
      fun L hL hne' hlt ↦ by
        rcases Sym2.mem_iff.mp hL with rfl | rfl
        · exact hne' rfl
        · exact lt_irrefl _ hlt,
      Finset.card_insert_of_notMem hL₁_not]
  · intro L hL hLq
    rw [rankAt_def, rankAt_def]; congr 1; ext M; simp only [Finset.mem_filter]
    refine and_congr_right fun hM ↦ ?_
    by_cases hML : M = L
    · subst hML; simp
    · have hqML : s(M, L) ≠ q := fun e ↦ by
        rcases Sym2.eq_iff.mp e with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hLq (Sym2.mem_mk_right _ _)
        · exact hLq (Sym2.mem_mk_left _ _)
      exact eval_lt_iff_of_notMem_Icc hx_lt.le hML
        (honly _ (mem_allInters_iff.mpr ⟨M, hM, L, hL, hML, rfl⟩) hqML)
  · intro L hL hlt x hx
    have hLq : L ∉ q := fun hm ↦ by
      rcases Sym2.mem_iff.mp hm with rfl | rfl <;> linarith [hL₁_s, hL₂_s]
    exact (hno_other L hL hLq x hx).1 hlt
  · intro L hL hgt x hx
    have hLq : L ∉ q := fun hm ↦ by
      rcases Sym2.mem_iff.mp hm with rfl | rfl <;> linarith [hL₁_s, hL₂_s]
    exact (hno_other L hL hLq x hx).2 hgt

/-- Sweep rule (`lem:sweep-rule`): let `q = s(L₁, L₂) ∈ allInters A B` with `L₁.slope < L₂.slope`,
and let `xL < interXCoord q < xR` isolate `q`. At level `k = interLevel A B q`, `L₁` enters
`lowestLines A B k`, `L₂` leaves `lowestLines A B k`, and all other lines keep their membership.
At any other level `k ≠ interLevel A B q`, `lowestLines A B k xL = lowestLines A B k xR`. -/
theorem sweep_rule {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) (hs : L₁.slope < L₂.slope)
    {xL xR : ℝ} (hxL : xL < interXCoord s(L₁, L₂)) (hxR : interXCoord s(L₁, L₂) < xR)
    (honly : ∀ q' ∈ allInters A B, q' ≠ s(L₁, L₂) → interXCoord q' ∉ Set.Icc xL xR) :
    let q := s(L₁, L₂)
    (∀ k : ℕ, k = interLevel A B q →
      L₁ ∉ lowestLines A B k xL ∧ L₁ ∈ lowestLines A B k xR ∧
      L₂ ∈ lowestLines A B k xL ∧ L₂ ∉ lowestLines A B k xR ∧
      ∀ L, L ∉ q → (L ∈ lowestLines A B k xL ↔ L ∈ lowestLines A B k xR)) ∧
    (∀ k : ℕ, k ≠ interLevel A B q →
      lowestLines A B k xL = lowestLines A B k xR) := by
  intro q
  obtain ⟨hr2L, hr1L, hr1R, hr2R, hrother, _, _⟩ :=
    rankAt_around_isolated hprep h₁ h₂ hs hxL hxR honly
  constructor
  · intro k hk; dsimp only [q] at hk; rw [hk, interLevel_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_lowestLines_iff, hr1L]; omega
    · rw [mem_lowestLines_iff, hr1R]; exact ⟨h₁, Nat.lt_succ_self _⟩
    · rw [mem_lowestLines_iff, hr2L]; exact ⟨h₂, Nat.lt_succ_self _⟩
    · rw [mem_lowestLines_iff, hr2R]; omega
    · intro L hLq
      rw [mem_lowestLines_iff, mem_lowestLines_iff]
      exact and_congr_right fun hL ↦ by rw [hrother L hL hLq]
  · intro k hk; dsimp only [q] at hk; rw [interLevel_def] at hk
    ext L; rw [mem_lowestLines_iff, mem_lowestLines_iff]
    refine and_congr_right fun hL ↦ ?_
    by_cases hL₁ : L = L₁
    · subst hL₁; rw [hr1L, hr1R]; omega
    · by_cases hL₂ : L = L₂
      · subst hL₂; rw [hr2L, hr2R]; omega
      · have hLq : L ∉ q := fun hm ↦ by rcases Sym2.mem_iff.mp hm with rfl | rfl <;> contradiction
        rw [hrother L hL hLq]

/-- Red-blue specialization of `sweep_rule`: at `s(r, b)` with `r ∈ redLines A, b ∈ blueLines B`,
`r` enters and `b` leaves at `interLevel A B s(r, b)`. -/
theorem sweep_rule_rb {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {r b : AffineLine2D}
    (hr : r ∈ redLines A) (hb : b ∈ blueLines B)
    {xL xR : ℝ} (hxL : xL < interXCoord s(r, b)) (hxR : interXCoord s(r, b) < xR)
    (honly : ∀ q' ∈ allInters A B, q' ≠ s(r, b) → interXCoord q' ∉ Set.Icc xL xR) :
    let k := interLevel A B s(r, b)
    r ∉ lowestLines A B k xL ∧ r ∈ lowestLines A B k xR ∧
    b ∈ lowestLines A B k xL ∧ b ∉ lowestLines A B k xR := by
  have h := (sweep_rule hprep (mem_allLines_iff.mpr (Or.inl hr))
    (mem_allLines_iff.mpr (Or.inr hb))
    ((red_slope_neg hprep hr).trans (blue_slope_pos hprep hb)) hxL hxR honly).1 _ rfl
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Heights strictly below `interYCoord q` place a line inside `L_k` right before and after
`q`. -/
theorem mem_lowestLines_around_of_eval_lt {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) (hs : L₁.slope < L₂.slope)
    {xL xR : ℝ} (hxL : xL < interXCoord s(L₁, L₂)) (hxR : interXCoord s(L₁, L₂) < xR)
    (honly : ∀ q' ∈ allInters A B, q' ≠ s(L₁, L₂) → interXCoord q' ∉ Set.Icc xL xR)
    {L : AffineLine2D} (hL : L ∈ allLines A B)
    (hlt : L.eval (interXCoord s(L₁, L₂)) < interYCoord s(L₁, L₂)) :
    let k := interLevel A B s(L₁, L₂)
    L ∈ lowestLines A B k xL ∧ L ∈ lowestLines A B k xR := by
  obtain ⟨hr2L, _, hr1R, _, _, hbelow, _⟩ := rankAt_around_isolated hprep h₁ h₂ hs hxL hxR honly
  have hx_lt := hxL.trans hxR
  rw [interLevel_def]
  exact ⟨mem_lowestLines_of_eval_le hL (by simp [mem_lowestLines_iff, h₂, hr2L])
      (hbelow L hL hlt xL ⟨le_rfl, hx_lt.le⟩).2.le,
    mem_lowestLines_of_eval_le hL (by simp [mem_lowestLines_iff, h₁, hr1R])
      (hbelow L hL hlt xR ⟨hx_lt.le, le_rfl⟩).1.le⟩

/-- Heights strictly above `interYCoord q` exclude a line from `L_k` right before and after
`q`. -/
theorem notMem_lowestLines_around_of_lt_eval {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {L₁ L₂ : AffineLine2D}
    (h₁ : L₁ ∈ allLines A B) (h₂ : L₂ ∈ allLines A B) (hs : L₁.slope < L₂.slope)
    {xL xR : ℝ} (hxL : xL < interXCoord s(L₁, L₂)) (hxR : interXCoord s(L₁, L₂) < xR)
    (honly : ∀ q' ∈ allInters A B, q' ≠ s(L₁, L₂) → interXCoord q' ∉ Set.Icc xL xR)
    {L : AffineLine2D} (hL : L ∈ allLines A B)
    (hgt : interYCoord s(L₁, L₂) < L.eval (interXCoord s(L₁, L₂))) :
    let k := interLevel A B s(L₁, L₂)
    L ∉ lowestLines A B k xL ∧ L ∉ lowestLines A B k xR := by
  obtain ⟨_, hr1L, _, hr2R, _, _, habove⟩ := rankAt_around_isolated hprep h₁ h₂ hs hxL hxR honly
  have hx_lt := hxL.trans hxR
  rw [interLevel_def]
  exact ⟨notMem_lowestLines_of_eval_le h₁ (by simp [mem_lowestLines_iff, hr1L])
      (habove L hL hgt xL ⟨le_rfl, hx_lt.le⟩).1.le,
    notMem_lowestLines_of_eval_le h₂ (by simp [mem_lowestLines_iff, hr2R])
      (habove L hL hgt xR ⟨hx_lt.le, le_rfl⟩).2.le⟩

/-- Every intersection `q ∈ allInters A B` admits an isolating closed interval `[xL, xR]`. -/
theorem exists_isolated_interval {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {q : Sym2 AffineLine2D} (hq : q ∈ allInters A B) :
    ∃ xL xR : ℝ, xL < interXCoord q ∧ interXCoord q < xR ∧
      ∀ q' ∈ allInters A B, q' ≠ q → interXCoord q' ∉ Set.Icc xL xR := by
  classical
  let s := interXCoord q
  let allDists : Finset ℝ :=
    insert 1 (((allInters A B).erase q).image fun q' ↦ |interXCoord q' - s|)
  have hne_dists : allDists.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ : ℝ := allDists.min' hne_dists
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff allDists hne_dists).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hr
      exact abs_pos.mpr (sub_ne_zero.mpr ((interXCoord_injOn hprep).ne
        (Finset.mem_erase.mp hq').2 hq (Finset.mem_erase.mp hq').1))
  refine ⟨s - δ / 2, s + δ / 2, by linarith, by linarith, fun q' hq' hne hmem ↦ ?_⟩
  have hle : δ ≤ |interXCoord q' - s| := Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hq'⟩)))
  have hlt : |interXCoord q' - s| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  linarith

/-- Given `s₁ < s₂`, there exist non-intersection coordinates `s₁ < xR < xL < s₂` with no
intersection of `allInters A B` in `(s₁, xR]` or `[xL, s₂)`. -/
theorem exists_inner_endpoints {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {s₁ s₂ : ℝ} (hlt : s₁ < s₂) :
    ∃ xR xL : ℝ, s₁ < xR ∧ xR < xL ∧ xL < s₂ ∧
      (∀ q ∈ allInters A B, interXCoord q ∉ Set.Ioc s₁ xR) ∧
      (∀ q ∈ allInters A B, interXCoord q ∉ Set.Ico xL s₂) := by
  classical
  let midQ := (allInters A B).filter fun q ↦ s₁ < interXCoord q ∧ interXCoord q < s₂
  let mid : Finset ℝ := midQ.image interXCoord
  by_cases hem : mid.Nonempty
  · let a := mid.min' hem; let b := mid.max' hem
    obtain ⟨qa, hqa, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hem)
    obtain ⟨qb, hqb, hb_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hem)
    have ha_b := ha_eq ▸ (Finset.mem_filter.mp hqa).2
    have hb_b := hb_eq ▸ (Finset.mem_filter.mp hqb).2
    have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem _ hem)
    refine ⟨(s₁ + a) / 2, (b + s₂) / 2, by linarith [ha_b.1], by linarith [ha_b.1, hab],
      by linarith [hb_b.2], ?_, ?_⟩
    · intro q hq hmem
      have hfil : q ∈ midQ := Finset.mem_filter.mpr ⟨hq, hmem.1, by linarith [hmem.2, ha_b.2]⟩
      have ha_le : a ≤ interXCoord q := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hfil)
      linarith [hmem.2, ha_b.1]
    · intro q hq hmem
      have hfil : q ∈ midQ := Finset.mem_filter.mpr ⟨hq, by linarith [hmem.1, hb_b.1], hmem.2⟩
      have hle_b : interXCoord q ≤ b := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hfil)
      linarith [hmem.1, hb_b.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hem
    refine ⟨s₁ + (s₂ - s₁) / 3, s₁ + 2 * (s₂ - s₁) / 3, by linarith, by linarith, by linarith,
      fun q hq hm ↦ ?_, fun q hq hm ↦ ?_⟩
    · have hfil : q ∈ midQ := Finset.mem_filter.mpr ⟨hq, hm.1, by linarith [hm.2]⟩
      have h : interXCoord q ∈ mid := Finset.mem_image_of_mem interXCoord hfil
      rw [hem] at h; exact Finset.notMem_empty _ h
    · have hfil : q ∈ midQ := Finset.mem_filter.mpr ⟨hq, by linarith [hm.1], hm.2⟩
      have h : interXCoord q ∈ mid := Finset.mem_image_of_mem interXCoord hfil
      rw [hem] at h; exact Finset.notMem_empty _ h

private lemma pick_first_inter_split {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {u v : ℝ} (huv : u < v)
    (huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ u ∧ interXCoord q ≠ v)
    (hne : ((allInters A B).filter fun q ↦ interXCoord q ∈ Set.Ioo u v).Nonempty) :
    ∃ q₀ ∈ allInters A B, ∃ m : ℝ, interXCoord q₀ ∈ Set.Ioo u m ∧ m < v ∧
      (∀ q ∈ allInters A B, q ≠ q₀ → interXCoord q ∉ Set.Icc u m) ∧
      ((allInters A B).filter fun q ↦ interXCoord q ∈ Set.Ioo m v).card <
        ((allInters A B).filter fun q ↦ interXCoord q ∈ Set.Ioo u v).card := by
  classical
  let Q := (allInters A B).filter fun q ↦ interXCoord q ∈ Set.Ioo u v
  let xs := Q.image interXCoord
  have hxs_ne : xs.Nonempty := hne.image interXCoord
  let s₀ := xs.min' hxs_ne
  obtain ⟨q₀, hq₀_Q, hq₀_x⟩ := Finset.mem_image.mp (Finset.min'_mem xs hxs_ne)
  have hq₀_all := (Finset.mem_filter.mp hq₀_Q).1
  have hs₀_ioo : s₀ ∈ Set.Ioo u v := by have h := (Finset.mem_filter.mp hq₀_Q).2; rwa [hq₀_x] at h
  let Q' := Q.erase q₀
  have hQ'_lt := Finset.card_erase_lt_of_mem hq₀_Q
  have hm_prop : ∃ m : ℝ, s₀ < m ∧ m < v ∧
      (∀ q ∈ allInters A B, q ≠ q₀ → interXCoord q ∉ Set.Icc u m) := by
    by_cases hQ' : Q' = ∅
    · refine ⟨(s₀ + v) / 2, by linarith [hs₀_ioo.2], by linarith [hs₀_ioo.2], fun q hq hne' hm ↦ ?_⟩
      rcases eq_or_lt_of_le hm.1 with rfl | h1
      · exact (huv_non q hq).1 rfl
      · have hmem : q ∈ Q' := Finset.mem_erase.mpr ⟨hne',
          Finset.mem_filter.mpr ⟨hq, h1, hm.2.trans_lt (by linarith [hs₀_ioo.2])⟩⟩
        rw [hQ'] at hmem; exact Finset.notMem_empty _ hmem
    · obtain ⟨q₁, hq₁⟩ := Finset.nonempty_iff_ne_empty.mpr hQ'
      let xs' := Q'.image interXCoord
      let s₁ := xs'.min' ⟨interXCoord q₁, Finset.mem_image_of_mem _ hq₁⟩
      obtain ⟨q₁', hq₁'_Q', hq₁'_x⟩ := Finset.mem_image.mp (Finset.min'_mem xs' _)
      have hq₁'_Q := (Finset.mem_erase.mp hq₁'_Q').2
      have hs₁_ioo : s₁ ∈ Set.Ioo u v := by
        have h := (Finset.mem_filter.mp hq₁'_Q).2; rwa [hq₁'_x] at h
      have hs₀_lt_s₁ : s₀ < s₁ := lt_of_le_of_ne
        (by dsimp only [s₀, s₁]
            have hle := Finset.min'_le xs (interXCoord q₁') (Finset.mem_image_of_mem _ hq₁'_Q)
            rwa [← hq₁'_x])
        (by dsimp only [s₀, s₁]; rw [← hq₀_x, ← hq₁'_x]
            exact (interXCoord_injOn hprep).ne hq₀_all (Finset.mem_filter.mp hq₁'_Q).1
              (Finset.mem_erase.mp hq₁'_Q').1.symm)
      refine ⟨(s₀ + s₁) / 2, by linarith, by linarith [hs₁_ioo.2], fun q hq hne' hm ↦ ?_⟩
      rcases eq_or_lt_of_le hm.1 with rfl | h1
      · exact (huv_non q hq).1 rfl
      · have hle : s₁ ≤ interXCoord q := Finset.min'_le _ _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr
            ⟨hq, h1, hm.2.trans_lt (by linarith [hs₁_ioo.2])⟩⟩))
        linarith [hm.2]
  obtain ⟨m, hm_gt, hm_lt, hm_only⟩ := hm_prop
  have hsub : (allInters A B).filter (fun q ↦ interXCoord q ∈ Set.Ioo m v) ⊆ Q' := fun q hq ↦ by
    obtain ⟨hq_all, hm1, hm2⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_erase.mpr ⟨fun heq ↦ by rw [heq, hq₀_x] at hm1; linarith,
      Finset.mem_filter.mpr ⟨hq_all, hs₀_ioo.1.trans (hm_gt.trans hm1), hm2⟩⟩
  exact ⟨q₀, hq₀_all, m, ⟨hq₀_x.symm ▸ hs₀_ioo.1, hq₀_x.symm ▸ hm_gt⟩, hm_lt, hm_only,
    (Finset.card_le_card hsub).trans_lt hQ'_lt⟩

private lemma exists_transition_between_aux {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) (L : AffineLine2D) :
    ∀ n : ℕ, ∀ u v : ℝ, u < v →
      (∀ q ∈ allInters A B, interXCoord q ≠ u ∧ interXCoord q ≠ v) →
      ((allInters A B).filter fun q ↦ interXCoord q ∈ Set.Ioo u v).card ≤ n →
      (L ∉ lowestLines A B k u ∧ L ∈ lowestLines A B k v →
        ∃ q ∈ allInters A B, interXCoord q ∈ Set.Ioo u v ∧ interLevel A B q = k ∧
          L ∈ q ∧ ∀ L' ∈ q, L' ≠ L → L.slope < L'.slope) ∧
      (L ∈ lowestLines A B k u ∧ L ∉ lowestLines A B k v →
        ∃ q ∈ allInters A B, interXCoord q ∈ Set.Ioo u v ∧ interLevel A B q = k ∧
          L ∈ q ∧ ∀ L' ∈ q, L' ≠ L → L'.slope < L.slope) := by
  classical
  intro n; induction n with
  | zero =>
    intro u v huv huv_non hcard
    have hempty := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hno : ∀ q ∈ allInters A B, interXCoord q ∉ Set.Icc u v := fun q hq hm ↦ by
      rcases eq_or_lt_of_le hm.1 with rfl | h1
      · exact (huv_non q hq).1 rfl
      · rcases eq_or_lt_of_le hm.2 with rfl | h2
        · exact (huv_non q hq).2 rfl
        · have hm' : q ∈ (allInters A B).filter fun q ↦ interXCoord q ∈ Set.Ioo u v :=
            Finset.mem_filter.mpr ⟨hq, h1, h2⟩
          rw [hempty] at hm'; exact Finset.notMem_empty _ hm'
    have heq := lowestLines_eq_of_no_inters_Icc (A := A) (B := B) k huv.le hno
    exact ⟨fun ⟨h1, h2⟩ ↦ absurd h2 (heq ▸ h1), fun ⟨h1, h2⟩ ↦ absurd (heq ▸ h1) h2⟩
  | succ n ih =>
    intro u v huv huv_non hcard
    by_cases hem : ((allInters A B).filter fun q ↦ interXCoord q ∈ Set.Ioo u v).Nonempty
    · obtain ⟨q₀, hq₀_all, m, hq₀_ioo, hm_lt, hm_only, hcard_lt⟩ :=
        pick_first_inter_split hprep huv huv_non hem
      have hum := hq₀_ioo.1.trans hq₀_ioo.2
      have hm_non : ∀ q ∈ allInters A B, interXCoord q ≠ m := fun q hq heq ↦ by
        by_cases hqq : q = q₀
        · subst hqq; rw [heq] at hq₀_ioo; exact lt_irrefl _ hq₀_ioo.2
        · exact hm_only q hq hqq (by rw [heq]; exact ⟨hum.le, le_rfl⟩)
      have ih_mv := ih m v hm_lt (fun q hq ↦ ⟨hm_non q hq, (huv_non q hq).2⟩)
        (Nat.le_of_lt_succ (hcard_lt.trans_le hcard))
      obtain ⟨L₁, h₁, L₂, h₂, h12, hq₀_eq⟩ := mem_allInters_iff.mp hq₀_all
      have hsw : ∃ A₁ A₂ : AffineLine2D, A₁ ∈ allLines A B ∧ A₂ ∈ allLines A B ∧
          A₁.slope < A₂.slope ∧ q₀ = s(A₁, A₂) := by
        rcases lt_or_gt_of_ne (slope_ne_of_ne hprep h₁ h₂ h12) with hlt | hgt
        · exact ⟨L₁, L₂, h₁, h₂, hlt, hq₀_eq⟩
        · exact ⟨L₂, L₁, h₂, h₁, hgt, hq₀_eq.trans Sym2.eq_swap⟩
      obtain ⟨A₁, A₂, hA₁, hA₂, hAslope, hAq⟩ := hsw
      have hsweep := sweep_rule hprep hA₁ hA₂ hAslope
        (hAq ▸ hq₀_ioo.1) (hAq ▸ hq₀_ioo.2) (fun q' hq' hqne ↦ hm_only q' hq' (hAq ▸ hqne))
      constructor
      · rintro ⟨hLu, hLv⟩
        by_cases hLm : L ∈ lowestLines A B k m
        · by_cases hk_eq : k = interLevel A B s(A₁, A₂)
          · have hk_sw := hsweep.1 k hk_eq
            have hLA₁ : L = A₁ := by
              by_contra hne1; by_cases hLA₂ : L = A₂
              · subst hLA₂; exact hk_sw.2.2.2.1 hLm
              · exact hLu ((hk_sw.2.2.2.2 L fun hm ↦ by
                  rcases Sym2.mem_iff.mp hm with rfl | rfl <;> contradiction).mpr hLm)
            subst hLA₁
            refine ⟨q₀, hq₀_all, ⟨hq₀_ioo.1, hq₀_ioo.2.trans hm_lt⟩, hAq ▸ hk_eq.symm,
              hAq ▸ Sym2.mem_mk_left _ _, fun L' hL' hne' ↦ ?_⟩
            rw [hAq] at hL'; rcases Sym2.mem_iff.mp hL' with rfl | rfl
            · exact absurd rfl hne'
            · exact hAslope
          · exact absurd ((hsweep.2 k hk_eq).symm ▸ hLm) hLu
        · obtain ⟨q, hq, hqx, hk, hLq, hslope⟩ := ih_mv.1 ⟨hLm, hLv⟩
          exact ⟨q, hq, ⟨hum.trans hqx.1, hqx.2⟩, hk, hLq, hslope⟩
      · rintro ⟨hLu, hLv⟩
        by_cases hLm : L ∈ lowestLines A B k m
        · obtain ⟨q, hq, hqx, hk, hLq, hslope⟩ := ih_mv.2 ⟨hLm, hLv⟩
          exact ⟨q, hq, ⟨hum.trans hqx.1, hqx.2⟩, hk, hLq, hslope⟩
        · by_cases hk_eq : k = interLevel A B s(A₁, A₂)
          · have hk_sw := hsweep.1 k hk_eq
            have hLA₂ : L = A₂ := by
              by_contra hne2; by_cases hLA₁ : L = A₁
              · subst hLA₁; exact hk_sw.1 hLu
              · exact hLm ((hk_sw.2.2.2.2 L fun hm ↦ by
                  rcases Sym2.mem_iff.mp hm with rfl | rfl <;> contradiction).mp hLu)
            subst hLA₂
            refine ⟨q₀, hq₀_all, ⟨hq₀_ioo.1, hq₀_ioo.2.trans hm_lt⟩, hAq ▸ hk_eq.symm,
              hAq ▸ Sym2.mem_mk_right _ _, fun L' hL' hne' ↦ ?_⟩
            rw [hAq] at hL'; rcases Sym2.mem_iff.mp hL' with rfl | rfl
            · exact hAslope
            · exact absurd rfl hne'
          · exact absurd ((hsweep.2 k hk_eq) ▸ hLu) hLm
    · rw [Finset.not_nonempty_iff_eq_empty] at hem
      exact ih u v huv huv_non (by rw [hem, Finset.card_empty]; exact Nat.zero_le _)

/-- Entrance transition lemma: if `u < v` are non-intersection coordinates and `L` enters
`lowestLines A B k` between `u` and `v`, then there is an intersection `q` in `(u, v)` of level
`k` at which `L` enters `lowestLines A B k`. -/
theorem exists_entrance_between {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) {L : AffineLine2D} {u v : ℝ} (huv : u < v)
    (huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ u ∧ interXCoord q ≠ v)
    (hLu : L ∉ lowestLines A B k u) (hLv : L ∈ lowestLines A B k v) :
    ∃ q ∈ allInters A B, interXCoord q ∈ Set.Ioo u v ∧ interLevel A B q = k ∧
      L ∈ q ∧ ∀ L' ∈ q, L' ≠ L → L.slope < L'.slope :=
  (exists_transition_between_aux hprep k L _ u v huv huv_non le_rfl).1 ⟨hLu, hLv⟩

/-- Exit transition lemma: if `u < v` are non-intersection coordinates and `L` leaves
`lowestLines A B k` between `u` and `v`, then there is an intersection `q` in `(u, v)` of level
`k` at which `L` leaves `lowestLines A B k`. -/
theorem exists_exit_between {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) {L : AffineLine2D} {u v : ℝ} (huv : u < v)
    (huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ u ∧ interXCoord q ≠ v)
    (hLu : L ∈ lowestLines A B k u) (hLv : L ∉ lowestLines A B k v) :
    ∃ q ∈ allInters A B, interXCoord q ∈ Set.Ioo u v ∧ interLevel A B q = k ∧
      L ∈ q ∧ ∀ L' ∈ q, L' ≠ L → L'.slope < L.slope :=
  (exists_transition_between_aux hprep k L _ u v huv huv_non le_rfl).2 ⟨hLu, hLv⟩

end LevelsAndSweep

/-! ### 4. Defective Same-Color Intersections and Correspondence (`lem:defect-correspondence`) -/

section DefectiveIntersections

/-- A same-color intersection is **defective** if opposite-color lines lie strictly both above
and below it at its horizontal coordinate. -/
def IsDefectiveInter (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (q : Sym2 AffineLine2D) : Prop :=
  (q ∈ rrInters A ∧
    (∃ b₁ ∈ blueLines B, b₁.eval (interXCoord q) < interYCoord q) ∧
    (∃ b₂ ∈ blueLines B, interYCoord q < b₂.eval (interXCoord q))) ∨
  (q ∈ bbInters B ∧
    (∃ r₁ ∈ redLines A, r₁.eval (interXCoord q) < interYCoord q) ∧
    (∃ r₂ ∈ redLines A, interYCoord q < r₂.eval (interXCoord q)))

/-- Definitional unfolding of `IsDefectiveInter`. -/
theorem isDefectiveInter_def (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (q : Sym2 AffineLine2D) :
    IsDefectiveInter A B q ↔
      (q ∈ rrInters A ∧
        (∃ b₁ ∈ blueLines B, b₁.eval (interXCoord q) < interYCoord q) ∧
        (∃ b₂ ∈ blueLines B, interYCoord q < b₂.eval (interXCoord q))) ∨
      (q ∈ bbInters B ∧
        (∃ r₁ ∈ redLines A, r₁.eval (interXCoord q) < interYCoord q) ∧
        (∃ r₂ ∈ redLines A, interYCoord q < r₂.eval (interXCoord q))) := by rfl

/-- Characterization of `IsDefectiveInter`. -/
@[simp, grind =]
theorem isDefectiveInter_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {q : Sym2 AffineLine2D} :
    IsDefectiveInter A B q ↔
      (q ∈ rrInters A ∧
        (∃ b₁ ∈ blueLines B, b₁.eval (interXCoord q) < interYCoord q) ∧
        (∃ b₂ ∈ blueLines B, interYCoord q < b₂.eval (interXCoord q))) ∨
      (q ∈ bbInters B ∧
        (∃ r₁ ∈ redLines A, r₁.eval (interXCoord q) < interYCoord q) ∧
        (∃ r₂ ∈ redLines A, interYCoord q < r₂.eval (interXCoord q))) := Iff.rfl

/-- The finite set of defective same-color intersections at level `k`. -/
noncomputable def defectiveInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Finset (Sym2 AffineLine2D) :=
  @Finset.filter _ (fun q ↦ IsDefectiveInter A B q ∧ interLevel A B q = k) (Classical.decPred _)
    (allInters A B)

/-- Definitional unfolding of `defectiveInters`. -/
theorem defectiveInters_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    defectiveInters A B k =
      @Finset.filter _ (fun q ↦ IsDefectiveInter A B q ∧ interLevel A B q = k)
        (Classical.decPred _) (allInters A B) := by rfl

/-- Membership characterization of `defectiveInters`. -/
@[simp, grind =]
theorem mem_defectiveInters_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Sym2 AffineLine2D} :
    q ∈ defectiveInters A B k ↔
      q ∈ allInters A B ∧ IsDefectiveInter A B q ∧ interLevel A B q = k := by
  rw [defectiveInters_def]; simp only [Finset.mem_filter]

/-- The count `T_k` of defective same-color intersections of level `k`. -/
noncomputable def defectCount (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : ℕ :=
  (defectiveInters A B k).card

/-- Definitional unfolding of `defectCount`. -/
theorem defectCount_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    defectCount A B k = (defectiveInters A B k).card := by rfl

private lemma opposite_sides_iff_dual_above_below {Y : Finset (EuclideanSpace ℝ (Fin 2))}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hs_ne : p₁ 0 ≠ p₂ 0) :
    let s := interXCoord s(AffineLine2D.dualLine p₁, AffineLine2D.dualLine p₂)
    let h := interYCoord s(AffineLine2D.dualLine p₁, AffineLine2D.dualLine p₂)
    ((∃ L₁ ∈ (@Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine Y), L₁.eval s < h) ∧
      (∃ L₂ ∈ (@Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine Y), h < L₂.eval s)) ↔
      ∃ y₁ ∈ Y, ∃ y₂ ∈ Y,
        stdPlaneOrientation.areaForm (p₂ -ᵥ p₁) (y₁ -ᵥ p₁) *
          stdPlaneOrientation.areaForm (p₂ -ᵥ p₁) (y₂ -ᵥ p₁) < 0 := by
  classical
  intro s h
  have hpos : 0 < (p₁ 0 - p₂ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne)
  constructor
  · rintro ⟨⟨L₁, hL₁, hlt₁⟩, ⟨L₂, hL₂, hgt₂⟩⟩
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hL₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hL₂
    refine ⟨y₁, hy₁, y₂, hy₂, ?_⟩
    rw [eq_side (z := y₁) hs_ne, eq_side (z := y₂) hs_ne]
    linarith [mul_neg_of_pos_of_neg hpos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hlt₁) (sub_pos.mpr hgt₂))]
  · rintro ⟨y₁, hy₁, y₂, hy₂, hneg⟩
    rw [eq_side (z := y₁) hs_ne, eq_side (z := y₂) hs_ne] at hneg
    have hprod : ((AffineLine2D.dualLine y₁).eval s - h) *
        ((AffineLine2D.dualLine y₂).eval s - h) < 0 := by
      have heq : (p₁ 0 - p₂ 0) * ((AffineLine2D.dualLine y₁).eval s - h) *
          ((p₁ 0 - p₂ 0) * ((AffineLine2D.dualLine y₂).eval s - h)) = (p₁ 0 - p₂ 0) ^ 2 *
          (((AffineLine2D.dualLine y₁).eval s - h) * ((AffineLine2D.dualLine y₂).eval s - h)) := by
        ring
      rw [heq] at hneg
      exact (mul_neg_iff.mp hneg).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hpos.not_gt)
    rcases mul_neg_iff.mp hprod with ⟨hy1_pos, hy2_neg⟩ | ⟨hy1_neg, hy2_pos⟩
    · exact ⟨⟨_, Finset.mem_image.mpr ⟨y₂, hy₂, rfl⟩, sub_neg.mp hy2_neg⟩,
        ⟨_, Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩, sub_pos.mp hy1_pos⟩⟩
    · exact ⟨⟨_, Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩, sub_neg.mp hy1_neg⟩,
        ⟨_, Finset.mem_image.mpr ⟨y₂, hy₂, rfl⟩, sub_pos.mp hy2_pos⟩⟩

/-- Defect correspondence for pairs in `A` (`lem:defect-correspondence`). -/
theorem defect_correspondence_red {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) :
    IsDefectiveInter A B s(AffineLine2D.dualLine a₁, AffineLine2D.dualLine a₂) ↔
      EuclideanGeometry.lineMeetsConvexHull a₁ a₂ B := by
  rw [sideTest_convexHull hprep.generalPosition (Finset.mem_union_left B ha₁)
    (Finset.mem_union_left B ha₂) hne Finset.subset_union_right
    (Finset.disjoint_left.mp hprep.disjoint ha₁) (Finset.disjoint_left.mp hprep.disjoint ha₂)]
  have hs_ne : a₁ 0 ≠ a₂ 0 := fun h ↦ hne (hprep.distinct_fst a₁ (Finset.mem_union_left B ha₁)
    a₂ (Finset.mem_union_left B ha₂) h)
  have hq_rr : s(AffineLine2D.dualLine a₁, AffineLine2D.dualLine a₂) ∈ rrInters A :=
    mem_rrInters_iff.mpr ⟨_, mem_redLines_iff.mpr ⟨a₁, ha₁, rfl⟩,
      _, mem_redLines_iff.mpr ⟨a₂, ha₂, rfl⟩, dualLine_injective.ne hne, rfl⟩
  have hq_not_bb : s(AffineLine2D.dualLine a₁, AffineLine2D.dualLine a₂) ∉ bbInters B :=
    Finset.disjoint_left.mp (disjoint_rrInters_bbInters hprep) hq_rr
  rw [isDefectiveInter_iff]
  simp only [hq_rr, hq_not_bb, true_and, false_and, or_false, blueLines_def]
  exact opposite_sides_iff_dual_above_below hs_ne

/-- Defect correspondence for pairs in `B` (`lem:defect-correspondence`). -/
theorem defect_correspondence_blue {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hne : b₁ ≠ b₂) :
    IsDefectiveInter A B s(AffineLine2D.dualLine b₁, AffineLine2D.dualLine b₂) ↔
      EuclideanGeometry.lineMeetsConvexHull b₁ b₂ A := by
  rw [sideTest_convexHull hprep.generalPosition (Finset.mem_union_right A hb₁)
    (Finset.mem_union_right A hb₂) hne Finset.subset_union_left
    (Finset.disjoint_right.mp hprep.disjoint hb₁) (Finset.disjoint_right.mp hprep.disjoint hb₂)]
  have hs_ne : b₁ 0 ≠ b₂ 0 := fun h ↦ hne (hprep.distinct_fst b₁ (Finset.mem_union_right A hb₁)
    b₂ (Finset.mem_union_right A hb₂) h)
  have hq_bb : s(AffineLine2D.dualLine b₁, AffineLine2D.dualLine b₂) ∈ bbInters B :=
    mem_bbInters_iff.mpr ⟨_, mem_blueLines_iff.mpr ⟨b₁, hb₁, rfl⟩,
      _, mem_blueLines_iff.mpr ⟨b₂, hb₂, rfl⟩, dualLine_injective.ne hne, rfl⟩
  have hq_not_rr : s(AffineLine2D.dualLine b₁, AffineLine2D.dualLine b₂) ∉ rrInters A :=
    Finset.disjoint_right.mp (disjoint_rrInters_bbInters hprep) hq_bb
  rw [isDefectiveInter_iff]
  simp only [hq_bb, hq_not_rr, true_and, false_and, false_or, redLines_def]
  exact opposite_sides_iff_dual_above_below hs_ne

private noncomputable def pairOfSym2 (q : Sym2 AffineLine2D) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact Sym2.lift ⟨fun L₁ L₂ ↦ {L₁.dualPoint, L₂.dualPoint},
    fun L₁ L₂ ↦ Finset.pair_comm L₁.dualPoint L₂.dualPoint⟩ q

private lemma card_defective_half {X Y : Finset (EuclideanSpace ℝ (Fin 2))}
    (inters : Finset (Sym2 AffineLine2D))
    (hinters : ∀ q, q ∈ inters ↔
      ∃ L₁ ∈ (@Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine X),
      ∃ L₂ ∈ (@Finset.image _ _ (Classical.decEq _) AffineLine2D.dualLine X),
        L₁ ≠ L₂ ∧ q = s(L₁, L₂))
    (P : Sym2 AffineLine2D → Prop)
    (hP : ∀ p₁ ∈ X, ∀ p₂ ∈ X, p₁ ≠ p₂ →
      (P s(AffineLine2D.dualLine p₁, AffineLine2D.dualLine p₂) ↔
        EuclideanGeometry.lineMeetsConvexHull p₁ p₂ Y)) :
    (@Finset.filter _ P (Classical.decPred _) inters).card =
      (@Finset.filter _ (fun s ↦ ∃ p₁ p₂, s = {p₁, p₂} ∧
        EuclideanGeometry.lineMeetsConvexHull p₁ p₂ Y) (Classical.decPred _)
        (X.powersetCard 2)).card := by
  classical
  refine Finset.card_bij (fun q _ ↦ pairOfSym2 q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨L₁, hL₁, L₂, hL₂, hne, rfl⟩ := (hinters q).mp (Finset.mem_filter.mp hq).1
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hL₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hL₂
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (h ▸ rfl)
    have hpair : pairOfSym2 s(AffineLine2D.dualLine p₁, AffineLine2D.dualLine p₂) = {p₁, p₂} := by
      ext z; simp [pairOfSym2]
    rw [hpair, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun z hz ↦ ?_, Finset.card_pair hp_ne⟩,
      p₁, p₂, rfl, (hP p₁ hp₁ p₂ hp₂ hp_ne).mp (Finset.mem_filter.mp hq).2⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hp₁
    · rw [Finset.mem_singleton.mp hz']; exact hp₂
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨L₁, _, L₂, _, h12, rfl⟩ := (hinters q₁).mp (Finset.mem_filter.mp hq₁).1
    obtain ⟨L₃, _, L₄, _, _, rfl⟩ := (hinters q₂).mp (Finset.mem_filter.mp hq₂).1
    have h1_mem : L₁.dualPoint ∈ pairOfSym2 s(L₃, L₄) := heq ▸ by simp [pairOfSym2]
    have h2_mem : L₂.dualPoint ∈ pairOfSym2 s(L₃, L₄) := heq ▸ by simp [pairOfSym2]
    simp only [pairOfSym2, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
    have hp12 : L₁.dualPoint ≠ L₂.dualPoint := dualPoint_injective.ne h12
    rcases h1_mem with h13 | h14
    · rcases h2_mem with h23 | h24
      · exact absurd (h13.trans h23.symm) hp12
      · rw [dualPoint_injective h13, dualPoint_injective h24]
    · rcases h2_mem with h23 | h24
      · rw [dualPoint_injective h14, dualPoint_injective h23, Sym2.eq_swap]
      · exact absurd (h14.trans h24.symm) hp12
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsX, hscard⟩, p₁, p₂, rfl, hline⟩ := hs
    have hp_ne : p₁ ≠ p₂ := fun h ↦ by subst h; simp at hscard
    have hp₁ := hsX (Finset.mem_insert_self _ _)
    have hp₂ := hsX (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨s(AffineLine2D.dualLine p₁, AffineLine2D.dualLine p₂),
      Finset.mem_filter.mpr ⟨(hinters _).mpr ⟨_, Finset.mem_image.mpr ⟨p₁, hp₁, rfl⟩,
        _, Finset.mem_image.mpr ⟨p₂, hp₂, rfl⟩, dualLine_injective.ne hp_ne, rfl⟩,
        (hP p₁ hp₁ p₂ hp₂ hp_ne).mpr hline⟩, ?_⟩
    ext z; simp [pairOfSym2]

/-- Total defect identity (`eq:sumT`): `∑ k ∈ Finset.Icc 1 (2 * m - 1), defectCount A B k =
avoidanceDefect A B`. -/
theorem sum_defectCount {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {m : ℕ} (hm : 1 ≤ m)
    (hA : A.card = m) (hB : B.card = m) :
    ∑ k ∈ Finset.Icc 1 (2 * m - 1), defectCount A B k =
      EuclideanGeometry.avoidanceDefect A B := by
  classical
  let allDef := (allInters A B).filter (fun q ↦ IsDefectiveInter A B q)
  have hsum : ∑ k ∈ Finset.Icc 1 (2 * m - 1), defectCount A B k = allDef.card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := allDef)
      (f := interLevel A B) (t := Finset.Icc 1 (2 * m - 1)) fun q hq ↦
      interLevel_mem_Icc hprep hm hA hB (Finset.mem_filter.mp hq).1
    rw [hcard]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [defectCount_def]; congr 1; ext q
    simp only [Finset.mem_filter, allDef, mem_defectiveInters_iff]; tauto
  rw [hsum, EuclideanGeometry.avoidanceDefect_def]
  let defRed := (rrInters A).filter (fun q ↦ IsDefectiveInter A B q)
  let defBlue := (bbInters B).filter (fun q ↦ IsDefectiveInter A B q)
  have hsplit : allDef = defRed ∪ defBlue := by
    ext q; simp only [allDef, defRed, defBlue, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨_, hdef⟩; rcases hdef with hrr | hbb
      · exact Or.inl ⟨hrr.1, Or.inl hrr⟩
      · exact Or.inr ⟨hbb.1, Or.inr hbb⟩
    · rintro (⟨hrr, hdef⟩ | ⟨hbb, hdef⟩)
      · exact ⟨rrInters_subset_allInters A B hrr, hdef⟩
      · exact ⟨bbInters_subset_allInters A B hbb, hdef⟩
  have hdisj : Disjoint defRed defBlue :=
    Finset.disjoint_left.mpr fun q h1 h2 ↦
      Finset.disjoint_left.mp (disjoint_rrInters_bbInters hprep)
        (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · exact card_defective_half (rrInters A) (fun q ↦ by simp only [mem_rrInters_iff, redLines_def])
      (IsDefectiveInter A B) (fun a₁ ha₁ a₂ ha₂ hne ↦ defect_correspondence_red hprep ha₁ ha₂ hne)
  · exact card_defective_half (bbInters B) (fun q ↦ by simp only [mem_bbInters_iff, blueLines_def])
      (IsDefectiveInter A B)
      (fun b₁ hb₁ b₂ hb₂ hne ↦ defect_correspondence_blue hprep hb₁ hb₂ hne)

end DefectiveIntersections

end Papers.arxiv_2609_29449

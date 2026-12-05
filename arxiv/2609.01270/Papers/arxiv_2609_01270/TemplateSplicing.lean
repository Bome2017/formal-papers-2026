module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikihiro Fujiwara, "Farey Structure in
   Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge",
   arXiv:2609.01270, https://arxiv.org/abs/2609.01270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01270.BoundaryTemplates
public import Papers.arxiv_2609_01270.MediantSplicing
public import TauCeti.Geometry.Polygon.Simple
public import PaperLib.Geometry.Polygon.Basic

/-!
# Mediant Splicing for Boundary Templates and Table 1 Variants

This module formalizes the boundary-template lifting of fan-twist mediant splicing
(`\label{thm:separation}` Part (2)), its specialization to all seven Modulo Krinkle variant
templates of Table 1, edge-length and equilaterality properties of
closed boundary polygons and prototiles, and the $k = 2$ central symmetry, area positivity, and
simplicity analysis of Remark 6.2 from Section 6
of Mikihiro Fujiwara, *Farey Structure in Modulo Krinkle Tilings: Mediant Splicing and Generation
of Prototiles from a Single Edge* (`arXiv:2609.01270`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_01270.fanTwistLeftEdges_eq_unitVec_zero_cons_tail`,
  `Papers.arxiv_2609_01270.fanTwistCoreSplice_eq_unitVec_zero_cons_tail`,
  `Papers.arxiv_2609_01270.tail_coreEdges_mediant_eq_tail_fanTwistCoreEdges`:
  initial-edge invariance and tail compatibility of fan-twist core splicing.
- `Papers.arxiv_2609_01270.BoundaryTemplate.spliceCoreEdges`,
  `Papers.arxiv_2609_01270.BoundaryTemplate.spliceEdges`,
  `Papers.arxiv_2609_01270.BoundaryTemplate.splicePath`,
  `Papers.arxiv_2609_01270.BoundaryTemplate.norm_mem_spliceEdges`,
  `Papers.arxiv_2609_01270.mediant_decVec_invariant`:
  template fan-twist splicing, unit-length preservation, and decoration-edge invariance.
- `Papers.arxiv_2609_01270.BoundaryTemplate.spliceEdges_eq_evalEdges`,
  `Papers.arxiv_2609_01270.BoundaryTemplate.splicePath_eq_evalPath`,
  `Papers.arxiv_2609_01270.separation_decoration_attachment`,
  `Papers.arxiv_2609_01270.Table1Variant.spliceEdges_eq_evalEdges`,
  `Papers.arxiv_2609_01270.Table1Variant.splicePath_eq_evalPath`,
  `Papers.arxiv_2609_01270.Table1Variant.separation_decoration_attachment`,
  `Papers.arxiv_2609_01270.Table1Variant.original_splicePath_eq_fanTwistSplicePath`:
  Theorem 6.1 Part (2) for arbitrary closed template pairs and all seven Table 1 rows.
- `Papers.arxiv_2609_01270.closedBoundaryPolygon_edgeVec`,
  `Papers.arxiv_2609_01270.closedBoundaryPolygon_edgeLength`,
  `Papers.arxiv_2609_01270.prototilePolygon_length`,
  `Papers.arxiv_2609_01270.prototilePolygon_edgeLength`,
  `Papers.arxiv_2609_01270.prototilePolygon_isEquilateral`:
  edge vectors, unit edge lengths, and equilaterality of closed boundary polygons and prototiles.
- `Papers.arxiv_2609_01270.constantAreaTemplate_one_two_centrallySymmetric`,
  `Papers.arxiv_2609_01270.signedArea_constantAreaTemplate_pos`,
  `Papers.arxiv_2609_01270.not_isSimple_constantAreaTemplate_two`,
  `Papers.arxiv_2609_01270.not_isSimple_constantAreaTemplate_three_one_two`,
  `Papers.arxiv_2609_01270.isSimple_constantAreaTemplate_one_two`:
  central symmetry, positive signed area for $t \ge 3$, degeneracy at $t = 2$ and
  $(t, m, k) = (3, 1, 2)$, and simplicity for $t \ge 4$ of the $k = 2$ constant-area hexagon.

## Source correspondence

- `main.tex`, `\label{sec:prelim}` (lines 176--186):
  `closedBoundaryPolygon_edgeVec`, `closedBoundaryPolygon_edgeLength`, `prototilePolygon_length`,
  `prototilePolygon_edgeLength`, `prototilePolygon_isEquilateral`.
- `main.tex`, `\label{thm:separation}`
  Part (2) (lines 501--585): `BoundaryTemplate.spliceCoreEdges`, `BoundaryTemplate.spliceEdges`,
  `BoundaryTemplate.splicePath`, `separation_decoration_attachment`, and `Table1Variant.*`.
- `main.tex`, `\label{rem:alphabet}` (lines 595--621):
  `constantAreaTemplate_one_two_centrallySymmetric`, `signedArea_constantAreaTemplate_pos`,
  `not_isSimple_constantAreaTemplate_two`, `not_isSimple_constantAreaTemplate_three_one_two`,
  `isSimple_constantAreaTemplate_one_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_01270

open EuclideanGeometry
open scoped EuclideanGeometry

/-! ### Tail Compatibility of Fan-Twist Core Splicing -/

/-- If `edges₁` begins with `unitVec 0`, then `fanTwistLeftEdges t k₁ k₂ edges₁` also begins
with `unitVec 0` (since the initial edge undergoes zero rotation). -/
theorem fanTwistLeftEdges_eq_unitVec_zero_cons_tail (t k₁ k₂ : ℕ)
    {edges₁ : List (EuclideanSpace ℝ (Fin 2))} (h1 : edges₁ = unitVec 0 :: edges₁.tail) :
    fanTwistLeftEdges t k₁ k₂ edges₁ =
      unitVec 0 :: (fanTwistLeftEdges t k₁ k₂ edges₁).tail := by
  have hlen : 0 < edges₁.length := by rw [h1]; simp
  have h0 : edges₁[0] = unitVec 0 := by
    have hopt := congr_arg (fun l ↦ l[0]?) h1
    simpa [List.getElem?_eq_getElem hlen] using hopt
  rcases hft : fanTwistLeftEdges t k₁ k₂ edges₁ with _ | ⟨x, xs⟩
  · have hnil : (fanTwistLeftEdges t k₁ k₂ edges₁).length = 0 := by rw [hft]; rfl
    rw [length_fanTwistLeftEdges] at hnil; omega
  · have hx : x = unitVec 0 := by
      have hidx : (fanTwistLeftEdges t k₁ k₂ edges₁)[0]'(by
          rw [length_fanTwistLeftEdges]; exact hlen) = x := by simp [hft]
      rw [getElem_fanTwistLeftEdges _ _ _ _ hlen, h0, Nat.cast_zero, zero_mul,
        planeRot_unitVec, add_zero] at hidx
      exact hidx.symm
    rw [hx, List.tail_cons]

/-- If `edges₁` begins with `unitVec 0`, then `fanTwistCoreSplice t k₁ k₂ edges₁ edges₂` also
begins with `unitVec 0`. -/
theorem fanTwistCoreSplice_eq_unitVec_zero_cons_tail (t k₁ k₂ : ℕ)
    {edges₁ edges₂ : List (EuclideanSpace ℝ (Fin 2))}
    (h1 : edges₁ = unitVec 0 :: edges₁.tail) :
    fanTwistCoreSplice t k₁ k₂ edges₁ edges₂ =
      unitVec 0 :: (fanTwistCoreSplice t k₁ k₂ edges₁ edges₂).tail := by
  have hL := fanTwistLeftEdges_eq_unitVec_zero_cons_tail t k₁ k₂ h1
  rw [fanTwistCoreSplice_def]
  conv_lhs => rw [hL, List.cons_append]
  conv_rhs => rw [hL, List.cons_append, List.tail_cons]

/-- Explicit tail formula for `fanTwistCoreSplice` when `edges₁` begins with `unitVec 0`. -/
theorem tail_fanTwistCoreSplice (t k₁ k₂ : ℕ)
    {edges₁ edges₂ : List (EuclideanSpace ℝ (Fin 2))}
    (h1 : edges₁ = unitVec 0 :: edges₁.tail) :
    (fanTwistCoreSplice t k₁ k₂ edges₁ edges₂).tail =
      (fanTwistLeftEdges t k₁ k₂ edges₁).tail ++ fanTwistRightEdges t k₁ k₂ edges₂ := by
  conv_lhs =>
    rw [fanTwistCoreSplice_def, fanTwistLeftEdges_eq_unitVec_zero_cons_tail t k₁ k₂ h1,
      List.cons_append, List.tail_cons]

/-- For $k \ge 1$, `coreEdges t m k` begins with `unitVec 0`. -/
theorem coreEdges_eq_unitVec_zero_cons_tail {t m k : ℕ} (hk : 1 ≤ k) :
    coreEdges t m k = unitVec 0 :: (coreEdges t m k).tail := by
  simpa [decVec_zero] using coreEdges_eq_decVec_zero_cons_tail (t := t) (m := m) hk

/-- For $k_1 \ge 1$, `fanTwistLeftEdges t k₁ k₂ (coreEdges t m₁ k₁)` begins with `unitVec 0`. -/
theorem fanTwistLeftEdges_coreEdges_eq_unitVec_zero_cons_tail (t m₁ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) :
    fanTwistLeftEdges t k₁ k₂ (coreEdges t m₁ k₁) =
      unitVec 0 :: (fanTwistLeftEdges t k₁ k₂ (coreEdges t m₁ k₁)).tail :=
  fanTwistLeftEdges_eq_unitVec_zero_cons_tail t k₁ k₂ (coreEdges_eq_unitVec_zero_cons_tail hk₁)

/-- For $k_1 \ge 1$, `fanTwistCoreEdges t m₁ k₁ m₂ k₂` begins with `unitVec 0`. -/
theorem fanTwistCoreEdges_eq_unitVec_zero_cons_tail (t m₁ k₁ m₂ k₂ : ℕ) (hk₁ : 1 ≤ k₁) :
    fanTwistCoreEdges t m₁ k₁ m₂ k₂ =
      unitVec 0 :: (fanTwistCoreEdges t m₁ k₁ m₂ k₂).tail := by
  rw [fanTwistCoreEdges_def]
  exact fanTwistCoreSplice_eq_unitVec_zero_cons_tail t k₁ k₂
    (coreEdges_eq_unitVec_zero_cons_tail hk₁)

/-- Length of `fanTwistCoreSplice t k₁ k₂ core₁ core₂`. -/
@[simp] theorem length_fanTwistCoreSplice (t k₁ k₂ : ℕ)
    (core₁ core₂ : List (EuclideanSpace ℝ (Fin 2))) :
    (fanTwistCoreSplice t k₁ k₂ core₁ core₂).length = core₁.length + core₂.length := by
  simp [fanTwistCoreSplice_def]

/-- Length of `fanTwistCoreEdges t m₁ k₁ m₂ k₂`. -/
@[simp] theorem length_fanTwistCoreEdges (t m₁ k₁ m₂ k₂ : ℕ) :
    (fanTwistCoreEdges t m₁ k₁ m₂ k₂).length = k₁ + k₂ := by
  simp [fanTwistCoreEdges_def]

/-- Tail compatibility of core mediant splicing: `(coreEdges t (m₁ + m₂) (k₁ + k₂)).tail`
coincides with `(fanTwistCoreEdges t m₁ k₁ m₂ k₂).tail`. -/
theorem tail_coreEdges_mediant_eq_tail_fanTwistCoreEdges {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) :
    (coreEdges t (m₁ + m₂) (k₁ + k₂)).tail = (fanTwistCoreEdges t m₁ k₁ m₂ k₂).tail :=
  congr_arg List.tail (coreEdges_mediant_eq_fanTwistCoreEdges h ht)

/-! ### Template Fan-Twist Splicing and Decoration-Edge Invariance -/

private theorem norm_mem_fanTwistCoreEdges (t m₁ k₁ m₂ k₂ : ℕ)
    {e : EuclideanSpace ℝ (Fin 2)} (he : e ∈ fanTwistCoreEdges t m₁ k₁ m₂ k₂) :
    ‖e‖ = 1 := by
  rw [fanTwistCoreEdges_def, fanTwistCoreSplice_def, List.mem_append] at he
  rcases he with heLeft | heRight
  · rcases List.mem_iff_getElem.mp heLeft with ⟨j, hj, rfl⟩
    rw [length_fanTwistLeftEdges] at hj
    rw [getElem_fanTwistLeftEdges _ _ _ _ hj, norm_planeRot,
      getElem_coreEdges _ _ _ (by simpa using hj), norm_dirVec]
  · rcases List.mem_iff_getElem.mp heRight with ⟨i, hi, rfl⟩
    rw [length_fanTwistRightEdges] at hi
    rw [getElem_fanTwistRightEdges _ _ _ _ hi, norm_planeRot,
      getElem_coreEdges _ _ _ (by simpa using hi), norm_dirVec]

/-- Invariance of decoration edges across the mediant $(m_1 + m_2, k_1 + k_2)$ and both Farey
parents $(m_1, k_1)$ and $(m_2, k_2)$: direction $c \cdot k$ represents the same unit vector
`decVec t c` in each system. -/
theorem mediant_decVec_invariant (t c : ℕ) {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    dirVec (t * (k₁ + k₂)) (c * (k₁ + k₂)) = decVec t c ∧
      dirVec (t * k₁) (c * k₁) = decVec t c ∧
      dirVec (t * k₂) (c * k₂) = decVec t c := by
  have hk₁ : 1 ≤ k₁ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1).1
  have hk₂ : 1 ≤ k₂ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1).1
  exact ⟨dirVec_mul_eq_decVec (by omega) c, dirVec_mul_eq_decVec hk₁ c,
    dirVec_mul_eq_decVec hk₂ c⟩

namespace BoundaryTemplate

/-- Fan-twist spliced edge list obtained from two core edge lists `core₁` and `core₂` by
inserting the invariant prefix and suffix decoration edges of `tmpl`. -/
noncomputable def spliceCoreEdges (tmpl : BoundaryTemplate) (t k₁ k₂ : ℕ)
    (core₁ core₂ : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) :=
  tmpl.prefixDecs.map (decVec t) ++
    (if tmpl.includeZeroCore then fanTwistCoreSplice t k₁ k₂ core₁ core₂
     else (fanTwistCoreSplice t k₁ k₂ core₁ core₂).tail) ++
    tmpl.suffixDecs.map (decVec t)

/-- Definitional unfolding of `BoundaryTemplate.spliceCoreEdges`. -/
theorem spliceCoreEdges_def (tmpl : BoundaryTemplate) (t k₁ k₂ : ℕ)
    (core₁ core₂ : List (EuclideanSpace ℝ (Fin 2))) :
    tmpl.spliceCoreEdges t k₁ k₂ core₁ core₂ =
      tmpl.prefixDecs.map (decVec t) ++
        (if tmpl.includeZeroCore then fanTwistCoreSplice t k₁ k₂ core₁ core₂
         else (fanTwistCoreSplice t k₁ k₂ core₁ core₂).tail) ++
        tmpl.suffixDecs.map (decVec t) := by rfl

/-- Length of `BoundaryTemplate.spliceCoreEdges`. -/
@[simp] theorem length_spliceCoreEdges (tmpl : BoundaryTemplate) (t k₁ k₂ : ℕ)
    (core₁ core₂ : List (EuclideanSpace ℝ (Fin 2))) :
    (tmpl.spliceCoreEdges t k₁ k₂ core₁ core₂).length =
      tmpl.prefixDecs.length +
        (if tmpl.includeZeroCore then core₁.length + core₂.length
         else core₁.length + core₂.length - 1) +
        tmpl.suffixDecs.length := by
  rw [spliceCoreEdges_def]
  cases tmpl.includeZeroCore <;> simp [Nat.add_assoc]

/-- Fan-twist spliced edge list for `tmpl` instantiated on the parent cores `(m₁, k₁)` and
`(m₂, k₂)`. -/
noncomputable def spliceEdges (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  tmpl.spliceCoreEdges t k₁ k₂ (coreEdges t m₁ k₁) (coreEdges t m₂ k₂)

/-- Definitional unfolding of `BoundaryTemplate.spliceEdges`. -/
theorem spliceEdges_def (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    tmpl.spliceEdges t m₁ k₁ m₂ k₂ =
      tmpl.spliceCoreEdges t k₁ k₂ (coreEdges t m₁ k₁) (coreEdges t m₂ k₂) := by rfl

/-- Length of `BoundaryTemplate.spliceEdges`. -/
@[simp] theorem length_spliceEdges (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    (tmpl.spliceEdges t m₁ k₁ m₂ k₂).length =
      tmpl.prefixDecs.length +
        (if tmpl.includeZeroCore then k₁ + k₂ else k₁ + k₂ - 1) +
        tmpl.suffixDecs.length := by
  simp [spliceEdges_def]

/-- Fan-twist spliced vertex path starting at the origin `0` for `tmpl` from `(m₁, k₁)` and
`(m₂, k₂)`. -/
noncomputable def splicePath (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  edgePathVertices (tmpl.spliceEdges t m₁ k₁ m₂ k₂)

/-- Definitional unfolding of `BoundaryTemplate.splicePath`. -/
theorem splicePath_def (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    tmpl.splicePath t m₁ k₁ m₂ k₂ = edgePathVertices (tmpl.spliceEdges t m₁ k₁ m₂ k₂) := by
  rfl

/-- Length of `BoundaryTemplate.splicePath`. -/
@[simp] theorem length_splicePath (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    (tmpl.splicePath t m₁ k₁ m₂ k₂).length =
      tmpl.prefixDecs.length +
        (if tmpl.includeZeroCore then k₁ + k₂ else k₁ + k₂ - 1) +
        tmpl.suffixDecs.length + 1 := by
  simp [splicePath_def]

/-- `BoundaryTemplate.splicePath` is always nonempty. -/
theorem splicePath_ne_nil (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    tmpl.splicePath t m₁ k₁ m₂ k₂ ≠ [] :=
  edgePathVertices_ne_nil _

/-- Terminal vertex of `BoundaryTemplate.splicePath` equals `(tmpl.spliceEdges ...).sum`. -/
theorem getLast_splicePath (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ) :
    (tmpl.splicePath t m₁ k₁ m₂ k₂).getLast (tmpl.splicePath_ne_nil t m₁ k₁ m₂ k₂) =
      (tmpl.spliceEdges t m₁ k₁ m₂ k₂).sum :=
  getLast_edgePathVertices _

/-- Every edge vector in `BoundaryTemplate.spliceEdges` has unit Euclidean length. -/
theorem norm_mem_spliceEdges (tmpl : BoundaryTemplate) (t m₁ k₁ m₂ k₂ : ℕ)
    {e : EuclideanSpace ℝ (Fin 2)} (he : e ∈ tmpl.spliceEdges t m₁ k₁ m₂ k₂) : ‖e‖ = 1 := by
  rw [spliceEdges_def, spliceCoreEdges_def, ← fanTwistCoreEdges_def] at he
  simp only [List.mem_append, List.mem_map] at he
  rcases he with ((⟨c, _, rfl⟩ | heCore) | ⟨c, _, rfl⟩)
  · exact norm_decVec t c
  · cases hzero : tmpl.includeZeroCore <;>
      simp only [hzero, ↓reduceIte, Bool.false_eq_true] at heCore
    · exact norm_mem_fanTwistCoreEdges t m₁ k₁ m₂ k₂ (List.mem_of_mem_tail heCore)
    · exact norm_mem_fanTwistCoreEdges t m₁ k₁ m₂ k₂ heCore
  · exact norm_decVec t c

/-- For $k_1 \ge 1$, the sum of `tmpl.spliceEdges` splits into `tmpl.decVecSum t` and the
spliced core tail sum. -/
theorem sum_spliceEdges_eq (tmpl : BoundaryTemplate) (t m₁ : ℕ) {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (m₂ k₂ : ℕ) :
    (tmpl.spliceEdges t m₁ k₁ m₂ k₂).sum =
      tmpl.decVecSum t + ((fanTwistCoreEdges t m₁ k₁ m₂ k₂).tail).sum := by
  have hcore : (fanTwistCoreEdges t m₁ k₁ m₂ k₂).sum =
      decVec t 0 + ((fanTwistCoreEdges t m₁ k₁ m₂ k₂).tail).sum := by
    conv_lhs =>
      rw [fanTwistCoreEdges_eq_unitVec_zero_cons_tail t m₁ k₁ m₂ k₂ hk₁, ← decVec_zero t]
    exact List.sum_cons
  rw [spliceEdges_def, spliceCoreEdges_def, ← fanTwistCoreEdges_def, decVecSum_def,
    effectiveDecs_def]
  cases tmpl.includeZeroCore <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, hcore] <;> abel

/-! ### Theorem 6.1 Part (2): Lifting Mediant Splicing to Templates and Table 1 Variants -/

/-- Template edge lifting: for Farey-adjacent `(m₁, k₁)` and `(m₂, k₂)` and $t \ge 2$, the
fan-twist spliced edge list of `tmpl` equals `tmpl.evalEdges t (m₁ + m₂) (k₁ + k₂)`. -/
theorem spliceEdges_eq_evalEdges {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) (tmpl : BoundaryTemplate) :
    tmpl.spliceEdges t m₁ k₁ m₂ k₂ = tmpl.evalEdges t (m₁ + m₂) (k₁ + k₂) := by
  have hk₁ : 1 ≤ k₁ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1).1
  have hk₂ : 1 ≤ k₂ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1).1
  have hk : 1 ≤ k₁ + k₂ := by omega
  rw [spliceEdges_def, spliceCoreEdges_def, ← fanTwistCoreEdges_def,
    tmpl.evalEdges_eq_of_one_le hk]
  cases tmpl.includeZeroCore
  · simp only [Bool.false_eq_true, ↓reduceIte,
      tail_coreEdges_mediant_eq_tail_fanTwistCoreEdges h ht]
  · simp only [↓reduceIte, coreEdges_mediant_eq_fanTwistCoreEdges h ht]

/-- Template path lifting: for Farey-adjacent `(m₁, k₁)` and `(m₂, k₂)` and $t \ge 2$, the
fan-twist spliced vertex path of `tmpl` equals `tmpl.evalPath t (m₁ + m₂) (k₁ + k₂)`. -/
theorem splicePath_eq_evalPath {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) (tmpl : BoundaryTemplate) :
    tmpl.splicePath t m₁ k₁ m₂ k₂ = tmpl.evalPath t (m₁ + m₂) (k₁ + k₂) := by
  rw [splicePath_def, evalPath_def, tmpl.spliceEdges_eq_evalEdges h ht]

end BoundaryTemplate

/-- Endpoint agreement of `splicePath` for $k_1 \ge 1$ is equivalent to `IsClosedTemplatePair`. -/
theorem splicePath_getLast_eq_iff_isClosedTemplatePair (t m₁ : ℕ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁)
    (m₂ k₂ : ℕ) (ℓ u : BoundaryTemplate) :
    (ℓ.splicePath t m₁ k₁ m₂ k₂).getLast (ℓ.splicePath_ne_nil t m₁ k₁ m₂ k₂) =
      (u.splicePath t m₁ k₁ m₂ k₂).getLast (u.splicePath_ne_nil t m₁ k₁ m₂ k₂) ↔
      IsClosedTemplatePair t ℓ u := by
  rw [ℓ.getLast_splicePath, u.getLast_splicePath, ℓ.sum_spliceEdges_eq t m₁ hk₁ m₂ k₂,
    u.sum_spliceEdges_eq t m₁ hk₁ m₂ k₂, add_right_cancel_iff, isClosedTemplatePair_iff]

/-- Theorem 6.1 Part (2) (decoration attachment): for Farey-adjacent `(m₁, k₁)` and `(m₂, k₂)`,
common $t \ge 2$, and any closed template pair `(ℓ, u)`, fan-twist mediant splicing produces the
child paths `ℓ.evalPath t (m₁ + m₂) (k₁ + k₂)` and `u.evalPath t (m₁ + m₂) (k₁ + k₂)`, preserving
endpoint closure for both the spliced and child paths. -/
theorem separation_decoration_attachment {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) {ℓ u : BoundaryTemplate}
    (hclosed : IsClosedTemplatePair t ℓ u) :
    ℓ.splicePath t m₁ k₁ m₂ k₂ = ℓ.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
      u.splicePath t m₁ k₁ m₂ k₂ = u.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
      (ℓ.splicePath t m₁ k₁ m₂ k₂).getLast (ℓ.splicePath_ne_nil t m₁ k₁ m₂ k₂) =
        (u.splicePath t m₁ k₁ m₂ k₂).getLast (u.splicePath_ne_nil t m₁ k₁ m₂ k₂) ∧
      (ℓ.evalPath t (m₁ + m₂) (k₁ + k₂)).getLast (ℓ.evalPath_ne_nil t (m₁ + m₂) (k₁ + k₂)) =
        (u.evalPath t (m₁ + m₂) (k₁ + k₂)).getLast (u.evalPath_ne_nil t (m₁ + m₂) (k₁ + k₂)) := by
  have hk₁ : 1 ≤ k₁ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1).1
  have hk₂ : 1 ≤ k₂ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1).1
  refine ⟨ℓ.splicePath_eq_evalPath h ht, u.splicePath_eq_evalPath h ht, ?_, ?_⟩
  · exact (splicePath_getLast_eq_iff_isClosedTemplatePair t m₁ hk₁ m₂ k₂ ℓ u).mpr hclosed
  · exact (evalPath_getLast_eq_iff_isClosedTemplatePair (by omega : 1 ≤ k₁ + k₂) ℓ u).mpr hclosed

namespace Table1Variant

/-- Edge-level mediant splice lifting specialized to every variant row `v : Table1Variant`. -/
theorem spliceEdges_eq_evalEdges {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) (v : Table1Variant) :
    v.lowerTemplate.spliceEdges t m₁ k₁ m₂ k₂ =
        v.lowerTemplate.evalEdges t (m₁ + m₂) (k₁ + k₂) ∧
      v.upperTemplate.spliceEdges t m₁ k₁ m₂ k₂ =
        v.upperTemplate.evalEdges t (m₁ + m₂) (k₁ + k₂) :=
  ⟨v.lowerTemplate.spliceEdges_eq_evalEdges h ht,
    v.upperTemplate.spliceEdges_eq_evalEdges h ht⟩

/-- Path-level mediant splice lifting specialized to every variant row `v : Table1Variant`. -/
theorem splicePath_eq_evalPath {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) (v : Table1Variant) :
    v.lowerTemplate.splicePath t m₁ k₁ m₂ k₂ =
        v.lowerTemplate.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
      v.upperTemplate.splicePath t m₁ k₁ m₂ k₂ =
        v.upperTemplate.evalPath t (m₁ + m₂) (k₁ + k₂) :=
  ⟨v.lowerTemplate.splicePath_eq_evalPath h ht,
    v.upperTemplate.splicePath_eq_evalPath h ht⟩

/-- Theorem 6.1 Part (2) specialized to all seven Table 1 variant rows: each row is a closed
template pair, so mediant splicing yields the child lower and upper paths with matching
endpoints. -/
theorem separation_decoration_attachment {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) (v : Table1Variant) :
    v.lowerTemplate.splicePath t m₁ k₁ m₂ k₂ =
        v.lowerTemplate.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
      v.upperTemplate.splicePath t m₁ k₁ m₂ k₂ =
        v.upperTemplate.evalPath t (m₁ + m₂) (k₁ + k₂) ∧
      (v.lowerTemplate.splicePath t m₁ k₁ m₂ k₂).getLast
          (v.lowerTemplate.splicePath_ne_nil t m₁ k₁ m₂ k₂) =
        (v.upperTemplate.splicePath t m₁ k₁ m₂ k₂).getLast
          (v.upperTemplate.splicePath_ne_nil t m₁ k₁ m₂ k₂) ∧
      (v.lowerTemplate.evalPath t (m₁ + m₂) (k₁ + k₂)).getLast
          (v.lowerTemplate.evalPath_ne_nil t (m₁ + m₂) (k₁ + k₂)) =
        (v.upperTemplate.evalPath t (m₁ + m₂) (k₁ + k₂)).getLast
          (v.upperTemplate.evalPath_ne_nil t (m₁ + m₂) (k₁ + k₂)) ∧
      IsClosedTemplatePair t v.lowerTemplate v.upperTemplate := by
  have hclosed := v.isClosedTemplatePair t
  rcases Papers.arxiv_2609_01270.separation_decoration_attachment h ht hclosed with
    ⟨hL, hU, hs, he⟩
  exact ⟨hL, hU, hs, he, hclosed⟩

/-- `Table1Variant.original.lowerTemplate.spliceEdges` recovers `fanTwistSpliceEdges` whenever
$1 \le k_1 + k_2$. -/
theorem original_spliceEdges_eq_fanTwistSpliceEdges (t m₁ k₁ m₂ k₂ : ℕ) (hk : 1 ≤ k₁ + k₂) :
    original.lowerTemplate.spliceEdges t m₁ k₁ m₂ k₂ = fanTwistSpliceEdges t m₁ k₁ m₂ k₂ := by
  rw [BoundaryTemplate.spliceEdges_def, BoundaryTemplate.spliceCoreEdges_def,
    ← fanTwistCoreEdges_def, lowerTemplate_original, fanTwistSpliceEdges_def]
  have hdec : decVec t 1 = dirVec (t * (k₁ + k₂)) (k₁ + k₂) := by
    rw [← dirVec_mul_eq_decVec hk 1, one_mul]
  simp [hdec]

/-- `Table1Variant.original.lowerTemplate.splicePath` recovers `fanTwistSplicePath` whenever
$1 \le k_1 + k_2$. -/
theorem original_splicePath_eq_fanTwistSplicePath (t m₁ k₁ m₂ k₂ : ℕ) (hk : 1 ≤ k₁ + k₂) :
    original.lowerTemplate.splicePath t m₁ k₁ m₂ k₂ = fanTwistSplicePath t m₁ k₁ m₂ k₂ := by
  rw [BoundaryTemplate.splicePath_def, fanTwistSplicePath_def,
    original_spliceEdges_eq_fanTwistSpliceEdges t m₁ k₁ m₂ k₂ hk]

/-- For Farey-adjacent parameters and $t \ge 2$, `Table1Variant.original.lowerTemplate.splicePath`
equals the child `lowerPath t (m₁ + m₂) (k₁ + k₂)`. -/
theorem original_lower_splicePath_eq_lowerPath {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) :
    original.lowerTemplate.splicePath t m₁ k₁ m₂ k₂ = lowerPath t (m₁ + m₂) (k₁ + k₂) := by
  rw [original.lowerTemplate.splicePath_eq_evalPath h ht, original_lowerTemplate_evalPath]

/-- For Farey-adjacent parameters and $t \ge 2$, `Table1Variant.original.upperTemplate.splicePath`
equals the child `upperPath t (m₁ + m₂) (k₁ + k₂)`. -/
theorem original_upper_splicePath_eq_upperPath {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) :
    original.upperTemplate.splicePath t m₁ k₁ m₂ k₂ = upperPath t (m₁ + m₂) (k₁ + k₂) := by
  have hk : 1 ≤ k₁ + k₂ := (isReducedParam_iff.mp h.mediant_isReducedParam).1
  rw [original.upperTemplate.splicePath_eq_evalPath h ht, original_upperTemplate_evalPath t hk]

end Table1Variant

/-! ### Remark 6.2: Central Symmetry of the $k = 2$ Constant-Area Exotic Hexagon -/

private theorem coreWord_one_two : coreWord 1 2 = [0, 1] := by
  simp [coreWord_def, List.range_succ]

/-- Explicit edge list of `constantAreaLowerTemplate` at $(m, k) = (1, 2)$. -/
theorem constantAreaLowerTemplate_evalEdges_one_two (t : ℕ) :
    constantAreaLowerTemplate.evalEdges t 1 2 =
      [dirVec (t * 2) 1, decVec t decZ, decVec t decK] := by
  rw [BoundaryTemplate.evalEdges_eq_of_one_le (by omega : 1 ≤ 2), constantAreaLowerTemplate_def]
  have htail : (coreEdges t 1 2).tail = [dirVec (t * 2) 1] := by
    rw [coreEdges_def, ← List.map_tail, coreWord_one_two]; simp
  simp [htail]

/-- Explicit edge list of `constantAreaUpperTemplate` at $(m, k) = (1, 2)$. -/
theorem constantAreaUpperTemplate_evalEdges_one_two (t : ℕ) :
    constantAreaUpperTemplate.evalEdges t 1 2 =
      [decVec t decK, decVec t decZ, dirVec (t * 2) 1] := by
  rw [BoundaryTemplate.evalEdges_eq_of_one_le (by omega : 1 ≤ 2), constantAreaUpperTemplate_def]
  have htail : (coreEdges t 1 2).tail = [dirVec (t * 2) 1] := by
    rw [coreEdges_def, ← List.map_tail, coreWord_one_two]; simp
  simp [htail]

/-- At $(m, k) = (1, 2)$, the closed constant-area template polygon has exactly $6$ vertices. -/
theorem constantAreaTemplate_one_two_length (t : ℕ) :
    (constantAreaLowerTemplate.evalEdges t 1 2).length +
      (constantAreaUpperTemplate.evalEdges t 1 2).length = 6 := by
  rw [constantAreaLowerTemplate_evalEdges_one_two, constantAreaUpperTemplate_evalEdges_one_two]
  rfl

/-- Remark 6.2: for $(m, k) = (1, 2)$, the 6-gon
`templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate t 1 2` is centrally
symmetric: opposite vertices `i + 3` (mod 6) and `i` sum to
`decVec t decZ + decVec t decK + dirVec (t * 2) 1`. -/
theorem constantAreaTemplate_one_two_centrallySymmetric (t : ℕ) (i : Fin 6) :
    templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate t 1 2
        (Fin.cast (constantAreaTemplate_one_two_length t).symm (i + 3)) +
      templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate t 1 2
        (Fin.cast (constantAreaTemplate_one_two_length t).symm i) =
      decVec t decZ + decVec t decK + dirVec (t * 2) 1 := by
  rw [templatePolygon_def, closedBoundaryPolygon_apply, closedBoundaryPolygon_apply,
    Fin.val_cast, Fin.val_cast, constantAreaLowerTemplate_evalEdges_one_two,
    constantAreaUpperTemplate_evalEdges_one_two]
  fin_cases i <;> simp <;> abel

/-! ### Edge Vectors, Unit Edge Lengths, and Equilaterality -/

private theorem sum_map_neg (xs : List (EuclideanSpace ℝ (Fin 2))) :
    (xs.map (- ·)).sum = -xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private theorem take_finRotate_sub_take_eq_getElem (edges : List (EuclideanSpace ℝ (Fin 2)))
    (hsum : edges.sum = 0) (i : Fin edges.length) :
    (edges.take (finRotate edges.length i).1).sum - (edges.take i.1).sum = edges[i.1] := by
  rcases edges with _ | ⟨e₀, tail⟩
  · exact Fin.elim0 i
  · change (List.take ((finRotate (tail.length + 1) i).1) (e₀ :: tail)).sum -
        (List.take i.1 (e₀ :: tail)).sum = (e₀ :: tail)[i.1]
    rw [finRotate_apply, Fin.val_add_one]
    split_ifs with hlast
    · subst hlast; simp only [List.take_zero, List.sum_nil, zero_sub, Fin.val_last]
      have h1 := List.take_add_one (l := e₀ :: tail) (i := tail.length)
      rw [List.getElem?_eq_getElem (by simp), Option.toList_some,
        List.take_of_length_le (by simp)] at h1
      have h2 := congr_arg List.sum h1; rw [hsum, List.sum_append, List.sum_singleton] at h2
      exact (eq_neg_of_add_eq_zero_right h2.symm).symm
    · rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some,
        List.sum_append, List.sum_singleton, add_sub_cancel_left]

/-- Each directed edge vector of `closedBoundaryPolygon eL eU` recovers the corresponding entry
of `eL ++ eU.reverse.map (- ·)` when `eL.sum = eU.sum`. -/
theorem closedBoundaryPolygon_edgeVec {eL eU : List (EuclideanSpace ℝ (Fin 2))}
    (hclose : eL.sum = eU.sum) (i : Fin (eL.length + eU.length)) :
    (closedBoundaryPolygon eL eU).edgeVec i = (eL ++ eU.reverse.map (- ·))[i.1]'(by simp) := by
  let edges := eL ++ eU.reverse.map (- ·)
  have hlen : edges.length = eL.length + eU.length := by simp [edges]
  have hsum : edges.sum = 0 := by simp [edges, sum_map_neg, List.sum_reverse, hclose]
  rw [Polygon.edgeVec_def, closedBoundaryPolygon_apply, closedBoundaryPolygon_apply, vsub_eq_sub,
    show (finRotate (eL.length + eU.length) i).1 =
      (finRotate edges.length (Fin.cast hlen.symm i)).1 by
      simp [finRotate_apply, Fin.val_add, hlen]]
  exact take_finRotate_sub_take_eq_getElem edges hsum (Fin.cast hlen.symm i)

/-- Every edge of `closedBoundaryPolygon eL eU` has Euclidean length $1$ when `eL` and `eU` have
equal sums and consist of unit vectors. -/
theorem closedBoundaryPolygon_edgeLength {eL eU : List (EuclideanSpace ℝ (Fin 2))}
    (hclose : eL.sum = eU.sum) (hL : ∀ e ∈ eL, ‖e‖ = 1) (hU : ∀ e ∈ eU, ‖e‖ = 1)
    (i : Fin (eL.length + eU.length)) : (closedBoundaryPolygon eL eU).edgeLength i = 1 := by
  rw [Polygon.edgeLength_eq_norm_edgeVec, closedBoundaryPolygon_edgeVec hclose i]
  rcases List.mem_append.mp (List.getElem_mem (l := eL ++ eU.reverse.map (- ·))
      (n := i.1) (by simp)) with he | he
  · exact hL _ he
  · rcases List.mem_map.mp he with ⟨e, he', h_eq⟩
    rw [← h_eq, norm_neg]; exact hU _ (List.mem_reverse.mp he')

/-- `prototilePolygon t m k` has $2k + 2$ vertices. -/
theorem prototilePolygon_length (t m k : ℕ) :
    (lowerEdges t m k).length + (upperEdges t m k).length = 2 * k + 2 := by
  rw [lowerEdges_def, upperEdges_def, List.length_map, List.length_map,
    length_lowerWord, length_upperWord]; omega

/-- Every edge of `prototilePolygon t m k` ($k \ge 1$) has unit Euclidean length. -/
theorem prototilePolygon_edgeLength (t m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin ((lowerEdges t m k).length + (upperEdges t m k).length)) :
    (prototilePolygon t m k).edgeLength i = 1 := by
  have hclose : (lowerEdges t m k).sum = (upperEdges t m k).sum := by
    rw [lowerEdges_def, upperEdges_def]
    exact ((upperWord_perm_lowerWord hk).symm.map (dirVec (t * k))).sum_eq
  rw [prototilePolygon_def]
  exact closedBoundaryPolygon_edgeLength hclose
    (fun _ he ↦ by rw [lowerEdges_def, List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; simp)
    (fun _ he ↦ by rw [upperEdges_def, List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; simp) i

/-- Every `prototilePolygon t m k` ($k \ge 1$) is an equilateral $(2k + 2)$-gon. -/
theorem prototilePolygon_isEquilateral (t m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (prototilePolygon t m k).IsEquilateral := by
  rw [Polygon.isEquilateral_iff]
  intro i j; rw [prototilePolygon_edgeLength t m hk i, prototilePolygon_edgeLength t m hk j]

/-! ### Remark 6.2: Simplicity, Degeneracies, and Area Positivity of the $k = 2$ Exotic Hexagon -/

/-- For every reduced parameter `(m, k)` and $t \ge 3$, the constant-area exotic template polygon
has strictly positive signed area $\sin(2\pi / t) > 0$. -/
theorem signedArea_constantAreaTemplate_pos {m k t : ℕ} (h : IsReducedParam m k) (ht : 3 ≤ t) :
    0 < (templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate t m k).signedArea
      stdPlaneOrientation := by
  rw [signedArea_constantAreaTemplate h (by omega)]
  have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

private theorem decVec_two_add_zero : decVec 2 decZ + decVec 2 decK = 0 := by
  ext i; rw [decVec_def, decVec_def, decZ_eq, decK_eq]
  have hpi : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.zero_apply, unitVec_apply_zero,
      Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]; rw [hpi, Real.cos_pi]; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.zero_apply, unitVec_apply_one,
      Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, zero_add]; rw [hpi, Real.sin_pi]

/-- At $t = 2$, the constant-area template polygon is not simple: vertices $k - 1$ and $k + 1$
collide because $\mathsf{Z} + \mathsf{K} = 0$. -/
theorem not_isSimple_constantAreaTemplate_two {m k : ℕ} (h : IsReducedParam m k) :
    ¬ (templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate 2 m k).IsSimple ℝ := by
  intro hs; have hk : 1 ≤ k := (isReducedParam_iff.mp h).1
  set poly := templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate 2 m k
  have heL : constantAreaLowerTemplate.evalEdges 2 m k =
      (coreEdges 2 m k).tail ++ [decVec 2 decZ, decVec 2 decK] := by
    rw [BoundaryTemplate.evalEdges_eq_of_one_le hk, constantAreaLowerTemplate_def]; simp
  have heU : constantAreaUpperTemplate.evalEdges 2 m k =
      [decVec 2 decK, decVec 2 decZ] ++ (coreEdges 2 m k).tail := by
    rw [BoundaryTemplate.evalEdges_eq_of_one_le hk, constantAreaUpperTemplate_def]; simp
  have htailLen : (coreEdges 2 m k).tail.length = k - 1 := by
    rw [List.length_tail, length_coreEdges]
  have hlenL : (constantAreaLowerTemplate.evalEdges 2 m k).length = k + 1 := by
    rw [heL, List.length_append, htailLen]; simp; omega
  let n := (constantAreaLowerTemplate.evalEdges 2 m k).length +
    (constantAreaUpperTemplate.evalEdges 2 m k).length
  have hn : n = 2 * k + 2 := by
    dsimp [n]; rw [heU, List.length_append, htailLen, hlenL]; simp; omega
  have : NeZero n := ⟨by omega⟩
  let i₁ : Fin n := ⟨k - 1, by omega⟩; let i₂ : Fin n := ⟨k + 1, by omega⟩
  have hne2 : i₁ ≠ finRotate n i₂ := by
    intro heq; have hv := congr_arg Fin.val heq; rw [finRotate_apply, Fin.val_add] at hv
    have h1v : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1v] at hv; dsimp [i₁, i₂] at hv
    by_cases hk1 : k = 1
    · subst hk1; simp [hn] at hv
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hcoll : poly i₁ = poly i₂ := by
    dsimp [poly]; rw [templatePolygon_def, closedBoundaryPolygon_apply, closedBoundaryPolygon_apply]
    have ht1 : (constantAreaLowerTemplate.evalEdges 2 m k ++ (constantAreaUpperTemplate.evalEdges
        2 m k).reverse.map (- ·)).take (k - 1) = (coreEdges 2 m k).tail := by
      rw [heL, List.append_assoc, List.take_left' (by simp [htailLen])]
    have ht2 : (constantAreaLowerTemplate.evalEdges 2 m k ++ (constantAreaUpperTemplate.evalEdges
        2 m k).reverse.map (- ·)).take (k + 1) = (coreEdges 2 m k).tail ++
        [decVec 2 decZ, decVec 2 decK] := by rw [List.take_left' (by omega), heL]
    dsimp [i₁, i₂]
    rw [ht1, ht2, List.sum_append, List.sum_cons, List.sum_singleton, decVec_two_add_zero, add_zero]
  exact hs.apply_notMem_edgeSet (by simp [Fin.ext_iff, i₁, i₂]) hne2
    (hcoll ▸ Polygon.apply_mem_edgeSet_self ℝ poly i₂)

private theorem decVec_three_add_eq_dirVec_six : decVec 3 decZ + decVec 3 decK = dirVec 6 1 := by
  ext i; rw [decVec_def, decVec_def, dirVec_def, decZ_eq, decK_eq]
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have h2 : 2 * Real.pi / 6 = Real.pi / 3 := by ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, unitVec_apply_zero, Nat.cast_zero,
      mul_zero, zero_div, Real.cos_zero, Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [h1, h2, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, unitVec_apply_one, Nat.cast_zero,
      mul_zero, zero_div, Real.sin_zero, zero_add, Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [h1, h2, Real.sin_pi_sub]

/-- At $t = 3$ and $(m, k) = (1, 2)$, the constant-area template polygon is not simple:
vertices $1$ and $4$ of the $6$-gon collide because $\mathsf{Z} + \mathsf{K} = v_6(1)$. -/
theorem not_isSimple_constantAreaTemplate_three_one_two :
    ¬ (templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate 3 1 2).IsSimple ℝ := by
  intro hs; set poly := templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate 3 1 2
  have hlen := constantAreaTemplate_one_two_length 3
  let n := (constantAreaLowerTemplate.evalEdges 3 1 2).length +
    (constantAreaUpperTemplate.evalEdges 3 1 2).length
  have : NeZero n := ⟨by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩; let i₂ : Fin n := ⟨4, by omega⟩
  have hne2 : i₁ ≠ finRotate n i₂ := by
    intro heq; have hv := congr_arg Fin.val heq; rw [finRotate_apply, Fin.val_add] at hv
    have h1v : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1v] at hv; dsimp [i₁, i₂] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hcoll : poly i₁ = poly i₂ := by
    dsimp [poly]; rw [templatePolygon_def, closedBoundaryPolygon_apply, closedBoundaryPolygon_apply]
    dsimp [i₁, i₂]; rw [constantAreaLowerTemplate_evalEdges_one_two,
      constantAreaUpperTemplate_evalEdges_one_two, ← decVec_three_add_eq_dirVec_six]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
    abel
  exact hs.apply_notMem_edgeSet (by simp [Fin.ext_iff, i₁, i₂]) hne2
    (hcoll ▸ Polygon.apply_mem_edgeSet_self ℝ poly i₂)

private theorem isSimple_of_eq_cast {R V P : Type*} [Ring R] [PartialOrder R]
    [AddCommGroup V] [Module R V] [AddTorsor V P] {m n : ℕ} (h : m = n)
    {p : Polygon P m} {q : Polygon P n} (hpq : ∀ i : Fin m, p i = q (Fin.cast h i))
    (hq : q.IsSimple R) : p.IsSimple R := by
  subst h; have hp : p = q := Polygon.ext fun i ↦ hpq i; rwa [hp]
private noncomputable def hexPolygon (c s : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[1 + c, -s], !₂[1 + 2 * c, 0], !₂[2 * c, 0], !₂[c, s]]⟩
private theorem mem_edgeSet_coords {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poly.edgeSet ℝ i) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x 0 = (1 - r) * poly i 0 + r * poly (finRotate n i) 0 ∧
      x 1 = (1 - r) * poly i 1 + r * poly (finRotate n i) 1 := by
  rw [Polygon.edgeSet_eq_image_edgePath] at hx; rcases hx with ⟨r, ⟨hr0, hr1⟩, rfl⟩
  refine ⟨r, hr0, hr1, ?_, ?_⟩ <;> simp [Polygon.edgePath, AffineMap.lineMap_apply_module,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem hexPolygon_eq_vertex_of_lt {c s : ℝ} (hs : 0 < s) (hc : 1 < 2 * c)
    {i j : Fin 6} {x : EuclideanSpace ℝ (Fin 2)} (hij : i < j)
    (hxi : x ∈ (hexPolygon c s).edgeSet ℝ i) (hxj : x ∈ (hexPolygon c s).edgeSet ℝ j) :
    (j = finRotate 6 i ∧ x = hexPolygon c s j) ∨ (i = finRotate 6 j ∧ x = hexPolygon c s i) := by
  have hc0 : 0 < c := by linarith
  have he0 {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (hexPolygon c s).edgeSet ℝ 0) :
      y 1 = 0 ∧ 0 ≤ y 0 ∧ y 0 ≤ 1 := by
    rcases mem_edgeSet_coords hy with ⟨r, hr0, hr1, hx0, hx1⟩
    simp only [hexPolygon, finRotate_apply] at hx0 hx1; norm_num at hx0 hx1
    exact ⟨hx1, by linarith, by linarith⟩
  have he1 {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (hexPolygon c s).edgeSet ℝ 1) :
      y 1 ≤ 0 ∧ 1 ≤ y 0 ∧ y 0 ≤ 1 + c ∧ (y 1 = 0 → y 0 = 1) ∧ (y 0 = 1 + c → y 1 = -s) := by
    rcases mem_edgeSet_coords hy with ⟨r, hr0, hr1, hx0, hx1⟩
    simp only [hexPolygon, finRotate_apply] at hx0 hx1; norm_num at hx0 hx1
    exact ⟨by nlinarith, by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have he2 {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (hexPolygon c s).edgeSet ℝ 2) :
      y 1 ≤ 0 ∧ 1 + c ≤ y 0 ∧ y 0 ≤ 1 + 2 * c ∧ (y 1 = 0 → y 0 = 1 + 2 * c) ∧
        (y 0 = 1 + c → y 1 = -s) := by
    rcases mem_edgeSet_coords hy with ⟨r, hr0, hr1, hx0, hx1⟩
    simp only [hexPolygon, finRotate_apply] at hx0 hx1; norm_num at hx0 hx1
    exact ⟨by nlinarith, by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have he3 {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (hexPolygon c s).edgeSet ℝ 3) :
      y 1 = 0 ∧ 2 * c ≤ y 0 ∧ y 0 ≤ 1 + 2 * c := by
    rcases mem_edgeSet_coords hy with ⟨r, hr0, hr1, hx0, hx1⟩
    simp only [hexPolygon, finRotate_apply] at hx0 hx1; norm_num at hx0 hx1
    exact ⟨hx1, by linarith, by linarith⟩
  have he4 {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (hexPolygon c s).edgeSet ℝ 4) :
      0 ≤ y 1 ∧ c ≤ y 0 ∧ y 0 ≤ 2 * c ∧ (y 1 = 0 → y 0 = 2 * c) ∧ (y 0 = c → y 1 = s) := by
    rcases mem_edgeSet_coords hy with ⟨r, hr0, hr1, hx0, hx1⟩
    simp only [hexPolygon, finRotate_apply] at hx0 hx1; norm_num at hx0 hx1
    exact ⟨by nlinarith, by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have he5 {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (hexPolygon c s).edgeSet ℝ 5) :
      0 ≤ y 1 ∧ 0 ≤ y 0 ∧ y 0 ≤ c ∧ (y 1 = 0 → y 0 = 0) ∧ (y 0 = c → y 1 = s) := by
    rcases mem_edgeSet_coords hy with ⟨r, hr0, hr1, hx0, hx1⟩
    simp only [hexPolygon, finRotate_apply] at hx0 hx1; norm_num at hx0 hx1
    exact ⟨by nlinarith, by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · have h0 := he0 hxi; have h1 := he1 hxj
    exact Or.inl ⟨by decide, by ext a; fin_cases a <;> simp [hexPolygon, h0.1, h1.2.2.2.1 h0.1]⟩
  · have h0 := he0 hxi; have h2 := he2 hxj; linarith
  · have h0 := he0 hxi; have h3 := he3 hxj; linarith
  · have h0 := he0 hxi; have := (he4 hxj).2.2.2.1 h0.1; linarith
  · have h0 := he0 hxi; have h5 := he5 hxj
    exact Or.inr ⟨by decide, by ext a; fin_cases a <;> simp [hexPolygon, h0.1, h5.2.2.2.1 h0.1]⟩
  · have h1 := he1 hxi; have h2 := he2 hxj; have hx0 : x 0 = 1 + c := by linarith
    exact Or.inl ⟨by decide, by ext a; fin_cases a <;> simp [hexPolygon, hx0, h1.2.2.2.2 hx0]⟩
  · have h1 := he1 hxi; have h3 := he3 hxj; have := h1.2.2.2.1 h3.1; linarith
  · have h1 := he1 hxi; have h4 := he4 hxj
    have := h1.2.2.2.1 (by linarith); have := h4.2.2.2.1 (by linarith); linarith
  · have h1 := he1 hxi; have h5 := he5 hxj
    have := h1.2.2.2.1 (by linarith); have := h5.2.2.2.1 (by linarith); linarith
  · have h2 := he2 hxi; have h3 := he3 hxj
    exact Or.inl ⟨by decide, by ext a; fin_cases a <;> simp [hexPolygon, h3.1, h2.2.2.2.1 h3.1]⟩
  · have h2 := he2 hxi; have h4 := he4 hxj
    have := h2.2.2.2.1 (by linarith); have := h4.2.2.2.1 (by linarith); linarith
  · have h2 := he2 hxi; have h5 := he5 hxj
    have := h2.2.2.2.1 (by linarith); have := h5.2.2.2.1 (by linarith); linarith
  · have h3 := he3 hxi; have h4 := he4 hxj
    exact Or.inl ⟨by decide, by ext a; fin_cases a <;> simp [hexPolygon, h3.1, h4.2.2.2.1 h3.1]⟩
  · have h3 := he3 hxi; have h5 := he5 hxj; linarith
  · have h4 := he4 hxi; have h5 := he5 hxj; have hx0 : x 0 = c := by linarith
    exact Or.inl ⟨by decide, by ext a; fin_cases a <;> simp [hexPolygon, hx0, h4.2.2.2.2 hx0]⟩

private theorem hexPolygon_isSimple {c s : ℝ} (hs : 0 < s) (hc : 1 < 2 * c) :
    (hexPolygon c s).IsSimple ℝ := by
  refine ⟨fun i heq ↦ ?_, fun i j x hne hxi hxj ↦ ?_⟩
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    fin_cases i <;> simp [hexPolygon, finRotate_apply] at h0 h1 <;> linarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hexPolygon_eq_vertex_of_lt hs hc hlt hxi hxj
    · exact (hexPolygon_eq_vertex_of_lt hs hc hgt hxj hxi).symm

/-- For every $t \ge 4$ and $(m, k) = (1, 2)$, the constant-area exotic template polygon is a
simple hexagon. -/
theorem isSimple_constantAreaTemplate_one_two {t : ℕ} (ht : 4 ≤ t) :
    (templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate t 1 2).IsSimple ℝ := by
  let θ : ℝ := Real.pi / (t : ℝ); let c : ℝ := Real.cos θ; let s : ℝ := Real.sin θ
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ0 (div_lt_self Real.pi_pos (by linarith))
  have hc : 1 < 2 * c := by
    have hcos_ge := Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le
      (div_le_self Real.pi_pos.le (by linarith))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ht4)
    have : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.cos_pi_div_four] at hcos_ge; linarith
  let rot := planeRot (-θ)
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := rot.toLinearMap.toAffineMap
  rw [← Polygon.isSimple_map_iff (f := f) rot.injective]
  refine isSimple_of_eq_cast (constantAreaTemplate_one_two_length t)
    (q := hexPolygon c s) ?_ (hexPolygon_isSimple hs hc)
  have hf_apply (v : EuclideanSpace ℝ (Fin 2)) : f v = rot v := rfl
  have hf_dir : rot (dirVec (t * 2) 1) = !₂[1, 0] := by
    have hθ_dir : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((t * 2 : ℕ) : ℝ) = θ := by
      dsimp [θ]; push_cast; ring
    rw [dirVec_def, hθ_dir, planeRot_unitVec, add_neg_cancel]
    ext a; fin_cases a <;> simp [unitVec_apply_zero, unitVec_apply_one]
  have hf_decZ : rot (unitVec 0) = !₂[c, -s] := by
    rw [planeRot_unitVec, zero_add]; ext a; fin_cases a <;> simp [unitVec_apply_zero,
      unitVec_apply_one, c, s]
  have hf_decK : rot (decVec t 1) = !₂[c, s] := by
    have h2θ : 2 * Real.pi * ((1 : ℕ) : ℝ) / (t : ℝ) = 2 * θ := by dsimp [θ]; push_cast; ring
    rw [decVec_def, h2θ, planeRot_unitVec, show 2 * θ + -θ = θ by ring]
    ext a; fin_cases a <;> simp [unitVec_apply_zero, unitVec_apply_one, c, s]
  have h_all : ∀ k : Fin 6, f ((constantAreaLowerTemplate.evalEdges t 1 2 ++
      (constantAreaUpperTemplate.evalEdges t 1 2).reverse.map (- ·)).take k.1).sum =
      hexPolygon c s k := by
    intro k; rw [constantAreaLowerTemplate_evalEdges_one_two,
      constantAreaUpperTemplate_evalEdges_one_two]
    simp only [hf_apply, decZ_eq, decK_eq, decVec_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, List.take_zero,
      List.take_succ_cons, List.sum_nil, List.sum_cons, add_zero, map_zero, map_add, map_neg,
      hf_dir, hf_decZ, hf_decK, hexPolygon] <;> ext a <;> fin_cases a <;>
      (first | (simp; done) | (simp; ring))
  intro i; rw [Polygon.map_apply, templatePolygon_def, closedBoundaryPolygon_apply]
  exact h_all (Fin.cast (constantAreaTemplate_one_two_length t) i)

end Papers.arxiv_2609_01270

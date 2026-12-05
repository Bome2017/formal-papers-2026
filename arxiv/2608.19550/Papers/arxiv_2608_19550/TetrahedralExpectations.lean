module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.TetrahedralFormulas

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2608_19550.TetrahedralConstructions
import Papers.arxiv_2608_19550.TetrahedralCountsBase
import Papers.arxiv_2608_19550.TetrahedralPlaneSums

/-!
# Recovery Expectations for the Weighted Full Tetrahedron and Weighted 3D Weak Arcs

This module proves the line incidence sums avoiding $P_0$, the exact closed-form expected recovery
read counts $\mathbb{E}[\tau_{P_i}(\mathscr{G})]$ and worst-case expectations $M(\mathscr{G})$
for the weighted full tetrahedron and weighted balanced three-dimensional quasi-arcs in
$\mathrm{PG}(3, F)$ of Van de Voorde and Zullo (`arXiv:2608.19550v1`), the strict finite-size
comparison against the weighted full tetrahedron, the geometric $K_4$-cycle recovery-completeness
properties ($2$-cycles on edges, $3$-cycles on faces, and $4$-cycles across skew edges), and the
explicit small-field realizations for $|F| \equiv 1 \pmod{4}$ and $F = \mathbb{F}_{17}$ ($a = 4$,
length $40$), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.finsum_lines_fullTetra`,
  `Papers.arxiv_2608_19550.finsum_lines_weakArc`: exact projective-line binomial-ratio incidence
  sums $\sum_{\ell \not\ni P_0} T(c_\ell)$ for `weightedFullTetraMultiset F` and
  `weightedQuasiArcMultiset a S`.
* `Papers.arxiv_2608_19550.multisetRecoveryExpectation_weightedFullTetraMultiset`,
  `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_weightedFullTetraMultiset`: exact
  evaluation $\mathbb{E}[\tau_{P_i}(\mathscr{G})] = \mathrm{fullTetraExpectationFormula}(|F|)$ and
  $M(\mathscr{G}) = \mathrm{fullTetraExpectationFormula}(|F|)$ for `weightedFullTetraMultiset F`
  over every finite field $F$ and every fundamental vertex $i : \mathrm{Fin}\, 4$.
* `Papers.arxiv_2608_19550.multisetRecoveryExpectation_weightedQuasiArcMultiset`,
  `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_weightedQuasiArcMultiset`: exact
  field-independent evaluation
  $\mathbb{E}[\tau_{P_i}(\mathscr{G})] = \mathrm{weightedWeakArcExpectationFormula}(a)$ and
  $M(\mathscr{G}) = \mathrm{weightedWeakArcExpectationFormula}(a)$ for every balanced quasi-arc
  $S \subseteq \mathrm{PG}(3, F)$ of parameter $a \ge 1$.
* `Papers.arxiv_2608_19550.multisetRecoveryExpectation_weightedQuasiArc_lt_fullTetra`,
  `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_weightedQuasiArc_lt_fullTetra`: strict
  comparison against the weighted full tetrahedron at matched parameters $a = |F| - 1$ and
  $a = |F|$.
* `Papers.arxiv_2608_19550.span_pair_mem_joinLine_eq`,
  `Papers.arxiv_2608_19550.span_face_edgeInterior_eq_of_isWeakCap`,
  `Papers.arxiv_2608_19550.span_fourCycle_edgeInterior_eq_top_of_isWeakArc`: geometric
  $K_4$-cycle recovery-completeness properties for distinct points on a tetrahedral edge, three
  open-edge points on a triangular face of a weak cap, and four open-edge points on a $4$-cycle of
  a weak arc.
* `Papers.arxiv_2608_19550.exists_weightedTetraWeakArc_of_card_mod_four_eq_one`,
  `Papers.arxiv_2608_19550.exists_weightedQuasiArcMultiset_zmod_seventeen`: explicit weighted
  balanced quasi-arc realizations for $|F| \equiv 1 \pmod{4}$ and over $\mathbb{F}_{17}$
  ($a = 4$, length $40$, expected reads $68825857 / 19575738$).

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

* Section 4.1: `finsum_lines_fullTetra`,
  `multisetRecoveryExpectation_weightedFullTetraMultiset`,
  `worstCaseRecoveryExpectation_weightedFullTetraMultiset`.
* Section 4.2 (, finite-size comparison remark, and $G_4(a, a)$
  recovery-completeness remark): `finsum_lines_weakArc`,
  `multisetRecoveryExpectation_weightedQuasiArcMultiset`,
  `worstCaseRecoveryExpectation_weightedQuasiArcMultiset`,
  `multisetRecoveryExpectation_weightedQuasiArc_lt_fullTetra`,
  `worstCaseRecoveryExpectation_weightedQuasiArc_lt_fullTetra`,
  `span_pair_mem_joinLine_eq`, `span_face_edgeInterior_eq_of_isWeakCap`,
  `span_fourCycle_edgeInterior_eq_top_of_isWeakArc`.
* Section 5 (, $q \equiv 1 \pmod{4}$ and $\mathbb{F}_{17}$ at $a = 4$):
  `exists_weightedTetraWeakArc_of_card_mod_four_eq_one`,
  `exists_weightedQuasiArcMultiset_zmod_seventeen`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Line Incidence Sum for the Weighted Full Tetrahedron -/

section FullTetraLineSum

private lemma multisetSubspaceCount_weightedFullTetra_of_equiv {F : Type*} [Field F] [Fintype F]
    {L : Projectivization.Subspace F (Fin 4 → F)} (e : Option F ≃ {Q : PG 3 F // Q ∈ L})
    [DecidablePred fun x : Option F ↦ supportSize (e x).1 = 1]
    [DecidablePred fun x : Option F ↦ supportSize (e x).1 = 2] :
    multisetSubspaceCount (weightedFullTetraMultiset F) L =
      (Fintype.card F - 1) *
          (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 1)).card +
        (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 2)).card := by
  classical
  rw [weightedFullTetraMultiset_def, multisetSubspaceCount_def, Multiset.filter_add,
    Multiset.filter_nsmul, Multiset.card_add, Multiset.card_nsmul]
  have hstr : ∀ (j : ℕ) [DecidablePred fun x : Option F ↦ supportSize (e x).1 = j],
      (Multiset.filter (· ∈ L) (supportStratum 3 F j).val).card =
        (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = j)).card := by
    intro j _
    rw [Finset.filter_congr_decidable, ← Finset.filter_val, Finset.card_val]
    symm
    refine Finset.card_bij (fun x _ ↦ (e x).1)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨mem_supportStratum_iff.mpr (Finset.mem_filter.mp hx).2, (e x).2⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun Q hQ ↦ ?_)
    obtain ⟨hQS, hQL⟩ := Finset.mem_filter.mp hQ
    exact ⟨e.symm ⟨Q, hQL⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using mem_supportStratum_iff.mp hQS⟩,
      by simp⟩
  rw [hstr 1, hstr 2]

private lemma card_filter_lin_zero_nz' {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F) :
    (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ u + t * v = 0)).card =
      if v = 0 then (if u = 0 then Fintype.card F - 1 else 0)
      else if u = 0 then 0 else 1 := by
  simpa using card_filter_two_lin_zero (0 : F) 0 u v

private lemma card_filter_cell3_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ : F) :
    (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 2)).card =
      (if a₁ = 0 then 0 else 1) +
        (if a₂ = 0 then (if a₁ = 0 then Fintype.card F - 1 else 0)
         else if a₁ = 0 then 0 else 1) := by
  have hdisj : Disjoint (if a₁ = 0 then (∅ : Finset F) else {0})
      (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0)) :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      split_ifs at h1
      · exact absurd h1 (Finset.notMem_empty t)
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_singleton.mp h1)
  rw [show Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 2) =
        (if a₁ = 0 then ∅ else {0}) ∪
          Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0) by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases ht : t = 0
      · subst ht; by_cases ha1 : a₁ = 0 <;> simp [ha1]
      · by_cases ha1 : a₁ = 0 <;> by_cases hlin : a₁ + t * a₂ = 0 <;> simp [ht, ha1, hlin],
    Finset.card_union_of_disjoint hdisj, card_filter_lin_zero_nz']
  by_cases ha1 : a₁ = 0 <;> simp [ha1]

private lemma multisetSubspaceCount_fullTetra_cell3 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (a₁ a₂ : F) :
    multisetSubspaceCount (weightedFullTetraMultiset F)
        (lineSpan ![a₁, 0, 1, 0] ![a₂, 0, 0, 1]) =
      let q := Fintype.card F
      if a₁ = 0 then (if a₂ = 0 then 3 * (q - 1) else q)
      else if a₂ = 0 then q else 3 := by
  rw [multisetSubspaceCount_weightedFullTetra_of_equiv (cell3Equiv a₁ a₂), card_cell3_one,
    card_filter_option_split]
  simp only [supportSize_cell3_none, supportSize_cell3_some, card_filter_cell3_two]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp [ha1, ha2] <;> omega

private lemma multisetSubspaceCount_fullTetra_cell2 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (a₁ a₂ u : F) :
    multisetSubspaceCount (weightedFullTetraMultiset F)
        (lineSpan ![a₁, 1, u, 0] ![a₂, 0, 0, 1]) =
      let q := Fintype.card F
      if u = 0 then
        if a₁ = 0 then (if a₂ = 0 then 3 * (q - 1) else q)
        else if a₂ = 0 then q else 3
      else
        if a₂ = 0 then (if a₁ = 0 then q else q - 1)
        else if a₁ = 0 then 2 else 1 := by
  rw [multisetSubspaceCount_weightedFullTetra_of_equiv (cell2Equiv a₁ a₂ u), card_cell2_one,
    card_filter_option_split]
  simp only [supportSize_cell2_none, supportSize_cell2_some]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hu : u = 0
  · subst hu
    simp only [ite_true, add_zero, card_filter_cell3_two]
    by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp [ha1, ha2] <;> omega
  · have h2b : (Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 2)).card = if a₁ = 0 then 1 else 0 := by
      rw [show Finset.univ.filter (fun t : F ↦
          (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
            (if t = 0 then 0 else 1) = 2) = if a₁ = 0 then {0} else ∅ by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, ite_false]
        by_cases ht : t = 0 <;> by_cases ha1 : a₁ = 0 <;> simp [ht, ha1]]
      by_cases ha1 : a₁ = 0 <;> simp [ha1]
    rw [h2b]
    by_cases ha1 : a₁ = 0
    · by_cases ha2 : a₂ = 0
      · simp [hu, ha1, ha2]; omega
      · simp [hu, ha1, ha2]
    · by_cases ha2 : a₂ = 0 <;> simp [hu, ha1, ha2]


private lemma multisetSubspaceCount_fullTetra_cell1 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (a₁ a₂ u v : F) :
    multisetSubspaceCount (weightedFullTetraMultiset F)
        (lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v]) =
      let q := Fintype.card F
      ((if a₂ = 0 ∧ v = 0 then 1 else 0) + (if a₁ = 0 ∧ u = 0 then 1 else 0)) * (q - 1) +
        ((if (a₂ = 0) ≠ (v = 0) then 1 else 0) + (if (a₁ = 0) ≠ (u = 0) then 1 else 0) +
          (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)).card) := by
  rw [multisetSubspaceCount_weightedFullTetra_of_equiv (cell1Equiv a₁ a₂ u v), card_cell1_one,
    card_filter_option_split]
  simp only [supportSize_cell1_none, supportSize_cell1_some]
  have h2n : (if (if a₂ = 0 then 0 else 1) + 1 + (if v = 0 then 0 else 1) = 2 then 1 else 0) =
      if (a₂ = 0) ≠ (v = 0) then 1 else 0 := by
    by_cases ha2 : a₂ = 0 <;> by_cases hv : v = 0 <;> simp [ha2, hv]
  have h2s : (Finset.univ.filter (fun t : F ↦
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
        (if u + t * v = 0 then 0 else 1) = 2)).card =
      (if (a₁ = 0) ≠ (u = 0) then 1 else 0) +
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)).card := by
    have hdisj : Disjoint (if (a₁ = 0) ≠ (u = 0) then ({0} : Finset F) else ∅)
        (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)) :=
      Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        split_ifs at h1
        · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_singleton.mp h1)
        · exact absurd h1 (Finset.notMem_empty t)
    rw [show Finset.univ.filter (fun t : F ↦
          (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
            (if u + t * v = 0 then 0 else 1) = 2) =
          (if (a₁ = 0) ≠ (u = 0) then {0} else ∅) ∪
            Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0) by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases ht : t = 0
        · subst ht; by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;> simp [ha1, hu]
        · by_cases h1 : a₁ + t * a₂ = 0 <;> by_cases h2 : u + t * v = 0 <;>
            by_cases hxor : (a₁ = 0) ≠ (u = 0) <;> simp [ht, h1, h2, hxor],
      Finset.card_union_of_disjoint hdisj]
    by_cases hxor : (a₁ = 0) ≠ (u = 0) <;> simp [hxor]
  rw [h2n, h2s]; ring

private lemma sum_cell3_fullTetra (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    let f := binomialRatioSum (10 * (q - 1))
    (∑ x : F × F, f (multisetSubspaceCount (weightedFullTetraMultiset F)
        (lineSpan ![x.1, 0, 1, 0] ![x.2, 0, 0, 1]))) =
      f (3 * (q - 1)) + 2 * ((q - 1 : ℕ) : ℝ) * f q +
        (((q - 1) ^ 2 : ℕ) : ℝ) * f 3 := by
  classical
  intro q f
  rw [Fintype.sum_prod_type]
  simp_rw [multisetSubspaceCount_fullTetra_cell3]
  have hinner : ∀ a₁ : F, (∑ a₂ : F, f (if a₁ = 0 then
        (if a₂ = 0 then 3 * (Fintype.card F - 1) else Fintype.card F)
      else if a₂ = 0 then Fintype.card F else 3)) =
      if a₁ = 0 then f (3 * (q - 1)) + ((q - 1 : ℕ) : ℝ) * f q
      else f q + ((q - 1 : ℕ) : ℝ) * f 3 := fun a₁ ↦ by
    by_cases ha1 : a₁ = 0 <;> simp only [ha1, ite_true, ite_false]
    · exact sum_univ_eq_zero_add_nz (by simp [q]) fun a₂ ha2 ↦ by simp [ha2, q]
    · exact sum_univ_eq_zero_add_nz (by simp [q]) fun a₂ ha2 ↦ by simp [ha2]
  simp_rw [hinner]
  rw [sum_univ_eq_zero_add_nz (a := f (3 * (q - 1)) + ((q - 1 : ℕ) : ℝ) * f q)
    (b := f q + ((q - 1 : ℕ) : ℝ) * f 3) (by simp) fun a₁ ha1 ↦ by simp [ha1]]
  dsimp only [q]; push_cast; ring

private lemma sum_cell2_fullTetra (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    let f := binomialRatioSum (10 * (q - 1))
    (∑ x : F × F × F, f (multisetSubspaceCount (weightedFullTetraMultiset F)
        (lineSpan ![x.1, 1, x.2.2, 0] ![x.2.1, 0, 0, 1]))) =
      f (3 * (q - 1)) + 3 * ((q - 1 : ℕ) : ℝ) * f q +
        (((q - 1) ^ 2 : ℕ) : ℝ) * f (q - 1) + (((q - 1) ^ 2 : ℕ) : ℝ) * f 3 := by
  classical
  intro q f
  have hf1 : f 1 = 0 := binomialRatioSum_eq_zero_of_le_two (by decide)
  have hf2 : f 2 = 0 := binomialRatioSum_eq_zero_of_le_two (by decide)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, multisetSubspaceCount_fullTetra_cell2]
  have hinner : ∀ a₁ a₂ : F, (∑ u : F, f (if u = 0 then
        if a₁ = 0 then (if a₂ = 0 then 3 * (Fintype.card F - 1) else Fintype.card F)
        else if a₂ = 0 then Fintype.card F else 3
      else if a₂ = 0 then (if a₁ = 0 then Fintype.card F else Fintype.card F - 1)
      else if a₁ = 0 then 2 else 1)) =
      (if a₁ = 0 then (if a₂ = 0 then f (3 * (q - 1)) else f q)
       else if a₂ = 0 then f q else f 3) +
      ((q - 1 : ℕ) : ℝ) *
        (if a₂ = 0 then (if a₁ = 0 then f q else f (q - 1)) else 0) := fun a₁ a₂ ↦ by
    refine sum_univ_eq_zero_add_nz ?_ fun u hu ↦ ?_
    · by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp [ha1, ha2, q]
    · by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp [hu, ha1, ha2, q, hf1, hf2]
  simp_rw [hinner]
  have hsum2 : ∀ a₁ : F, (∑ a₂ : F,
      ((if a₁ = 0 then (if a₂ = 0 then f (3 * (q - 1)) else f q)
        else if a₂ = 0 then f q else f 3) +
       ((q - 1 : ℕ) : ℝ) * (if a₂ = 0 then (if a₁ = 0 then f q else f (q - 1)) else 0))) =
      if a₁ = 0 then f (3 * (q - 1)) + 2 * ((q - 1 : ℕ) : ℝ) * f q
      else f q + ((q - 1 : ℕ) : ℝ) * f 3 + ((q - 1 : ℕ) : ℝ) * f (q - 1) := fun a₁ ↦ by
    by_cases ha1 : a₁ = 0 <;> simp only [ha1, ite_true, ite_false]
    · rw [sum_univ_eq_zero_add_nz (a := f (3 * (q - 1)) + ((q - 1 : ℕ) : ℝ) * f q)
        (b := f q) (by simp) fun a₂ ha2 ↦ by simp [ha2]]
      ring
    · rw [sum_univ_eq_zero_add_nz (a := f q + ((q - 1 : ℕ) : ℝ) * f (q - 1))
        (b := f 3) (by simp) fun a₂ ha2 ↦ by simp [ha2]]
      ring
  simp_rw [hsum2]
  rw [sum_univ_eq_zero_add_nz (a := f (3 * (q - 1)) + 2 * ((q - 1 : ℕ) : ℝ) * f q)
    (b := f q + ((q - 1 : ℕ) : ℝ) * f 3 + ((q - 1 : ℕ) : ℝ) * f (q - 1))
    (by simp) fun a₁ ha1 ↦ by simp [ha1]]
  dsimp only [q]; push_cast; ring

private lemma sum_cell1_fullTetra (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    let f := binomialRatioSum (10 * (q - 1))
    (∑ x : F × F × F × F, f (multisetSubspaceCount (weightedFullTetraMultiset F)
        (lineSpan ![x.1, 1, 0, x.2.2.1] ![x.2.1, 0, 1, x.2.2.2]))) =
      f (3 * (q - 1)) + 4 * ((q - 1 : ℕ) : ℝ) * f q +
        2 * (((q - 1) ^ 2 : ℕ) : ℝ) * f (q - 1) + 2 * (((q - 1) ^ 2 : ℕ) : ℝ) * f 3 := by
  classical
  intro q f
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hf0 : f 0 = 0 := binomialRatioSum_eq_zero_of_le_two (by decide)
  have hf1 : f 1 = 0 := binomialRatioSum_eq_zero_of_le_two (by decide)
  have hf2 : f 2 = 0 := binomialRatioSum_eq_zero_of_le_two (by decide)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, multisetSubspaceCount_fullTetra_cell1, card_filter_two_lin_zero]
  have hsum_v : ∀ a₁ a₂ u : F,
      (∑ v : F, f (((if a₂ = 0 ∧ v = 0 then 1 else 0) +
          (if a₁ = 0 ∧ u = 0 then 1 else 0)) * (Fintype.card F - 1) +
          ((if (a₂ = 0) ≠ (v = 0) then 1 else 0) + (if (a₁ = 0) ≠ (u = 0) then 1 else 0) +
            (if a₂ = 0 then
              if a₁ = 0 then (if v = 0 then (if u = 0 then Fintype.card F - 1 else 0)
                else if u = 0 then 0 else 1) else 0
             else if a₁ = 0 then 0 else if a₁ * v = a₂ * u then 1 else 0)))) =
      if a₁ = 0 then
        if u = 0 then
          if a₂ = 0 then f (3 * (q - 1)) + ((q - 1 : ℕ) : ℝ) * f q
          else f q + ((q - 1 : ℕ) : ℝ) * f (q - 1)
        else
          if a₂ = 0 then f q + ((q - 1 : ℕ) : ℝ) * f 3 else 0
      else
        if u = 0 then
          if a₂ = 0 then f q else f 3
        else
          if a₂ = 0 then f (q - 1) else 0 := fun a₁ a₂ u ↦ by
    by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;> by_cases ha2 : a₂ = 0 <;>
      simp only [ha1, hu, ha2, ite_true, ite_false]
    · rw [sum_univ_eq_zero_add_nz (a := f (3 * (q - 1))) (b := f q)
        (by simp; congr 1; dsimp only [q]; omega)
        (fun v hv ↦ by simp [hv]; congr 1; dsimp only [q]; omega)]
    · rw [sum_univ_eq_zero_add_nz (a := f q) (b := f (q - 1))
        (by simp; congr 1; dsimp only [q]; omega) (fun v hv ↦ by simp [hv]; rfl)]
    · rw [sum_univ_eq_zero_add_nz (a := f q) (b := f 3)
        (by simp; congr 1; dsimp only [q]; omega) (fun v hv ↦ by simp [hv])]
    · rw [sum_univ_eq_zero_add_nz (a := 0) (b := 0) (by simp [hf2]) (fun v hv ↦ by simp [hv, hf1])]
      ring
    · rw [sum_univ_eq_zero_add_nz (a := f q) (b := 0)
        (by simp; congr 1; dsimp only [q]; omega) (fun v hv ↦ by simp [hv, hf2])]
      ring
    · rw [sum_univ_eq_zero_add_nz (a := f 3) (b := 0) (by simp)
        (fun v hv ↦ by simp [hv, ha1, hf1])]
      ring
    · rw [sum_univ_eq_zero_add_nz (a := f (q - 1)) (b := 0) (by simp; rfl)
        (fun v hv ↦ by simp [hv, hf1])]
      ring
    · rw [sum_univ_eq_zero_add_nz (a := 0) (b := 0) (by simp [ha2, hu, hf1]) fun v hv ↦ by
        simp only [hv, ite_false, and_false, add_zero, zero_mul, ne_eq, zero_add]
        by_cases hdet : a₁ * v = a₂ * u <;> simp [hdet, hf0, hf1]]
      ring
  simp_rw [hsum_v]
  have hsum_u : ∀ a₁ a₂ : F,
      (∑ u : F, if a₁ = 0 then
          if u = 0 then
            if a₂ = 0 then f (3 * (q - 1)) + ((q - 1 : ℕ) : ℝ) * f q
            else f q + ((q - 1 : ℕ) : ℝ) * f (q - 1)
          else if a₂ = 0 then f q + ((q - 1 : ℕ) : ℝ) * f 3 else 0
        else
          if u = 0 then if a₂ = 0 then f q else f 3
          else if a₂ = 0 then f (q - 1) else 0) =
      if a₁ = 0 then
        if a₂ = 0 then
          f (3 * (q - 1)) + 2 * ((q - 1 : ℕ) : ℝ) * f q + (((q - 1) ^ 2 : ℕ) : ℝ) * f 3
        else f q + ((q - 1 : ℕ) : ℝ) * f (q - 1)
      else
        if a₂ = 0 then f q + ((q - 1 : ℕ) : ℝ) * f (q - 1) else f 3 := fun a₁ a₂ ↦ by
    by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp only [ha1, ha2, ite_true, ite_false]
    · rw [sum_univ_eq_zero_add_nz (a := f (3 * (q - 1)) + ((q - 1 : ℕ) : ℝ) * f q)
        (b := f q + ((q - 1 : ℕ) : ℝ) * f 3) (by simp) fun u hu ↦ by simp [hu]]
      dsimp only [q]; push_cast; ring
    · rw [sum_univ_eq_zero_add_nz (a := f q + ((q - 1 : ℕ) : ℝ) * f (q - 1))
        (b := 0) (by simp) fun u hu ↦ by simp [hu]]
      ring
    · rw [sum_univ_eq_zero_add_nz (a := f q) (b := f (q - 1)) (by simp) fun u hu ↦ by simp [hu]]
    · rw [sum_univ_eq_zero_add_nz (a := f 3) (b := 0) (by simp) fun u hu ↦ by simp [hu]]
      ring
  simp_rw [hsum_u]
  have hsum_a2 : ∀ a₁ : F,
      (∑ a₂ : F, if a₁ = 0 then
          if a₂ = 0 then
            f (3 * (q - 1)) + 2 * ((q - 1 : ℕ) : ℝ) * f q + (((q - 1) ^ 2 : ℕ) : ℝ) * f 3
          else f q + ((q - 1 : ℕ) : ℝ) * f (q - 1)
        else
          if a₂ = 0 then f q + ((q - 1 : ℕ) : ℝ) * f (q - 1) else f 3) =
      if a₁ = 0 then
        f (3 * (q - 1)) + 3 * ((q - 1 : ℕ) : ℝ) * f q +
          (((q - 1) ^ 2 : ℕ) : ℝ) * f (q - 1) + (((q - 1) ^ 2 : ℕ) : ℝ) * f 3
      else
        f q + ((q - 1 : ℕ) : ℝ) * f (q - 1) + ((q - 1 : ℕ) : ℝ) * f 3 := fun a₁ ↦ by
    by_cases ha1 : a₁ = 0 <;> simp only [ha1, ite_true, ite_false]
    · rw [sum_univ_eq_zero_add_nz
        (a := f (3 * (q - 1)) + 2 * ((q - 1 : ℕ) : ℝ) * f q + (((q - 1) ^ 2 : ℕ) : ℝ) * f 3)
        (b := f q + ((q - 1 : ℕ) : ℝ) * f (q - 1)) (by simp) fun a₂ ha2 ↦ by simp [ha2]]
      dsimp only [q]; push_cast; ring
    · rw [sum_univ_eq_zero_add_nz (a := f q + ((q - 1 : ℕ) : ℝ) * f (q - 1))
        (b := f 3) (by simp) fun a₂ ha2 ↦ by simp [ha2]]
  simp_rw [hsum_a2]
  rw [sum_univ_eq_zero_add_nz
    (a := f (3 * (q - 1)) + 3 * ((q - 1 : ℕ) : ℝ) * f q +
      (((q - 1) ^ 2 : ℕ) : ℝ) * f (q - 1) + (((q - 1) ^ 2 : ℕ) : ℝ) * f 3)
    (b := f q + ((q - 1 : ℕ) : ℝ) * f (q - 1) + ((q - 1 : ℕ) : ℝ) * f 3)
    (by simp) fun a₁ ha1 ↦ by simp [ha1]]
  dsimp only [q]; push_cast; ring

/-- Line binomial-ratio incidence sum $\sum_{\ell \not\ni P_0} T_{10(q-1)}(c_\ell)$ for
`weightedFullTetraMultiset F`. -/
theorem finsum_lines_fullTetra (F : Type*) [Field F] [Fintype F] :
    (∑ᶠ L ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ W},
        binomialRatioSum (10 * (Fintype.card F - 1))
          (multisetSubspaceCount (weightedFullTetraMultiset F) L)) =
      3 * binomialRatioSum (10 * (Fintype.card F - 1)) (3 * (Fintype.card F - 1)) +
        9 * ((Fintype.card F : ℝ) - 1) *
          binomialRatioSum (10 * (Fintype.card F - 1)) (Fintype.card F) +
        3 * ((Fintype.card F : ℝ) - 1) ^ 2 *
          binomialRatioSum (10 * (Fintype.card F - 1)) (Fintype.card F - 1) +
        4 * ((Fintype.card F : ℝ) - 1) ^ 2 *
          binomialRatioSum (10 * (Fintype.card F - 1)) 3 := by
  rw [finsum_lines_eq_sum_cells, sum_cell1_fullTetra, sum_cell2_fullTetra, sum_cell3_fullTetra]
  have hqm1 : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F), Nat.cast_one]
  push_cast; rw [hqm1]; ring

end FullTetraLineSum

/-! ### 2. Line Incidence Sum for Weighted Balanced Quasi-Arcs -/

section WeakArcLineSum

private lemma ne01 : (0 : Fin 4) ≠ 1 := by decide
private lemma ne02 : (0 : Fin 4) ≠ 2 := by decide
private lemma ne03 : (0 : Fin 4) ≠ 3 := by decide
private lemma ne12 : (1 : Fin 4) ≠ 2 := by decide
private lemma ne13 : (1 : Fin 4) ≠ 3 := by decide
private lemma ne23 : (2 : Fin 4) ≠ 3 := by decide

private lemma card_edgeParam_of_balanced {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) {i j : Fin 4} (hij : i ≠ j)
    [DecidablePred fun x : Fˣ ↦ edgePt hij x ∈ S] :
    (Finset.univ.filter (fun x : Fˣ ↦ edgePt hij x ∈ S)).card = a := by
  classical
  rw [Finset.filter_congr_decidable, ← Set.ncard_coe_finset]
  have himg : edgePt hij '' ((Finset.univ.filter (fun x : Fˣ ↦ edgePt hij x ∈ S) : Finset Fˣ) :
      Set Fˣ) = S ∩ edgeInterior (fundamentalPoint 3 F) i j := by
    ext Q; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff]
    refine ⟨fun ⟨x, hxS, hxQ⟩ ↦ ⟨hxQ ▸ hxS, hxQ ▸ edgePt_mem_edgeInterior hij x⟩,
      fun ⟨hQS, hQE⟩ ↦ ?_⟩
    obtain ⟨x, hQx⟩ := exists_edgePt_of_mem_edgeInterior hij hQE
    exact ⟨x, hQx ▸ hQS, hQx.symm⟩
  rw [← Set.ncard_image_of_injective _ (edgePt_injective hij), himg]
  exact ((isBalancedTetraEdgeSet_iff.mp hB).2.2 i j hij).2

private lemma sum_units_ite_edgePt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) {i j : Fin 4} (hij : i ≠ j)
    (φ : Fˣ ≃ Fˣ) (f : ℕ → ℝ) [DecidablePred fun x : Fˣ ↦ edgePt hij (φ x) ∈ S] :
    (∑ x : Fˣ, f (a + if edgePt hij (φ x) ∈ S then 1 else 0)) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
  classical
  let P (x : Fˣ) : Prop := edgePt hij (φ x) ∈ S
  have hA_card : (Finset.univ.filter P).card = a := by
    have hbij : (Finset.univ.filter P).card =
        (Finset.univ.filter (fun y : Fˣ ↦ edgePt hij y ∈ S)).card :=
      Finset.card_bij (fun x _ ↦ φ x)
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun y hy ↦ ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [P] using (Finset.mem_filter.mp hy).2⟩, φ.apply_symm_apply y⟩)
    rw [hbij, card_edgeParam_of_balanced hB]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have h1 : (∑ x ∈ Finset.univ.filter P,
      f (a + if edgePt hij (φ x) ∈ S then 1 else 0)) = (a : ℝ) * f (a + 1) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ f (a + 1)) fun x hx ↦ by
        have h : edgePt hij (φ x) ∈ S := (Finset.mem_filter.mp hx).2
        simp [h],
      Finset.sum_const, nsmul_eq_mul, hA_card]
  have h2 : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x),
      f (a + if edgePt hij (φ x) ∈ S then 1 else 0)) =
      ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ f a) fun x hx ↦ by
        have h : edgePt hij (φ x) ∉ S := (Finset.mem_filter.mp hx).2
        simp [h],
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Fˣ)) P
    rw [hA_card, Finset.card_univ, Fintype.card_units] at hcomp
    have hr := congr_arg (Nat.cast (R := ℝ)) hcomp
    rw [Nat.cast_add, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F), Nat.cast_one] at hr
    linarith
  exact congr_arg₂ (· + ·) h1 h2

private lemma binomialRatioSum_line_of_disjoint_range {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hcap : IsWeakCap (fundamentalPoint 3 F) S)
    {L : Projectivization.Subspace F (Fin 4 → F)} (hL : IsProjectiveLine L)
    (hdisj : ∀ i : Fin 4, fundamentalPoint 3 F i ∉ L) :
    binomialRatioSum (10 * a) (multisetSubspaceCount (weightedQuasiArcMultiset a S) L) = 0 := by
  have hgen : IsGeneralLine (fundamentalPoint 3 F) L := isGeneralLine_iff.mpr ⟨hL, hdisj⟩
  have hle2 : Set.ncard ((L : Set (PG 3 F)) ∩ S) ≤ 2 := ((isWeakCap_iff.mp hcap) L hgen).2
  have hverts : {i : Fin 4 | fundamentalPoint 3 F i ∈ L} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr hdisj
  have hmsc : multisetSubspaceCount (weightedQuasiArcMultiset a S) L ≤ 2 := by
    rw [multisetSubspaceCount_weightedQuasiArcMultiset, hverts, Set.ncard_empty, mul_zero,
      zero_add]
    exact (Set.ncard_le_ncard (Set.inter_subset_inter_right _ Set.sdiff_subset)
      (Set.toFinite _)).trans hle2
  exact binomialRatioSum_eq_zero_of_le_two hmsc

private lemma forall_notMem_of_card_supportSize_one_eq_zero {F : Type*} [Field F] [Fintype F]
    {L : Projectivization.Subspace F (Fin 4 → F)} (e : Option F ≃ {Q : PG 3 F // Q ∈ L})
    (h0 : (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 1)).card = 0) :
    ∀ i : Fin 4, fundamentalPoint 3 F i ∉ L := fun i hi ↦ by
  have hx : e.symm ⟨fundamentalPoint 3 F i, hi⟩ ∈
      Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  rw [Finset.card_eq_zero] at h0
  exact absurd (h0 ▸ hx) (Finset.notMem_empty _)

private lemma lineSpan_eq_joinLine_fundamentalPoint {F : Type*} [Field F] (i j : Fin 4) :
    lineSpan (Pi.single i (1 : F)) (Pi.single j (1 : F)) =
      Projectivization.joinLine (fundamentalPoint 3 F i) (fundamentalPoint 3 F j) := by
  apply Projectivization.Subspace.submodule.injective
  rw [lineSpan_def, Projectivization.Subspace.submodule.apply_symm_apply,
    Projectivization.submodule_joinLine, fundamentalPoint_def, fundamentalPoint_def,
    Projectivization.submodule_mk, Projectivization.submodule_mk, ← Submodule.span_union,
    Set.singleton_union]

private lemma count_lineSpan_single_eq {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) {i j : Fin 4} (hij : i ≠ j)
    {v₁ v₂ : Fin 4 → F} (hv₁ : v₁ = Pi.single i 1) (hv₂ : v₂ = Pi.single j 1) :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) (lineSpan v₁ v₂) = 3 * a := by
  rw [hv₁, hv₂, lineSpan_eq_joinLine_fundamentalPoint]
  exact multisetSubspaceCount_joinLine_fundamentalPoint hB hij

private lemma multisetSubspaceCount_weightedQuasiArc_of_equiv {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    {L : Projectivization.Subspace F (Fin 4 → F)} (e : Option F ≃ {Q : PG 3 F // Q ∈ L})
    [DecidablePred fun x : Option F ↦ supportSize (e x).1 = 1]
    [DecidablePred fun x : Option F ↦ supportSize (e x).1 = 2 ∧ (e x).1 ∈ S] :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) L =
      a * (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 1)).card +
        (Finset.univ.filter (fun x : Option F ↦
          supportSize (e x).1 = 2 ∧ (e x).1 ∈ S)).card := by
  classical
  rw [multisetSubspaceCount_weightedQuasiArcMultiset, Finset.filter_congr_decidable,
    Finset.filter_congr_decidable]
  have h1 : Set.ncard {i : Fin 4 | fundamentalPoint 3 F i ∈ L} =
      (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 1)).card := by
    have h1s : ({i : Fin 4 | fundamentalPoint 3 F i ∈ L} : Set (Fin 4)) =
        (Finset.univ.filter (fun i : Fin 4 ↦ fundamentalPoint 3 F i ∈ L) : Finset (Fin 4)) := by
      ext; simp
    rw [h1s, Set.ncard_coe_finset]
    refine Finset.card_bij (fun i hi ↦ e.symm ⟨fundamentalPoint 3 F i, (Finset.mem_filter.mp hi).2⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun i₁ _ i₂ _ h ↦ injective_fundamentalPoint 3 F
        (congr_arg Subtype.val (e.symm.injective h)))
      (fun x hx ↦ ?_)
    obtain ⟨i, hi_eq⟩ := supportSize_eq_one_iff.mp (Finset.mem_filter.mp hx).2
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq ▸ (e x).2⟩, ?_⟩
    exact e.symm_apply_eq.mpr (Subtype.ext hi_eq)
  have h2 : Set.ncard ((L : Set (PG 3 F)) ∩ (S \ Set.range (fundamentalPoint 3 F))) =
      (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 2 ∧ (e x).1 ∈ S)).card := by
    rw [← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (Subtype.val_injective.comp e.injective)]
    refine congr_arg Set.ncard ?_
    ext Q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_sdiff, Set.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, not_exists]
    refine ⟨fun ⟨hQL, hQS, hnotP⟩ ↦ ?_, fun ⟨x, ⟨hs2, hxS⟩, hxQ⟩ ↦ ?_⟩
    · have hle2 := mem_simplexEdges_fundamentalPoint_iff.mp
        ((isBalancedTetraEdgeSet_iff.mp hB).2.1 hQS)
      have hne1 : supportSize Q ≠ 1 := fun h1 ↦
        let ⟨y, hy⟩ := supportSize_eq_one_iff.mp h1; hnotP y hy
      have hge1 := one_le_supportSize Q
      refine ⟨e.symm ⟨Q, hQL⟩, ⟨?_, ?_⟩, by simp⟩
      · simp; omega
      · simpa using hQS
    · dsimp only [Function.comp_apply] at hxQ
      refine ⟨hxQ ▸ (e x).2, hxQ ▸ hxS, fun i hi ↦ ?_⟩
      have h1 : supportSize (e x).1 = 1 := by rw [hxQ, ← hi, supportSize_fundamentalPoint]
      omega
  rw [h1, h2]

private lemma multisetSubspaceCount_line_one_vertex_edge {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    {L : Projectivization.Subspace F (Fin 4 → F)} (e : Option F ≃ {Q : PG 3 F // Q ∈ L})
    [DecidablePred fun x : Option F ↦ supportSize (e x).1 = 1]
    (h1 : (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 1)).card = 1)
    {x₀ : Option F} {Q : PG 3 F} (hx₀ : (e x₀).1 = Q) (hsQ : supportSize Q = 2)
    (hother : ∀ x : Option F, x ≠ x₀ → supportSize (e x).1 ≠ 2) [Decidable (Q ∈ S)] :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) L = a + if Q ∈ S then 1 else 0 := by
  classical
  rw [multisetSubspaceCount_weightedQuasiArc_of_equiv hB e, Finset.filter_congr_decidable, h1,
    mul_one]
  congr 1
  rw [show Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 2 ∧ (e x).1 ∈ S) =
      if Q ∈ S then {x₀} else ∅ by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x = x₀
    · subst hx; rw [hx₀]; by_cases hQS : Q ∈ S <;> simp [hQS, hsQ]
    · by_cases hQS : Q ∈ S <;> simp [hx, hQS, hother x hx]]
  by_cases hQS : Q ∈ S <;> simp [hQS]

private lemma multisetSubspaceCount_line_one_vertex_empty {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    {L : Projectivization.Subspace F (Fin 4 → F)} (e : Option F ≃ {Q : PG 3 F // Q ∈ L})
    [DecidablePred fun x : Option F ↦ supportSize (e x).1 = 1]
    (h1 : (Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 1)).card = 1)
    (hnone : ∀ x : Option F, supportSize (e x).1 ≠ 2) :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) L = a := by
  classical
  rw [multisetSubspaceCount_weightedQuasiArc_of_equiv hB e, h1, mul_one]
  have hemp : Finset.univ.filter (fun x : Option F ↦ supportSize (e x).1 = 2 ∧ (e x).1 ∈ S) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x _ ⟨h2, _⟩ ↦ hnone x h2
  rw [hemp, Finset.card_empty, add_zero]

private lemma mk_eq_edgePt_of_pair {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j)
    {v : Fin 4 → F} (hv : v ≠ 0) (hi : v i ≠ 0)
    (hother : ∀ k : Fin 4, k ≠ i → k ≠ j → v k = 0) (x : Fˣ) (hx : (x : F) = v j * (v i)⁻¹) :
    Projectivization.mk F v hv = edgePt hij x := by
  rw [edgePt_def, Projectivization.mk_eq_mk_iff']
  refine ⟨v i, funext fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simp [Pi.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm,
        Pi.single_eq_same, zero_add, mul_one, hx]
      rw [mul_left_comm, mul_inv_cancel₀ hi, mul_one]
    · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hother k hki hkj]

private lemma sum_units_lineSpan_one_vertex_edge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    {L : Fˣ → Projectivization.Subspace F (Fin 4 → F)}
    (e : ∀ x : Fˣ, Option F ≃ {Q : PG 3 F // Q ∈ L x})
    (h1 : ∀ x : Fˣ,
      (Finset.univ.filter (fun y : Option F ↦ supportSize (e x y).1 = 1)).card = 1)
    {i j : Fin 4} (hij : i ≠ j) (φ : Fˣ ≃ Fˣ) (x₀ : Option F)
    (hx₀ : ∀ x : Fˣ, (e x x₀).1 = edgePt hij (φ x))
    (hother : ∀ x : Fˣ, ∀ y : Option F, y ≠ x₀ → supportSize (e x y).1 ≠ 2) (f : ℕ → ℝ) :
    (∑ x : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S) (L x))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
  classical
  have hsQ : ∀ x : Fˣ, supportSize (edgePt hij (φ x)) = 2 := fun _ ↦ by
    rw [supportSize_def, pointSupport_edgePt hij, Finset.card_pair hij]
  have hpt : ∀ x : Fˣ, multisetSubspaceCount (weightedQuasiArcMultiset a S) (L x) =
      a + if edgePt hij (φ x) ∈ S then 1 else 0 := fun x ↦
    multisetSubspaceCount_line_one_vertex_edge hB (e x) (h1 x) (hx₀ x) (hsQ x) (hother x)
  simp_rw [hpt]
  exact sum_units_ite_edgePt hB hij φ f

private lemma sum_cell3_weakArc {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    (hcap : IsWeakCap (fundamentalPoint 3 F) S) :
    let f := binomialRatioSum (10 * a)
    (∑ x : F × F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![x.1, 0, 1, 0] ![x.2, 0, 0, 1]))) =
      f (3 * a) + 2 * (a : ℝ) * f (a + 1) + 2 * ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
  classical
  intro f
  rw [Fintype.sum_prod_type, sum_univ_zero_add_units]
  have h00 : f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(0 : F), 0, 1, 0] ![0, 0, 0, 1])) = f (3 * a) := by
    rw [count_lineSpan_single_eq hB ne23 (by ext k; fin_cases k <;> rfl)
      (by ext k; fin_cases k <;> rfl)]
  have h0_nz : (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 0, 1, 0] ![(u : F), 0, 0, 1]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun u ↦ cell3Equiv 0 (u : F))
      (fun u ↦ by rw [card_cell3_one]; simp [u.ne_zero]) ne03 (Equiv.inv Fˣ) none
      (fun u ↦ (cell3Equiv_none_eq_mk 0 (u : F) (fun h ↦ one_ne_zero (congr_fun h 3))).trans
        (mk_eq_edgePt_of_pair ne03 _ u.ne_zero
          (fun k h0 h3 ↦ by fin_cases k <;> simp_all) u⁻¹ (by simp)))
      (fun u y hne ↦ by
        rcases y with _ | t
        · exact (hne rfl).elim
        · rw [supportSize_cell3_some]; by_cases ht : t = 0 <;> simp [ht, u.ne_zero]) f
  have h_nz0 : (∑ a₁ : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(a₁ : F), 0, 1, 0] ![0, 0, 0, 1]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun a₁ ↦ cell3Equiv (a₁ : F) 0)
      (fun a₁ ↦ by rw [card_cell3_one]; simp [a₁.ne_zero]) ne02 (Equiv.inv Fˣ) (some 0)
      (fun a₁ ↦ (cell3Equiv_some_zero_eq_mk (a₁ : F) 0
          (fun h ↦ one_ne_zero (congr_fun h 2))).trans
        (mk_eq_edgePt_of_pair ne02 _ (by simp [a₁.ne_zero])
          (fun k h0 h2 ↦ by fin_cases k <;> simp_all) a₁⁻¹ (by simp)))
      (fun a₁ y hne ↦ by
        rcases y with _ | t
        · rw [supportSize_cell3_none]; simp
        · have ht : t ≠ 0 := fun h0 ↦ hne (congr_arg some h0)
          rw [supportSize_cell3_some]; simp [ht, a₁.ne_zero]) f
  have h_nznz : ∀ a₁ a₂ : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(a₁ : F), 0, 1, 0] ![(a₂ : F), 0, 0, 1])) = 0 := fun a₁ a₂ ↦
    binomialRatioSum_line_of_disjoint_range hcap
      (lineSpan_finrank_and_notMem (i := 2) (j := 3) (by decide) (by decide) rfl rfl rfl rfl).1
      (forall_notMem_of_card_supportSize_one_eq_zero (cell3Equiv (a₁ : F) (a₂ : F))
        (by rw [card_cell3_one]; simp [a₁.ne_zero, a₂.ne_zero]))
  rw [sum_univ_zero_add_units, h00, h0_nz]
  simp_rw [sum_univ_zero_add_units, Finset.sum_add_distrib, h_nz0, h_nznz,
    Finset.sum_const_zero, add_zero]
  ring

private lemma sum_cell2_weakArc {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    (hcap : IsWeakCap (fundamentalPoint 3 F) S) :
    let f := binomialRatioSum (10 * a)
    (∑ x : F × F × F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![x.1, 1, x.2.2, 0] ![x.2.1, 0, 0, 1]))) =
      f (3 * a) + 3 * (a : ℝ) * f (a + 1) +
        (3 * ((Fintype.card F : ℝ) - 1 - (a : ℝ)) +
          ((Fintype.card F : ℝ) - 1) ^ 2) * f a := by
  classical
  intro f
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h000 : f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(0 : F), 1, 0, 0] ![0, 0, 0, 1])) = f (3 * a) := by
    rw [count_lineSpan_single_eq hB ne13 (by ext k; fin_cases k <;> rfl)
      (by ext k; fin_cases k <;> rfl)]
  have h0_nz_0 : (∑ a₂ : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 1, 0, 0] ![(a₂ : F), 0, 0, 1]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun a₂ ↦ cell2Equiv 0 (a₂ : F) 0)
      (fun a₂ ↦ by rw [card_cell2_one]; simp [a₂.ne_zero]) ne03 (Equiv.inv Fˣ) none
      (fun a₂ ↦ (cell2Equiv_none_eq_mk 0 (a₂ : F) 0
          (fun h ↦ one_ne_zero (congr_fun h 3))).trans
        (mk_eq_edgePt_of_pair ne03 _ a₂.ne_zero
          (fun k h0 h3 ↦ by fin_cases k <;> simp_all) a₂⁻¹ (by simp)))
      (fun a₂ y hne ↦ by
        rcases y with _ | t
        · exact (hne rfl).elim
        · rw [supportSize_cell2_some]; by_cases ht : t = 0 <;> simp [ht, a₂.ne_zero]) f
  have h_nz_00 : (∑ a₁ : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(a₁ : F), 1, 0, 0] ![0, 0, 0, 1]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun a₁ ↦ cell2Equiv (a₁ : F) 0 0)
      (fun a₁ ↦ by rw [card_cell2_one]; simp [a₁.ne_zero]) ne01 (Equiv.inv Fˣ) (some 0)
      (fun a₁ ↦ (cell2Equiv_some_zero_eq_mk (a₁ : F) 0 0
          (fun h ↦ one_ne_zero (congr_fun h 1))).trans
        (mk_eq_edgePt_of_pair ne01 _ (by simp [a₁.ne_zero])
          (fun k h0 h1 ↦ by fin_cases k <;> simp_all) a₁⁻¹ (by simp)))
      (fun a₁ y hne ↦ by
        rcases y with _ | t
        · rw [supportSize_cell2_none]; simp
        · have ht : t ≠ 0 := fun h0 ↦ hne (congr_arg some h0)
          rw [supportSize_cell2_some]; simp [ht, a₁.ne_zero]) f
  have h00_u : (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 1, (u : F), 0] ![0, 0, 0, 1]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun u ↦ cell2Equiv 0 0 (u : F))
      (fun u ↦ by rw [card_cell2_one]; simp [u.ne_zero]) ne12 (Equiv.refl Fˣ) (some 0)
      (fun u ↦ (cell2Equiv_some_zero_eq_mk 0 0 (u : F)
          (fun h ↦ one_ne_zero (congr_fun h 1))).trans
        (mk_eq_edgePt_of_pair ne12 _ (by simp)
          (fun k h1 h2 ↦ by fin_cases k <;> simp_all) u (by simp)))
      (fun u y hne ↦ by
        rcases y with _ | t
        · rw [supportSize_cell2_none]; simp
        · have ht : t ≠ 0 := fun h0 ↦ hne (congr_arg some h0)
          rw [supportSize_cell2_some]; simp [ht, u.ne_zero]) f
  have h_nz0_u : ∀ a₁ u : Fˣ, multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(a₁ : F), 1, (u : F), 0] ![0, 0, 0, 1]) = a := fun a₁ u ↦ by
    refine multisetSubspaceCount_line_one_vertex_empty hB (cell2Equiv (a₁ : F) 0 (u : F))
      (by rw [card_cell2_one]; simp [a₁.ne_zero]) ?_
    rintro (_ | t)
    · rw [supportSize_cell2_none]; simp
    · rw [supportSize_cell2_some]; by_cases ht : t = 0 <;> simp [ht, a₁.ne_zero, u.ne_zero]
  have h_disj : ∀ (a₁ : F) (a₂ : Fˣ) (u : F), ¬ (a₁ = 0 ∧ u = 0) →
      f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, u, 0] ![(a₂ : F), 0, 0, 1])) = 0 := fun a₁ a₂ u hnot ↦
    binomialRatioSum_line_of_disjoint_range hcap
      (lineSpan_finrank_and_notMem (i := 1) (j := 3) (by decide) (by decide) rfl rfl rfl rfl).1
      (forall_notMem_of_card_supportSize_one_eq_zero (cell2Equiv a₁ (a₂ : F) u)
        (by rw [card_cell2_one]; simp [a₂.ne_zero, hnot]))
  have h_a2_nz : ∀ (a₁ : F) (a₂ : Fˣ), a₁ ≠ 0 →
      (∑ u : F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, u, 0] ![(a₂ : F), 0, 0, 1]))) = 0 := fun a₁ a₂ ha1 ↦
    Finset.sum_eq_zero fun u _ ↦ h_disj a₁ a₂ u (fun h ↦ ha1 h.1)
  have h_a1_0_a2_nz : ∀ a₂ : Fˣ,
      (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![0, 1, (u : F), 0] ![(a₂ : F), 0, 0, 1]))) = 0 := fun a₂ ↦
    Finset.sum_eq_zero fun u _ ↦ h_disj 0 a₂ (u : F) (fun h ↦ u.ne_zero h.2)
  have hunit_sq : (∑ _a₁ : Fˣ, ∑ _u : Fˣ, f a) = ((Fintype.card F : ℝ) - 1) ^ 2 * f a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul]
    rw [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F), Nat.cast_one]; ring
  have hzero_tail :
      (∑ x : Fˣ, ∑ y : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
          (lineSpan ![(x : F), 1, 0, 0] ![(y : F), 0, 0, 1]))) +
        (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
          f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
            (lineSpan ![(x : F), 1, (z : F), 0] ![(y : F), 0, 0, 1]))) = 0 := by
    have hzt : (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : F,
        f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
          (lineSpan ![(x : F), 1, z, 0] ![(y : F), 0, 0, 1]))) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ h_a2_nz (x : F) y x.ne_zero
    simp_rw [sum_univ_zero_add_units, Finset.sum_add_distrib] at hzt
    exact hzt
  rw [sum_univ_zero_add_units]
  simp_rw [sum_univ_zero_add_units]
  rw [h000, h00_u]
  simp_rw [h_a1_0_a2_nz, add_zero, h0_nz_0, Finset.sum_add_distrib, h_nz_00, h_nz0_u]
  rw [add_assoc _ (∑ x : Fˣ, ∑ u : Fˣ, _), hzero_tail, hunit_sq]
  ring

private lemma sum_cell1_weakArc {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S)
    (hcap : IsWeakCap (fundamentalPoint 3 F) S) :
    let f := binomialRatioSum (10 * a)
    (∑ x : F × F × F × F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![x.1, 1, 0, x.2.2.1] ![x.2.1, 0, 1, x.2.2.2]))) =
      f (3 * a) + 4 * (a : ℝ) * f (a + 1) +
        (4 * ((Fintype.card F : ℝ) - 1 - (a : ℝ)) +
          2 * ((Fintype.card F : ℝ) - 1) ^ 2) * f a := by
  classical
  intro f
  have h0000 : f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(0 : F), 1, 0, 0] ![0, 0, 1, 0])) = f (3 * a) := by
    rw [count_lineSpan_single_eq hB ne12 (by ext k; fin_cases k <;> rfl)
      (by ext k; fin_cases k <;> rfl)]
  have h00_0v : (∑ v : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 1, 0, 0] ![0, 0, 1, (v : F)]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun v ↦ cell1Equiv 0 0 0 (v : F))
      (fun v ↦ by rw [card_cell1_one]; simp [v.ne_zero]) ne23 (Equiv.refl Fˣ) none
      (fun v ↦ (cell1Equiv_none_eq_mk 0 0 0 (v : F)
          (fun h ↦ one_ne_zero (congr_fun h 2))).trans
        (mk_eq_edgePt_of_pair ne23 _ one_ne_zero
          (fun k h2 h3 ↦ by fin_cases k <;> simp_all) v (by simp)))
      (fun v y hne ↦ by
        rcases y with _ | t
        · exact (hne rfl).elim
        · rw [supportSize_cell1_some]; by_cases ht : t = 0 <;> simp [ht, v.ne_zero]) f
  have h00_a20 : (∑ a₂ : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 1, 0, 0] ![(a₂ : F), 0, 1, 0]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun a₂ ↦ cell1Equiv 0 (a₂ : F) 0 0)
      (fun a₂ ↦ by rw [card_cell1_one]; simp [a₂.ne_zero]) ne02 (Equiv.inv Fˣ) none
      (fun a₂ ↦ (cell1Equiv_none_eq_mk 0 (a₂ : F) 0 0
          (fun h ↦ one_ne_zero (congr_fun h 2))).trans
        (mk_eq_edgePt_of_pair ne02 _ a₂.ne_zero
          (fun k h0 h2 ↦ by fin_cases k <;> simp_all) a₂⁻¹ (by simp)))
      (fun a₂ y hne ↦ by
        rcases y with _ | t
        · exact (hne rfl).elim
        · rw [supportSize_cell1_some]; by_cases ht : t = 0 <;> simp [ht, a₂.ne_zero]) f
  have h00_nz : ∀ a₂ v : Fˣ, multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 1, 0, 0] ![(a₂ : F), 0, 1, (v : F)]) = a := fun a₂ v ↦ by
    refine multisetSubspaceCount_line_one_vertex_empty hB (cell1Equiv 0 (a₂ : F) 0 (v : F))
      (by rw [card_cell1_one]; simp [a₂.ne_zero]) ?_
    rintro (_ | t)
    · rw [supportSize_cell1_none]; simp [a₂.ne_zero, v.ne_zero]
    · rw [supportSize_cell1_some]; by_cases ht : t = 0 <;> simp [ht, a₂.ne_zero, v.ne_zero]
  have h0u_00 : (∑ u : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 1, 0, (u : F)] ![0, 0, 1, 0]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun u ↦ cell1Equiv 0 0 (u : F) 0)
      (fun u ↦ by rw [card_cell1_one]; simp [u.ne_zero]) ne13 (Equiv.refl Fˣ) (some 0)
      (fun u ↦ (cell1Equiv_some_zero_eq_mk 0 0 (u : F) 0
          (fun h ↦ one_ne_zero (congr_fun h 1))).trans
        (mk_eq_edgePt_of_pair ne13 _ one_ne_zero
          (fun k h1 h3 ↦ by fin_cases k <;> simp_all) u (by simp)))
      (fun u y hne ↦ by
        rcases y with _ | t
        · rw [supportSize_cell1_none]; simp
        · have ht : t ≠ 0 := fun h0 ↦ hne (congr_arg some h0)
          rw [supportSize_cell1_some]; simp [ht, u.ne_zero]) f
  have ha10_00 : (∑ a₁ : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(a₁ : F), 1, 0, 0] ![0, 0, 1, 0]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    refine sum_units_lineSpan_one_vertex_edge hB (fun a₁ ↦ cell1Equiv (a₁ : F) 0 0 0)
      (fun a₁ ↦ by rw [card_cell1_one]; simp [a₁.ne_zero]) ne01 (Equiv.inv Fˣ) (some 0)
      (fun a₁ ↦ (cell1Equiv_some_zero_eq_mk (a₁ : F) 0 0 0
          (fun h ↦ one_ne_zero (congr_fun h 1))).trans
        (mk_eq_edgePt_of_pair ne01 _ a₁.ne_zero
          (fun k h0 h1 ↦ by fin_cases k <;> simp_all) a₁⁻¹ (by simp)))
      (fun a₁ y hne ↦ by
        rcases y with _ | t
        · rw [supportSize_cell1_none]; simp
        · have ht : t ≠ 0 := fun h0 ↦ hne (congr_arg some h0)
          rw [supportSize_cell1_some]; simp [ht, a₁.ne_zero]) f
  have h_nznz_00 : ∀ a₁ u : Fˣ, multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![(a₁ : F), 1, 0, (u : F)] ![0, 0, 1, 0]) = a := fun a₁ u ↦ by
    refine multisetSubspaceCount_line_one_vertex_empty hB (cell1Equiv (a₁ : F) 0 (u : F) 0)
      (by rw [card_cell1_one]; simp [a₁.ne_zero]) ?_
    rintro (_ | t)
    · rw [supportSize_cell1_none]; simp
    · rw [supportSize_cell1_some]; by_cases ht : t = 0 <;> simp [ht, a₁.ne_zero, u.ne_zero]
  have h_disj : ∀ a₁ a₂ u v : F, ¬ (a₁ = 0 ∧ u = 0) → ¬ (a₂ = 0 ∧ v = 0) →
      f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v])) = 0 := fun a₁ a₂ u v h1 h2 ↦
    binomialRatioSum_line_of_disjoint_range hcap
      (lineSpan_finrank_and_notMem (i := 1) (j := 2) (by decide) (by decide) rfl rfl rfl rfl).1
      (forall_notMem_of_card_supportSize_one_eq_zero (cell1Equiv a₁ a₂ u v)
        (by rw [card_cell1_one]; simp [h1, h2]))
  have hunit_sq : (∑ _x : Fˣ, ∑ _y : Fˣ, f a) = ((Fintype.card F : ℝ) - 1) ^ 2 * f a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul]
    rw [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F), Nat.cast_one]; ring
  have h_rest_sum : ∀ (a₁ u : F), ¬ (a₁ = 0 ∧ u = 0) →
      (∑ a₂ : F, ∑ v : F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v]))) =
      f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, 0, u] ![0, 0, 1, 0])) := fun a₁ u h1 ↦ by
    rw [sum_univ_zero_add_units]; simp_rw [sum_univ_zero_add_units]
    have z1 : (∑ v : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, 0, u] ![0, 0, 1, (v : F)]))) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ h_disj a₁ 0 u (v : F) h1 (fun h ↦ v.ne_zero h.2)
    have z2 : (∑ a₂ : Fˣ, (f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, 0, u] ![(a₂ : F), 0, 1, 0])) +
        ∑ v : Fˣ, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
          (lineSpan ![a₁, 1, 0, u] ![(a₂ : F), 0, 1, (v : F)])))) = 0 :=
      Finset.sum_eq_zero fun a₂ _ ↦ by
        rw [h_disj a₁ (a₂ : F) u 0 h1 (fun h ↦ a₂.ne_zero h.1), zero_add]
        exact Finset.sum_eq_zero fun v _ ↦
          h_disj a₁ (a₂ : F) u (v : F) h1 (fun h ↦ a₂.ne_zero h.1)
    rw [z1, z2, add_zero, add_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsplit : (∑ a₁ : F, ∑ a₂ : F, ∑ u : F, ∑ v : F,
      f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v]))) =
      (∑ a₂ : F, ∑ v : F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![0, 1, 0, 0] ![a₂, 0, 1, v]))) +
      (∑ u : Fˣ, ∑ a₂ : F, ∑ v : F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![0, 1, 0, (u : F)] ![a₂, 0, 1, v]))) +
      (∑ a₁ : Fˣ, ∑ a₂ : F, ∑ v : F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![(a₁ : F), 1, 0, 0] ![a₂, 0, 1, v]))) +
      (∑ a₁ : Fˣ, ∑ u : Fˣ, ∑ a₂ : F, ∑ v : F,
        f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
          (lineSpan ![(a₁ : F), 1, 0, (u : F)] ![a₂, 0, 1, v]))) := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a₂ u ↦ ∑ v : F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![_, 1, 0, u] ![a₂, 0, 1, v])))]
    rw [sum_univ_zero_add_units]; simp_rw [sum_univ_zero_add_units, Finset.sum_add_distrib]
    ring
  rw [hsplit]
  have hblock1 : (∑ a₂ : F, ∑ v : F, f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
      (lineSpan ![0, 1, 0, 0] ![a₂, 0, 1, v]))) =
      f (3 * a) + 2 * (a : ℝ) * f (a + 1) +
        (2 * ((Fintype.card F : ℝ) - 1 - (a : ℝ)) + ((Fintype.card F : ℝ) - 1) ^ 2) * f a := by
    rw [sum_univ_zero_add_units]; simp_rw [sum_univ_zero_add_units]
    rw [h0000, h00_0v]
    simp_rw [h00_nz]
    rw [Finset.sum_add_distrib, h00_a20, hunit_sq]; ring
  have hblock2 : (∑ u : Fˣ, ∑ a₂ : F, ∑ v : F,
      f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![0, 1, 0, (u : F)] ![a₂, 0, 1, v]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    rw [Finset.sum_congr rfl fun (u : Fˣ) _ ↦ h_rest_sum 0 (u : F) (fun h ↦ u.ne_zero h.2),
      h0u_00]
  have hblock3 : (∑ a₁ : Fˣ, ∑ a₂ : F, ∑ v : F,
      f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![(a₁ : F), 1, 0, 0] ![a₂, 0, 1, v]))) =
      (a : ℝ) * f (a + 1) + ((Fintype.card F : ℝ) - 1 - (a : ℝ)) * f a := by
    rw [Finset.sum_congr rfl fun (a₁ : Fˣ) _ ↦ h_rest_sum (a₁ : F) 0 (fun h ↦ a₁.ne_zero h.1),
      ha10_00]
  have hblock4 : (∑ a₁ : Fˣ, ∑ u : Fˣ, ∑ a₂ : F, ∑ v : F,
      f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (lineSpan ![(a₁ : F), 1, 0, (u : F)] ![a₂, 0, 1, v]))) =
      ((Fintype.card F : ℝ) - 1) ^ 2 * f a := by
    have hcon : ∀ a₁ u : Fˣ, (∑ a₂ : F, ∑ v : F,
        f (multisetSubspaceCount (weightedQuasiArcMultiset a S)
          (lineSpan ![(a₁ : F), 1, 0, (u : F)] ![a₂, 0, 1, v]))) = f a := fun a₁ u ↦ by
      rw [h_rest_sum (a₁ : F) (u : F) (fun h ↦ a₁.ne_zero h.1), h_nznz_00]
    simp_rw [hcon, hunit_sq]
  rw [hblock1, hblock2, hblock3, hblock4]; ring

/-- Line binomial-ratio incidence sum $\sum_{\ell \not\ni P_0} T_{10a}(c_\ell)$ for any weighted
balanced quasi-arc `weightedQuasiArcMultiset a S` with $a \ge 1$. -/
theorem finsum_lines_weakArc {F : Type*} [Field F] [Fintype F] {a : ℕ} {S : Set (PG 3 F)}
    (ha : 1 ≤ a) (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    (∑ᶠ L ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ W},
        binomialRatioSum (10 * a) (multisetSubspaceCount (weightedQuasiArcMultiset a S) L)) =
      3 * binomialRatioSum (10 * a) (3 * a) +
        9 * (a : ℝ) * binomialRatioSum (10 * a) (a + 1) +
        3 * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) - 2 - 3 * (a : ℝ)) *
          binomialRatioSum (10 * a) a := by
  have hB : IsBalancedTetraEdgeSet a S := hQ.isBalancedTetraEdgeSet
  have hcap : IsWeakCap (fundamentalPoint 3 F) S := hQ.isWeakCap_pg_three ha
  rw [finsum_lines_eq_sum_cells, sum_cell1_weakArc hB hcap, sum_cell2_weakArc hB hcap,
    sum_cell3_weakArc hB hcap]
  ring

end WeakArcLineSum

/-! ### 3. Main Expectation Theorems, Finite Comparison, $K_4$ Recovery, and Realizations -/

section MainResults

/-- Exact closed-form expected recovery read count at each fundamental point $P_i$ for the
weighted full tetrahedron `weightedFullTetraMultiset F` over any finite field $F$. -/
theorem multisetRecoveryExpectation_weightedFullTetraMultiset
    (F : Type*) [Field F] [Fintype F] (i : Fin 4) :
    multisetRecoveryExpectation (fundamentalPoint 3 F i) (weightedFullTetraMultiset F) =
      fullTetraExpectationFormula (Fintype.card F : ℝ) := by
  classical
  rw [multisetRecoveryExpectation_weightedFullTetraMultiset_congr F i 0]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hP0_span : fundamentalPoint 3 F 0 ∈
      Projectivization.Subspace.span {Q | Q ∈ weightedFullTetraMultiset F} := by
    rw [weightedFullTetraMultiset_eq_weightedQuasiArcMultiset]
    exact fundamentalPoint_mem_span_weightedQuasiArcMultiset (by omega) _ 0
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta hP0_span]
  have hcard : (weightedFullTetraMultiset F).card = 10 * (Fintype.card F - 1) :=
    card_weightedFullTetraMultiset F
  have hsplit : Finset.Icc 1 ((weightedFullTetraMultiset F).card - 1) =
      insert 1 (insert 2 (Finset.Icc 3 ((weightedFullTetraMultiset F).card - 1))) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hB := isBalancedTetraEdgeSet_simplexEdges F
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hb1 : betaCount (fundamentalPoint 3 F 0) (weightedFullTetraMultiset F) 1 =
      9 * (Fintype.card F - 1) := by
    rw [weightedFullTetraMultiset_eq_weightedQuasiArcMultiset]
    exact betaCount_one_weightedQuasiArcMultiset hB
  have hb2 : betaCount (fundamentalPoint 3 F 0) (weightedFullTetraMultiset F) 2 =
      3 * (Fintype.card F - 1) * (12 * (Fintype.card F - 1) - 1) := by
    rw [weightedFullTetraMultiset_eq_weightedQuasiArcMultiset]
    exact betaCount_two_weightedQuasiArcMultiset hB
  have hpts : (∑ᶠ Q ∈ {Q : PG 3 F | Q ≠ fundamentalPoint 3 F 0},
      binomialRatioSum (weightedFullTetraMultiset F).card
        ((weightedFullTetraMultiset F).count Q)) =
      3 * binomialRatioSum (10 * (Fintype.card F - 1)) (Fintype.card F - 1) := by
    rw [hcard, weightedFullTetraMultiset_eq_weightedQuasiArcMultiset]
    exact finsum_points_weightedQuasiArcMultiset
  rw [hb1, hb2, sum_betaCount_div_choose_eq_plane_line_point (Module.finrank_fin_fun F),
    hpts, hcard, finsum_planes_fullTetra, finsum_lines_fullTetra]
  have hform := fullTetra_sum_eq_formula hq
  rw [show Fintype.card F - 1 + 1 = Fintype.card F by omega] at hform
  dsimp only at hform ⊢
  linear_combination hform

/-- Exact worst-case recovery expectation $M(\mathscr{G})$ for the weighted full tetrahedron
`weightedFullTetraMultiset F` over any finite field $F$. -/
theorem worstCaseRecoveryExpectation_weightedFullTetraMultiset
    (F : Type*) [Field F] [Fintype F] :
    worstCaseRecoveryExpectation (fundamentalPoint 3 F) (weightedFullTetraMultiset F) =
      fullTetraExpectationFormula (Fintype.card F : ℝ) :=
  worstCaseRecoveryExpectation_eq_of_const
    (multisetRecoveryExpectation_weightedFullTetraMultiset F)

private lemma multisetRecoveryExpectation_weightedQuasiArcMultiset_zero
    {F : Type*} [Field F] [Fintype F] {a : ℕ} {S : Set (PG 3 F)}
    (ha : 1 ≤ a) (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    multisetRecoveryExpectation (fundamentalPoint 3 F 0) (weightedQuasiArcMultiset a S) =
      weightedWeakArcExpectationFormula (a : ℝ) := by
  classical
  have hP0_span : fundamentalPoint 3 F 0 ∈
      Projectivization.Subspace.span {Q | Q ∈ weightedQuasiArcMultiset a S} :=
    fundamentalPoint_mem_span_weightedQuasiArcMultiset ha S 0
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta hP0_span]
  have hcard : (weightedQuasiArcMultiset a S).card = 10 * a := card_weightedQuasiArcMultiset hQ
  have hsplit : Finset.Icc 1 ((weightedQuasiArcMultiset a S).card - 1) =
      insert 1 (insert 2 (Finset.Icc 3 ((weightedQuasiArcMultiset a S).card - 1))) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hB : IsBalancedTetraEdgeSet a S := hQ.isBalancedTetraEdgeSet
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    betaCount_one_weightedQuasiArcMultiset hB, betaCount_two_weightedQuasiArcMultiset hB,
    sum_betaCount_div_choose_eq_plane_line_point (Module.finrank_fin_fun F), hcard,
    finsum_planes_weakArc ha hQ, finsum_lines_weakArc ha hQ,
    finsum_points_weightedQuasiArcMultiset]
  have hform := weakArc_sum_eq_formula ha (Fintype.card F : ℝ)
  dsimp only at hform ⊢
  linear_combination hform

/-- Exact field-independent expected recovery read count at each fundamental point $P_i$ for
`weightedQuasiArcMultiset a S` whenever $S \subseteq \mathrm{PG}(3, F)$ is a balanced quasi-arc
of parameter $a \ge 1$. -/
theorem multisetRecoveryExpectation_weightedQuasiArcMultiset
    {F : Type*} [Field F] [Fintype F] {a : ℕ} {S : Set (PG 3 F)}
    (ha : 1 ≤ a) (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) (i : Fin 4) :
    multisetRecoveryExpectation (fundamentalPoint 3 F i) (weightedQuasiArcMultiset a S) =
      weightedWeakArcExpectationFormula (a : ℝ) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap i 0
  have h := multisetRecoveryExpectation_mapEquiv (coordPermEquiv F σ)
    (fundamentalPoint 3 F i) (weightedQuasiArcMultiset a S)
  rw [mapEquiv_coordPermEquiv_fundamentalPoint, show σ i = 0 from Equiv.swap_apply_left i 0,
    map_weightedQuasiArcMultiset_coordPermEquiv] at h
  rw [← h]
  exact multisetRecoveryExpectation_weightedQuasiArcMultiset_zero ha (hQ.image_coordPermEquiv σ)

/-- Exact field-independent worst-case recovery expectation $M(\mathscr{G})$ for
`weightedQuasiArcMultiset a S` whenever $S \subseteq \mathrm{PG}(3, F)$ is a balanced quasi-arc
of parameter $a \ge 1$. -/
theorem worstCaseRecoveryExpectation_weightedQuasiArcMultiset
    {F : Type*} [Field F] [Fintype F] {a : ℕ} {S : Set (PG 3 F)}
    (ha : 1 ≤ a) (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    worstCaseRecoveryExpectation (fundamentalPoint 3 F) (weightedQuasiArcMultiset a S) =
      weightedWeakArcExpectationFormula (a : ℝ) :=
  worstCaseRecoveryExpectation_eq_of_const
    (multisetRecoveryExpectation_weightedQuasiArcMultiset ha hQ)

/-- Strict finite-size superiority over the weighted full tetrahedron: at matched parameter
$a = |F| - 1$ (same multiset length $10(|F| - 1)$) or $a = |F|$, any weighted balanced quasi-arc
in $\mathrm{PG}(3, F')$ has strictly lower expected recovery read count than
`weightedFullTetraMultiset F`. -/
theorem multisetRecoveryExpectation_weightedQuasiArc_lt_fullTetra
    {F F' : Type*} [Field F] [Fintype F] [Field F'] [Fintype F'] {a : ℕ} {S : Set (PG 3 F')}
    (ha_eq : a = Fintype.card F - 1 ∨ a = Fintype.card F)
    (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F') a S) (i j : Fin 4) :
    multisetRecoveryExpectation (fundamentalPoint 3 F' i) (weightedQuasiArcMultiset a S) <
      multisetRecoveryExpectation (fundamentalPoint 3 F j) (weightedFullTetraMultiset F) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ha : 1 ≤ a := by rcases ha_eq with rfl | rfl <;> omega
  rw [multisetRecoveryExpectation_weightedQuasiArcMultiset ha hQ i,
    multisetRecoveryExpectation_weightedFullTetraMultiset F j]
  have hqr : (2 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.ofNat_le_cast.mpr hq
  rcases ha_eq with rfl | rfl
  · rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    exact weightedWeakArcExpectationFormula_sub_one_lt_fullTetraExpectationFormula hqr
  · exact weightedWeakArcExpectationFormula_lt_fullTetraExpectationFormula hqr

/-- Worst-case finite-size superiority of weighted balanced quasi-arcs over the weighted full
tetrahedron at matched parameter $a = |F| - 1$ or $a = |F|$. -/
theorem worstCaseRecoveryExpectation_weightedQuasiArc_lt_fullTetra
    {F F' : Type*} [Field F] [Fintype F] [Field F'] [Fintype F'] {a : ℕ} {S : Set (PG 3 F')}
    (ha_eq : a = Fintype.card F - 1 ∨ a = Fintype.card F)
    (hQ : IsBalancedQuasiArc (fundamentalPoint 3 F') a S) :
    worstCaseRecoveryExpectation (fundamentalPoint 3 F') (weightedQuasiArcMultiset a S) <
      worstCaseRecoveryExpectation (fundamentalPoint 3 F) (weightedFullTetraMultiset F) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ha : 1 ≤ a := by rcases ha_eq with rfl | rfl <;> omega
  rw [worstCaseRecoveryExpectation_weightedQuasiArcMultiset ha hQ,
    worstCaseRecoveryExpectation_weightedFullTetraMultiset F,
    ← multisetRecoveryExpectation_weightedQuasiArcMultiset ha hQ 0,
    ← multisetRecoveryExpectation_weightedFullTetraMultiset F 0]
  exact multisetRecoveryExpectation_weightedQuasiArc_lt_fullTetra ha_eq hQ 0 0

/-- Two distinct points on a fundamental edge $P_i \vee P_j$ ($i \ne j$) span the entire edge
line $P_i \vee P_j$ (and in particular recover both endpoints $P_i$ and $P_j$). -/
theorem span_pair_mem_joinLine_eq {F : Type*} [Field F] {i j : Fin 4} (hij : i ≠ j)
    {p₁ p₂ : PG 3 F} (hp₁₂ : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ Projectivization.joinLine (fundamentalPoint 3 F i) (fundamentalPoint 3 F j))
    (hp₂ : p₂ ∈ Projectivization.joinLine (fundamentalPoint 3 F i) (fundamentalPoint 3 F j)) :
    Projectivization.Subspace.span ({p₁, p₂} : Set (PG 3 F)) =
      Projectivization.joinLine (fundamentalPoint 3 F i) (fundamentalPoint 3 F j) :=
  (span_pair_eq_joinLine p₁ p₂).trans
    (joinLine_eq_of_mem_ne hp₁₂ ((injective_fundamentalPoint 3 F).ne hij) hp₁ hp₂)

/-- Three points of a finite weak cap $S \subseteq \mathrm{PG}(3, F)$ lying on the three open
edges of a triangular face $\{i, j, k\}$ span the entire face plane
$\mathrm{span}\{P_i, P_j, P_k\}$. -/
theorem span_face_edgeInterior_eq_of_isWeakCap {F : Type*} [Field F] [Finite F]
    {S : Set (PG 3 F)} (hcap : IsWeakCap (fundamentalPoint 3 F) S)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p₁ p₂ p₃ : PG 3 F}
    (hp₁S : p₁ ∈ S) (hp₁E : p₁ ∈ edgeInterior (fundamentalPoint 3 F) i j)
    (hp₂S : p₂ ∈ S) (hp₂E : p₂ ∈ edgeInterior (fundamentalPoint 3 F) i k)
    (hp₃S : p₃ ∈ S) (hp₃E : p₃ ∈ edgeInterior (fundamentalPoint 3 F) j k) :
    Projectivization.Subspace.span ({p₁, p₂, p₃} : Set (PG 3 F)) =
      Projectivization.Subspace.span
        ({fundamentalPoint 3 F i, fundamentalPoint 3 F j, fundamentalPoint 3 F k} :
          Set (PG 3 F)) := by
  have hs1 := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hij).mp hp₁E
  have hs2 := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hik).mp hp₂E
  have hs3 := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hjk).mp hp₃E
  have hd12 : ({i, j} : Finset (Fin 4)) ≠ {i, k} := by
    intro h; have hk : k ∈ ({i, j} : Finset (Fin 4)) := h ▸ by simp
    simp [hik.symm, hjk.symm] at hk
  have hd13 : ({i, j} : Finset (Fin 4)) ≠ {j, k} := by
    intro h; have hk : k ∈ ({i, j} : Finset (Fin 4)) := h ▸ by simp
    simp [hik.symm, hjk.symm] at hk
  have hd23 : ({i, k} : Finset (Fin 4)) ≠ {j, k} := by
    intro h; have hj : j ∈ ({i, k} : Finset (Fin 4)) := h ▸ by simp
    simp [hij.symm, hjk] at hj
  have hp12 : p₁ ≠ p₂ := fun h ↦ hd12 (hs1.symm.trans ((congr_arg pointSupport h).trans hs2))
  have hp13 : p₁ ≠ p₃ := fun h ↦ hd13 (hs1.symm.trans ((congr_arg pointSupport h).trans hs3))
  have hp23 : p₂ ≠ p₃ := fun h ↦ hd23 (hs2.symm.trans ((congr_arg pointSupport h).trans hs3))
  let L := Projectivization.joinLine p₁ p₂
  have hnot_end : ∀ {u v w : Fin 4} {a b : PG 3 F}, u ≠ v → u ≠ w → v ≠ w → a ≠ b →
      a ∈ edgeInterior (fundamentalPoint 3 F) u v → w ∈ pointSupport b →
      fundamentalPoint 3 F u ∉ Projectivization.joinLine a b := by
    intro u v w a b huv huw hvw hab haE hw hr
    have har : a ≠ fundamentalPoint 3 F u := (mem_edgeInterior_iff.mp haE).2.1
    have hEq1 : Projectivization.joinLine a (fundamentalPoint 3 F u) =
        Projectivization.joinLine a b :=
      joinLine_eq_of_mem_ne har hab (Projectivization.mem_joinLine_left _ _) hr
    have hEq2 : Projectivization.joinLine a (fundamentalPoint 3 F u) =
        Projectivization.joinLine (fundamentalPoint 3 F u) (fundamentalPoint 3 F v) :=
      joinLine_eq_of_mem_ne har ((injective_fundamentalPoint 3 F).ne huv)
        (mem_edgeInterior_iff.mp haE).1 (Projectivization.mem_joinLine_left _ _)
    have hb_on : b ∈ Projectivization.joinLine (fundamentalPoint 3 F u)
        (fundamentalPoint 3 F v) :=
      (hEq1.symm.trans hEq2) ▸ Projectivization.mem_joinLine_right a b
    have hsub := pointSupport_subset_of_mem_joinLine hb_on hw
    simp [huw.symm, hvw.symm] at hsub
  have hk2 : k ∈ pointSupport p₂ := by rw [hs2]; simp
  have hj1 : j ∈ pointSupport p₁ := by rw [hs1]; simp
  have hL_gen : IsGeneralLine (fundamentalPoint 3 F) L := by
    refine isGeneralLine_iff.mpr ⟨isProjectiveLine_joinLine_iff.mpr hp12, fun r hr ↦ ?_⟩
    by_cases hri : r = i
    · exact hnot_end hij hik hjk hp12 hp₁E hk2 (hri ▸ hr)
    · by_cases hrj : r = j
      · exact hnot_end hij.symm hjk hik hp12
          (edgeInterior_comm (fundamentalPoint 3 F) i j ▸ hp₁E) hk2 (hrj ▸ hr)
      · by_cases hrk : r = k
        · exact hnot_end hik.symm hjk.symm hij hp12.symm
            (edgeInterior_comm (fundamentalPoint 3 F) i k ▸ hp₂E) hj1
            (by rw [Projectivization.joinLine_comm]; exact hrk ▸ hr)
        · have hmemH : ∀ {q : PG 3 F}, r ∉ pointSupport q →
              q ∈ coordHyperplane (Pi.single r (1 : F)) := fun {q} hqr ↦ by
            rw [mem_coordHyperplane_iff_sum_pointSupport]
            exact Finset.sum_eq_zero fun m hm ↦ by
              rw [Pi.single_eq_of_ne (fun h : m = r ↦ hqr (h ▸ hm)), zero_mul]
          have hL_le : L ≤ coordHyperplane (Pi.single r (1 : F)) :=
            Projectivization.joinLine_le_iff.mpr
              ⟨hmemH (by rw [hs1]; simp [hri, hrj]), hmemH (by rw [hs2]; simp [hri, hrk])⟩
          have hr_mem := hL_le hr
          rw [fundamentalPoint_mem_coordHyperplane_iff, Pi.single_eq_same] at hr_mem
          exact one_ne_zero hr_mem
  have hp3_not : p₃ ∉ L := fun hp3L ↦
    (isWeakCap_iff_forall_three.mp hcap) L hL_gen hp₁S hp₂S hp₃S
      (Projectivization.mem_joinLine_left p₁ p₂) (Projectivization.mem_joinLine_right p₁ p₂) hp3L
      hp12 hp13 hp23
  let W₁ := Projectivization.Subspace.span ({p₁, p₂, p₃} : Set (PG 3 F))
  let W₂ := Projectivization.Subspace.span
    ({fundamentalPoint 3 F i, fundamentalPoint 3 F j, fundamentalPoint 3 F k} : Set (PG 3 F))
  have hle : W₁ ≤ W₂ := by
    rw [Projectivization.Subspace.span_le_subspace_iff]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hsub_join : ∀ {u v : Fin 4},
        u ∈ ({i, j, k} : Set (Fin 4)) → v ∈ ({i, j, k} : Set (Fin 4)) →
        Projectivization.joinLine (fundamentalPoint 3 F u) (fundamentalPoint 3 F v) ≤ W₂ :=
      fun hu hv ↦ Projectivization.joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span _ (by
          rcases hu with rfl | rfl | rfl <;> simp),
         Projectivization.Subspace.subset_span _ (by
          rcases hv with rfl | rfl | rfl <;> simp)⟩
    rcases hx with rfl | rfl | rfl
    · exact hsub_join (by simp) (by simp) (mem_edgeInterior_iff.mp hp₁E).1
    · exact hsub_join (by simp) (by simp) (mem_edgeInterior_iff.mp hp₂E).1
    · exact hsub_join (by simp) (by simp) (mem_edgeInterior_iff.mp hp₃E).1
  have hL_lt : L.submodule < W₁.submodule := by
    refine lt_of_le_of_ne ?_ fun heq ↦ hp3_not ?_
    · exact Projectivization.Subspace.submodule.monotone
        (Projectivization.joinLine_le_iff.mpr
          ⟨Projectivization.Subspace.subset_span _ (by simp),
           Projectivization.Subspace.subset_span _ (by simp)⟩)
    · have hp3_W1 : p₃ ∈ W₁ := Projectivization.Subspace.subset_span _ (by simp)
      have hp3_sub := (Projectivization.Subspace.mem_submodule_iff W₁ p₃.rep_ne_zero).mpr
        (by rwa [p₃.mk_rep])
      rw [← heq] at hp3_sub
      exact (Projectivization.Subspace.mem_submodule_iff L p₃.rep_ne_zero).mp hp3_sub |>
        fun h ↦ by rwa [p₃.mk_rep] at h
  have hL_dim : Module.finrank F L.submodule = 2 := isProjectiveLine_joinLine_iff.mpr hp12
  have hW1_gt2 : 2 < Module.finrank F W₁.submodule :=
    hL_dim ▸ Submodule.finrank_lt_finrank_of_lt hL_lt
  have hW2_le3 : Module.finrank F W₂.submodule ≤ 3 := by
    have hsub_eq : W₂.submodule = (fundamentalPoint 3 F i).submodule ⊔
        ((fundamentalPoint 3 F j).submodule ⊔ (fundamentalPoint 3 F k).submodule) := by
      rw [Projectivization.Subspace.submodule_span, iSup_insert, iSup_insert, iSup_singleton]
    rw [hsub_eq]
    have hjk_le : Module.finrank F
        ↥((fundamentalPoint 3 F j).submodule ⊔ (fundamentalPoint 3 F k).submodule) ≤ 2 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (fundamentalPoint 3 F j).submodule (fundamentalPoint 3 F k).submodule
      rw [Projectivization.finrank_submodule, Projectivization.finrank_submodule] at hmod
      omega
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (fundamentalPoint 3 F i).submodule
      ((fundamentalPoint 3 F j).submodule ⊔ (fundamentalPoint 3 F k).submodule)
    rw [Projectivization.finrank_submodule] at hmod
    omega
  have hW1_le : Module.finrank F W₁.submodule ≤ Module.finrank F W₂.submodule :=
    Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle)
  exact Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle)
      (by dsimp only [W₁, W₂] at *; omega))

/-- Four points of a finite weak arc $S \subseteq \mathrm{PG}(3, F)$ lying on the four open edges
of a $4$-cycle $(i_0, i_1, i_2, i_3)$ of the fundamental tetrahedron span all of
$\mathrm{PG}(3, F)$. -/
theorem span_fourCycle_edgeInterior_eq_top_of_isWeakArc {F : Type*} [Field F] [Finite F]
    {S : Set (PG 3 F)} (hwa : IsWeakArc (fundamentalPoint 3 F) S) {i₀ i₁ i₂ i₃ : Fin 4}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) {p₁ p₂ p₃ p₄ : PG 3 F}
    (hp₁S : p₁ ∈ S) (hp₁E : p₁ ∈ edgeInterior (fundamentalPoint 3 F) i₀ i₁)
    (hp₂S : p₂ ∈ S) (hp₂E : p₂ ∈ edgeInterior (fundamentalPoint 3 F) i₁ i₂)
    (hp₃S : p₃ ∈ S) (hp₃E : p₃ ∈ edgeInterior (fundamentalPoint 3 F) i₂ i₃)
    (hp₄S : p₄ ∈ S) (hp₄E : p₄ ∈ edgeInterior (fundamentalPoint 3 F) i₃ i₀) :
    Projectivization.Subspace.span ({p₁, p₂, p₃, p₄} : Set (PG 3 F)) = ⊤ := by
  classical
  by_contra hne_top
  let W := Projectivization.Subspace.span ({p₁, p₂, p₃, p₄} : Set (PG 3 F))
  have hW_ne : W.submodule ≠ ⊤ := fun htop ↦ hne_top <|
    Projectivization.Subspace.submodule.injective
      (htop.trans Projectivization.Subspace.submodule.map_top.symm)
  have _ : Nontrivial ((Fin 4 → F) ⧸ W.submodule) := Submodule.Quotient.nontrivial_iff.mpr hW_ne
  let B := Module.Free.chooseBasis F ((Fin 4 → F) ⧸ W.submodule)
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : (Fin 4 → F) ⧸ W.submodule)
  have hrep_ne : B.repr q₀ ≠ 0 := fun h0 ↦ hq₀ (B.repr.injective (by simp [h0]))
  obtain ⟨ι₀, hι₀⟩ := Finsupp.support_nonempty_iff.mpr hrep_ne
  let ψ : ((Fin 4 → F) ⧸ W.submodule) →ₗ[F] F := B.coord ι₀
  have hψ_ne : ψ q₀ ≠ 0 := Finsupp.mem_support_iff.mp hι₀
  let φ : (Fin 4 → F) →ₗ[F] F := ψ.comp W.submodule.mkQ
  obtain ⟨v₀, hv₀⟩ := Submodule.Quotient.mk_surjective W.submodule q₀
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hψ_ne (by simpa [φ, hv₀] using congr_arg (· v₀) h0)
  let H : Projectivization.Subspace F (Fin 4 → F) := (LinearMap.ker φ).projectivization
  have hH_sub : H.submodule = LinearMap.ker φ :=
    Projectivization.Subspace.submodule.apply_symm_apply _
  have hW_le_H : W ≤ H := by
    rw [← Projectivization.Subspace.submodule.le_iff_le, hH_sub]
    intro v hv
    rw [LinearMap.mem_ker]; simp [φ, (Submodule.Quotient.mk_eq_zero _).mpr hv]
  have hH_hyp : IsHyperplane H := by
    rw [isHyperplane_iff, hH_sub]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp (LinearMap.coe_injective.ne hφ_ne)
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨(c * (φ w₀)⁻¹) • w₀,
        by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw₀, mul_one]⟩
    have hfr : Module.finrank F (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    omega
  have hp1H : p₁ ∈ H := hW_le_H (Projectivization.Subspace.subset_span _ (by simp))
  have hp2H : p₂ ∈ H := hW_le_H (Projectivization.Subspace.subset_span _ (by simp))
  have hp3H : p₃ ∈ H := hW_le_H (Projectivization.Subspace.subset_span _ (by simp))
  have hp4H : p₄ ∈ H := hW_le_H (Projectivization.Subspace.subset_span _ (by simp))
  have hstep : ∀ {u v : Fin 4} {p : PG 3 F}, u ≠ v →
      p ∈ edgeInterior (fundamentalPoint 3 F) u v → p ∈ H →
      fundamentalPoint 3 F u ∈ H → fundamentalPoint 3 F v ∈ H := fun {u v p} huv hpE hpH huH ↦ by
    have hpu : p ≠ fundamentalPoint 3 F u := (mem_edgeInterior_iff.mp hpE).2.1
    have heq := joinLine_eq_of_mem_ne hpu.symm ((injective_fundamentalPoint 3 F).ne huv)
      (Projectivization.mem_joinLine_left _ _) (mem_edgeInterior_iff.mp hpE).1
    have hle := Projectivization.joinLine_le_iff.mpr ⟨huH, hpH⟩
    rw [heq] at hle
    exact hle (Projectivization.mem_joinLine_right _ _)
  have hnotP : ∀ i : Fin 4, fundamentalPoint 3 F i ∉ H := by
    have huniv : ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton, Fintype.card_fin])
    have hall : (∀ r ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin 4)), fundamentalPoint 3 F r ∈ H) →
        False := fun hall ↦ by
      have htop_le : (⊤ : Projectivization.Subspace F (Fin 4 → F)) ≤ H := by
        rw [← span_range_fundamentalPoint 3 F, Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨r, rfl⟩; exact hall r (huniv ▸ Finset.mem_univ r)
      have h4 : 4 ≤ Module.finrank F H.submodule := by
        have htop := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone htop_le)
        rwa [Projectivization.Subspace.submodule.map_top, finrank_top,
          Module.finrank_fin_fun] at htop
      rw [isHyperplane_iff, Module.finrank_fin_fun] at hH_hyp; omega
    intro i hi
    have hi_mem : i ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
    have h0 : fundamentalPoint 3 F i₀ ∈ H := by
      rcases hi_mem with rfl | rfl | rfl | rfl
      · exact hi
      · exact hstep h03.symm hp₄E hp4H (hstep h23 hp₃E hp3H (hstep h12 hp₂E hp2H hi))
      · exact hstep h03.symm hp₄E hp4H (hstep h23 hp₃E hp3H hi)
      · exact hstep h03.symm hp₄E hp4H hi
    have h1 := hstep h01 hp₁E hp1H h0
    have h2 := hstep h12 hp₂E hp2H h1
    have h3 := hstep h23 hp₃E hp3H h2
    exact hall fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hH_gen : IsGeneralHyperplane (fundamentalPoint 3 F) H :=
    isGeneralHyperplane_iff.mpr ⟨hH_hyp, hnotP⟩
  have hdisj_p : ∀ {u v w z : Fin 4} {x y : PG 3 F}, u ≠ v → w ≠ z →
      ({u, v} : Finset (Fin 4)) ≠ {w, z} →
      x ∈ edgeInterior (fundamentalPoint 3 F) u v →
      y ∈ edgeInterior (fundamentalPoint 3 F) w z → x ≠ y := by
    intro u v w z x y huv hwz hset hx hy heq
    apply hset
    have hx' := (mem_edgeInterior_fundamentalPoint_iff_pointSupport huv).mp hx
    have hy' := (mem_edgeInterior_fundamentalPoint_iff_pointSupport hwz).mp hy
    exact hx'.symm.trans ((congr_arg pointSupport heq).trans hy')
  have hpair : ∀ {a b c d : Fin 4}, a ≠ c → a ≠ d → ({a, b} : Finset (Fin 4)) ≠ {c, d} :=
    fun {a b c d} hac had h ↦ by
      have ha : a ∈ ({c, d} : Finset (Fin 4)) := h ▸ by simp
      simp [hac, had] at ha
  have hp12 := hdisj_p h01 h12 (hpair h01 h02) hp₁E hp₂E
  have hp13 := hdisj_p h01 h23 (hpair h02 h03) hp₁E hp₃E
  have hp14 := hdisj_p h01 h03.symm (by rw [Finset.pair_comm i₀ i₁]; exact hpair h13 h01.symm)
    hp₁E hp₄E
  have hp23 := hdisj_p h12 h23 (hpair h12 h13) hp₂E hp₃E
  have hp24 := hdisj_p h12 h03.symm (hpair h13 h01.symm) hp₂E hp₄E
  have hp34 := hdisj_p h23 h03.symm (hpair h23 h02.symm) hp₃E hp₄E
  let F4 : Finset (PG 3 F) := {p₁, p₂, p₃, p₄}
  have hcard4 : F4.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hp12, hp13, hp14]),
      Finset.card_insert_of_notMem (by simp [hp23, hp24]),
      Finset.card_insert_of_notMem (by simp [hp34]), Finset.card_singleton]
  have hsub4 : (F4 : Set (PG 3 F)) ⊆ (H : Set (PG 3 F)) ∩ S := fun x hx ↦ by
    simp only [F4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hnc : Set.ncard (F4 : Set (PG 3 F)) = 4 := (Set.ncard_coe_finset F4).trans hcard4
  have h4le : 4 ≤ Set.ncard ((H : Set (PG 3 F)) ∩ S) :=
    hnc.symm.trans_le (Set.ncard_le_ncard hsub4 (Set.toFinite _))
  have hle3 := ((isWeakArc_iff.mp hwa) H hH_gen).2
  rw [Fintype.card_fin] at hle3
  omega

/-- Explicit weighted balanced quasi-arc realization for every finite field $F$ with
$|F| \equiv 1 \pmod{4}$: parameter $a = (|F| - 1) / 4 \ge 1$, underlying arc size
$(3|F| + 5) / 2$, multiset length $10(|F| - 1) / 4$, and expected recovery read count
`weightedWeakArcExpectationFormula ((|F| - 1) / 4)`. -/
theorem exists_weightedTetraWeakArc_of_card_mod_four_eq_one
    {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F % 4 = 1) :
    ∃ S : Set (PG 3 F),
      IsBalancedQuasiArc (fundamentalPoint 3 F) ((Fintype.card F - 1) / 4) S ∧
      Set.ncard S = (3 * Fintype.card F + 5) / 2 ∧
      (weightedQuasiArcMultiset ((Fintype.card F - 1) / 4) S).card =
        10 * ((Fintype.card F - 1) / 4) ∧
      (∀ i : Fin 4,
        multisetRecoveryExpectation (fundamentalPoint 3 F i)
          (weightedQuasiArcMultiset ((Fintype.card F - 1) / 4) S) =
        weightedWeakArcExpectationFormula (((Fintype.card F - 1) / 4 : ℕ) : ℝ)) ∧
      worstCaseRecoveryExpectation (fundamentalPoint 3 F)
          (weightedQuasiArcMultiset ((Fintype.card F - 1) / 4) S) =
        weightedWeakArcExpectationFormula (((Fintype.card F - 1) / 4 : ℕ) : ℝ) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ha : 1 ≤ (Fintype.card F - 1) / 4 := by omega
  obtain ⟨S, hQ, hcardS⟩ := exists_tetraWeakArc_of_card_mod_four_eq_one hF
  exact ⟨S, hQ, hcardS, card_weightedQuasiArcMultiset hQ,
    fun i ↦ multisetRecoveryExpectation_weightedQuasiArcMultiset ha hQ i,
    worstCaseRecoveryExpectation_weightedQuasiArcMultiset ha hQ⟩

/-- Local primality witness `Fact (Nat.Prime 17)` providing `Field (ZMod 17)` for the explicit
$\mathbb{F}_{17}$ weighted balanced quasi-arc witness. -/
local instance instFactPrimeSeventeenTetra : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Explicit small-field realization over $\mathbb{F}_{17}$ ($17 \equiv 1 \pmod{4}$): there
exists a balanced quasi-arc $S \subseteq \mathrm{PG}(3, \mathbb{F}_{17})$ of parameter $a = 4$
and size $28$ whose weighted multiset of length $40$ attains expected recovery read count
$68825857 / 19575738$ at every fundamental point. -/
theorem exists_weightedQuasiArcMultiset_zmod_seventeen :
    ∃ S : Set (PG 3 (ZMod 17)),
      IsBalancedQuasiArc (fundamentalPoint 3 (ZMod 17)) 4 S ∧
      Set.ncard S = 28 ∧
      (weightedQuasiArcMultiset 4 S).card = 40 ∧
      (∀ i : Fin 4,
        multisetRecoveryExpectation (fundamentalPoint 3 (ZMod 17) i)
          (weightedQuasiArcMultiset 4 S) = 68825857 / 19575738) ∧
      worstCaseRecoveryExpectation (fundamentalPoint 3 (ZMod 17))
          (weightedQuasiArcMultiset 4 S) = 68825857 / 19575738 := by
  have hmod : Fintype.card (ZMod 17) % 4 = 1 := by rw [ZMod.card]
  simpa [ZMod.card, weightedWeakArcExpectationFormula_four] using
    exists_weightedTetraWeakArc_of_card_mod_four_eq_one hmod

end MainResults

end Papers.arxiv_2608_19550

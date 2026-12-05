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

public import Papers.arxiv_2609_01270.Defs
import Mathlib.Data.Set.Finite.Range

/-!
# Boundary Templates, Closed Prototile Polygons, and the Decoration Alphabet

This module formalizes the boundary template framework, the seven Modulo Krinkle variant rows of
Table 1, closed polygonal boundaries with their chord-area shoelace
decomposition, and Remark 6.2 from Section 6 of
Mikihiro Fujiwara, *Farey Structure in Modulo Krinkle Tilings: Mediant Splicing and Generation of
Prototiles from a Single Edge* (`arXiv:2609.01270`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_01270.decZ`, `Papers.arxiv_2609_01270.decK`,
  `Papers.arxiv_2609_01270.decW`, `Papers.arxiv_2609_01270.decX`,
  `Papers.arxiv_2609_01270.decVec`: decoration tokens and system-invariant unit vectors.
- `Papers.arxiv_2609_01270.BoundaryTemplate`, `Papers.arxiv_2609_01270.IsClosedTemplatePair`,
  `Papers.arxiv_2609_01270.Table1Variant`: general boundary templates, endpoint closure, and
  the seven Table 1 template pairs.
- `Papers.arxiv_2609_01270.closedBoundaryPolygon`, `Papers.arxiv_2609_01270.templatePolygon`,
  `Papers.arxiv_2609_01270.prototilePolygon`, `Papers.arxiv_2609_01270.pathChordArea`:
  closed boundary polygons and chord-area shoelace difference formulas.
- `Papers.arxiv_2609_01270.dirVec_eq_decVec_iff_dvd`,
  `Papers.arxiv_2609_01270.dirVec_eq_decVec_iff_dvd_nat`,
  `Papers.arxiv_2609_01270.systemInvariant_dirVec_iff_dvd`,
  `Papers.arxiv_2609_01270.systemInvariant_dirVec_iff_dvd_nat`,
  `Papers.arxiv_2609_01270.card_image_decVec`, `Papers.arxiv_2609_01270.decVec_three_sum_zero`,
  `Papers.arxiv_2609_01270.infinite_closedTemplatePairs`,
  `Papers.arxiv_2609_01270.signedArea_constantAreaTemplate`,
  `Papers.arxiv_2609_01270.signedArea_constantAreaTemplate_two`,
  `Papers.arxiv_2609_01270.signedArea_prototilePolygon`,
  `Papers.arxiv_2609_01270.signedArea_constantAreaTemplate_lt_prototilePolygon`:
  Remark 6.2 alphabet and area theorems.

## Source correspondence

- `main.tex`, `\label{tab:templates}`
  (lines 493--571): `BoundaryTemplate`, `IsClosedTemplatePair`, `Table1Variant`.
- `main.tex`, `\label{rem:alphabet}` (lines 581--607):
  `dirVec_eq_decVec_iff_dvd`, `dirVec_eq_decVec_iff_dvd_nat`,
  `systemInvariant_dirVec_iff_dvd`, `systemInvariant_dirVec_iff_dvd_nat`,
  `card_image_decVec`, `decVec_three_sum_zero`, `exists_closedTemplatePair_three_not_perm`,
  `infinite_closedTemplatePairs`, `signedArea_constantAreaTemplate`,
  `signedArea_constantAreaTemplate_two`, `signedArea_prototilePolygon`,
  `signedArea_constantAreaTemplate_lt_prototilePolygon`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_01270

open EuclideanGeometry
open scoped EuclideanGeometry

/-! ### Decoration Tokens and General Boundary Templates -/

/-- Decoration token $\mathsf{Z}$ ($c = 0$, angle $0$). -/
def decZ : ℕ := 0
@[simp, grind =] theorem decZ_eq : decZ = 0 := by rfl
/-- Decoration token $\mathsf{K}$ ($c = 1$, angle $2\pi / t$). -/
def decK : ℕ := 1
@[simp, grind =] theorem decK_eq : decK = 1 := by rfl
/-- Decoration token $\mathsf{W}$ ($c = 2$, angle $4\pi / t$). -/
def decW : ℕ := 2
@[simp, grind =] theorem decW_eq : decW = 2 := by rfl
/-- Decoration token $\mathsf{X}$ ($c = 3$, angle $6\pi / t$). -/
def decX : ℕ := 3
@[simp, grind =] theorem decX_eq : decX = 3 := by rfl

/-- System-invariant decoration unit vector $(\cos(2\pi c / t), \sin(2\pi c / t))$. -/
noncomputable def decVec (t c : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  unitVec (2 * Real.pi * (c : ℝ) / (t : ℝ))
theorem decVec_def (t c : ℕ) : decVec t c = unitVec (2 * Real.pi * (c : ℝ) / (t : ℝ)) := by rfl
@[simp] theorem decVec_zero (t : ℕ) : decVec t 0 = unitVec 0 := by simp [decVec_def]
@[simp] theorem norm_decVec (t c : ℕ) : ‖decVec t c‖ = 1 := norm_unitVec _

/-- In any circular direction system of size $n = t k$ with $k \ge 1$, the scaled direction
$c \cdot k$ equals the system-invariant decoration vector `decVec t c`. -/
theorem dirVec_mul_eq_decVec {t k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    dirVec (t * k) (c * k) = decVec t c := by rw [dirVec_mul_right hk, decVec_def]

/-- Decomposition `coreEdges t m k = decVec t 0 :: (coreEdges t m k).tail` for $k \ge 1$. -/
theorem coreEdges_eq_decVec_zero_cons_tail {t m k : ℕ} (hk : 1 ≤ k) :
    coreEdges t m k = decVec t 0 :: (coreEdges t m k).tail := by
  have htail : (coreEdges t m k).tail = (coreWord m k).tail.map (dirVec (t * k)) := by
    rw [coreEdges_def, List.map_tail]
  rw [htail, coreEdges_def, coreWord_eq_zero_cons_tail hk, List.map_cons, dirVec_zero, decVec_zero]
  rfl

/-- A Modulo Krinkle boundary template of shape
$(\text{decorations})^*\,(\text{contiguous core run})\,(\text{decorations})^*$. -/
@[ext]
structure BoundaryTemplate where
  /-- Decoration letters attached before the contiguous core run. -/
  prefixDecs : List ℕ
  /-- Whether the core run includes $\mathsf{C}_0$ (`true`) or starts at $\mathsf{C}_1$. -/
  includeZeroCore : Bool
  /-- Decoration letters attached after the contiguous core run. -/
  suffixDecs : List ℕ
  deriving DecidableEq, Repr

namespace BoundaryTemplate

/-- `tmpl` uses the $t$-letter decoration alphabet when every decoration index satisfies $c < t$. -/
def UsesAlphabet (tmpl : BoundaryTemplate) (t : ℕ) : Prop :=
  ∀ c ∈ tmpl.prefixDecs ++ tmpl.suffixDecs, c < t
theorem usesAlphabet_def (tmpl : BoundaryTemplate) (t : ℕ) :
    tmpl.UsesAlphabet t = (∀ c ∈ tmpl.prefixDecs ++ tmpl.suffixDecs, c < t) := by rfl
@[simp, grind =] theorem usesAlphabet_iff {tmpl : BoundaryTemplate} {t : ℕ} :
    tmpl.UsesAlphabet t ↔ ∀ c ∈ tmpl.prefixDecs ++ tmpl.suffixDecs, c < t := by rfl

/-- Direction-index word instantiating `tmpl` at `(m, k)` by scaling decorations by $k$. -/
def evalWord (tmpl : BoundaryTemplate) (m k : ℕ) : List ℕ :=
  tmpl.prefixDecs.map (· * k) ++
    (if tmpl.includeZeroCore then coreWord m k else (coreWord m k).tail) ++
    tmpl.suffixDecs.map (· * k)
theorem evalWord_def (tmpl : BoundaryTemplate) (m k : ℕ) :
    tmpl.evalWord m k = tmpl.prefixDecs.map (· * k) ++
      (if tmpl.includeZeroCore then coreWord m k else (coreWord m k).tail) ++
      tmpl.suffixDecs.map (· * k) := by rfl

/-- Edge vector list obtained by evaluating `tmpl` in the circular system of size $n = t k$. -/
noncomputable def evalEdges (tmpl : BoundaryTemplate) (t m k : ℕ) :
    List (EuclideanSpace ℝ (Fin 2)) := (tmpl.evalWord m k).map (dirVec (t * k))
theorem evalEdges_def (tmpl : BoundaryTemplate) (t m k : ℕ) :
    tmpl.evalEdges t m k = (tmpl.evalWord m k).map (dirVec (t * k)) := by rfl
/-- Every edge produced by `BoundaryTemplate.evalEdges` has unit Euclidean length. -/
theorem norm_mem_evalEdges (tmpl : BoundaryTemplate) (t m k : ℕ)
    {e : EuclideanSpace ℝ (Fin 2)} (he : e ∈ tmpl.evalEdges t m k) : ‖e‖ = 1 := by
  rw [evalEdges_def, List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; exact norm_dirVec _ _

/-- For $k \ge 1$, `evalEdges` decomposes into system-invariant `decVec t` prefix/suffix edges. -/
theorem evalEdges_eq_of_one_le {t m k : ℕ} (hk : 1 ≤ k) (tmpl : BoundaryTemplate) :
    tmpl.evalEdges t m k = tmpl.prefixDecs.map (decVec t) ++
      (if tmpl.includeZeroCore then coreEdges t m k else (coreEdges t m k).tail) ++
      tmpl.suffixDecs.map (decVec t) := by
  rw [evalEdges_def, evalWord_def, List.map_append, List.map_append, List.map_map, List.map_map]
  have hfn : (dirVec (t * k) ∘ fun c ↦ c * k) = decVec t := funext (dirVec_mul_eq_decVec hk)
  rw [hfn]; congr 1; congr 1; cases tmpl.includeZeroCore <;> simp [coreEdges_def, List.map_tail]

/-- Polygonal vertex path starting at the origin $0$ induced by `tmpl` at `(t, m, k)`. -/
noncomputable def evalPath (tmpl : BoundaryTemplate) (t m k : ℕ) :
    List (EuclideanSpace ℝ (Fin 2)) := edgePathVertices (tmpl.evalEdges t m k)
theorem evalPath_def (tmpl : BoundaryTemplate) (t m k : ℕ) :
    tmpl.evalPath t m k = edgePathVertices (tmpl.evalEdges t m k) := by rfl
theorem evalPath_ne_nil (tmpl : BoundaryTemplate) (t m k : ℕ) : tmpl.evalPath t m k ≠ [] :=
  edgePathVertices_ne_nil _
theorem getLast_evalPath (tmpl : BoundaryTemplate) (t m k : ℕ) :
    (tmpl.evalPath t m k).getLast (tmpl.evalPath_ne_nil t m k) = (tmpl.evalEdges t m k).sum :=
  getLast_edgePathVertices (tmpl.evalEdges t m k)

/-- Effective decoration letter list of `tmpl`, counting $\mathsf{C}_0$ as $\mathsf{Z} = 0$. -/
def effectiveDecs (tmpl : BoundaryTemplate) : List ℕ :=
  tmpl.prefixDecs ++ (if tmpl.includeZeroCore then [0] else []) ++ tmpl.suffixDecs
theorem effectiveDecs_def (tmpl : BoundaryTemplate) :
    tmpl.effectiveDecs =
      tmpl.prefixDecs ++ (if tmpl.includeZeroCore then [0] else []) ++ tmpl.suffixDecs := by rfl

/-- System-invariant decoration vector sum of `tmpl` (counting $\mathsf{C}_0$ as $\mathsf{Z}$). -/
noncomputable def decVecSum (tmpl : BoundaryTemplate) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (tmpl.effectiveDecs.map (decVec t)).sum
theorem decVecSum_def (tmpl : BoundaryTemplate) (t : ℕ) :
    tmpl.decVecSum t = (tmpl.effectiveDecs.map (decVec t)).sum := by rfl

/-- For $k \ge 1$, `(tmpl.evalEdges t m k).sum` splits into `decVecSum` and core tail sum. -/
theorem sum_evalEdges_eq (tmpl : BoundaryTemplate) {t m k : ℕ} (hk : 1 ≤ k) :
    (tmpl.evalEdges t m k).sum = tmpl.decVecSum t + ((coreEdges t m k).tail).sum := by
  have hcore : (coreEdges t m k).sum = decVec t 0 + ((coreEdges t m k).tail).sum := by
    conv_lhs => rw [coreEdges_eq_decVec_zero_cons_tail hk]
    exact List.sum_cons
  rw [tmpl.evalEdges_eq_of_one_le hk, decVecSum_def, effectiveDecs_def]
  cases tmpl.includeZeroCore <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, hcore] <;> abel

/-- For $k \ge 1$, `tmpl.evalWord m k` is a permutation of scaled `effectiveDecs` + core tail. -/
theorem evalWord_perm_effectiveDecs_append_tail (tmpl : BoundaryTemplate) {m k : ℕ} (hk : 1 ≤ k) :
    List.Perm (tmpl.evalWord m k) (tmpl.effectiveDecs.map (· * k) ++ (coreWord m k).tail) := by
  rw [evalWord_def, effectiveDecs_def, List.map_append, List.map_append]
  cases tmpl.includeZeroCore
  · simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · simp only [↓reduceIte, List.map_singleton, zero_mul]; rw [coreWord_eq_zero_cons_tail hk]
    change List.Perm
      (tmpl.prefixDecs.map (· * k) ++ ([0] ++ (coreWord m k).tail) ++ tmpl.suffixDecs.map (· * k))
      ((tmpl.prefixDecs.map (· * k) ++ [0] ++ tmpl.suffixDecs.map (· * k)) ++ (coreWord m k).tail)
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

/-- Permutation equivalence of `effectiveDecs` implies permutation equivalence of `evalWord`. -/
theorem evalWord_perm_of_effectiveDecs_perm {m k : ℕ} (hk : 1 ≤ k) {ℓ u : BoundaryTemplate}
    (h : List.Perm ℓ.effectiveDecs u.effectiveDecs) : List.Perm (ℓ.evalWord m k) (u.evalWord m k) :=
  (ℓ.evalWord_perm_effectiveDecs_append_tail hk).trans
    (((h.map (· * k)).append_right _).trans (u.evalWord_perm_effectiveDecs_append_tail hk).symm)

end BoundaryTemplate

/-- A pair `(ℓ, u)` of boundary templates is closed when their decoration vector sums agree. -/
def IsClosedTemplatePair (t : ℕ) (ℓ u : BoundaryTemplate) : Prop := ℓ.decVecSum t = u.decVecSum t
theorem isClosedTemplatePair_def (t : ℕ) (ℓ u : BoundaryTemplate) :
    IsClosedTemplatePair t ℓ u = (ℓ.decVecSum t = u.decVecSum t) := by rfl
@[simp, grind =] theorem isClosedTemplatePair_iff {t : ℕ} {ℓ u : BoundaryTemplate} :
    IsClosedTemplatePair t ℓ u ↔ ℓ.decVecSum t = u.decVecSum t := by rfl

/-- Endpoint agreement of `evalPath` for $k \ge 1$ is equivalent to `IsClosedTemplatePair`. -/
theorem evalPath_getLast_eq_iff_isClosedTemplatePair {t m k : ℕ} (hk : 1 ≤ k)
    (ℓ u : BoundaryTemplate) :
    (ℓ.evalPath t m k).getLast (ℓ.evalPath_ne_nil t m k) =
      (u.evalPath t m k).getLast (u.evalPath_ne_nil t m k) ↔ IsClosedTemplatePair t ℓ u := by
  rw [ℓ.getLast_evalPath, u.getLast_evalPath, ℓ.sum_evalEdges_eq hk, u.sum_evalEdges_eq hk,
    add_right_cancel_iff, isClosedTemplatePair_iff]

/-- Permutation equivalence of `evalWord` for $k \ge 1$ implies `IsClosedTemplatePair`. -/
theorem isClosedTemplatePair_of_evalWord_perm {m k : ℕ} (hk : 1 ≤ k) {ℓ u : BoundaryTemplate}
    (t : ℕ) (hperm : List.Perm (ℓ.evalWord m k) (u.evalWord m k)) : IsClosedTemplatePair t ℓ u := by
  have hsum : (ℓ.evalEdges t m k).sum = (u.evalEdges t m k).sum := by
    rw [BoundaryTemplate.evalEdges_def, BoundaryTemplate.evalEdges_def]
    exact (hperm.map (dirVec (t * k))).sum_eq
  rw [ℓ.sum_evalEdges_eq hk, u.sum_evalEdges_eq hk] at hsum
  exact isClosedTemplatePair_iff.mpr (add_right_cancel hsum)

/-- Permutation equivalence of `effectiveDecs` implies `IsClosedTemplatePair` for every $t$. -/
theorem isClosedTemplatePair_of_effectiveDecs_perm (t : ℕ) {ℓ u : BoundaryTemplate}
    (h : List.Perm ℓ.effectiveDecs u.effectiveDecs) : IsClosedTemplatePair t ℓ u := by
  rw [isClosedTemplatePair_iff, BoundaryTemplate.decVecSum_def, BoundaryTemplate.decVecSum_def]
  exact (h.map (decVec t)).sum_eq

/-! ### The Seven Boundary Templates of Table 1 -/

/-- Enumeration of the seven Modulo Krinkle boundary templates: the original prototile and the
two mirror-image parts of each variant $\mathrm{m}$, $\mathrm{p}$, and $\mathrm{q}$. -/
inductive Table1Variant where
  /-- Original prototile (`C₀..C_{k-1} K` and `K C₁..C_{k-1} Z`). -/
  | original
  /-- Variant `m`, part 1 (`C₀..C_{k-1}` and `C₁..C_{k-1} Z`). -/
  | mPart1
  /-- Variant `m`, part 2 (`C₁..C_{k-1} K` and `K C₁..C_{k-1}`). -/
  | mPart2
  /-- Variant `p`, part 1 (`C₀..C_{k-1} K` and `K Z C₁..C_{k-1}`). -/
  | pPart1
  /-- Variant `p`, part 2 (`C₀..C_{k-1} K` and `C₁..C_{k-1} K Z`). -/
  | pPart2
  /-- Variant `q`, part 1 (`C₁..C_{k-1} Z K` and `K C₁..C_{k-1} Z`). -/
  | qPart1
  /-- Variant `q`, part 2 (`Z K C₁..C_{k-1}` and `K C₁..C_{k-1} Z`). -/
  | qPart2
  deriving DecidableEq, Repr

namespace Table1Variant

/-- Lower boundary template $\ell$ of each `Table1Variant`. -/
def lowerTemplate : Table1Variant → BoundaryTemplate
  | .original => ⟨[], true, [decK]⟩
  | .mPart1 => ⟨[], true, []⟩
  | .mPart2 => ⟨[], false, [decK]⟩
  | .pPart1 => ⟨[], true, [decK]⟩
  | .pPart2 => ⟨[], true, [decK]⟩
  | .qPart1 => ⟨[], false, [decZ, decK]⟩
  | .qPart2 => ⟨[decZ, decK], false, []⟩

@[simp] theorem lowerTemplate_original : original.lowerTemplate = ⟨[], true, [decK]⟩ := by rfl
@[simp] theorem lowerTemplate_mPart1 : mPart1.lowerTemplate = ⟨[], true, []⟩ := by rfl
@[simp] theorem lowerTemplate_mPart2 : mPart2.lowerTemplate = ⟨[], false, [decK]⟩ := by rfl
@[simp] theorem lowerTemplate_pPart1 : pPart1.lowerTemplate = ⟨[], true, [decK]⟩ := by rfl
@[simp] theorem lowerTemplate_pPart2 : pPart2.lowerTemplate = ⟨[], true, [decK]⟩ := by rfl
@[simp] theorem lowerTemplate_qPart1 : qPart1.lowerTemplate = ⟨[], false, [decZ, decK]⟩ := by rfl
@[simp] theorem lowerTemplate_qPart2 : qPart2.lowerTemplate = ⟨[decZ, decK], false, []⟩ := by rfl

/-- Upper boundary template $u$ of each `Table1Variant`. -/
def upperTemplate : Table1Variant → BoundaryTemplate
  | .original => ⟨[decK], false, [decZ]⟩
  | .mPart1 => ⟨[], false, [decZ]⟩
  | .mPart2 => ⟨[decK], false, []⟩
  | .pPart1 => ⟨[decK, decZ], false, []⟩
  | .pPart2 => ⟨[], false, [decK, decZ]⟩
  | .qPart1 => ⟨[decK], false, [decZ]⟩
  | .qPart2 => ⟨[decK], false, [decZ]⟩

@[simp] theorem upperTemplate_original : original.upperTemplate = ⟨[decK], false, [decZ]⟩ := by rfl
@[simp] theorem upperTemplate_mPart1 : mPart1.upperTemplate = ⟨[], false, [decZ]⟩ := by rfl
@[simp] theorem upperTemplate_mPart2 : mPart2.upperTemplate = ⟨[decK], false, []⟩ := by rfl
@[simp] theorem upperTemplate_pPart1 : pPart1.upperTemplate = ⟨[decK, decZ], false, []⟩ := by rfl
@[simp] theorem upperTemplate_pPart2 : pPart2.upperTemplate = ⟨[], false, [decK, decZ]⟩ := by rfl
@[simp] theorem upperTemplate_qPart1 : qPart1.upperTemplate = ⟨[decK], false, [decZ]⟩ := by rfl
@[simp] theorem upperTemplate_qPart2 : qPart2.upperTemplate = ⟨[decK], false, [decZ]⟩ := by rfl

/-- Evaluating `original.lowerTemplate` recovers `lowerWord m k`. -/
theorem original_lowerTemplate_evalWord (m k : ℕ) :
    original.lowerTemplate.evalWord m k = lowerWord m k := by
  simp [BoundaryTemplate.evalWord_def, lowerWord_def]

/-- Evaluating `original.upperTemplate` for $k \ge 1$ recovers `upperWord m k`. -/
theorem original_upperTemplate_evalWord {m k : ℕ} (hk : 1 ≤ k) :
    original.upperTemplate.evalWord m k = upperWord m k := by
  simp [BoundaryTemplate.evalWord_def, upperWord_of_one_le hk]

/-- Edge evaluation of `original.lowerTemplate` recovers `lowerEdges t m k`. -/
theorem original_lowerTemplate_evalEdges (t m k : ℕ) :
    original.lowerTemplate.evalEdges t m k = lowerEdges t m k := by
  rw [BoundaryTemplate.evalEdges_def, original_lowerTemplate_evalWord, lowerEdges_def]

/-- Edge evaluation of `original.upperTemplate` for $k \ge 1$ recovers `upperEdges t m k`. -/
theorem original_upperTemplate_evalEdges (t : ℕ) {m k : ℕ} (hk : 1 ≤ k) :
    original.upperTemplate.evalEdges t m k = upperEdges t m k := by
  rw [BoundaryTemplate.evalEdges_def, original_upperTemplate_evalWord hk, upperEdges_def]

/-- Path evaluation of `original.lowerTemplate` recovers `lowerPath t m k`. -/
theorem original_lowerTemplate_evalPath (t m k : ℕ) :
    original.lowerTemplate.evalPath t m k = lowerPath t m k := by
  rw [BoundaryTemplate.evalPath_def, original_lowerTemplate_evalEdges, lowerPath_def]

/-- Path evaluation of `original.upperTemplate` for $k \ge 1$ recovers `upperPath t m k`. -/
theorem original_upperTemplate_evalPath (t : ℕ) {m k : ℕ} (hk : 1 ≤ k) :
    original.upperTemplate.evalPath t m k = upperPath t m k := by
  rw [BoundaryTemplate.evalPath_def, original_upperTemplate_evalEdges t hk, upperPath_def]

/-- Every variant in `Table1Variant` belongs to the $t$-letter alphabet whenever $t \ge 2$. -/
theorem usesAlphabet {t : ℕ} (ht : 2 ≤ t) (v : Table1Variant) :
    v.lowerTemplate.UsesAlphabet t ∧ v.upperTemplate.UsesAlphabet t := by
  cases v <;> simp [BoundaryTemplate.usesAlphabet_iff] <;> omega

/-- Every `Table1Variant` has permutation-equivalent lower and upper `effectiveDecs`. -/
theorem effectiveDecs_perm (v : Table1Variant) :
    List.Perm v.lowerTemplate.effectiveDecs v.upperTemplate.effectiveDecs := by
  cases v <;> simp only [lowerTemplate_original, lowerTemplate_mPart1, lowerTemplate_mPart2,
    lowerTemplate_pPart1, lowerTemplate_pPart2, lowerTemplate_qPart1, lowerTemplate_qPart2,
    upperTemplate_original, upperTemplate_mPart1, upperTemplate_mPart2, upperTemplate_pPart1,
    upperTemplate_pPart2, upperTemplate_qPart1, upperTemplate_qPart2,
    BoundaryTemplate.effectiveDecs_def, decZ_eq, decK_eq, List.nil_append, List.append_nil,
    ↓reduceIte, Bool.false_eq_true]
  all_goals first | exact List.Perm.refl _ | exact List.Perm.swap 1 0 []

/-- For $k \ge 1$, the lower and upper words of every `Table1Variant` are permutations. -/
theorem evalWord_perm {m k : ℕ} (hk : 1 ≤ k) (v : Table1Variant) :
    List.Perm (v.lowerTemplate.evalWord m k) (v.upperTemplate.evalWord m k) :=
  BoundaryTemplate.evalWord_perm_of_effectiveDecs_perm hk v.effectiveDecs_perm

/-- Every `Table1Variant` forms a closed boundary template pair for every $t$. -/
theorem isClosedTemplatePair (t : ℕ) (v : Table1Variant) :
    IsClosedTemplatePair t v.lowerTemplate v.upperTemplate :=
  isClosedTemplatePair_of_effectiveDecs_perm t v.effectiveDecs_perm

end Table1Variant

/-! ### Closed Boundary Polygons and Chord-Area Shoelace Decomposition -/

/-- Closed polygon formed by traversing `eL` from the origin and returning along `eU` reversed. -/
noncomputable def closedBoundaryPolygon (eL eU : List (EuclideanSpace ℝ (Fin 2))) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (eL.length + eU.length) :=
  ⟨fun i ↦ ((eL ++ eU.reverse.map (- ·)).take i.1).sum⟩
theorem closedBoundaryPolygon_def (eL eU : List (EuclideanSpace ℝ (Fin 2))) :
    closedBoundaryPolygon eL eU = ⟨fun i ↦ ((eL ++ eU.reverse.map (- ·)).take i.1).sum⟩ := by rfl
@[simp] theorem closedBoundaryPolygon_apply (eL eU : List (EuclideanSpace ℝ (Fin 2)))
    (i : Fin (eL.length + eU.length)) :
    closedBoundaryPolygon eL eU i = ((eL ++ eU.reverse.map (- ·)).take i.1).sum := by rfl

/-- Closed polygon of a boundary template pair `(ℓ, u)` evaluated at `(t, m, k)`. -/
noncomputable def templatePolygon (ℓ u : BoundaryTemplate) (t m k : ℕ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) ((ℓ.evalEdges t m k).length + (u.evalEdges t m k).length) :=
  closedBoundaryPolygon (ℓ.evalEdges t m k) (u.evalEdges t m k)
theorem templatePolygon_def (ℓ u : BoundaryTemplate) (t m k : ℕ) :
    templatePolygon ℓ u t m k = closedBoundaryPolygon (ℓ.evalEdges t m k) (u.evalEdges t m k) :=
  by rfl

/-- Closed $(2k + 2)$-gon prototile of the original Modulo Krinkle boundary pair at `(t, m, k)`. -/
noncomputable def prototilePolygon (t m k : ℕ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) ((lowerEdges t m k).length + (upperEdges t m k).length) :=
  closedBoundaryPolygon (lowerEdges t m k) (upperEdges t m k)
theorem prototilePolygon_def (t m k : ℕ) :
    prototilePolygon t m k = closedBoundaryPolygon (lowerEdges t m k) (upperEdges t m k) := by rfl

/-- Chord-area functional $\frac{1}{2} \sum_{\alpha < \beta} \omega(e_\alpha, e_\beta)$ of a
polygonal edge list, measuring the signed area swept relative to its closing chord. -/
noncomputable def pathChordArea : List (EuclideanSpace ℝ (Fin 2)) → ℝ
  | [] => 0
  | x :: xs => 2⁻¹ * stdPlaneOrientation.areaForm x xs.sum + pathChordArea xs
@[simp] theorem pathChordArea_nil : pathChordArea [] = 0 := by rfl
@[simp] theorem pathChordArea_cons (x : EuclideanSpace ℝ (Fin 2))
    (xs : List (EuclideanSpace ℝ (Fin 2))) :
    pathChordArea (x :: xs) =
      2⁻¹ * stdPlaneOrientation.areaForm x xs.sum + pathChordArea xs := by rfl
theorem pathChordArea_singleton (x : EuclideanSpace ℝ (Fin 2)) : pathChordArea [x] = 0 := by simp

private theorem sum_map_neg (xs : List (EuclideanSpace ℝ (Fin 2))) :
    (xs.map (- ·)).sum = -xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; abel

/-- Additivity of `pathChordArea` under list concatenation, with cross term
$\frac{1}{2}\,\omega(\sum e_1, \sum e_2)$. -/
theorem pathChordArea_append (e₁ e₂ : List (EuclideanSpace ℝ (Fin 2))) :
    pathChordArea (e₁ ++ e₂) =
      pathChordArea e₁ + pathChordArea e₂ + 2⁻¹ * stdPlaneOrientation.areaForm e₁.sum e₂.sum := by
  induction e₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, pathChordArea_cons, List.sum_append, ih, List.sum_cons, map_add,
      LinearMap.add_apply]; ring

/-- Reversing an edge path and negating every edge vector negates `pathChordArea`. -/
theorem pathChordArea_reverse_map_neg (edges : List (EuclideanSpace ℝ (Fin 2))) :
    pathChordArea (edges.reverse.map (- ·)) = -pathChordArea edges := by
  induction edges with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, pathChordArea_append, ih,
      pathChordArea_singleton, sum_map_neg, List.sum_reverse, List.sum_singleton,
      pathChordArea_cons]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.neg_apply]; ring

private theorem sum_fin_getElem (xs : List (EuclideanSpace ℝ (Fin 2))) :
    (∑ i : Fin xs.length, xs[i.1]) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), (x :: xs)[i.1]) = (x :: xs).sum
    rw [Fin.sum_univ_succ]; simp [ih]

private theorem sum_areaForm_take_eq_pathChordArea (edges : List (EuclideanSpace ℝ (Fin 2))) :
    2⁻¹ * (∑ i : Fin edges.length,
      stdPlaneOrientation.areaForm ((edges.take i.1).sum) (edges[i.1])) = pathChordArea edges := by
  induction edges with
  | nil => simp
  | cons x xs ih =>
    change 2⁻¹ * (∑ i : Fin (xs.length + 1),
      stdPlaneOrientation.areaForm (((x :: xs).take i.1).sum) ((x :: xs)[i.1])) =
      pathChordArea (x :: xs)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.sum_nil, map_zero, LinearMap.zero_apply,
      zero_add, Fin.val_succ, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ,
      map_add, LinearMap.add_apply, Finset.sum_add_distrib]
    rw [← map_sum, sum_fin_getElem, mul_add, ih, pathChordArea_cons]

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
      have h2 := congr_arg List.sum h1
      rw [hsum, List.sum_append, List.sum_singleton] at h2
      exact (eq_neg_of_add_eq_zero_right h2.symm).symm
    · rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some,
        List.sum_append, List.sum_singleton, add_sub_cancel_left]

private theorem signedArea_take_sum_eq_pathChordArea (edges : List (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} (hn : edges.length = n) (hsum : edges.sum = 0) :
    (⟨fun i : Fin n ↦ (edges.take i.1).sum⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) n).signedArea stdPlaneOrientation =
      pathChordArea edges := by
  subst hn; rw [Polygon.signedArea_eq_sum_vsub_edge stdPlaneOrientation 0]
  have hcongr : ∀ i : Fin edges.length,
      stdPlaneOrientation.areaForm ((edges.take i.1).sum -ᵥ (0 : EuclideanSpace ℝ (Fin 2)))
          ((edges.take (finRotate edges.length i).1).sum -ᵥ (edges.take i.1).sum) =
        stdPlaneOrientation.areaForm ((edges.take i.1).sum) (edges[i.1]) := fun i ↦ by
    simp only [vsub_eq_sub, sub_zero, take_finRotate_sub_take_eq_getElem edges hsum i]
  simp_rw [hcongr]; exact sum_areaForm_take_eq_pathChordArea edges

/-- Shoelace difference formula for `closedBoundaryPolygon eL eU` when `eL.sum = eU.sum`. -/
theorem signedArea_closedBoundaryPolygon {eL eU : List (EuclideanSpace ℝ (Fin 2))}
    (hclose : eL.sum = eU.sum) :
    (closedBoundaryPolygon eL eU).signedArea stdPlaneOrientation =
      pathChordArea eL - pathChordArea eU := by
  have hsum0 : (eL ++ eU.reverse.map (- ·)).sum = 0 := by
    rw [List.sum_append, sum_map_neg, List.sum_reverse, hclose, add_neg_cancel]
  rw [closedBoundaryPolygon_def,
    signedArea_take_sum_eq_pathChordArea (eL ++ eU.reverse.map (- ·)) (by simp) hsum0,
    pathChordArea_append, pathChordArea_reverse_map_neg, sum_map_neg, List.sum_reverse,
    ← hclose, map_neg, stdPlaneOrientation.areaForm_apply_self, neg_zero, mul_zero, add_zero]; ring

/-- Signed area of `templatePolygon ℓ u t m k` for a closed template pair `(ℓ, u)` and $k \ge 1$. -/
theorem signedArea_templatePolygon {ℓ u : BoundaryTemplate} {t m k : ℕ} (hk : 1 ≤ k)
    (hclosed : IsClosedTemplatePair t ℓ u) :
    (templatePolygon ℓ u t m k).signedArea stdPlaneOrientation =
      pathChordArea (ℓ.evalEdges t m k) - pathChordArea (u.evalEdges t m k) := by
  rw [templatePolygon_def]
  exact signedArea_closedBoundaryPolygon
    (by rw [ℓ.sum_evalEdges_eq hk, u.sum_evalEdges_eq hk, isClosedTemplatePair_iff.mp hclosed])

/-! ### Remark 6.2: The $t$-Letter Decoration Alphabet, Closure vs. Multisets, and Signed Areas -/

private theorem unitVec_two_pi_div_eq {a m b n : ℕ} (ha : a < m) (hb : b < n)
    (heq : unitVec (2 * Real.pi * (a : ℝ) / (m : ℝ)) =
      unitVec (2 * Real.pi * (b : ℝ) / (n : ℝ))) : (a : ℝ) / (m : ℝ) = (b : ℝ) / (n : ℝ) := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 2 * Real.pi * (a : ℝ) / (m : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hm]; have : (a : ℝ) < (m : ℝ) := by exact_mod_cast ha
    nlinarith [Real.pi_pos]
  have hβ : 2 * Real.pi * (b : ℝ) / (n : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]; have : (b : ℝ) < (n : ℝ) := by exact_mod_cast hb
    nlinarith [Real.pi_pos]
  have hang := (unitVec_eq_iff_of_mem_Ico (by positivity) hα (by positivity) hβ).mp heq
  rw [mul_div_assoc, mul_div_assoc] at hang; exact mul_left_cancel₀ (by positivity) hang

/-- Direction $d < t k$ ($t, k \ge 1$) equals some `decVec t c` ($c < t$) iff $k \mid d$. -/
theorem dirVec_eq_decVec_iff_dvd {t k d : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hd : d < t * k) :
    (∃ c < t, dirVec (t * k) d = decVec t c) ↔ k ∣ d := by
  constructor
  · rintro ⟨c, hct, heq⟩; rw [dirVec_eq_unitVec, decVec_def] at heq
    have hdiv := unitVec_two_pi_div_eq hd hct heq
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hmul : (d : ℝ) = (k : ℝ) * (c : ℝ) := by push_cast at hdiv; field_simp at hdiv; linarith
    exact ⟨c, by exact_mod_cast hmul⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, by nlinarith, by rw [mul_comm k c, dirVec_mul_eq_decVec hk c]⟩

/-- Direction $d < t k$ ($t, k \ge 1$) is system-invariant across all $k' \ge 1$ iff $k \mid d$. -/
theorem systemInvariant_dirVec_iff_dvd {t k d : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hd : d < t * k) :
    (∀ k', 1 ≤ k' → ∃ d' < t * k', dirVec (t * k') d' = dirVec (t * k) d) ↔ k ∣ d := by
  rw [← dirVec_eq_decVec_iff_dvd ht hk hd]; constructor
  · intro h; rcases h 1 le_rfl with ⟨c, hct, heq⟩
    have hc1 : dirVec (t * 1) c = decVec t c := by
      simpa using dirVec_mul_eq_decVec (t := t) (k := 1) le_rfl c
    exact ⟨c, by omega, heq.symm.trans hc1⟩
  · rintro ⟨c, hct, heq⟩ k' hk'
    exact ⟨c * k', by nlinarith, by rw [dirVec_mul_eq_decVec hk' c, heq]⟩

private theorem dirVec_mod_eq {n : ℕ} (hn : 0 < n) (d : ℕ) :
    dirVec n d = dirVec n (d % n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hang : 2 * Real.pi * (d : ℝ) / (n : ℝ) =
      2 * Real.pi * ((d % n : ℕ) : ℝ) / (n : ℝ) + ((d / n : ℕ) : ℝ) * (2 * Real.pi) := by
    have hd : (d : ℝ) = ((n * (d / n) + d % n : ℕ) : ℝ) := by rw [Nat.div_add_mod]
    rw [hd]; push_cast
    rw [show 2 * Real.pi * ((n : ℝ) * ((d / n : ℕ) : ℝ) + ((d % n : ℕ) : ℝ)) =
        2 * Real.pi * ((d % n : ℕ) : ℝ) + ((d / n : ℕ) : ℝ) * (2 * Real.pi) * (n : ℝ) by ring]
    rw [add_div, mul_div_cancel_right₀ _ hn0]
  rw [dirVec_eq_unitVec, dirVec_eq_unitVec, hang]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, unitVec_apply_zero, Real.cos_add_nat_mul_two_pi]
  · simp only [Fin.mk_one, Fin.isValue, unitVec_apply_one, Real.sin_add_nat_mul_two_pi]

private theorem dvd_mod_mul_left_iff (t k d : ℕ) : k ∣ d % (t * k) ↔ k ∣ d := by
  have hmul : k ∣ t * k * (d / (t * k)) := ⟨t * (d / (t * k)), by ring⟩
  calc
    k ∣ d % (t * k) ↔ k ∣ t * k * (d / (t * k)) + d % (t * k) := (Nat.dvd_add_right hmul).symm
    _ ↔ k ∣ d := by rw [Nat.div_add_mod]

/-- Unrestricted natural-number alphabet characterization (`\label{rem:alphabet}`, lines
596--598): for any $t, k \ge 1$ and $d \in \mathbb{N}$, direction $d$ equals some decoration vector
`decVec t c` ($c < t$) iff $k \mid d$. -/
theorem dirVec_eq_decVec_iff_dvd_nat {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (d : ℕ) :
    (∃ c < t, dirVec (t * k) d = decVec t c) ↔ k ∣ d := by
  have htk : 0 < t * k := Nat.mul_pos (by omega) (by omega)
  rw [dirVec_mod_eq htk d, dirVec_eq_decVec_iff_dvd ht hk (Nat.mod_lt d htk),
    dvd_mod_mul_left_iff]

/-- Unrestricted natural-number system-invariance characterization (`\label{rem:alphabet}`, lines
596--598): for any $t, k \ge 1$ and $d \in \mathbb{N}$, `dirVec (t * k) d` appears in every circular
direction system of size $t k'$ ($k' \ge 1$) iff $k \mid d$. -/
theorem systemInvariant_dirVec_iff_dvd_nat {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (d : ℕ) :
    (∀ k', 1 ≤ k' → ∃ d' < t * k', dirVec (t * k') d' = dirVec (t * k) d) ↔ k ∣ d := by
  have htk : 0 < t * k := Nat.mul_pos (by omega) (by omega)
  have hiff : (∀ k', 1 ≤ k' → ∃ d' < t * k', dirVec (t * k') d' = dirVec (t * k) d) ↔
      (∀ k', 1 ≤ k' → ∃ d' < t * k', dirVec (t * k') d' = dirVec (t * k) (d % (t * k))) := by
    simp only [dirVec_mod_eq htk d]
  exact hiff.trans ((systemInvariant_dirVec_iff_dvd ht hk (Nat.mod_lt d htk)).trans
    (dvd_mod_mul_left_iff t k d))

/-- The $t$ decoration letters $c \in \mathrm{Fin}\,t$ yield pairwise distinct unit vectors. -/
theorem decVec_injective_on_fin (t : ℕ) : Function.Injective (fun c : Fin t ↦ decVec t c.1) := by
  intro c₁ c₂ heq; dsimp only at heq; rw [decVec_def, decVec_def] at heq
  have ht0 : (t : ℝ) ≠ 0 := by
    have : 0 < t := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 c₁); positivity
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ ht0).mp (unitVec_two_pi_div_eq c₁.2 c₂.2 heq))

/-- The admissible decoration alphabet has cardinality exactly $t$. -/
theorem card_image_decVec (t : ℕ) :
    (Finset.univ.image (fun c : Fin t ↦ decVec t c.1)).card = t := by
  rw [Finset.card_image_of_injective _ (decVec_injective_on_fin t), Finset.card_fin]

/-- For $t = 3$, the three decoration vectors $\mathsf{Z}, \mathsf{K}, \mathsf{W}$ sum to zero. -/
theorem decVec_three_sum_zero : decVec 3 decZ + decVec 3 decK + decVec 3 decW = 0 := by
  ext i; rw [decVec_def, decVec_def, decVec_def, decZ_eq, decK_eq, decW_eq]
  have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
    push_cast; ring
  have h2 : 2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi := by
    push_cast; ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.zero_apply, Nat.cast_zero,
      mul_zero, zero_div, unitVec_apply_zero, Real.cos_zero, h1, h2, Real.cos_pi_sub,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.zero_apply, Nat.cast_zero,
      mul_zero, zero_div, unitVec_apply_one, Real.sin_zero, h1, h2, Real.sin_pi_sub,
      Real.sin_add_pi]; ring

/-- Lower template $\mathsf{Z}\,\mathsf{K}\,\mathsf{W}\,\mathsf{C}_1 \cdots \mathsf{C}_{k-1}$
witnessing zero-sum decoration cancellation at $t = 3$. -/
def threeZeroSumLowerTemplate : BoundaryTemplate := ⟨[decZ, decK, decW], false, []⟩
theorem threeZeroSumLowerTemplate_def :
    threeZeroSumLowerTemplate = ⟨[decZ, decK, decW], false, []⟩ := by rfl

/-- Upper positive-core template paired with `threeZeroSumLowerTemplate` at $t = 3$. -/
def threeZeroSumUpperTemplate : BoundaryTemplate := ⟨[], false, []⟩
theorem threeZeroSumUpperTemplate_def : threeZeroSumUpperTemplate = ⟨[], false, []⟩ := by rfl

/-- At $t = 3$, `threeZeroSumLowerTemplate` and `threeZeroSumUpperTemplate` form an admissible
closed pair whose evaluated words are never permutations. -/
theorem threeZeroSumTemplate_closed_not_perm :
    threeZeroSumLowerTemplate.UsesAlphabet 3 ∧ threeZeroSumUpperTemplate.UsesAlphabet 3 ∧
      IsClosedTemplatePair 3 threeZeroSumLowerTemplate threeZeroSumUpperTemplate ∧
      ∀ m k : ℕ, ¬List.Perm (threeZeroSumLowerTemplate.evalWord m k)
        (threeZeroSumUpperTemplate.evalWord m k) := by
  refine ⟨by simp [threeZeroSumLowerTemplate_def, BoundaryTemplate.usesAlphabet_iff],
    by simp [threeZeroSumUpperTemplate_def, BoundaryTemplate.usesAlphabet_iff], ?_, ?_⟩
  · rw [isClosedTemplatePair_iff, BoundaryTemplate.decVecSum_def, BoundaryTemplate.decVecSum_def,
      threeZeroSumLowerTemplate_def, threeZeroSumUpperTemplate_def,
      BoundaryTemplate.effectiveDecs_def, BoundaryTemplate.effectiveDecs_def]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]; rw [← add_assoc, decVec_three_sum_zero]
  · intro m k hperm; have hlen := hperm.length_eq
    simp only [BoundaryTemplate.evalWord_def, threeZeroSumLowerTemplate_def,
      threeZeroSumUpperTemplate_def, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hlen; omega

/-- Closedness of boundary template pairs is strictly weaker than multiset equality (`t = 3`). -/
theorem exists_closedTemplatePair_three_not_perm :
    ∃ ℓ u : BoundaryTemplate, ℓ.UsesAlphabet 3 ∧ u.UsesAlphabet 3 ∧ IsClosedTemplatePair 3 ℓ u ∧
      ∀ m k : ℕ, 1 ≤ k → ¬List.Perm (ℓ.evalWord m k) (u.evalWord m k) := by
  rcases threeZeroSumTemplate_closed_not_perm with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨threeZeroSumLowerTemplate, threeZeroSumUpperTemplate, h₁, h₂, h₃, fun m k _ ↦ h₄ m k⟩

/-- For every $t \ge 1$, the set of alphabet-admissible closed template pairs is infinite. -/
theorem infinite_closedTemplatePairs {t : ℕ} (ht : 1 ≤ t) :
    {p : BoundaryTemplate × BoundaryTemplate |
      p.1.UsesAlphabet t ∧ p.2.UsesAlphabet t ∧ IsClosedTemplatePair t p.1 p.2}.Infinite := by
  let f : ℕ → BoundaryTemplate × BoundaryTemplate :=
    fun r ↦ (⟨List.replicate r decZ, false, []⟩, ⟨List.replicate r decZ, false, []⟩)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro r₁ r₂ heq; have hlen := congr_arg (fun p ↦ p.1.prefixDecs.length) heq
    dsimp only [f] at hlen; rwa [List.length_replicate, List.length_replicate] at hlen
  · intro r; refine ⟨?_, ?_, rfl⟩ <;>
    · rw [BoundaryTemplate.usesAlphabet_iff]; intro c hc; dsimp only [f] at hc
      simp only [List.append_nil, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩; rw [decZ_eq]; omega

/-- Lower template $\mathsf{C}_1 \cdots \mathsf{C}_{k-1}\,\mathsf{Z}\,\mathsf{K}$ of the
constant-area exotic pair. -/
def constantAreaLowerTemplate : BoundaryTemplate := ⟨[], false, [decZ, decK]⟩
theorem constantAreaLowerTemplate_def :
    constantAreaLowerTemplate = ⟨[], false, [decZ, decK]⟩ := by rfl
/-- Upper template $\mathsf{K}\,\mathsf{Z}\,\mathsf{C}_1 \cdots \mathsf{C}_{k-1}$ of the
constant-area exotic pair. -/
def constantAreaUpperTemplate : BoundaryTemplate := ⟨[decK, decZ], false, []⟩
theorem constantAreaUpperTemplate_def :
    constantAreaUpperTemplate = ⟨[decK, decZ], false, []⟩ := by rfl

/-- The constant-area exotic pair has permutation-equivalent direction words for all $m, k$. -/
theorem constantAreaTemplate_evalWord_perm (m k : ℕ) :
    List.Perm (constantAreaLowerTemplate.evalWord m k)
      (constantAreaUpperTemplate.evalWord m k) := by
  rw [BoundaryTemplate.evalWord_def, BoundaryTemplate.evalWord_def, constantAreaLowerTemplate_def,
    constantAreaUpperTemplate_def]
  simp only [List.map_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.map_cons, decZ_eq, zero_mul, decK_eq, one_mul]
  exact List.perm_append_comm.trans ((List.Perm.swap 0 k []).symm.append_right _)

/-- The constant-area exotic pair is closed for every $t$. -/
theorem constantAreaTemplate_isClosedTemplatePair (t : ℕ) :
    IsClosedTemplatePair t constantAreaLowerTemplate constantAreaUpperTemplate := by
  apply isClosedTemplatePair_of_effectiveDecs_perm
  rw [constantAreaLowerTemplate_def, constantAreaUpperTemplate_def,
    BoundaryTemplate.effectiveDecs_def, BoundaryTemplate.effectiveDecs_def]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, decZ_eq, decK_eq]
  exact List.Perm.swap 1 0 []

private theorem sum_map_range_eq_finset_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sum_tail_coreEdges_eq_sum_Ico {m k : ℕ} (h : IsReducedParam m k) (t : ℕ) :
    ((coreEdges t m k).tail).sum = ∑ j ∈ Finset.Ico 1 k, dirVec (t * k) j := by
  rcases isReducedParam_iff.mp h with ⟨hk, _, hcop⟩
  have hperm := (coreWord_tail_perm_map_succ hk hcop).map (dirVec (t * k))
  have htail : (coreWord m k).tail.map (dirVec (t * k)) = (coreEdges t m k).tail := by
    rw [coreEdges_def, List.map_tail]
  rw [← htail, hperm.sum_eq, List.map_map, sum_map_range_eq_finset_sum, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp_apply, add_comm]

private theorem sum_Ico_sub_eq_self {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ j ∈ Finset.Ico 1 k, f (k - j) = ∑ j ∈ Finset.Ico 1 k, f j := by
  refine Finset.sum_nbij (fun j ↦ k - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂ heq; omega
  · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
    exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩

private theorem areaForm_decVec_zero_one (t : ℕ) :
    stdPlaneOrientation.areaForm (decVec t 0) (decVec t 1) = Real.sin (2 * Real.pi / (t : ℝ)) := by
  rw [decVec_zero, decVec_def, areaForm_unitVec]; congr 1; push_cast; ring

private theorem areaForm_tail_coreEdges_decVec_zero_one {m k t : ℕ} (h : IsReducedParam m k)
    (ht : 2 ≤ t) :
    stdPlaneOrientation.areaForm (decVec t 0) ((coreEdges t m k).tail).sum =
        ∑ j ∈ Finset.Ico 1 k, Real.sin (2 * Real.pi * (j : ℝ) / ((t * k : ℕ) : ℝ)) ∧
      stdPlaneOrientation.areaForm ((coreEdges t m k).tail).sum (decVec t 1) =
        ∑ j ∈ Finset.Ico 1 k, Real.sin (2 * Real.pi * (j : ℝ) / ((t * k : ℕ) : ℝ)) := by
  rcases isReducedParam_iff.mp h with ⟨hk, _, _⟩
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  constructor
  · rw [sum_tail_coreEdges_eq_sum_Ico h t, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [decVec_zero, dirVec_eq_unitVec, areaForm_unitVec, sub_zero]
  · rw [sum_tail_coreEdges_eq_sum_Ico h t, map_sum, LinearMap.sum_apply]
    have hterm : ∀ j ∈ Finset.Ico 1 k,
        stdPlaneOrientation.areaForm (dirVec (t * k) j) (decVec t 1) =
          Real.sin (2 * Real.pi * ((k - j : ℕ) : ℝ) / ((t * k : ℕ) : ℝ)) := fun j hj ↦ by
      rw [dirVec_eq_unitVec, decVec_def, areaForm_unitVec]; congr 1
      rw [Nat.cast_sub (Finset.mem_Ico.mp hj).2.le]; push_cast; field_simp
    rw [Finset.sum_congr rfl hterm,
      sum_Ico_sub_eq_self (fun j ↦ Real.sin (2 * Real.pi * (j : ℝ) / ((t * k : ℕ) : ℝ))) k]

/-- For every reduced parameter `(m, k)` and $t \ge 2$, the signed area of the exotic pair
$(\mathsf{C}_1 \cdots \mathsf{C}_{k-1}\,\mathsf{Z}\,\mathsf{K},\,
\mathsf{K}\,\mathsf{Z}\,\mathsf{C}_1 \cdots \mathsf{C}_{k-1})$ is the constant $\sin(2\pi / t)$. -/
theorem signedArea_constantAreaTemplate {m k t : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    (templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate t m k).signedArea
        stdPlaneOrientation = Real.sin (2 * Real.pi / (t : ℝ)) := by
  have hk : 1 ≤ k := (isReducedParam_iff.mp h).1
  rw [signedArea_templatePolygon hk (constantAreaTemplate_isClosedTemplatePair t),
    BoundaryTemplate.evalEdges_eq_of_one_le hk, BoundaryTemplate.evalEdges_eq_of_one_le hk,
    constantAreaLowerTemplate_def, constantAreaUpperTemplate_def]
  simp only [List.map_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.map_cons, decZ_eq, decK_eq, pathChordArea_append, pathChordArea_cons, pathChordArea_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rcases areaForm_tail_coreEdges_decVec_zero_one h ht with ⟨hzC, hCw⟩
  have hzw := areaForm_decVec_zero_one t
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.zero_apply] at hzC hCw hzw ⊢
  linarith

/-- At $t = 2$, the constant-area exotic template degenerates to signed area $0$. -/
theorem signedArea_constantAreaTemplate_two {m k : ℕ} (h : IsReducedParam m k) :
    (templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate 2 m k).signedArea
        stdPlaneOrientation = 0 := by
  rw [signedArea_constantAreaTemplate h (by omega)]
  have hpi : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  rw [hpi, Real.sin_pi]

/-- For every reduced parameter `(m, k)` and $t \ge 2$, the signed area of `prototilePolygon`
equals $\sin(2\pi / t) + 2 \sum_{j=1}^{k-1} \sin(2\pi j / (t k))$. -/
theorem signedArea_prototilePolygon {m k t : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t) :
    (prototilePolygon t m k).signedArea stdPlaneOrientation =
      Real.sin (2 * Real.pi / (t : ℝ)) +
        2 * ∑ j ∈ Finset.Ico 1 k, Real.sin (2 * Real.pi * (j : ℝ) / ((t * k : ℕ) : ℝ)) := by
  have hk : 1 ≤ k := (isReducedParam_iff.mp h).1
  have hclose : (lowerEdges t m k).sum = (upperEdges t m k).sum := by
    rw [lowerEdges_def, upperEdges_def]
    exact ((upperWord_perm_lowerWord hk).symm.map (dirVec (t * k))).sum_eq
  rw [prototilePolygon_def, signedArea_closedBoundaryPolygon hclose]
  have heL : lowerEdges t m k = [decVec t 0] ++ (coreEdges t m k).tail ++ [decVec t 1] := by
    rw [← Table1Variant.original_lowerTemplate_evalEdges,
      BoundaryTemplate.evalEdges_eq_of_one_le hk, Table1Variant.lowerTemplate_original,
      coreEdges_eq_decVec_zero_cons_tail hk]; simp
  have heU : upperEdges t m k = [decVec t 1] ++ (coreEdges t m k).tail ++ [decVec t 0] := by
    rw [← Table1Variant.original_upperTemplate_evalEdges t hk,
      BoundaryTemplate.evalEdges_eq_of_one_le hk, Table1Variant.upperTemplate_original]; simp
  rw [heL, heU, pathChordArea_append, pathChordArea_append, pathChordArea_append,
    pathChordArea_append]
  simp only [pathChordArea_singleton, zero_add, add_zero, List.sum_append, List.sum_singleton]
  rcases areaForm_tail_coreEdges_decVec_zero_one h ht with ⟨hzC, hCw⟩
  have hzw := areaForm_decVec_zero_one t
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply] at hzC hCw hzw ⊢; linarith

/-- For every reduced parameter `(m, k)` with $k \ge 2$ and $t \ge 2$, the signed area
$\sin(2\pi / t)$ of the constant-area exotic template is strictly smaller than that of
`prototilePolygon t m k` (`\label{rem:alphabet}`, lines 611--614). -/
theorem signedArea_constantAreaTemplate_lt_prototilePolygon {m k t : ℕ} (h : IsReducedParam m k)
    (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (templatePolygon constantAreaLowerTemplate constantAreaUpperTemplate t m k).signedArea
        stdPlaneOrientation <
      (prototilePolygon t m k).signedArea stdPlaneOrientation := by
  rw [signedArea_constantAreaTemplate h ht, signedArea_prototilePolygon h ht]
  have hsum : 0 < ∑ j ∈ Finset.Ico 1 k, Real.sin (2 * Real.pi * (j : ℝ) / ((t * k : ℕ) : ℝ)) := by
    refine Finset.sum_pos ?_ (Finset.nonempty_Ico.mpr (by omega))
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have htk0 : (0 : ℝ) < ((t * k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ htk0]
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hjkR : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    have h2j : 2 * (j : ℝ) < (t : ℝ) * (k : ℝ) :=
      (by linarith : 2 * (j : ℝ) < 2 * (k : ℝ)).trans_le
        (mul_le_mul_of_nonneg_right htR (by positivity))
    calc
      2 * Real.pi * (j : ℝ) = Real.pi * (2 * (j : ℝ)) := by ring
      _ < Real.pi * ((t : ℝ) * (k : ℝ)) := mul_lt_mul_of_pos_left h2j Real.pi_pos
      _ = Real.pi * ((t * k : ℕ) : ℝ) := by push_cast; rfl
  linarith

end Papers.arxiv_2609_01270

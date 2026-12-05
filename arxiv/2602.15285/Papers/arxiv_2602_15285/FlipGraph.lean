module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2602_15285.SymplecticReduction
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flip Graph Search, Local Transformations, and Span Invariance

Formalization of Sec. 6 and the local transition analysis in Appendix A of
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`).
The full flip graph connectivity theorems are proved in
`Papers.arxiv_2602_15285.FlipGraphConnectivity`.

## Main definitions

* `Papers.arxiv_2602_15285.listTripleWedgeSum`: alternating 3-tensor represented by a list
  of rank-1 CP terms.
* `Papers.arxiv_2602_15285.AllIndep`: predicate that every CP term in a decomposition spans
  a genuine 3-dimensional subspace (linearly independent triple).
* `Papers.arxiv_2602_15285.factorSpan`: ambient linear span of all factor vectors in a
  CP decomposition.
* `Papers.arxiv_2602_15285.FlipStep`, `Papers.arxiv_2602_15285.PlusStep`,
  `Papers.arxiv_2602_15285.SplitStep`, `Papers.arxiv_2602_15285.ReductionStep`,
  `Papers.arxiv_2602_15285.GL3PermStep`: the local flip graph transitions (`main.tex` §6,
  App. A).
* `Papers.arxiv_2602_15285.FlipGraphConnected`,
  `Papers.arxiv_2602_15285.IndepFlipGraphConnected`: undirected connectivity in the flip
  graph (general and strictly non-degenerate).

## Main results

* `Papers.arxiv_2602_15285.flipPair_tripleWedge_eq`,
  `Papers.arxiv_2602_15285.flipPair_involutive`,
  `Papers.arxiv_2602_15285.plusTriple_raw_tensor_eq`,
  `Papers.arxiv_2602_15285.plusTriple_tripleWedge_eq`,
  `Papers.arxiv_2602_15285.splitPair_tripleWedge_eq`: exact preservation of alternating
  (and raw) 3-tensor sums under flips, plus transitions, and splits (`main.tex` §6, App. A).
* `Papers.arxiv_2602_15285.splitStep_implies_reductionStep_symm`: every split is the exact
  reverse of a pairwise shared-factor reduction (`main.tex:892`).
* `Papers.arxiv_2602_15285.split_by_existing_of_plus_and_flips`,
  `Papers.arxiv_2602_15285.factorSpan_eq_of_flipPlusGL3Connected`,
  `Papers.arxiv_2602_15285.split_not_reachable_by_flip_plus_gl3`: splitting a term by a
  factor already present in a second term is realized by 1 plus transition followed by 2 flips,
  whereas a general split introducing a vector outside `factorSpan` cannot be realized by
  two-term plus transitions, flips, and `GL(3, 2)` moves alone (clarifying `main.tex:895`).
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Matrix

private lemma zmod2_add_cancel_right {n : ℕ} (a b : Fin n → ZMod 2) : (a + b) + b = a := by
  funext i
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (b i) * h2

private lemma zmod2_add_cancel_left {n : ℕ} (a b : Fin n → ZMod 2) : a + (a + b) = b := by
  funext i
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (a i) * h2

private lemma zmod2_add_cancel_outer {n : ℕ} (a b : Fin n → ZMod 2) : b + (a + b) = a := by
  rw [add_comm b (a + b), zmod2_add_cancel_right]

/-! ### List-Based CP Decompositions and Ambient Factor Span -/

/-- Alternating 3-tensor represented by a list of rank-1 CP terms. -/
def listTripleWedgeSum {n : ℕ} (L : List (CPTerm n)) :
    Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  (L.map CPTerm.toTripleWedge).sum

theorem listTripleWedgeSum_nil (n : ℕ) :
    listTripleWedgeSum ([] : List (CPTerm n)) = 0 := by rfl

theorem listTripleWedgeSum_cons {n : ℕ} (t : CPTerm n) (L : List (CPTerm n)) :
    listTripleWedgeSum (t :: L) = t.toTripleWedge + listTripleWedgeSum L := by rfl

theorem listTripleWedgeSum_append {n : ℕ} (L₁ L₂ : List (CPTerm n)) :
    listTripleWedgeSum (L₁ ++ L₂) = listTripleWedgeSum L₁ + listTripleWedgeSum L₂ := by
  simp only [listTripleWedgeSum, List.map_append, List.sum_append]

theorem listTripleWedgeSum_perm {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : L₁.Perm L₂) :
    listTripleWedgeSum L₁ = listTripleWedgeSum L₂ :=
  (h.map CPTerm.toTripleWedge).sum_eq

theorem listTripleWedgeSum_isAltTensor {n : ℕ} (L : List (CPTerm n)) :
    IsAltTensor (listTripleWedgeSum L) := by
  induction L with
  | nil => exact isAltTensor_zero n
  | cons t ts ih =>
    rw [listTripleWedgeSum_cons, CPTerm.toTripleWedge_eq]
    exact (tripleWedge_isAltTensor t.u t.v t.w).add ih

/-- Every term in `L` is a linearly independent triple (spans a 3-dimensional subspace /
genuine 7-set). -/
@[expose]
def AllIndep {n : ℕ} (L : List (CPTerm n)) : Prop :=
  ∀ t ∈ L, LinearIndependent (ZMod 2) ![t.u, t.v, t.w]

theorem allIndep_nil (n : ℕ) : AllIndep ([] : List (CPTerm n)) := fun _ h ↦ by simp at h

theorem allIndep_cons {n : ℕ} {t : CPTerm n} {L : List (CPTerm n)} :
    AllIndep (t :: L) ↔ LinearIndependent (ZMod 2) ![t.u, t.v, t.w] ∧ AllIndep L := by
  simp only [AllIndep, List.mem_cons, forall_eq_or_imp]

theorem allIndep_append {n : ℕ} {L₁ L₂ : List (CPTerm n)} :
    AllIndep (L₁ ++ L₂) ↔ AllIndep L₁ ∧ AllIndep L₂ := by
  simp only [AllIndep, List.mem_append, or_imp, forall_and]

theorem allIndep_perm {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : L₁.Perm L₂) :
    AllIndep L₁ ↔ AllIndep L₂ := by
  simp only [AllIndep]
  exact ⟨fun h1 t ht ↦ h1 t (h.symm.subset ht), fun h2 t ht ↦ h2 t (h.subset ht)⟩

/-- Linear span over `𝔽₂` of all factor vectors appearing in a CP decomposition list `L`. -/
def factorSpan {n : ℕ} (L : List (CPTerm n)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) { x : Fin n → ZMod 2 | ∃ t ∈ L, x = t.u ∨ x = t.v ∨ x = t.w }

private lemma factorSpan_le_iff {n : ℕ} {L : List (CPTerm n)}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    factorSpan L ≤ W ↔ ∀ t ∈ L, t.u ∈ W ∧ t.v ∈ W ∧ t.w ∈ W := by
  rw [factorSpan, Submodule.span_le]
  constructor
  · intro h t ht
    exact ⟨h ⟨t, ht, Or.inl rfl⟩, h ⟨t, ht, Or.inr (Or.inl rfl)⟩,
      h ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
  · rintro h x ⟨t, ht, rfl | rfl | rfl⟩
    · exact (h t ht).1
    · exact (h t ht).2.1
    · exact (h t ht).2.2

private lemma mem_factorSpan_u {n : ℕ} {L : List (CPTerm n)} {t : CPTerm n} (ht : t ∈ L) :
    t.u ∈ factorSpan L :=
  Submodule.subset_span ⟨t, ht, Or.inl rfl⟩

private lemma mem_factorSpan_v {n : ℕ} {L : List (CPTerm n)} {t : CPTerm n} (ht : t ∈ L) :
    t.v ∈ factorSpan L :=
  Submodule.subset_span ⟨t, ht, Or.inr (Or.inl rfl)⟩

private lemma mem_factorSpan_w {n : ℕ} {L : List (CPTerm n)} {t : CPTerm n} (ht : t ∈ L) :
    t.w ∈ factorSpan L :=
  Submodule.subset_span ⟨t, ht, Or.inr (Or.inr rfl)⟩

/-! ### Local Algebraic Identities: Flip, Plus, and Split (`main.tex` §6, App. A) -/

/-- Rank-preserving flip of two terms sharing factor `z` (`main.tex:502`):
`(u₁, v₁, z), (u₂, v₂, z) ↦ (u₁ + u₂, v₁, z), (u₂, v₁ + v₂, z)`. -/
def flipPair {n : ℕ} (u₁ v₁ u₂ v₂ z : Fin n → ZMod 2) : CPTerm n × CPTerm n :=
  (⟨u₁ + u₂, v₁, z⟩, ⟨u₂, v₁ + v₂, z⟩)

theorem flipPair_fst {n : ℕ} (u₁ v₁ u₂ v₂ z : Fin n → ZMod 2) :
    (flipPair u₁ v₁ u₂ v₂ z).1 = ⟨u₁ + u₂, v₁, z⟩ := by rfl

theorem flipPair_snd {n : ℕ} (u₁ v₁ u₂ v₂ z : Fin n → ZMod 2) :
    (flipPair u₁ v₁ u₂ v₂ z).2 = ⟨u₂, v₁ + v₂, z⟩ := by rfl

/-- A flip preserves the sum of alternating triple wedges (`main.tex:502`). -/
theorem flipPair_tripleWedge_eq {n : ℕ} (u₁ v₁ u₂ v₂ z : Fin n → ZMod 2) :
    (flipPair u₁ v₁ u₂ v₂ z).1.toTripleWedge + (flipPair u₁ v₁ u₂ v₂ z).2.toTripleWedge =
      tripleWedge u₁ v₁ z + tripleWedge u₂ v₂ z := by
  rw [flipPair_fst, flipPair_snd, CPTerm.toTripleWedge_eq, CPTerm.toTripleWedge_eq,
    tripleWedge_add_left, tripleWedge_add_mid]
  funext i j k
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (tripleWedge u₂ v₁ z i j k) * h2

/-- Applying the same flip twice over `𝔽₂` returns the original pair. -/
theorem flipPair_involutive {n : ℕ} (u₁ v₁ u₂ v₂ z : Fin n → ZMod 2) :
    let p := flipPair u₁ v₁ u₂ v₂ z
    flipPair p.1.u p.1.v p.2.u p.2.v z = (⟨u₁, v₁, z⟩, ⟨u₂, v₂, z⟩) := by
  simp only [flipPair]
  exact Prod.ext (CPTerm.ext (zmod2_add_cancel_right u₁ u₂) rfl rfl)
    (CPTerm.ext rfl (zmod2_add_cancel_left v₁ v₂) rfl)

/-- Kauers–Moosbauer plus transition on two CP terms (`main.tex:505, 895`):
`(u₁, v₁, w₁), (u₂, v₂, w₂) ↦ (u₁ + u₂, v₁, w₁), (u₂, v₁ + v₂, w₂), (u₂, v₁, w₁ + w₂)`. -/
def plusTriple {n : ℕ} (t₁ t₂ : CPTerm n) : CPTerm n × CPTerm n × CPTerm n :=
  (⟨t₁.u + t₂.u, t₁.v, t₁.w⟩, ⟨t₂.u, t₁.v + t₂.v, t₂.w⟩, ⟨t₂.u, t₁.v, t₁.w + t₂.w⟩)

/-- A plus transition preserves even the raw order-3 tensor sum over `𝔽₂`. -/
theorem plusTriple_raw_tensor_eq {n : ℕ} (t₁ t₂ : CPTerm n) (i j k : Fin n) :
    (t₁.u i + t₂.u i) * t₁.v j * t₁.w k +
      t₂.u i * (t₁.v j + t₂.v j) * t₂.w k +
      t₂.u i * t₁.v j * (t₁.w k + t₂.w k) =
      t₁.u i * t₁.v j * t₁.w k + t₂.u i * t₂.v j * t₂.w k := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (t₂.u i * t₁.v j * t₁.w k + t₂.u i * t₁.v j * t₂.w k) * h2

/-- A plus transition preserves the alternating 3-tensor sum (`main.tex:505`). -/
theorem plusTriple_tripleWedge_eq {n : ℕ} (t₁ t₂ : CPTerm n) :
    let p := plusTriple t₁ t₂
    p.1.toTripleWedge + p.2.1.toTripleWedge + p.2.2.toTripleWedge =
      t₁.toTripleWedge + t₂.toTripleWedge := by
  simp only [plusTriple, CPTerm.toTripleWedge_eq, tripleWedge_add_left, tripleWedge_add_mid,
    tripleWedge_add_right]
  funext i j k
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination
    (tripleWedge t₂.u t₁.v t₁.w i j k + tripleWedge t₂.u t₁.v t₂.w i j k) * h2

/-- Split of a rank-1 term `(u, v, w)` by a vector `w'` (`main.tex:892`):
`(u, v, w) ↦ (u, v, w'), (u, v, w + w')`. -/
def splitPair {n : ℕ} (u v w w' : Fin n → ZMod 2) : CPTerm n × CPTerm n :=
  (⟨u, v, w'⟩, ⟨u, v, w + w'⟩)

/-- A split preserves the alternating 3-tensor sum (`main.tex:893`). -/
theorem splitPair_tripleWedge_eq {n : ℕ} (u v w w' : Fin n → ZMod 2) :
    (splitPair u v w w').1.toTripleWedge + (splitPair u v w w').2.toTripleWedge =
      tripleWedge u v w := by
  simp only [splitPair, CPTerm.toTripleWedge_eq, tripleWedge_add_right]
  funext i j k
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (tripleWedge u v w' i j k) * h2

/-! ### Flip Graph Transition Relations (`main.tex` §6, App. A) -/

/-- A single rank-preserving flip edge on two terms sharing their third factor (`main.tex:502`). -/
inductive FlipStep {n : ℕ} : List (CPTerm n) → List (CPTerm n) → Prop
  | flip (u₁ v₁ u₂ v₂ z : Fin n → ZMod 2) (rest : List (CPTerm n)) :
      FlipStep (⟨u₁, v₁, z⟩ :: ⟨u₂, v₂, z⟩ :: rest)
        (⟨u₁ + u₂, v₁, z⟩ :: ⟨u₂, v₁ + v₂, z⟩ :: rest)

/-- A single two-term plus transition increasing rank by 1 (`main.tex:505`). -/
inductive PlusStep {n : ℕ} : List (CPTerm n) → List (CPTerm n) → Prop
  | plus (t₁ t₂ : CPTerm n) (rest : List (CPTerm n)) :
      PlusStep (t₁ :: t₂ :: rest)
        (⟨t₁.u + t₂.u, t₁.v, t₁.w⟩ :: ⟨t₂.u, t₁.v + t₂.v, t₂.w⟩ ::
          ⟨t₂.u, t₁.v, t₁.w + t₂.w⟩ :: rest)

/-- A single split replacing `(u, v, w)` by `(u, v, w')` and `(u, v, w + w')` (`main.tex:892`). -/
inductive SplitStep {n : ℕ} : List (CPTerm n) → List (CPTerm n) → Prop
  | split (u v w w' : Fin n → ZMod 2) (rest : List (CPTerm n)) :
      SplitStep (⟨u, v, w⟩ :: rest) (⟨u, v, w'⟩ :: ⟨u, v, w + w'⟩ :: rest)

/-- A single rank-reducing transition: pairwise shared-factor combination, duplicate cancellation,
linearly dependent term removal, or general SGE reduction (`main.tex` §§5–6, App. A). -/
inductive ReductionStep {n : ℕ} : List (CPTerm n) → List (CPTerm n) → Prop
  | combine (u v w₁ w₂ : Fin n → ZMod 2) (rest : List (CPTerm n)) :
      ReductionStep (⟨u, v, w₁⟩ :: ⟨u, v, w₂⟩ :: rest) (⟨u, v, w₁ + w₂⟩ :: rest)
  | cancelDup (t : CPTerm n) (rest : List (CPTerm n)) :
      ReductionStep (t :: t :: rest) rest
  | dropDep (t : CPTerm n) (ht : ¬ LinearIndependent (ZMod 2) ![t.u, t.v, t.w])
      (rest : List (CPTerm n)) :
      ReductionStep (t :: rest) rest
  | sge (z : Fin n → ZMod 2) (shared red rest : List (CPTerm n))
      (hshared : ∀ t ∈ shared, t.w = z) (hred : ∀ t ∈ red, t.w = z)
      (hsum : listTripleWedgeSum red = listTripleWedgeSum shared)
      (hcard : red.length < shared.length)
      (hspan : factorSpan red ≤ factorSpan shared) :
      ReductionStep (shared ++ rest) (red ++ rest)

/-- Equivalence of CP decompositions under term permutation and `GL(3, 2)` subspace gauge
transformations (`main.tex` §§3, 5, App. A). -/
inductive GL3PermStep {n : ℕ} : List (CPTerm n) → List (CPTerm n) → Prop
  | perm {L₁ L₂ : List (CPTerm n)} (h : L₁.Perm L₂) : GL3PermStep L₁ L₂
  | gl3 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hM : M.det = 1)
      (t : CPTerm n) (rest : List (CPTerm n)) :
      GL3PermStep (t :: rest) (gl3Action M t.u t.v t.w :: rest)

/-- Every split is literally the reverse of a pairwise reduction (`main.tex:892`). -/
theorem splitStep_implies_reductionStep_symm {n : ℕ} {L₁ L₂ : List (CPTerm n)}
    (h : SplitStep L₁ L₂) : ReductionStep L₂ L₁ := by
  rcases h with ⟨u, v, w, w', rest⟩
  have hred := ReductionStep.combine u v w' (w + w') rest
  rwa [zmod2_add_cancel_outer] at hred

theorem flipStep_preserves_sum {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : FlipStep L₁ L₂) :
    listTripleWedgeSum L₂ = listTripleWedgeSum L₁ := by
  rcases h with ⟨u₁, v₁, u₂, v₂, z, rest⟩
  simp only [listTripleWedgeSum_cons, ← add_assoc]
  congr 1
  simpa [flipPair, CPTerm.toTripleWedge_eq] using flipPair_tripleWedge_eq u₁ v₁ u₂ v₂ z

theorem plusStep_preserves_sum {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : PlusStep L₁ L₂) :
    listTripleWedgeSum L₂ = listTripleWedgeSum L₁ := by
  rcases h with ⟨t₁, t₂, rest⟩
  simp only [listTripleWedgeSum_cons, ← add_assoc]
  congr 1
  simpa [plusTriple] using plusTriple_tripleWedge_eq t₁ t₂

theorem splitStep_preserves_sum {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : SplitStep L₁ L₂) :
    listTripleWedgeSum L₂ = listTripleWedgeSum L₁ := by
  rcases h with ⟨u, v, w, w', rest⟩
  simp only [listTripleWedgeSum_cons, ← add_assoc]
  congr 1
  simpa [splitPair, CPTerm.toTripleWedge_eq] using splitPair_tripleWedge_eq u v w w'

theorem reductionStep_preserves_sum {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : ReductionStep L₁ L₂) :
    listTripleWedgeSum L₂ = listTripleWedgeSum L₁ := by
  cases h with
  | combine u v w₁ w₂ rest =>
    simp only [listTripleWedgeSum_cons, ← add_assoc, CPTerm.toTripleWedge_eq, tripleWedge_add_right]
  | cancelDup t rest =>
    simp only [listTripleWedgeSum_cons, ← add_assoc]
    have h0 : t.toTripleWedge + t.toTripleWedge = 0 := by
      funext i j k; simp [zmod2_add_self]
    rw [h0, zero_add]
  | dropDep t ht rest =>
    simp only [listTripleWedgeSum_cons]
    have h0 : t.toTripleWedge = 0 := by
      rw [CPTerm.toTripleWedge_eq]
      exact (tripleWedge_eq_zero_iff_not_linearIndependent t.u t.v t.w).mpr ht
    rw [h0, zero_add]
  | sge _ _ _ _ _ _ hsum _ _ =>
    simp only [listTripleWedgeSum_append, hsum]

theorem gl3PermStep_preserves_sum {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : GL3PermStep L₁ L₂) :
    listTripleWedgeSum L₂ = listTripleWedgeSum L₁ := by
  cases h with
  | perm hperm => exact (listTripleWedgeSum_perm hperm).symm
  | gl3 M hM t rest =>
    rw [listTripleWedgeSum_cons, listTripleWedgeSum_cons, tripleWedge_gl3Action, hM, one_smul,
      CPTerm.toTripleWedge_eq]

/-! ### Exact Plus/Split/Flip Identities and Span-Invariance Clarification (`main.tex:895`) -/

/-- Elementary `3 × 3` swap matrix in `GL(3, 2)` exchanging slots 2 and 3 inside a triple. -/
private def matSwap23 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

private lemma matSwap23_det : matSwap23.det = 1 := by decide

private lemma gl3Action_matSwap23 {n : ℕ} (u v w : Fin n → ZMod 2) :
    gl3Action matSwap23 u v w = ⟨u, w, v⟩ := by
  apply CPTerm.ext
  · rw [gl3Action_u]; simp [matSwap23]
  · rw [gl3Action_v]; simp [matSwap23]
  · rw [gl3Action_w]; simp [matSwap23]

/-- Single step in the flip-plus-`GL(3, 2)` subgraph (excluding arbitrary splits and reductions). -/
def FlipPlusGL3Step {n : ℕ} (L₁ L₂ : List (CPTerm n)) : Prop :=
  FlipStep L₁ L₂ ∨ PlusStep L₁ L₂ ∨ GL3PermStep L₁ L₂

/-- Undirected reachability using flips, two-term plus transitions, `GL(3, 2)` moves, and
permutations (and their inverses), without external splits. -/
def FlipPlusGL3Connected {n : ℕ} (L₁ L₂ : List (CPTerm n)) : Prop :=
  Relation.EqvGen FlipPlusGL3Step L₁ L₂

private lemma flipPlusGL3_trans {n : ℕ} {A B C : List (CPTerm n)}
    (h1 : FlipPlusGL3Connected A B) (h2 : FlipPlusGL3Connected B C) :
    FlipPlusGL3Connected A C :=
  Relation.EqvGen.trans _ _ _ h1 h2

private lemma flipPlusGL3_perm {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : L₁.Perm L₂) :
    FlipPlusGL3Connected L₁ L₂ :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (GL3PermStep.perm h)))

private lemma flipPlusGL3_gl3 {n : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hM : M.det = 1)
    (t : CPTerm n) (rest : List (CPTerm n)) :
    FlipPlusGL3Connected (t :: rest) (gl3Action M t.u t.v t.w :: rest) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (GL3PermStep.gl3 M hM t rest)))

private lemma flipPlusGL3_swap23_head {n : ℕ} (u v w : Fin n → ZMod 2) (rest : List (CPTerm n)) :
    FlipPlusGL3Connected (⟨u, v, w⟩ :: rest) (⟨u, w, v⟩ :: rest) := by
  simpa [gl3Action_matSwap23] using flipPlusGL3_gl3 matSwap23 matSwap23_det ⟨u, v, w⟩ rest

private lemma flipPlusGL3_swap23_second {n : ℕ} (t : CPTerm n) (u v w : Fin n → ZMod 2)
    (rest : List (CPTerm n)) :
    FlipPlusGL3Connected (t :: ⟨u, v, w⟩ :: rest) (t :: ⟨u, w, v⟩ :: rest) :=
  flipPlusGL3_trans
    (flipPlusGL3_perm (List.Perm.swap _ _ rest))
    (flipPlusGL3_trans
      (flipPlusGL3_swap23_head u v w (t :: rest))
      (flipPlusGL3_perm (List.Perm.swap _ _ rest)))

/-- Splitting a term `(u₁, v₁, w₁)` by a factor `w₂` that already occurs in a second term
`(u₂, v₂, w₂)` is realized by 1 plus transition followed by 2 flips (plus `GL(3, 2)` slot swaps
and list permutations), making the positive half of `main.tex:895` precise. -/
theorem split_by_existing_of_plus_and_flips {n : ℕ}
    (u₁ v₁ w₁ u₂ v₂ w₂ : Fin n → ZMod 2) (rest : List (CPTerm n)) :
    FlipPlusGL3Connected
      (⟨u₁, v₁, w₁⟩ :: ⟨u₂, v₂, w₂⟩ :: rest)
      (⟨u₁, v₁, w₂⟩ :: ⟨u₁, v₁, w₁ + w₂⟩ :: ⟨u₂, v₂, w₂⟩ :: rest) := by
  -- Step 1: Plus transition on `(u₁, v₁, w₁), (u₂, v₂, w₂)`.
  have h1 : FlipPlusGL3Connected
      (⟨u₁, v₁, w₁⟩ :: ⟨u₂, v₂, w₂⟩ :: rest)
      (⟨u₁ + u₂, v₁, w₁⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: ⟨u₂, v₁, w₁ + w₂⟩ :: rest) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl (PlusStep.plus ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ rest)))
  -- Step 2: Permute terms 1 and 3 to front, swap slots 2 & 3 so shared factor `v₁` is in slot 3.
  have h2 : FlipPlusGL3Connected
      (⟨u₁ + u₂, v₁, w₁⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: ⟨u₂, v₁, w₁ + w₂⟩ :: rest)
      (⟨u₁ + u₂, w₁, v₁⟩ :: ⟨u₂, w₁ + w₂, v₁⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: rest) :=
    flipPlusGL3_trans
      (flipPlusGL3_perm (List.Perm.cons _ (List.Perm.swap _ _ rest)))
      (flipPlusGL3_trans
        (flipPlusGL3_swap23_head (u₁ + u₂) v₁ w₁ _)
        (flipPlusGL3_swap23_second _ u₂ v₁ (w₁ + w₂) _))
  -- Step 3: Swap front two terms and flip on shared factor `v₁`.
  have h3 : FlipPlusGL3Connected
      (⟨u₁ + u₂, w₁, v₁⟩ :: ⟨u₂, w₁ + w₂, v₁⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: rest)
      (⟨u₁, w₁ + w₂, v₁⟩ :: ⟨u₁ + u₂, w₂, v₁⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: rest) := by
    refine flipPlusGL3_trans (flipPlusGL3_perm (List.Perm.swap _ _ _)) ?_
    have hfl := FlipStep.flip u₂ (w₁ + w₂) (u₁ + u₂) w₁ v₁ (⟨u₂, v₁ + v₂, w₂⟩ :: rest)
    have hw2' : (w₁ + w₂) + w₁ = w₂ := by rw [add_comm w₁ w₂, zmod2_add_cancel_right]
    rw [zmod2_add_cancel_outer, hw2'] at hfl
    exact Relation.EqvGen.rel _ _ (Or.inl hfl)
  -- Step 4: Swap slots 2 & 3 back on terms 1 & 2, then move terms 2 & 3 to front for flip on `w₂`.
  have h4 : FlipPlusGL3Connected
      (⟨u₁, w₁ + w₂, v₁⟩ :: ⟨u₁ + u₂, w₂, v₁⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: rest)
      (⟨u₁ + u₂, v₁, w₂⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: ⟨u₁, v₁, w₁ + w₂⟩ :: rest) :=
    flipPlusGL3_trans
      (flipPlusGL3_swap23_head u₁ (w₁ + w₂) v₁ _)
      (flipPlusGL3_trans
        (flipPlusGL3_swap23_second _ (u₁ + u₂) w₂ v₁ _)
        (flipPlusGL3_trans
          (flipPlusGL3_perm (List.Perm.swap _ _ _))
          (flipPlusGL3_perm (List.Perm.cons _ (List.Perm.swap _ _ rest)))))
  -- Step 5: Flip on shared factor `w₂`, yielding `(u₁, v₁, w₂)` and `(u₂, v₂, w₂)`.
  have h5 : FlipPlusGL3Connected
      (⟨u₁ + u₂, v₁, w₂⟩ :: ⟨u₂, v₁ + v₂, w₂⟩ :: ⟨u₁, v₁, w₁ + w₂⟩ :: rest)
      (⟨u₁, v₁, w₂⟩ :: ⟨u₂, v₂, w₂⟩ :: ⟨u₁, v₁, w₁ + w₂⟩ :: rest) := by
    have hfl := FlipStep.flip (u₁ + u₂) v₁ u₂ (v₁ + v₂) w₂ (⟨u₁, v₁, w₁ + w₂⟩ :: rest)
    rw [zmod2_add_cancel_right, zmod2_add_cancel_left] at hfl
    exact Relation.EqvGen.rel _ _ (Or.inl hfl)
  -- Step 6: Permute terms 2 & 3 into target order.
  have h6 : FlipPlusGL3Connected
      (⟨u₁, v₁, w₂⟩ :: ⟨u₂, v₂, w₂⟩ :: ⟨u₁, v₁, w₁ + w₂⟩ :: rest)
      (⟨u₁, v₁, w₂⟩ :: ⟨u₁, v₁, w₁ + w₂⟩ :: ⟨u₂, v₂, w₂⟩ :: rest) :=
    flipPlusGL3_perm (List.Perm.cons _ (List.Perm.swap _ _ rest))
  exact flipPlusGL3_trans h1 (flipPlusGL3_trans h2
    (flipPlusGL3_trans h3 (flipPlusGL3_trans h4 (flipPlusGL3_trans h5 h6))))

/-- Every flip preserves the ambient factor span with exact equality. -/
theorem factorSpan_eq_of_flipStep {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : FlipStep L₁ L₂) :
    factorSpan L₂ = factorSpan L₁ := by
  rcases h with ⟨u₁, v₁, u₂, v₂, z, rest⟩
  let a₁ : CPTerm n := ⟨u₁, v₁, z⟩
  let a₂ : CPTerm n := ⟨u₂, v₂, z⟩
  let b₁ : CPTerm n := ⟨u₁ + u₂, v₁, z⟩
  let b₂ : CPTerm n := ⟨u₂, v₁ + v₂, z⟩
  apply le_antisymm
  · rw [factorSpan_le_iff]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨Submodule.add_mem _ (mem_factorSpan_u (t := a₁) (by simp [a₁]))
          (mem_factorSpan_u (t := a₂) (by simp [a₂])),
        mem_factorSpan_v (t := a₁) (by simp [a₁]),
        mem_factorSpan_w (t := a₁) (by simp [a₁])⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨mem_factorSpan_u (t := a₂) (by simp [a₂]),
          Submodule.add_mem _ (mem_factorSpan_v (t := a₁) (by simp [a₁]))
            (mem_factorSpan_v (t := a₂) (by simp [a₂])),
          mem_factorSpan_w (t := a₂) (by simp [a₂])⟩
      · exact ⟨mem_factorSpan_u (by simp [ht]), mem_factorSpan_v (by simp [ht]),
          mem_factorSpan_w (by simp [ht])⟩
  · rw [factorSpan_le_iff]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have hu1 : u₁ ∈ factorSpan (b₁ :: b₂ :: rest) := by
        have hsum : b₁.u + b₂.u ∈ factorSpan (b₁ :: b₂ :: rest) :=
          Submodule.add_mem _ (mem_factorSpan_u (t := b₁) (by simp))
            (mem_factorSpan_u (t := b₂) (by simp))
        simpa [b₁, b₂, zmod2_add_cancel_right] using hsum
      exact ⟨hu1, mem_factorSpan_v (t := b₁) (by simp [b₁]),
        mem_factorSpan_w (t := b₁) (by simp [b₁])⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · have hv2 : v₂ ∈ factorSpan (b₁ :: b₂ :: rest) := by
          have hsum : b₁.v + b₂.v ∈ factorSpan (b₁ :: b₂ :: rest) :=
            Submodule.add_mem _ (mem_factorSpan_v (t := b₁) (by simp))
              (mem_factorSpan_v (t := b₂) (by simp))
          simpa [b₁, b₂, zmod2_add_cancel_left] using hsum
        exact ⟨mem_factorSpan_u (t := b₂) (by simp [b₂]), hv2,
          mem_factorSpan_w (t := b₂) (by simp [b₂])⟩
      · exact ⟨mem_factorSpan_u (by simp [ht]), mem_factorSpan_v (by simp [ht]),
          mem_factorSpan_w (by simp [ht])⟩

/-- Every two-term plus transition preserves the ambient factor span with exact equality. -/
theorem factorSpan_eq_of_plusStep {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : PlusStep L₁ L₂) :
    factorSpan L₂ = factorSpan L₁ := by
  rcases h with ⟨⟨u₁, v₁, w₁⟩, ⟨u₂, v₂, w₂⟩, rest⟩
  let a₁ : CPTerm n := ⟨u₁, v₁, w₁⟩
  let a₂ : CPTerm n := ⟨u₂, v₂, w₂⟩
  let b₁ : CPTerm n := ⟨u₁ + u₂, v₁, w₁⟩
  let b₂ : CPTerm n := ⟨u₂, v₁ + v₂, w₂⟩
  let b₃ : CPTerm n := ⟨u₂, v₁, w₁ + w₂⟩
  apply le_antisymm
  · rw [factorSpan_le_iff]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨Submodule.add_mem _ (mem_factorSpan_u (t := a₁) (by simp [a₁]))
          (mem_factorSpan_u (t := a₂) (by simp [a₂])),
        mem_factorSpan_v (t := a₁) (by simp [a₁]),
        mem_factorSpan_w (t := a₁) (by simp [a₁])⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨mem_factorSpan_u (t := a₂) (by simp [a₂]),
          Submodule.add_mem _ (mem_factorSpan_v (t := a₁) (by simp [a₁]))
            (mem_factorSpan_v (t := a₂) (by simp [a₂])),
          mem_factorSpan_w (t := a₂) (by simp [a₂])⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨mem_factorSpan_u (t := a₂) (by simp [a₂]),
            mem_factorSpan_v (t := a₁) (by simp [a₁]),
            Submodule.add_mem _ (mem_factorSpan_w (t := a₁) (by simp [a₁]))
              (mem_factorSpan_w (t := a₂) (by simp [a₂]))⟩
        · exact ⟨mem_factorSpan_u (by simp [ht]), mem_factorSpan_v (by simp [ht]),
            mem_factorSpan_w (by simp [ht])⟩
  · rw [factorSpan_le_iff]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have hu1 : u₁ ∈ factorSpan (b₁ :: b₂ :: b₃ :: rest) := by
        have hsum : b₁.u + b₂.u ∈ factorSpan (b₁ :: b₂ :: b₃ :: rest) :=
          Submodule.add_mem _ (mem_factorSpan_u (t := b₁) (by simp))
            (mem_factorSpan_u (t := b₂) (by simp))
        simpa [b₁, b₂, zmod2_add_cancel_right] using hsum
      exact ⟨hu1, mem_factorSpan_v (t := b₁) (by simp [b₁]),
        mem_factorSpan_w (t := b₁) (by simp [b₁])⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · have hv2 : v₂ ∈ factorSpan (b₁ :: b₂ :: b₃ :: rest) := by
          have hsum : b₁.v + b₂.v ∈ factorSpan (b₁ :: b₂ :: b₃ :: rest) :=
            Submodule.add_mem _ (mem_factorSpan_v (t := b₁) (by simp))
              (mem_factorSpan_v (t := b₂) (by simp))
          simpa [b₁, b₂, zmod2_add_cancel_left] using hsum
        exact ⟨mem_factorSpan_u (t := b₂) (by simp [b₂]), hv2,
          mem_factorSpan_w (t := b₂) (by simp [b₂])⟩
      · exact ⟨mem_factorSpan_u (by simp [ht]), mem_factorSpan_v (by simp [ht]),
          mem_factorSpan_w (by simp [ht])⟩

private lemma gl3Action_inv_recovery {n : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hM : M.det = 1) (u v w : Fin n → ZMod 2) :
    let t' := gl3Action M u v w
    gl3Action M⁻¹ t'.u t'.v t'.w = ⟨u, v, w⟩ := by
  have hunit : IsUnit M.det := by rw [hM]; exact isUnit_one
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hcoord : ∀ a : Fin 3,
      (M⁻¹ a 0 • (gl3Action M u v w).u + M⁻¹ a 1 • (gl3Action M u v w).v +
        M⁻¹ a 2 • (gl3Action M u v w).w) = ![u, v, w] a := by
    intro a
    funext i
    simp only [gl3Action_u, gl3Action_v, gl3Action_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ b : Fin 3,
        M⁻¹ a 0 * M 0 b + M⁻¹ a 1 * M 1 b + M⁻¹ a 2 * M 2 b = if a = b then 1 else 0 := by
      intro b
      have h := congrFun (congrFun hinv a) b
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h
      simpa [add_assoc] using h
    have h0 := hmul 0
    have h1 := hmul 1
    have h2 := hmul 2
    have hlin :
        M⁻¹ a 0 * (M 0 0 * u i + M 0 1 * v i + M 0 2 * w i) +
        M⁻¹ a 1 * (M 1 0 * u i + M 1 1 * v i + M 1 2 * w i) +
        M⁻¹ a 2 * (M 2 0 * u i + M 2 1 * v i + M 2 2 * w i) =
        (M⁻¹ a 0 * M 0 0 + M⁻¹ a 1 * M 1 0 + M⁻¹ a 2 * M 2 0) * u i +
        (M⁻¹ a 0 * M 0 1 + M⁻¹ a 1 * M 1 1 + M⁻¹ a 2 * M 2 1) * v i +
        (M⁻¹ a 0 * M 0 2 + M⁻¹ a 1 * M 1 2 + M⁻¹ a 2 * M 2 2) * w i := by ring
    rw [hlin, h0, h1, h2]
    fin_cases a <;> simp
  apply CPTerm.ext
  · rw [gl3Action_u]; exact hcoord 0
  · rw [gl3Action_v]; exact hcoord 1
  · rw [gl3Action_w]; exact hcoord 2

/-- Every `GL(3, 2)` gauge move or permutation preserves `factorSpan` with exact equality. -/
theorem factorSpan_eq_of_gl3PermStep {n : ℕ} {L₁ L₂ : List (CPTerm n)} (h : GL3PermStep L₁ L₂) :
    factorSpan L₂ = factorSpan L₁ := by
  cases h with
  | perm hperm =>
    apply le_antisymm <;> rw [factorSpan_le_iff] <;> intro s hs
    · exact ⟨mem_factorSpan_u (hperm.symm.subset hs), mem_factorSpan_v (hperm.symm.subset hs),
        mem_factorSpan_w (hperm.symm.subset hs)⟩
    · exact ⟨mem_factorSpan_u (hperm.subset hs), mem_factorSpan_v (hperm.subset hs),
        mem_factorSpan_w (hperm.subset hs)⟩
  | gl3 M hM t rest =>
    have hstep_le : ∀ (N : Matrix (Fin 3) (Fin 3) (ZMod 2)) (s : CPTerm n) (r : List (CPTerm n)),
        factorSpan (gl3Action N s.u s.v s.w :: r) ≤ factorSpan (s :: r) := by
      intro N s r
      rw [factorSpan_le_iff]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨?_, ?_, ?_⟩
        · rw [gl3Action_u]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (mem_factorSpan_u (t := s) (by simp)))
            (Submodule.smul_mem _ _ (mem_factorSpan_v (t := s) (by simp))))
            (Submodule.smul_mem _ _ (mem_factorSpan_w (t := s) (by simp)))
        · rw [gl3Action_v]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (mem_factorSpan_u (t := s) (by simp)))
            (Submodule.smul_mem _ _ (mem_factorSpan_v (t := s) (by simp))))
            (Submodule.smul_mem _ _ (mem_factorSpan_w (t := s) (by simp)))
        · rw [gl3Action_w]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (mem_factorSpan_u (t := s) (by simp)))
            (Submodule.smul_mem _ _ (mem_factorSpan_v (t := s) (by simp))))
            (Submodule.smul_mem _ _ (mem_factorSpan_w (t := s) (by simp)))
      · exact ⟨mem_factorSpan_u (by simp [hx]), mem_factorSpan_v (by simp [hx]),
          mem_factorSpan_w (by simp [hx])⟩
    apply le_antisymm (hstep_le M t rest)
    have hback := hstep_le M⁻¹ (gl3Action M t.u t.v t.w) rest
    have hrec := gl3Action_inv_recovery M hM t.u t.v t.w
    rwa [hrec] at hback

/-- **Ambient span invariance**: flips, two-term plus transitions, `GL(3, 2)` moves, permutations,
and their inverses all leave `factorSpan` strictly invariant. -/
theorem factorSpan_eq_of_flipPlusGL3Connected {n : ℕ} {L₁ L₂ : List (CPTerm n)}
    (h : FlipPlusGL3Connected L₁ L₂) : factorSpan L₂ = factorSpan L₁ := by
  induction h with
  | rel _ _ hxy =>
    rcases hxy with hf | hp | hg
    · exact factorSpan_eq_of_flipStep hf
    · exact factorSpan_eq_of_plusStep hp
    · exact factorSpan_eq_of_gl3PermStep hg
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih2.trans ih1

/-- **Clarification of `main.tex:895`**: a general split introducing a vector outside `factorSpan`
(even on a 2-term disjoint decomposition) cannot be realized by two-term plus transitions, flips,
and `GL(3, 2)` moves alone (without using splits / reverse reductions directly). -/
theorem split_not_reachable_by_flip_plus_gl3 :
    ∃ (L₁ L₂ : List (CPTerm 7)),
      AllIndep L₁ ∧ AllIndep L₂ ∧ L₁.length = 2 ∧
      SplitStep L₁ L₂ ∧ ¬ FlipPlusGL3Connected L₁ L₂ := by
  let e : Fin 7 → Fin 7 → ZMod 2 := fun i ↦ Pi.single i 1
  let L₁ : List (CPTerm 7) := [⟨e 0, e 1, e 2⟩, ⟨e 3, e 4, e 5⟩]
  let L₂ : List (CPTerm 7) := [⟨e 0, e 1, e 6⟩, ⟨e 0, e 1, e 2 + e 6⟩, ⟨e 3, e 4, e 5⟩]
  have hli_basis : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      LinearIndependent (ZMod 2) ![e a, e b, e c] := by
    intro a b c hab hac hbc
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    rw [Fin.sum_univ_three] at hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hr
    fin_cases i
    · have := congrFun hr a; simpa [e, Pi.single_eq_of_ne, hab, hac] using this
    · have := congrFun hr b; simpa [e, Pi.single_eq_of_ne, hab.symm, hbc] using this
    · have := congrFun hr c; simpa [e, Pi.single_eq_of_ne, hac.symm, hbc.symm] using this
  have hli_sum : LinearIndependent (ZMod 2) ![e 0, e 1, e 2 + e 6] := by
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    rw [Fin.sum_univ_three] at hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hr
    fin_cases i
    · have := congrFun hr 0; simpa [e] using this
    · have := congrFun hr 1; simpa [e] using this
    · have := congrFun hr 6; simpa [e] using this
  refine ⟨L₁, L₂, ?_, ?_, rfl, SplitStep.split (e 0) (e 1) (e 2) (e 6) [⟨e 3, e 4, e 5⟩], ?_⟩
  · rw [allIndep_cons, allIndep_cons]
    exact ⟨hli_basis 0 1 2 (by decide) (by decide) (by decide),
      hli_basis 3 4 5 (by decide) (by decide) (by decide), allIndep_nil 7⟩
  · rw [allIndep_cons, allIndep_cons, allIndep_cons]
    exact ⟨hli_basis 0 1 6 (by decide) (by decide) (by decide), hli_sum,
      hli_basis 3 4 5 (by decide) (by decide) (by decide), allIndep_nil 7⟩
  · intro hconn
    have hspan := factorSpan_eq_of_flipPlusGL3Connected hconn
    let W : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
      { carrier := { x | x 6 = 0 }
        add_mem' := fun {a b} hx hy ↦ by
          change a 6 + b 6 = 0
          rw [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} hx ↦ by
          change c * x 6 = 0
          rw [Set.mem_ofPred_eq.mp hx, mul_zero] }
    have hL1_le : factorSpan L₁ ≤ W := by
      rw [factorSpan_le_iff]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨by simp [W, e], by simp [W, e], by simp [W, e]⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨by simp [W, e], by simp [W, e], by simp [W, e]⟩
        · simp at ht
    have he6 : e 6 ∈ factorSpan L₂ := mem_factorSpan_w (t := ⟨e 0, e 1, e 6⟩) (by simp [L₂])
    rw [hspan] at he6
    have h0 : e 6 6 = 0 := hL1_le he6
    simp [e] at h0

/-! ### Full Undirected Flip Graph Relations (`main.tex` App. A) -/

/-- One undirected generator step of the flip graph for cubic phase polynomials (`main.tex` §6,
App. A). Splits are reverse-reduction edges via `splitStep_implies_reductionStep_symm`. -/
@[expose]
def FlipGraphStep {n : ℕ} (L₁ L₂ : List (CPTerm n)) : Prop :=
  FlipStep L₁ L₂ ∨ ReductionStep L₁ L₂ ∨ PlusStep L₁ L₂ ∨ GL3PermStep L₁ L₂

/-- Undirected flip graph connectivity between arbitrary CP decompositions (`main.tex` App. A). -/
@[expose]
def FlipGraphConnected {n : ℕ} (L₁ L₂ : List (CPTerm n)) : Prop :=
  Relation.EqvGen FlipGraphStep L₁ L₂

/-- Non-degenerate flip graph step preserving `AllIndep` at both endpoints. -/
@[expose]
def IndepFlipGraphStep {n : ℕ} (L₁ L₂ : List (CPTerm n)) : Prop :=
  FlipGraphStep L₁ L₂ ∧ AllIndep L₁ ∧ AllIndep L₂

/-- Undirected flip graph connectivity strictly within linearly independent (`AllIndep`)
decompositions (`main.tex` App. A). -/
@[expose]
def IndepFlipGraphConnected {n : ℕ} (L₁ L₂ : List (CPTerm n)) : Prop :=
  Relation.EqvGen IndepFlipGraphStep L₁ L₂

theorem indepFlipGraphConnected_implies_flipGraphConnected {n : ℕ} {L₁ L₂ : List (CPTerm n)}
    (h : IndepFlipGraphConnected L₁ L₂) : FlipGraphConnected L₁ L₂ := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy.1
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem flipGraphConnected_preserves_sum {n : ℕ} {L₁ L₂ : List (CPTerm n)}
    (h : FlipGraphConnected L₁ L₂) : listTripleWedgeSum L₂ = listTripleWedgeSum L₁ := by
  induction h with
  | rel _ _ hxy =>
    rcases hxy with hf | hr | hp | hg
    · exact flipStep_preserves_sum hf
    · exact reductionStep_preserves_sum hr
    · exact plusStep_preserves_sum hp
    · exact gl3PermStep_preserves_sum hg
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih2.trans ih1

end Papers.arxiv_2602_15285

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.CirculantSharpness

/-!
# Four-Part Sharpness Digraph for Antipaths and Anticycles

This module constructs the four-part oriented digraph `fourPartDigraph k` on `FourPartVertex k`
(`V₁ ⊔ V₂ ⊔ V₃ ⊔ V₄` of part sizes `(k + 2) / 2`, `k`, `(k + 2) / 2`, `k`) used for the `k ≥ 3`
case of Proposition 1.4 of Gao and Lo (`arXiv:2607.24738v1`). Parts `V₁` and `V₃` are independent,
parts `V₂` and `V₄` induce copies of `inducedCirculantTournament k`, and all cross-part arcs are
directed cyclically `V₁ → V₂ → V₃ → V₄ → V₁`. For `1 ≤ k`, `fourPartDigraph k` has minimum
semidegree and minimum pseudo-semidegree `k`, and for `3 ≤ k` it contains neither an antipath nor
an anticycle of length `2 * k`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_24738.FourPartVertex`,
  `Papers.arxiv_2607_24738.fourPartEquiv`,
  `Papers.arxiv_2607_24738.instFintypeFourPartVertex`,
  `Papers.arxiv_2607_24738.instNonemptyFourPartVertex`: the four-part vertex type and its
  finiteness and nonemptiness instances.
- `Papers.arxiv_2607_24738.fourPartDigraph`,
  `Papers.arxiv_2607_24738.fourPartDigraph_def`,
  `Papers.arxiv_2607_24738.fourPartDigraph_adj`,
  `Papers.arxiv_2607_24738.instDecidableRelFourPartDigraphAdj`,
  `Papers.arxiv_2607_24738.isOriented_fourPartDigraph`: the four-part oriented digraph and its
  adjacency API.
- `Papers.arxiv_2607_24738.fourPartShift`: the half-turn automorphism exchanging `V₁ ↔ V₃` and
  `V₂ ↔ V₄`.
- `Papers.arxiv_2607_24738.minSemidegree_fourPartDigraph`,
  `Papers.arxiv_2607_24738.minPseudoSemidegree_fourPartDigraph`: minimum semidegree and minimum
  pseudo-semidegree identities for `1 ≤ k`.
- `Papers.arxiv_2607_24738.not_containsCopy_antipath_fourPart`,
  `Papers.arxiv_2607_24738.not_containsAntipath_fourPartDigraph`,
  `Papers.arxiv_2607_24738.not_containsCopy_anticycle_fourPart`,
  `Papers.arxiv_2607_24738.not_containsAnticycle_fourPartDigraph`: absence of
  `(2 * k)`-antipaths and `(2 * k)`-anticycles in `fourPartDigraph k` for `3 ≤ k`.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 1, Proposition 1.4 (`lines 166–185`): `FourPartVertex`, `fourPartDigraph`,
    `isOriented_fourPartDigraph`, `fourPartShift`, `minSemidegree_fourPartDigraph`,
    `pseudoSemidegree_fourPartDigraph`, `not_containsCopy_antipath_fourPart`,
    `not_containsAntipath_fourPartDigraph`, `not_containsCopy_anticycle_fourPart`,
    `not_containsAnticycle_fourPartDigraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### The Four-Part Sharpness Digraph for `k ≥ 3` -/

section FourPart

/-- Four-part vertex type `V₁ ⊔ V₂ ⊔ V₃ ⊔ V₄` with part sizes `(k + 2) / 2`, `k`,
`(k + 2) / 2`, `k`. -/
inductive FourPartVertex (k : ℕ) : Type
  /-- Vertex in the first independent part `V₁` of size `(k + 2) / 2`. -/
  | v1 : Fin ((k + 2) / 2) → FourPartVertex k
  /-- Vertex in the first tournament part `V₂` of size `k`. -/
  | v2 : Fin k → FourPartVertex k
  /-- Vertex in the second independent part `V₃` of size `(k + 2) / 2`. -/
  | v3 : Fin ((k + 2) / 2) → FourPartVertex k
  /-- Vertex in the second tournament part `V₄` of size `k`. -/
  | v4 : Fin k → FourPartVertex k
  deriving DecidableEq

/-- Equivalence between `FourPartVertex k` and a nested sum of `Fin`s. -/
def fourPartEquiv (k : ℕ) :
    FourPartVertex k ≃ (Fin ((k + 2) / 2) ⊕ Fin k) ⊕ (Fin ((k + 2) / 2) ⊕ Fin k) where
  toFun
    | .v1 i => .inl (.inl i)
    | .v2 i => .inl (.inr i)
    | .v3 i => .inr (.inl i)
    | .v4 i => .inr (.inr i)
  invFun
    | .inl (.inl i) => .v1 i
    | .inl (.inr i) => .v2 i
    | .inr (.inl i) => .v3 i
    | .inr (.inr i) => .v4 i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (x | x) <;> cases x <;> rfl

/-- Definitional unfolding of `fourPartEquiv`. -/
lemma fourPartEquiv_def (k : ℕ) :
    fourPartEquiv k =
      { toFun := fun
          | .v1 i => .inl (.inl i)
          | .v2 i => .inl (.inr i)
          | .v3 i => .inr (.inl i)
          | .v4 i => .inr (.inr i)
        invFun := fun
          | .inl (.inl i) => .v1 i
          | .inl (.inr i) => .v2 i
          | .inr (.inl i) => .v3 i
          | .inr (.inr i) => .v4 i
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun x ↦ by rcases x with (x | x) <;> cases x <;> rfl } :=
  (rfl)

/-- Evaluation of `fourPartEquiv` on `.v1 i`. -/
@[simp] theorem fourPartEquiv_v1 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    fourPartEquiv k (.v1 i) = .inl (.inl i) := by
  rw [fourPartEquiv_def]; rfl

/-- Evaluation of `fourPartEquiv` on `.v2 i`. -/
@[simp] theorem fourPartEquiv_v2 {k : ℕ} (i : Fin k) :
    fourPartEquiv k (.v2 i) = .inl (.inr i) := by
  rw [fourPartEquiv_def]; rfl

/-- Evaluation of `fourPartEquiv` on `.v3 i`. -/
@[simp] theorem fourPartEquiv_v3 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    fourPartEquiv k (.v3 i) = .inr (.inl i) := by
  rw [fourPartEquiv_def]; rfl

/-- Evaluation of `fourPartEquiv` on `.v4 i`. -/
@[simp] theorem fourPartEquiv_v4 {k : ℕ} (i : Fin k) :
    fourPartEquiv k (.v4 i) = .inr (.inr i) := by
  rw [fourPartEquiv_def]; rfl

/-- Evaluation of `(fourPartEquiv k).symm` on `.inl (.inl i)`. -/
@[simp] theorem fourPartEquiv_symm_inl_inl {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartEquiv k).symm (.inl (.inl i)) = .v1 i := by
  rw [fourPartEquiv_def]; rfl

/-- Evaluation of `(fourPartEquiv k).symm` on `.inl (.inr i)`. -/
@[simp] theorem fourPartEquiv_symm_inl_inr {k : ℕ} (i : Fin k) :
    (fourPartEquiv k).symm (.inl (.inr i)) = .v2 i := by
  rw [fourPartEquiv_def]; rfl

/-- Evaluation of `(fourPartEquiv k).symm` on `.inr (.inl i)`. -/
@[simp] theorem fourPartEquiv_symm_inr_inl {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartEquiv k).symm (.inr (.inl i)) = .v3 i := by
  rw [fourPartEquiv_def]; rfl

/-- Evaluation of `(fourPartEquiv k).symm` on `.inr (.inr i)`. -/
@[simp] theorem fourPartEquiv_symm_inr_inr {k : ℕ} (i : Fin k) :
    (fourPartEquiv k).symm (.inr (.inr i)) = .v4 i := by
  rw [fourPartEquiv_def]; rfl

/-- `Fintype` instance for `FourPartVertex`. -/
instance instFintypeFourPartVertex (k : ℕ) : Fintype (FourPartVertex k) :=
  Fintype.ofEquiv _ (fourPartEquiv k).symm

/-- `Nonempty` instance for `FourPartVertex`. -/
instance instNonemptyFourPartVertex (k : ℕ) : Nonempty (FourPartVertex k) :=
  ⟨.v1 ⟨0, by omega⟩⟩

/-- The four-part oriented digraph on `FourPartVertex k`: `V₁` and `V₃` are independent, `V₂` and
`V₄` induce `inducedCirculantTournament k`, and all arcs go `V₁ → V₂ → V₃ → V₄ → V₁`. -/
def fourPartDigraph (k : ℕ) : Digraph (FourPartVertex k) where
  Adj u v := match u, v with
    | .v1 _, .v2 _ => True
    | .v2 i, .v2 j => (inducedCirculantTournament k).Adj i j
    | .v2 _, .v3 _ => True
    | .v3 _, .v4 _ => True
    | .v4 i, .v4 j => (inducedCirculantTournament k).Adj i j
    | .v4 _, .v1 _ => True
    | _, _ => False

/-- Definitional unfolding of `fourPartDigraph`. -/
lemma fourPartDigraph_def (k : ℕ) :
    fourPartDigraph k = ⟨fun u v : FourPartVertex k ↦ match u, v with
      | .v1 _, .v2 _ => True
      | .v2 i, .v2 j => (inducedCirculantTournament k).Adj i j
      | .v2 _, .v3 _ => True
      | .v3 _, .v4 _ => True
      | .v4 i, .v4 j => (inducedCirculantTournament k).Adj i j
      | .v4 _, .v1 _ => True
      | _, _ => False⟩ :=
  (rfl)

/-- Adjacency characterization for `fourPartDigraph`. -/
@[simp, grind =] theorem fourPartDigraph_adj (k : ℕ) (u v : FourPartVertex k) :
    (fourPartDigraph k).Adj u v ↔ match u, v with
      | .v1 _, .v2 _ => True
      | .v2 i, .v2 j => (inducedCirculantTournament k).Adj i j
      | .v2 _, .v3 _ => True
      | .v3 _, .v4 _ => True
      | .v4 i, .v4 j => (inducedCirculantTournament k).Adj i j
      | .v4 _, .v1 _ => True
      | _, _ => False := by
  rw [fourPartDigraph_def]

/-- Decidable adjacency instance for `fourPartDigraph`. -/
instance instDecidableRelFourPartDigraphAdj (k : ℕ) :
    DecidableRel (fourPartDigraph k).Adj := fun u v ↦ by
  rw [fourPartDigraph_adj]
  cases u <;> cases v <;> dsimp only <;> infer_instance

/-- `fourPartDigraph k` is an oriented digraph for every `k : ℕ`. -/
theorem isOriented_fourPartDigraph (k : ℕ) : (fourPartDigraph k).IsOriented := by
  have hT := (isTournament_inducedCirculantTournament k).isOriented
  intro u v huv hvu
  cases u <;> cases v <;> simp only [fourPartDigraph_adj] at huv hvu
  exacts [hT huv hvu, hT huv hvu]

/-- The half-turn symmetry shifting `V₁ ↔ V₃` and `V₂ ↔ V₄`. -/
def fourPartShift (k : ℕ) : (fourPartDigraph k).Iso (fourPartDigraph k) where
  toEquiv :=
    { toFun := fun
        | .v1 i => .v3 i
        | .v2 i => .v4 i
        | .v3 i => .v1 i
        | .v4 i => .v2 i
      invFun := fun
        | .v1 i => .v3 i
        | .v2 i => .v4 i
        | .v3 i => .v1 i
        | .v4 i => .v2 i
      left_inv x := by cases x <;> rfl
      right_inv x := by cases x <;> rfl }
  map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp

/-- Definitional unfolding of `fourPartShift`. -/
lemma fourPartShift_def (k : ℕ) :
    fourPartShift k =
      { toEquiv :=
          { toFun := fun
              | .v1 i => .v3 i
              | .v2 i => .v4 i
              | .v3 i => .v1 i
              | .v4 i => .v2 i
            invFun := fun
              | .v1 i => .v3 i
              | .v2 i => .v4 i
              | .v3 i => .v1 i
              | .v4 i => .v2 i
            left_inv := fun x ↦ by cases x <;> rfl
            right_inv := fun x ↦ by cases x <;> rfl }
        map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp } :=
  (rfl)

/-- Evaluation of `fourPartShift` on `.v1 i`. -/
@[simp] theorem fourPartShift_v1 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    fourPartShift k (.v1 i) = .v3 i := by
  rw [fourPartShift_def]; rfl

/-- Evaluation of `fourPartShift` on `.v2 i`. -/
@[simp] theorem fourPartShift_v2 {k : ℕ} (i : Fin k) :
    fourPartShift k (.v2 i) = .v4 i := by
  rw [fourPartShift_def]; rfl

/-- Evaluation of `fourPartShift` on `.v3 i`. -/
@[simp] theorem fourPartShift_v3 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    fourPartShift k (.v3 i) = .v1 i := by
  rw [fourPartShift_def]; rfl

/-- Evaluation of `fourPartShift` on `.v4 i`. -/
@[simp] theorem fourPartShift_v4 {k : ℕ} (i : Fin k) :
    fourPartShift k (.v4 i) = .v2 i := by
  rw [fourPartShift_def]; rfl

/-- Evaluation of `(fourPartShift k).symm` on `.v1 i`. -/
@[simp] theorem fourPartShift_symm_v1 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartShift k).symm (.v1 i) = .v3 i := by
  rw [fourPartShift_def]; rfl

/-- Evaluation of `(fourPartShift k).symm` on `.v2 i`. -/
@[simp] theorem fourPartShift_symm_v2 {k : ℕ} (i : Fin k) :
    (fourPartShift k).symm (.v2 i) = .v4 i := by
  rw [fourPartShift_def]; rfl

/-- Evaluation of `(fourPartShift k).symm` on `.v3 i`. -/
@[simp] theorem fourPartShift_symm_v3 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartShift k).symm (.v3 i) = .v1 i := by
  rw [fourPartShift_def]; rfl

/-- Evaluation of `(fourPartShift k).symm` on `.v4 i`. -/
@[simp] theorem fourPartShift_symm_v4 {k : ℕ} (i : Fin k) :
    (fourPartShift k).symm (.v4 i) = .v2 i := by
  rw [fourPartShift_def]; rfl

private lemma sum_fourPartVertex {k : ℕ} (f : FourPartVertex k → ℕ) :
    ∑ x : FourPartVertex k, f x =
      (∑ i, f (.v1 i)) + (∑ i, f (.v2 i)) + (∑ i, f (.v3 i)) + (∑ i, f (.v4 i)) := by
  rw [← (fourPartEquiv k).symm.sum_comp]
  simp [Fintype.sum_sum_type, add_assoc]

private lemma outDegree_fourPart_v1 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartDigraph k).outDegree (.v1 i) = k := by
  rw [outDegree_eq_card_filter, Finset.card_filter, sum_fourPartVertex]
  simp

private lemma inDegree_fourPart_v1 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartDigraph k).inDegree (.v1 i) = k := by
  rw [inDegree_eq_card_filter, Finset.card_filter, sum_fourPartVertex]
  simp

private lemma outDegree_fourPart_v3 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartDigraph k).outDegree (.v3 i) = k := by
  rw [← fourPartShift_v1 i, (fourPartShift k).outDegree_eq (.v1 i), outDegree_fourPart_v1]

private lemma inDegree_fourPart_v3 {k : ℕ} (i : Fin ((k + 2) / 2)) :
    (fourPartDigraph k).inDegree (.v3 i) = k := by
  rw [← fourPartShift_v1 i, (fourPartShift k).inDegree_eq (.v1 i), inDegree_fourPart_v1]

private lemma outDegree_fourPart_v2 {k : ℕ} (i : Fin k) :
    (fourPartDigraph k).outDegree (.v2 i) =
      (inducedCirculantTournament k).outDegree i + (k + 2) / 2 := by
  rw [outDegree_eq_card_filter, Finset.card_filter, sum_fourPartVertex]
  simp only [fourPartDigraph_adj, ite_false, ite_true, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add, add_zero]
  rw [← Finset.card_filter, ← outDegree_eq_card_filter]

private lemma inDegree_fourPart_v2 {k : ℕ} (i : Fin k) :
    (fourPartDigraph k).inDegree (.v2 i) =
      (inducedCirculantTournament k).inDegree i + (k + 2) / 2 := by
  rw [inDegree_eq_card_filter, Finset.card_filter, sum_fourPartVertex]
  simp only [fourPartDigraph_adj, ite_false, ite_true, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_zero]
  rw [← Finset.card_filter, ← inDegree_eq_card_filter, add_comm]

private lemma outDegree_fourPart_v4 {k : ℕ} (i : Fin k) :
    (fourPartDigraph k).outDegree (.v4 i) =
      (inducedCirculantTournament k).outDegree i + (k + 2) / 2 := by
  rw [← fourPartShift_v2 i, (fourPartShift k).outDegree_eq (.v2 i), outDegree_fourPart_v2]

private lemma inDegree_fourPart_v4 {k : ℕ} (i : Fin k) :
    (fourPartDigraph k).inDegree (.v4 i) =
      (inducedCirculantTournament k).inDegree i + (k + 2) / 2 := by
  rw [← fourPartShift_v2 i, (fourPartShift k).inDegree_eq (.v2 i), inDegree_fourPart_v2]

/-- For `1 ≤ k`, `fourPartDigraph k` has minimum semidegree `k`. -/
theorem minSemidegree_fourPartDigraph {k : ℕ} (hk : 1 ≤ k) :
    (fourPartDigraph k).minSemidegree = k := by
  have hhalf : (k - 1) / 2 + (k + 2) / 2 = k := by omega
  refine le_antisymm
    (((fourPartDigraph k).minSemidegree_le_outDegree (.v1 ⟨0, by omega⟩)).trans_eq
      (outDegree_fourPart_v1 _)) ?_
  rw [le_minSemidegree_iff]
  rintro (i | i | i | i)
  · exact ⟨(outDegree_fourPart_v1 i).ge, (inDegree_fourPart_v1 i).ge⟩
  · have hout := (minSemidegree_inducedCirculantTournament hk).symm.trans_le
      ((inducedCirculantTournament k).minSemidegree_le_outDegree i)
    have hin := (minSemidegree_inducedCirculantTournament hk).symm.trans_le
      ((inducedCirculantTournament k).minSemidegree_le_inDegree i)
    rw [outDegree_fourPart_v2, inDegree_fourPart_v2]; omega
  · exact ⟨(outDegree_fourPart_v3 i).ge, (inDegree_fourPart_v3 i).ge⟩
  · have hout := (minSemidegree_inducedCirculantTournament hk).symm.trans_le
      ((inducedCirculantTournament k).minSemidegree_le_outDegree i)
    have hin := (minSemidegree_inducedCirculantTournament hk).symm.trans_le
      ((inducedCirculantTournament k).minSemidegree_le_inDegree i)
    rw [outDegree_fourPart_v4, inDegree_fourPart_v4]; omega

/-- For `1 ≤ k`, `fourPartDigraph k` has minimum pseudo-semidegree `k`. -/
theorem pseudoSemidegree_fourPartDigraph {k : ℕ} (hk : 1 ≤ k) :
    (fourPartDigraph k).minPseudoSemidegree = k := by
  have hadj : (fourPartDigraph k).Adj (.v1 ⟨0, by omega⟩) (.v2 ⟨0, hk⟩) := by simp
  refine le_antisymm ?_
    ((minSemidegree_fourPartDigraph hk).symm.le.trans
      (fourPartDigraph k).minSemidegree_le_minPseudoSemidegree)
  exact (le_outDegree_of_le_minPseudoSemidegree_of_adj le_rfl hadj).trans_eq
    (outDegree_fourPart_v1 _)

private def isV1 {k : ℕ} : FourPartVertex k → Prop
  | .v1 _ => True | _ => False
private def isV2 {k : ℕ} : FourPartVertex k → Prop
  | .v2 _ => True | _ => False
private def isV3 {k : ℕ} : FourPartVertex k → Prop
  | .v3 _ => True | _ => False
private def isV4 {k : ℕ} : FourPartVertex k → Prop
  | .v4 _ => True | _ => False
private def isOddPart {k : ℕ} (x : FourPartVertex k) : Prop := isV1 x ∨ isV3 x

private instance instDecidableIsV1 {k : ℕ} (x : FourPartVertex k) : Decidable (isV1 x) := by
  cases x <;> simp only [isV1] <;> infer_instance
private instance instDecidableIsV2 {k : ℕ} (x : FourPartVertex k) : Decidable (isV2 x) := by
  cases x <;> simp only [isV2] <;> infer_instance
private instance instDecidableIsV3 {k : ℕ} (x : FourPartVertex k) : Decidable (isV3 x) := by
  cases x <;> simp only [isV3] <;> infer_instance
private instance instDecidableIsV4 {k : ℕ} (x : FourPartVertex k) : Decidable (isV4 x) := by
  cases x <;> simp only [isV4] <;> infer_instance
private instance instDecidableIsOddPart {k : ℕ} (x : FourPartVertex k) :
    Decidable (isOddPart x) :=
  inferInstanceAs (Decidable (isV1 x ∨ isV3 x))

private lemma fourPart_cases {k : ℕ} (x : FourPartVertex k) :
    isOddPart x ∨ isV2 x ∨ isV4 x := by
  cases x <;> simp [isOddPart, isV1, isV2, isV3, isV4]

private lemma isOddPart_adj_not {k : ℕ} {x y : FourPartVertex k}
    (hxy : (fourPartDigraph k).Adj x y ∨ (fourPartDigraph k).Adj y x)
    (hx : isOddPart x) : ¬ isOddPart y := by
  cases x <;> cases y <;> simp_all [isOddPart, isV1, isV3]

private lemma isV2_adj_not_isV4 {k : ℕ} {x y : FourPartVertex k}
    (hxy : (fourPartDigraph k).Adj x y ∨ (fourPartDigraph k).Adj y x)
    (hx : isV2 x) : ¬ isV4 y := by
  cases x <;> cases y <;> simp_all [isV2, isV4]

private lemma isV2_fourPartShift_of_isV4 {k : ℕ} {x : FourPartVertex k} (hx : isV4 x) :
    isV2 (fourPartShift k x) := by
  cases x <;> simp_all [isV4, isV2]

private lemma chain_no_v2_to_v4 {U : Type*} {H : Digraph U} (hH : H.IsAntiDirected)
    {k : ℕ} (f : H.Copy (fourPartDigraph k)) (u : ℕ → U) (m : ℕ)
    (hstep : ∀ t, t < m → H.Adj (u t) (u (t + 1)) ∨ H.Adj (u (t + 1)) (u t))
    (h0 : isV2 (f (u 0))) :
    ∀ t ≤ m, isV2 (f (u t)) ∨ (0 < t ∧ isOddPart (f (u t)) ∧ isV2 (f (u (t - 1)))) := by
  intro t ht
  induction t with
  | zero => exact .inl h0
  | succ j ih =>
    rcases ih (by omega) with hj2 | ⟨hjpos, hjodd, hprev2⟩
    · have hnext := hstep j ht
      have hG : (fourPartDigraph k).Adj (f (u j)) (f (u (j + 1))) ∨
          (fourPartDigraph k).Adj (f (u (j + 1))) (f (u j)) :=
        hnext.imp f.map_adj f.map_adj
      rcases fourPart_cases (f (u (j + 1))) with hodd | hv2 | hv4
      · exact .inr ⟨Nat.succ_pos j, hodd, hj2⟩
      · exact .inl hv2
      · exact (isV2_adj_not_isV4 hG hj2 hv4).elim
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
      have h1 := hstep p (by omega)
      have h2 := hstep (p + 1) ht
      have hsame : ((fourPartDigraph k).Adj (f (u p)) (f (u (p + 1))) ∧
            (fourPartDigraph k).Adj (f (u (p + 2))) (f (u (p + 1)))) ∨
          ((fourPartDigraph k).Adj (f (u (p + 1))) (f (u p)) ∧
            (fourPartDigraph k).Adj (f (u (p + 1))) (f (u (p + 2)))) := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hH (u p) (u (p + 1)) (u (p + 2)) ⟨h1, h2⟩).elim
        · exact .inl ⟨f.map_adj h1, f.map_adj h2⟩
        · exact .inr ⟨f.map_adj h1, f.map_adj h2⟩
        · exact (hH (u (p + 2)) (u (p + 1)) (u p) ⟨h2, h1⟩).elim
      change isV2 (f (u p)) at hprev2
      refine .inl ?_
      cases hfp : f (u (p + 1)) <;> cases hfa : f (u p) <;> cases hfc : f (u (p + 2)) <;>
        simp_all [isOddPart, isV1, isV2, isV3]

private lemma antiDirected_no_v2_and_v4 {U : Type*} {H : Digraph U} (hH : H.IsAntiDirected)
    {k : ℕ} (f : H.Copy (fourPartDigraph k)) (u : ℕ → U) (m : ℕ)
    (hstep : ∀ t, t < m → H.Adj (u t) (u (t + 1)) ∨ H.Adj (u (t + 1)) (u t))
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hv2 : isV2 (f (u i))) (hv4 : isV4 (f (u j))) :
    False := by
  rcases le_total i j with hij | hji
  · have h := chain_no_v2_to_v4 hH f (fun t ↦ u (i + t)) (j - i)
      (fun t ht ↦ by simpa [Nat.add_assoc] using hstep (i + t) (by omega)) (by simpa using hv2)
      (j - i) le_rfl
    have heq : i + (j - i) = j := Nat.add_sub_of_le hij
    rw [heq] at h
    rcases h with h2 | ⟨_, hodd, _⟩
    · cases hfj : f (u j) <;> simp_all [isV2, isV4]
    · cases hfj : f (u j) <;> simp_all [isOddPart, isV1, isV3, isV4]
  · have h := chain_no_v2_to_v4 hH f (fun t ↦ u (i - t)) (i - j)
      (fun t ht ↦ by
        have hstep' := hstep (i - t - 1) (by omega)
        rwa [show i - t - 1 + 1 = i - t by omega, or_comm] at hstep')
      (by simpa using hv2) (i - j) le_rfl
    have heq : i - (i - j) = j := by omega
    rw [heq] at h
    rcases h with h2 | ⟨_, hodd, _⟩
    · cases hfj : f (u j) <;> simp_all [isV2, isV4]
    · cases hfj : f (u j) <;> simp_all [isOddPart, isV1, isV3, isV4]

private lemma exists_v1_v3_transition {m k : ℕ} (hm : (k + 2) / 2 < m + 1)
    {s : Fin (m + 1) → FourPartVertex k} (hinj : Injective s)
    (hodd : ∀ i, isOddPart (s i)) :
    ∃ (i : ℕ) (hi : i < m),
      (isV1 (s ⟨i, by omega⟩) ∧ isV3 (s ⟨i + 1, by omega⟩)) ∨
        (isV3 (s ⟨i, by omega⟩) ∧ isV1 (s ⟨i + 1, by omega⟩)) := by
  have not_all_v1 : ¬ ∀ i, isV1 (s i) := by
    intro hall
    let g : Fin (m + 1) → Fin ((k + 2) / 2) := fun i ↦ match s i with
      | .v1 a => a
      | _ => ⟨0, by omega⟩
    have hginj : Injective g := fun i j hij ↦ hinj (by
      have hi := hall i; have hj := hall j
      cases hsi : s i <;> cases hsj : s j <;> simp_all [g, isV1])
    have hle := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hle
    omega
  have not_all_v3 : ¬ ∀ i, isV3 (s i) := by
    intro hall
    let g : Fin (m + 1) → Fin ((k + 2) / 2) := fun i ↦ match s i with
      | .v3 a => a
      | _ => ⟨0, by omega⟩
    have hginj : Injective g := fun i j hij ↦ hinj (by
      have hi := hall i; have hj := hall j
      cases hsi : s i <;> cases hsj : s j <;> simp_all [g, isV3])
    have hle := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hle
    omega
  by_contra hnone
  push Not at hnone
  have hconst : ∀ (i : ℕ) (hi : i < m + 1), isV1 (s ⟨i, hi⟩) ↔ isV1 (s 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ j ih =>
      have hstep := hnone j (by omega)
      have hj_odd := hodd ⟨j, by omega⟩
      have hj1_odd := hodd ⟨j + 1, hi⟩
      have hj_iff := ih (by omega)
      rcases hj_odd with h1 | h3 <;> rcases hj1_odd with h1' | h3'
      · exact ⟨fun _ ↦ hj_iff.mp h1, fun _ ↦ h1'⟩
      · exact (hstep.1 h1 h3').elim
      · exact (hstep.2 h3 h1').elim
      · have not1 : ¬ isV1 (s ⟨j, by omega⟩) := by
          cases hs : s ⟨j, by omega⟩ <;> simp_all [isV1, isV3]
        have not1' : ¬ isV1 (s ⟨j + 1, hi⟩) := by
          cases hs : s ⟨j + 1, hi⟩ <;> simp_all [isV1, isV3]
        exact ⟨fun h ↦ (not1' h).elim, fun h ↦ (not1 (hj_iff.mpr h)).elim⟩
  by_cases h0 : isV1 (s 0)
  · exact not_all_v1 fun i ↦ (hconst i.val i.isLt).mpr h0
  · exact not_all_v3 fun i ↦ (hodd i).resolve_left fun h1 ↦ h0 ((hconst i.val i.isLt).mp h1)

private lemma contradiction_of_v1_v2_v3 {U : Type*} {H : Digraph U} (hH : H.IsAntiDirected)
    {k : ℕ} (f : H.Copy (fourPartDigraph k)) {a m c : U}
    (ham : H.Adj a m ∨ H.Adj m a) (hmc : H.Adj m c ∨ H.Adj c m)
    (hm : isV2 (f m))
    (hac : (isV1 (f a) ∧ isV3 (f c)) ∨ (isV3 (f a) ∧ isV1 (f c))) : False := by
  rcases hac with ⟨ha1, hc3⟩ | ⟨ha3, hc1⟩
  · have h_am : H.Adj a m := ham.resolve_right fun hma ↦ by
      have := f.map_adj hma
      cases hfm : f m <;> cases hfa : f a <;> simp_all [isV2, isV1]
    have h_mc : H.Adj m c := hmc.resolve_right fun hcm ↦ by
      have := f.map_adj hcm
      cases hfm : f m <;> cases hfc : f c <;> simp_all [isV2, isV3]
    exact hH a m c ⟨h_am, h_mc⟩
  · have h_cm : H.Adj c m := hmc.resolve_left fun hmc' ↦ by
      have := f.map_adj hmc'
      cases hfm : f m <;> cases hfc : f c <;> simp_all [isV2, isV1]
    have h_ma : H.Adj m a := ham.resolve_left fun ham' ↦ by
      have := f.map_adj ham'
      cases hfm : f m <;> cases hfa : f a <;> simp_all [isV2, isV3]
    exact hH c m a ⟨h_cm, h_ma⟩

private lemma card_oddPart_ge_of_no_v4 {U : Type*} [Fintype U] {H : Digraph U} {k : ℕ}
    (hk : 1 ≤ k) (f : H.Copy (fourPartDigraph k)) (hno_v4 : ∀ u : U, ¬ isV4 (f u)) :
    (∀ u : U, isOddPart (f u) ∨ isV2 (f u)) ∧
      Fintype.card U - k ≤ #{u : U | isOddPart (f u)} := by
  classical
  have hin : ∀ u : U, isOddPart (f u) ∨ isV2 (f u) := fun u ↦
    (fourPart_cases (f u)).imp_right fun h ↦ h.resolve_right (hno_v4 u)
  let toV2 : U → Fin k := fun u ↦ match f u with
    | .v2 a => a | _ => ⟨0, hk⟩
  have hcard_v2 : #{u : U | isV2 (f u)} ≤ k := by
    calc #{u : U | isV2 (f u)}
        ≤ #(univ : Finset (Fin k)) := by
          refine Finset.card_le_card_of_injOn toV2 (fun _ _ ↦ mem_coe.mpr (mem_univ _)) ?_
          intro a ha b hb hab
          rw [mem_coe, mem_filter] at ha hb
          have hfa := ha.2; have hfb := hb.2
          refine f.injective ?_
          cases hxa : f a <;> cases hxb : f b <;> simp_all [toV2, isV2]
      _ = k := Finset.card_fin k
  have hsplit : #{u : U | isOddPart (f u)} + #{u : U | isV2 (f u)} = Fintype.card U := by
    rw [← Finset.card_union_of_disjoint, show (univ.filter fun u ↦ isOddPart (f u)) ∪
        (univ.filter fun u ↦ isV2 (f u)) = univ from ?_, Finset.card_univ]
    · ext u; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact hin u
    · rw [Finset.disjoint_filter]
      intro u _ h1 h2; cases hf : f u <;> simp_all [isOddPart, isV1, isV3, isV2]
  exact ⟨hin, by omega⟩

private lemma antipath_avoid_v4 {k : ℕ} (b : Bool)
    (f₀ : (antipath b (2 * k)).Copy (fourPartDigraph k)) :
    ∃ f : (antipath b (2 * k)).Copy (fourPartDigraph k),
      ∀ i : Fin (2 * k + 1), ¬ isV4 (f i) := by
  have hanti := isAntiDirected_antipath b (2 * k)
  have hstep : ∀ (t : ℕ) (ht : t < 2 * k),
      (antipath b (2 * k)).Adj ⟨t, by omega⟩ ⟨t + 1, by omega⟩ ∨
        (antipath b (2 * k)).Adj ⟨t + 1, by omega⟩ ⟨t, by omega⟩ := fun t ht ↦ by
    simp only [antipath_adj]
    cases b <;> by_cases hp : t % 2 = 0 <;> simp [ht, hp]
  by_cases h4 : ∃ i : Fin (2 * k + 1), isV4 (f₀ i)
  · obtain ⟨i₀, hi₀⟩ := h4
    let f : (antipath b (2 * k)).Copy (fourPartDigraph k) :=
      (Copy.ofIso (fourPartShift k)).comp f₀
    let uSeq : ℕ → Fin (2 * k + 1) := fun t ↦ if ht : t ≤ 2 * k then ⟨t, by omega⟩ else 0
    refine ⟨f, fun i hi4 ↦ ?_⟩
    have hi₀' : isV2 (f (uSeq i₀.val)) := by
      simpa [uSeq, show i₀.val ≤ 2 * k by omega, f] using isV2_fourPartShift_of_isV4 hi₀
    have hi4' : isV4 (f (uSeq i.val)) := by
      simpa [uSeq, show i.val ≤ 2 * k by omega] using hi4
    refine antiDirected_no_v2_and_v4 hanti f uSeq (2 * k) (fun t ht ↦ ?_)
      (by omega : i₀.val ≤ 2 * k) (by omega : i.val ≤ 2 * k) hi₀' hi4'
    simpa [uSeq, show t ≤ 2 * k by omega, show t + 1 ≤ 2 * k by omega] using hstep t ht
  · push Not at h4; exact ⟨f₀, h4⟩

/-- For `3 ≤ k` and every starting parity `b : Bool`, `fourPartDigraph k` contains no copy of
`antipath b (2 * k)`. -/
theorem not_containsCopy_antipath_fourPart {k : ℕ} (hk : 3 ≤ k) (b : Bool) :
    ¬ (antipath b (2 * k)).ContainsCopy (fourPartDigraph k) := by
  rintro ⟨f₀⟩
  have hanti := isAntiDirected_antipath b (2 * k)
  have hstep : ∀ (t : ℕ) (ht : t < 2 * k),
      (antipath b (2 * k)).Adj ⟨t, by omega⟩ ⟨t + 1, by omega⟩ ∨
        (antipath b (2 * k)).Adj ⟨t + 1, by omega⟩ ⟨t, by omega⟩ := fun t ht ↦ by
    simp only [antipath_adj]
    cases b <;> by_cases hp : t % 2 = 0 <;> simp [ht, hp]
  obtain ⟨f, hno_v4⟩ := antipath_avoid_v4 b f₀
  obtain ⟨hin_v123, hcard_odd_ge⟩ := card_oddPart_ge_of_no_v4 (by omega) f hno_v4
  rw [Fintype.card_fin] at hcard_odd_ge
  let pair : Fin k → Finset (Fin (2 * k + 1)) := fun i ↦
    {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}
  have hpair_card : ∀ i : Fin k, #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) ≤ 1 := by
    intro i
    by_contra hgt
    have hsub : pair i ⊆ univ.filter (fun x ↦ isOddPart (f x)) := by
      intro x hx
      have hle : #(pair i) ≤ 2 := Finset.card_le_two
      have hle2 : #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans hle
      have heq_p : pair i ∩ univ.filter (fun x ↦ isOddPart (f x)) = pair i :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq_p] at hx; exact (mem_inter.mp hx).2
    have h0 := (mem_filter.mp (hsub (mem_insert_self _ _))).2
    have h1 := (mem_filter.mp (hsub (mem_insert_of_mem (mem_singleton_self _)))).2
    exact isOddPart_adj_not ((hstep (2 * i.val) (by omega)).imp f.map_adj f.map_adj) h0 h1
  have hcov : univ.filter (fun x : Fin (2 * k + 1) ↦ isOddPart (f x)) ⊆
      ({Fin.last (2 * k)} ∪ Finset.biUnion univ pair) := by
    intro x _
    by_cases hlast : x.val = 2 * k
    · exact mem_union_left _ (mem_singleton.mpr (Fin.ext hlast))
    · refine mem_union_right _ (mem_biUnion.mpr ⟨⟨x.val / 2, by omega⟩, mem_univ _, ?_⟩)
      by_cases hp : x.val % 2 = 0
      · exact mem_insert.mpr (.inl (Fin.ext (by dsimp; omega)))
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (Fin.ext (by dsimp; omega))))
  have hsum_pair : k + 1 ≤
      (if isOddPart (f (Fin.last (2 * k))) then 1 else 0) +
        ∑ i : Fin k, #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) := by
    have h1 : #(univ.filter (fun x : Fin (2 * k + 1) ↦ isOddPart (f x))) ≤
        #(({Fin.last (2 * k)} ∩ univ.filter (fun x ↦ isOddPart (f x))) ∪
          (Finset.biUnion univ pair ∩ univ.filter (fun x ↦ isOddPart (f x)))) := by
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [← Finset.union_inter_distrib_right]
      exact mem_inter.mpr ⟨hcov hx, hx⟩
    have h2 : #(({Fin.last (2 * k)} ∩ univ.filter (fun x ↦ isOddPart (f x))) ∪
        (Finset.biUnion univ pair ∩ univ.filter (fun x ↦ isOddPart (f x)))) ≤
        #({Fin.last (2 * k)} ∩ univ.filter (fun x ↦ isOddPart (f x))) +
          #(Finset.biUnion univ pair ∩ univ.filter (fun x ↦ isOddPart (f x))) :=
      Finset.card_union_le _ _
    have h3 : #(Finset.biUnion univ pair ∩ univ.filter (fun x ↦ isOddPart (f x))) ≤
        ∑ i : Fin k, #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) := by
      rw [Finset.biUnion_inter]
      exact Finset.card_biUnion_le
    have hlast_card : #({Fin.last (2 * k)} ∩ univ.filter (fun x ↦ isOddPart (f x))) =
        if isOddPart (f (Fin.last (2 * k))) then 1 else 0 := by
      split_ifs with hl
      · rw [show {Fin.last (2 * k)} ∩ univ.filter (fun x ↦ isOddPart (f x)) = {Fin.last (2 * k)}
          from by ext x; simp [hl], Finset.card_singleton]
      · rw [show {Fin.last (2 * k)} ∩ univ.filter (fun x ↦ isOddPart (f x)) = ∅
          from by ext x; simp [hl], Finset.card_empty]
    omega
  have hsum_le_k : ∑ i : Fin k, #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) ≤ k := by
    calc _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ hpair_card i
      _ = k := by simp
  have hlast_odd : isOddPart (f (Fin.last (2 * k))) := by
    by_contra hnot
    simp only [hnot, ite_false] at hsum_pair
    omega
  have hpair_eq1 : ∀ i : Fin k, #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) = 1 := by
    intro i
    by_contra hne
    have hlt : #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) = 0 := by
      have := hpair_card i; omega
    have hlt_sum : ∑ j : Fin k, #(pair j ∩ univ.filter (fun x ↦ isOddPart (f x))) < k := by
      have hsplit : ∑ j : Fin k, #(pair j ∩ univ.filter (fun x ↦ isOddPart (f x))) =
          #(pair i ∩ univ.filter (fun x ↦ isOddPart (f x))) +
            ∑ j ∈ univ.erase i, #(pair j ∩ univ.filter (fun x ↦ isOddPart (f x))) :=
        (Finset.add_sum_erase univ _ (mem_univ i)).symm
      have hrest : ∑ j ∈ univ.erase i, #(pair j ∩ univ.filter (fun x ↦ isOddPart (f x))) ≤
          k - 1 := by
        calc _ ≤ ∑ _j ∈ univ.erase i, 1 := Finset.sum_le_sum fun j _ ↦ hpair_card j
          _ = k - 1 := by simp [Finset.card_erase_of_mem (mem_univ i)]
      omega
    have hlast_le : (if isOddPart (f (Fin.last (2 * k))) then 1 else 0) ≤ 1 := by
      split_ifs; omega
    omega
  have hpair_or : ∀ (i : ℕ) (hi : i < k),
      isOddPart (f ⟨2 * i, by omega⟩) ∨ isOddPart (f ⟨2 * i + 1, by omega⟩) := by
    intro i hi
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hpair_eq1 ⟨i, hi⟩]; omega)
    rw [mem_inter, mem_filter] at hx
    rcases mem_insert.mp hx.1 with rfl | hx1
    · exact .inl hx.2.2
    · rw [mem_singleton.mp hx1] at hx; exact .inr hx.2.2
  have heven_odd : ∀ (i : ℕ) (hi : i ≤ k), isOddPart (f ⟨2 * i, by omega⟩) := by
    intro i hi
    obtain ⟨d, hd⟩ : ∃ d, i + d = k := ⟨k - i, by omega⟩
    induction d generalizing i with
    | zero =>
      exact (show (⟨2 * i, by omega⟩ : Fin (2 * k + 1)) = Fin.last (2 * k) from
        Fin.ext (by dsimp; omega)) ▸ hlast_odd
    | succ d ih =>
      have hi1 : isOddPart (f ⟨2 * (i + 1), by omega⟩) := ih (i + 1) (by omega) (by omega)
      have hnot_mid : ¬ isOddPart (f ⟨2 * i + 1, by omega⟩) := fun hmid ↦
        isOddPart_adj_not ((hstep (2 * i + 1) (by omega)).imp f.map_adj f.map_adj) hmid hi1
      exact (hpair_or i (by omega)).resolve_right hnot_mid
  have hmid_v2 : ∀ (i : ℕ) (hi : i < k), isV2 (f ⟨2 * i + 1, by omega⟩) := fun i hi ↦
    (hin_v123 ⟨2 * i + 1, by omega⟩).resolve_left fun hmid ↦
      isOddPart_adj_not ((hstep (2 * i) (by omega)).imp f.map_adj f.map_adj)
        (heven_odd i (by omega)) hmid
  let s : Fin (k + 1) → FourPartVertex k := fun i ↦ f ⟨2 * i.val, by omega⟩
  have hsinj : Injective s := fun i j hij ↦ by
    have hval := congrArg Fin.val (f.injective hij); dsimp at hval; exact Fin.ext (by omega)
  obtain ⟨i, hi, htrans⟩ := exists_v1_v3_transition (by omega : (k + 2) / 2 < k + 1) hsinj
    (fun i ↦ heven_odd i.val (by omega))
  exact contradiction_of_v1_v2_v3 hanti f
    (hstep (2 * i) (by omega)) (hstep (2 * i + 1) (by omega)) (hmid_v2 i hi) htrans

/-- For `3 ≤ k`, `fourPartDigraph k` contains no antipath of length `2 * k`. -/
theorem not_containsAntipath_fourPartDigraph {k : ℕ} (hk : 3 ≤ k) :
    ¬ (fourPartDigraph k).ContainsAntipath (2 * k) := by
  rintro ⟨b, hcopy⟩
  exact not_containsCopy_antipath_fourPart hk b hcopy

private lemma anticycle_avoid_v4 {k : ℕ} (hk : 3 ≤ k)
    (f₀ : (anticycle k).Copy (fourPartDigraph k)) :
    ∃ f : (anticycle k).Copy (fourPartDigraph k), ∀ x : ZMod (2 * k), ¬ isV4 (f x) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hanti := anticycle_isAntiDirected k
  have hstep : ∀ x : ZMod (2 * k),
      (anticycle k).Adj x (x + 1) ∨ (anticycle k).Adj (x + 1) x := fun x ↦ by
    rw [anticycle_adj, anticycle_adj]
    rcases Nat.mod_two_eq_zero_or_one x.val with hp | hp
    · exact .inl (.inl ⟨rfl, hp⟩)
    · exact .inr (.inr ⟨rfl, hp⟩)
  by_cases h4 : ∃ x : ZMod (2 * k), isV4 (f₀ x)
  · obtain ⟨x₀, hx₀⟩ := h4
    let f : (anticycle k).Copy (fourPartDigraph k) :=
      (Copy.ofIso (fourPartShift k)).comp f₀
    refine ⟨f, fun x hx4 ↦ ?_⟩
    have hx₀' : isV2 (f x₀) := by simpa [f] using isV2_fourPartShift_of_isV4 hx₀
    let d : ℕ := (x - x₀).val
    refine antiDirected_no_v2_and_v4 hanti f (fun t ↦ x₀ + (t : ZMod (2 * k))) d
      (fun t _ ↦ by simpa [Nat.cast_succ, add_assoc] using hstep (x₀ + (t : ZMod (2 * k))))
      (Nat.zero_le d) le_rfl (by simpa using hx₀') ?_
    simpa [d, ZMod.natCast_zmod_val] using hx4
  · push Not at h4; exact ⟨f₀, h4⟩

/-- For `3 ≤ k`, `fourPartDigraph k` contains no copy of `anticycle k` (length `2 * k`). -/
theorem not_containsCopy_anticycle_fourPart {k : ℕ} (hk : 3 ≤ k) :
    ¬ (anticycle k).ContainsCopy (fourPartDigraph k) := by
  rintro ⟨f₀⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have hanti := anticycle_isAntiDirected k
  have hstep : ∀ x : ZMod (2 * k),
      (anticycle k).Adj x (x + 1) ∨ (anticycle k).Adj (x + 1) x := fun x ↦ by
    rw [anticycle_adj, anticycle_adj]
    rcases Nat.mod_two_eq_zero_or_one x.val with hp | hp
    · exact .inl (.inl ⟨rfl, hp⟩)
    · exact .inr (.inr ⟨rfl, hp⟩)
  obtain ⟨f, hno_v4⟩ := anticycle_avoid_v4 hk f₀
  obtain ⟨hin_v123, hcard_odd_ge⟩ := card_oddPart_ge_of_no_v4 (by omega) f hno_v4
  rw [ZMod.card] at hcard_odd_ge
  have hpair_or : ∀ x : ZMod (2 * k), isOddPart (f x) ∨ isOddPart (f (x + 1)) := by
    intro x
    let e : Fin k × Fin 2 ≃ ZMod (2 * k) :=
      { toFun := fun p ↦ x + ((2 * p.1.val + p.2.val : ℕ) : ZMod (2 * k))
        invFun := fun z ↦ (⟨(z - x).val / 2, by have := ZMod.val_lt (z - x); omega⟩,
          ⟨(z - x).val % 2, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨a, b⟩ ↦ by
          have hlt : 2 * a.val + b.val < 2 * k := by have := a.isLt; have := b.isLt; omega
          simp only [add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
          ext <;> dsimp <;> omega
        right_inv := fun z ↦ by
          dsimp
          rw [show 2 * ((z - x).val / 2) + (z - x).val % 2 = (z - x).val by omega,
            ZMod.natCast_zmod_val]
          ring }
    have hsum_le : #{z : ZMod (2 * k) | isOddPart (f z)} =
        ∑ i : Fin k, ((if isOddPart (f (e (i, 0))) then 1 else 0) +
          (if isOddPart (f (e (i, 1))) then 1 else 0)) := by
      rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
    have hterm_le : ∀ i : Fin k,
        (if isOddPart (f (e (i, 0))) then 1 else 0) +
          (if isOddPart (f (e (i, 1))) then 1 else 0) ≤ 1 := fun i ↦ by
      split_ifs with h0 h1
      · exfalso
        have hstep_i : (anticycle k).Adj (e (i, 0)) (e (i, 1)) ∨
            (anticycle k).Adj (e (i, 1)) (e (i, 0)) := by
          have : e (i, 1) = e (i, 0) + 1 := by simp [e, Nat.cast_add]; ring
          rw [this]; exact hstep (e (i, 0))
        exact isOddPart_adj_not (hstep_i.imp f.map_adj f.map_adj) h0 h1
      · omega
      · omega
      · omega
    by_contra hneither
    push Not at hneither
    have h0_zero : (if isOddPart (f (e (⟨0, by omega⟩, 0))) then 1 else 0) +
        (if isOddPart (f (e (⟨0, by omega⟩, 1))) then 1 else 0) = 0 := by
      have he0 : e (⟨0, by omega⟩, 0) = x := by simp [e]
      have he1 : e (⟨0, by omega⟩, 1) = x + 1 := by simp [e]
      rw [he0, he1]; simp [hneither.1, hneither.2]
    have hsum_lt : ∑ i : Fin k, ((if isOddPart (f (e (i, 0))) then 1 else 0) +
        (if isOddPart (f (e (i, 1))) then 1 else 0)) < k := by
      have hsplit := Finset.add_sum_erase univ
        (fun i : Fin k ↦ (if isOddPart (f (e (i, 0))) then 1 else 0) +
          (if isOddPart (f (e (i, 1))) then 1 else 0)) (mem_univ ⟨0, by omega⟩)
      have hrest : ∑ i ∈ univ.erase ⟨0, by omega⟩, ((if isOddPart (f (e (i, 0))) then 1 else 0) +
          (if isOddPart (f (e (i, 1))) then 1 else 0)) ≤ k - 1 := by
        calc _ ≤ ∑ _i ∈ univ.erase ⟨0, by omega⟩, 1 := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = k - 1 := by simp [Finset.card_erase_of_mem (mem_univ (⟨0, by omega⟩ : Fin k))]
      omega
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ZMod (2 * k), isOddPart (f x₀) := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #{x : ZMod (2 * k) | isOddPart (f x)})
    exact ⟨x₀, (mem_filter.mp hx₀).2⟩
  have heven_odd : ∀ t : ℕ, isOddPart (f (x₀ + ((2 * t : ℕ) : ZMod (2 * k)))) := by
    intro t
    induction t with
    | zero => simpa using hx₀
    | succ j ih =>
      have hnot_mid : ¬ isOddPart (f (x₀ + ((2 * j : ℕ) : ZMod (2 * k)) + 1)) := fun hmid ↦
        isOddPart_adj_not ((hstep _).imp f.map_adj f.map_adj) ih hmid
      have hor := hpair_or (x₀ + ((2 * j : ℕ) : ZMod (2 * k)) + 1)
      have heq : x₀ + ((2 * j : ℕ) : ZMod (2 * k)) + 1 + 1 =
          x₀ + ((2 * (j + 1) : ℕ) : ZMod (2 * k)) := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq] at hor
      exact hor.resolve_left hnot_mid
  have hmid_v2 : ∀ t : ℕ, isV2 (f (x₀ + ((2 * t : ℕ) : ZMod (2 * k)) + 1)) := fun t ↦
    (hin_v123 _).resolve_left fun hmid ↦
      isOddPart_adj_not ((hstep _).imp f.map_adj f.map_adj) (heven_odd t) hmid
  let s : Fin k → FourPartVertex k := fun i ↦ f (x₀ + ((2 * i.val : ℕ) : ZMod (2 * k)))
  have hsinj : Injective s := fun i j hij ↦ by
    have hij' := add_left_cancel (f.injective hij)
    have hi : 2 * i.val < 2 * k := by have := i.isLt; omega
    have hj : 2 * j.val < 2 * k := by have := j.isLt; omega
    have hval := congrArg ZMod.val hij'
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext (by omega)
  let s' : Fin ((k - 1) + 1) → FourPartVertex k := fun i ↦ s ⟨i.val, by omega⟩
  have hs'inj : Injective s' := fun i j hij ↦ by
    have hval := congrArg Fin.val (hsinj hij)
    exact Fin.ext hval
  obtain ⟨i, hi, htrans⟩ := exists_v1_v3_transition (by omega : (k + 2) / 2 < (k - 1) + 1) hs'inj
    (fun i ↦ heven_odd i.val)
  have heq_a : x₀ + ((2 * i : ℕ) : ZMod (2 * k)) + 1 + 1 =
      x₀ + ((2 * (i + 1) : ℕ) : ZMod (2 * k)) := by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring
  have hstep2 := hstep (x₀ + ((2 * i : ℕ) : ZMod (2 * k)) + 1)
  rw [heq_a] at hstep2
  exact contradiction_of_v1_v2_v3 hanti f
    (hstep (x₀ + ((2 * i : ℕ) : ZMod (2 * k)))) hstep2 (hmid_v2 i) htrans

/-- For `3 ≤ k`, `fourPartDigraph k` contains no anticycle of length `2 * k`. -/
theorem not_containsAnticycle_fourPartDigraph {k : ℕ} (hk : 3 ≤ k) :
    ¬ (fourPartDigraph k).ContainsAnticycle (2 * k) := by
  rintro ⟨_, _, hcopy⟩
  have heq : (2 * k) / 2 = k := by omega
  rw [heq] at hcopy
  exact not_containsCopy_anticycle_fourPart hk hcopy

end FourPart

end Papers.arxiv_2607_24738

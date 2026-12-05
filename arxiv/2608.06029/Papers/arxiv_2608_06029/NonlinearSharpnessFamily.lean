module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06029.EdgeCuts

import Mathlib.Data.Nat.Choose.Basic

/-!
# Uniform Nonlinear Hypergraph Family: Construction, Degrees, and Edge-Connectivity

Constructs the `r`-uniform nonlinear hypergraph family `\mathcal{H}_{r,t}` (`r ≥ 3`, `t ≥ 2`) on
`2 t (r - 1) + 1` vertices and establishes its combinatorial structure, vertex degrees, minimum
incidence degree `\delta(\mathcal{H}_{r,t}) = 2 t`, connectedness, and exact edge-connectivity
`\lambda(\mathcal{H}_{r,t}) = t = \delta(\mathcal{H}_{r,t}) - t`.

## Main declarations

- `Papers.arxiv_2608_06029.NonlinearSharpnessVert`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessB`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessA`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessC`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessBlockA`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessBlockC`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph`: vertex carrier
  `V_{r,t} = A \sqcup C \sqcup \{b\}`, side blocks `A_i`, `C_i`, and hypergraph `\mathcal{H}_{r,t}`.
- `Papers.arxiv_2608_06029.nonlinearSharpness_dl_identity`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_finite_vertexSet`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_isLocallyFinite`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_isUniform`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_isSperner`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_not_isLinear`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_degree_b`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_degree_of_mem_A_union_C`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_minDegree`: combinatorial parameters,
  structural properties, vertex degrees, and minimum degree `\delta(\mathcal{H}_{r,t}) = 2t`.
- `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_edgeBoundary_A`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_edgeConnectivity_le`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_deleteEdges_isConnected`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_isConnected`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_edgeConnectivity`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_edgeConnectivity_eq_minDegree_sub`:
  connectedness and exact edge-connectivity `\lambda(\mathcal{H}_{r,t}) = t = \delta - t`.

## Source correspondence

- `\label{ex:6.1}`, `\label{eq:Hrt-edges}` (`arXiv:2608.06029`):
  `NonlinearSharpnessVert`, `nonlinearSharpnessB`, `nonlinearSharpnessA`, `nonlinearSharpnessC`,
  `nonlinearSharpnessBlockA`, `nonlinearSharpnessBlockC`, `nonlinearSharpnessHypergraph`.
- `\label{eq:nonlinear-DL-identity}`,
  `\label{eq:nonlinear-edgecon}`: `nonlinearSharpness_dl_identity`,
  `nonlinearSharpnessHypergraph_degree_b`, `nonlinearSharpnessHypergraph_degree_of_mem_A_union_C`,
  `nonlinearSharpnessHypergraph_minDegree`, `nonlinearSharpnessHypergraph_edgeBoundary_A`,
  `nonlinearSharpnessHypergraph_edgeConnectivity_le`,
  `nonlinearSharpnessHypergraph_edgeConnectivity`,
  `nonlinearSharpnessHypergraph_edgeConnectivity_eq_minDegree_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2608_06029

section Construction

/-- Canonical vertex type `V_{r,t} = A \sqcup C \sqcup \{b\}` of the `r`-uniform nonlinear
hypergraph `\mathcal{H}_{r,t}`, where `A` and `C` each consist of `t` blocks of `r - 1` vertices
and `Unit` represents the central bridge vertex `b`. -/
abbrev NonlinearSharpnessVert (r t : ℕ) : Type :=
  (Fin t × Fin (r - 1)) ⊕ (Fin t × Fin (r - 1)) ⊕ Unit

/-- The central bridge vertex `b` of `\mathcal{H}_{r,t}`. -/
def nonlinearSharpnessB (r t : ℕ) : NonlinearSharpnessVert r t := Sum.inr (Sum.inr ())

/-- Definitional unfolding of `nonlinearSharpnessB`. -/
lemma nonlinearSharpnessB_def (r t : ℕ) : nonlinearSharpnessB r t = Sum.inr (Sum.inr ()) := rfl

/-- The left `t (r - 1)`-element vertex side `A` of `\mathcal{H}_{r,t}`. -/
def nonlinearSharpnessA (r t : ℕ) : Set (NonlinearSharpnessVert r t) := Set.range Sum.inl

/-- Definitional unfolding of `nonlinearSharpnessA`. -/
lemma nonlinearSharpnessA_def (r t : ℕ) : nonlinearSharpnessA r t = Set.range Sum.inl := rfl

/-- The right `t (r - 1)`-element vertex side `C` of `\mathcal{H}_{r,t}`. -/
def nonlinearSharpnessC (r t : ℕ) : Set (NonlinearSharpnessVert r t) :=
  Set.range (fun p : Fin t × Fin (r - 1) ↦ Sum.inr (Sum.inl p))

/-- Definitional unfolding of `nonlinearSharpnessC`. -/
lemma nonlinearSharpnessC_def (r t : ℕ) :
    nonlinearSharpnessC r t = Set.range (fun p : Fin t × Fin (r - 1) ↦ Sum.inr (Sum.inl p)) := rfl

/-- The `i`-th `(r - 1)`-element block `A_i` of `A` in `\mathcal{H}_{r,t}`. -/
def nonlinearSharpnessBlockA (r t : ℕ) (i : Fin t) : Set (NonlinearSharpnessVert r t) :=
  Set.range (fun j : Fin (r - 1) ↦ Sum.inl (i, j))

/-- Definitional unfolding of `nonlinearSharpnessBlockA`. -/
lemma nonlinearSharpnessBlockA_def (r t : ℕ) (i : Fin t) :
    nonlinearSharpnessBlockA r t i = Set.range (fun j : Fin (r - 1) ↦ Sum.inl (i, j)) := rfl

/-- The `i`-th `(r - 1)`-element block `C_i` of `C` in `\mathcal{H}_{r,t}`. -/
def nonlinearSharpnessBlockC (r t : ℕ) (i : Fin t) : Set (NonlinearSharpnessVert r t) :=
  Set.range (fun j : Fin (r - 1) ↦ Sum.inr (Sum.inl (i, j)))

/-- Definitional unfolding of `nonlinearSharpnessBlockC`. -/
lemma nonlinearSharpnessBlockC_def (r t : ℕ) (i : Fin t) :
    nonlinearSharpnessBlockC r t i =
      Set.range (fun j : Fin (r - 1) ↦ Sum.inr (Sum.inl (i, j))) := rfl

/-- The `r`-uniform nonlinear hypergraph `\mathcal{H}_{r,t}` on `NonlinearSharpnessVert r t`, whose
hyperedges are all `r`-subsets of `A`, all `r`-subsets of `C`, and the `2t` bridge hyperedges
`{b} ∪ A_i` and `{b} ∪ C_i` (`i : Fin t`). -/
def nonlinearSharpnessHypergraph (r t : ℕ) : Hypergraph (NonlinearSharpnessVert r t) where
  vertexSet := Set.univ
  edgeSet :=
    {e | e ⊆ nonlinearSharpnessA r t ∧ e.ncard = r} ∪
    {e | e ⊆ nonlinearSharpnessC r t ∧ e.ncard = r} ∪
    Set.range (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i) ∪
    Set.range (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockC r t i)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `nonlinearSharpnessHypergraph r t` is `Set.univ`. -/
@[simp, grind =]
theorem nonlinearSharpnessHypergraph_vertexSet (r t : ℕ) :
    V(nonlinearSharpnessHypergraph r t) = Set.univ := rfl

/-- Explicit hyperedge-set decomposition of `nonlinearSharpnessHypergraph r t`. -/
lemma nonlinearSharpnessHypergraph_edgeSet (r t : ℕ) :
    E(nonlinearSharpnessHypergraph r t) =
      {e | e ⊆ nonlinearSharpnessA r t ∧ e.ncard = r} ∪
      {e | e ⊆ nonlinearSharpnessC r t ∧ e.ncard = r} ∪
      Set.range (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i) ∪
      Set.range (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockC r t i) := rfl

end Construction

section CombinatorialHelpers

/-- Elementary size inequalities for `t * (r - 1)` when `3 ≤ r` and `2 ≤ t`. -/
lemma nonlinearSharpness_mul_sub_one_bounds {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    r + 1 ≤ t * (r - 1) ∧ 2 * t ≤ t * (r - 1) ∧ t + 2 ≤ t * (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
  have hsub : 3 + r' - 1 = 2 + r' := by omega
  rw [hsub]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private lemma self_le_choose_aux {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    m ≤ m.choose k := by
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => rw [add_zero, Nat.choose_succ_self_right]
    | succ d ih =>
      have hih : k' + 1 + 1 + d ≤ (k' + 1 + 1 + d).choose (k' + 1) := ih (by omega)
      have hpos : 0 < (k' + 1 + 1 + d).choose k' := Nat.choose_pos (by omega)
      have hstep : (k' + 1 + 1 + (d + 1)).choose (k' + 1) =
          (k' + 1 + 1 + d).choose k' + (k' + 1 + 1 + d).choose (k' + 1) := by
        simpa [Nat.add_assoc] using Nat.choose_succ_succ (k' + 1 + 1 + d) k'
      omega

/-- Absorption identity `(t (r - 1) - 1) \binom{t (r - 1) - 2}{r - 2} =
(r - 1) \binom{t (r - 1) - 1}{r - 1}` for `3 ≤ r` and `2 ≤ t`. -/
theorem nonlinearSharpness_dl_identity {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    (t * (r - 1) - 1) * (t * (r - 1) - 2).choose (r - 2) =
      (r - 1) * (t * (r - 1) - 1).choose (r - 1) := by
  have hb := (nonlinearSharpness_mul_sub_one_bounds hr ht).1
  have h1 : t * (r - 1) - 2 + 1 = t * (r - 1) - 1 := by omega
  have h2 : r - 2 + 1 = r - 1 := by omega
  have hid := Nat.add_one_mul_choose_eq (t * (r - 1) - 2) (r - 2)
  rw [h1, h2, mul_comm _ (r - 1)] at hid
  simpa [Nat.mul_comm] using hid

/-- Lower bound `t * (r - 1) - 1 ≤ (t * (r - 1) - 1).choose (r - 1)` for `3 ≤ r` and `2 ≤ t`. -/
lemma nonlinearSharpness_choose_D_ge_sub_one {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    t * (r - 1) - 1 ≤ (t * (r - 1) - 1).choose (r - 1) := by
  have hb := (nonlinearSharpness_mul_sub_one_bounds hr ht).1
  exact self_le_choose_aux (by omega) (by omega)

/-- Lower bound `t * (r - 1) - 2 ≤ (t * (r - 1) - 2).choose (r - 2)` for `3 ≤ r` and `2 ≤ t`. -/
lemma nonlinearSharpness_choose_L_ge_sub_two {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    t * (r - 1) - 2 ≤ (t * (r - 1) - 2).choose (r - 2) := by
  have hb := (nonlinearSharpness_mul_sub_one_bounds hr ht).1
  exact self_le_choose_aux (by omega) (by omega)

/-- Count of `r`-subsets of a finite set `S` containing a subset `T ⊆ S`. -/
lemma nonlinearSharpness_ncard_subsets_containing {α : Type*} [Finite α]
    {S T : Set α} (hTS : T ⊆ S) (r : ℕ) (htr : T.ncard ≤ r) :
    {e : Set α | e ⊆ S ∧ e.ncard = r ∧ T ⊆ e}.ncard =
      (S.ncard - T.ncard).choose (r - T.ncard) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  set SF : Finset α := S.toFinset
  set TF : Finset α := T.toFinset
  have hTFSF : TF ⊆ SF := fun x hx ↦ Set.mem_toFinset.mpr (hTS (Set.mem_toFinset.mp hx))
  have hScard : S.ncard = SF.card := Set.ncard_eq_toFinset_card' S
  have hTcard : T.ncard = TF.card := Set.ncard_eq_toFinset_card' T
  let P : Finset (Finset α) := (SF \ TF).powersetCard (r - TF.card)
  let φ : Finset α → Set α := fun u ↦ T ∪ (u : Set α)
  have hφ_inj : Set.InjOn φ (P : Set (Finset α)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hd₁ : Disjoint T (u₁ : Set α) := Set.disjoint_left.mpr fun x hxT hxu₁ ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hu₁).1 hxu₁)).2
        (Set.mem_toFinset.mpr hxT)
    have hd₂ : Disjoint T (u₂ : Set α) := Set.disjoint_left.mpr fun x hxT hxu₂ ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hu₂).1 hxu₂)).2
        (Set.mem_toFinset.mpr hxT)
    have hdiff : (T ∪ (u₁ : Set α)) \ T = (T ∪ (u₂ : Set α)) \ T := congrArg (· \ T) heq
    rw [Set.union_sdiff_left, Set.union_sdiff_left, hd₁.sdiff_eq_right,
      hd₂.sdiff_eq_right] at hdiff
    exact Finset.coe_injective hdiff
  have himg : φ '' (P : Set (Finset α)) = {e : Set α | e ⊆ S ∧ e.ncard = r ∧ T ⊆ e} := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hu_sub, hu_card⟩ := Finset.mem_powersetCard.mp hu
      have huS : (u : Set α) ⊆ S := fun x hx ↦
        Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hu_sub hx)).1
      have hd : Disjoint T (u : Set α) := Set.disjoint_left.mpr fun x hxT hxu ↦
        (Finset.mem_sdiff.mp (hu_sub hxu)).2 (Set.mem_toFinset.mpr hxT)
      refine ⟨Set.union_subset hTS huS, ?_, Set.subset_union_left⟩
      rw [Set.ncard_union_eq hd (Set.toFinite T) u.finite_toSet, Set.ncard_coe_finset,
        hu_card, hTcard]
      omega
    · rintro ⟨heS, he_card, hTe⟩
      let u : Finset α := (e \ T).toFinset
      have huP : u ∈ P := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · obtain ⟨hxe, hxT⟩ := Set.mem_toFinset.mp hx
          exact Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr (heS hxe),
            fun h ↦ hxT (Set.mem_toFinset.mp h)⟩
        · rw [(Set.ncard_eq_toFinset_card' (e \ T)).symm, Set.ncard_sdiff hTe (Set.toFinite T),
            he_card, hTcard]
      refine ⟨u, huP, ?_⟩
      dsimp only [φ, u]
      rw [Set.coe_toFinset, Set.union_sdiff_cancel hTe]
  rw [← himg, hφ_inj.ncard_image, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hTFSF, hScard, hTcard]

end CombinatorialHelpers

section SymmetryAndVertexSets

/-- Canonical involutive automorphism swapping the `A` and `C` halves while fixing `b`. -/
def nonlinearSharpnessSwapAC (r t : ℕ) :
    NonlinearSharpnessVert r t ≃ NonlinearSharpnessVert r t where
  toFun
    | Sum.inl p => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inl p) => Sum.inl p
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl p => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inl p) => Sum.inl p
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  left_inv x := by rcases x with p | (p | u) <;> rfl
  right_inv x := by rcases x with p | (p | u) <;> rfl

/-- `nonlinearSharpnessSwapAC` is an involution. -/
@[simp]
lemma nonlinearSharpnessSwapAC_apply_self (r t : ℕ) (x : NonlinearSharpnessVert r t) :
    nonlinearSharpnessSwapAC r t (nonlinearSharpnessSwapAC r t x) = x :=
  (nonlinearSharpnessSwapAC r t).left_inv x

/-- `nonlinearSharpnessSwapAC` fixes `nonlinearSharpnessB r t`. -/
@[simp]
lemma nonlinearSharpnessSwapAC_b (r t : ℕ) :
    nonlinearSharpnessSwapAC r t (nonlinearSharpnessB r t) = nonlinearSharpnessB r t := rfl

@[simp]
private lemma swapAC_inl (r t : ℕ) (p : Fin t × Fin (r - 1)) :
    nonlinearSharpnessSwapAC r t (Sum.inl p) = Sum.inr (Sum.inl p) := rfl

@[simp]
private lemma swapAC_inr_inl (r t : ℕ) (p : Fin t × Fin (r - 1)) :
    nonlinearSharpnessSwapAC r t (Sum.inr (Sum.inl p)) = Sum.inl p := rfl

@[simp]
private lemma mem_nonlinearSharpnessA_iff {r t : ℕ} {x : NonlinearSharpnessVert r t} :
    x ∈ nonlinearSharpnessA r t ↔ ∃ p, x = Sum.inl p := by
  simp [nonlinearSharpnessA_def, eq_comm]

@[simp]
private lemma mem_nonlinearSharpnessC_iff {r t : ℕ} {x : NonlinearSharpnessVert r t} :
    x ∈ nonlinearSharpnessC r t ↔ ∃ p, x = Sum.inr (Sum.inl p) := by
  simp [nonlinearSharpnessC_def, eq_comm]

/-- Disjointness of `nonlinearSharpnessA r t` and `nonlinearSharpnessC r t`. -/
lemma nonlinearSharpness_disjoint_A_C (r t : ℕ) :
    Disjoint (nonlinearSharpnessA r t) (nonlinearSharpnessC r t) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ nomatch h1.trans h2.symm

/-- The bridge vertex `b` does not lie in `A`. -/
lemma nonlinearSharpness_notMem_A_b (r t : ℕ) :
    nonlinearSharpnessB r t ∉ nonlinearSharpnessA r t := fun ⟨_, h⟩ ↦ nomatch h

/-- The bridge vertex `b` does not lie in `C`. -/
lemma nonlinearSharpness_notMem_C_b (r t : ℕ) :
    nonlinearSharpnessB r t ∉ nonlinearSharpnessC r t := fun ⟨_, h⟩ ↦ nomatch h

/-- Partition trichotomy of `NonlinearSharpnessVert r t` into `A`, `C`, and `{b}`. -/
lemma nonlinearSharpness_vert_trichotomy {r t : ℕ} (x : NonlinearSharpnessVert r t) :
    x ∈ nonlinearSharpnessA r t ∨ x ∈ nonlinearSharpnessC r t ∨ x = nonlinearSharpnessB r t := by
  rcases x with p | (p | ⟨⟩)
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr (Or.inl ⟨p, rfl⟩)
  · exact Or.inr (Or.inr rfl)

private lemma image_swapAC_A (r t : ℕ) :
    nonlinearSharpnessSwapAC r t '' nonlinearSharpnessA r t = nonlinearSharpnessC r t := by
  ext x; simp only [Set.mem_image, mem_nonlinearSharpnessA_iff, mem_nonlinearSharpnessC_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨Sum.inl p, ⟨p, rfl⟩, rfl⟩

private lemma image_swapAC_C (r t : ℕ) :
    nonlinearSharpnessSwapAC r t '' nonlinearSharpnessC r t = nonlinearSharpnessA r t := by
  ext x; simp only [Set.mem_image, mem_nonlinearSharpnessC_iff, mem_nonlinearSharpnessA_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨Sum.inr (Sum.inl p), ⟨p, rfl⟩, rfl⟩

private lemma image_swapAC_blockA (r t : ℕ) (i : Fin t) :
    nonlinearSharpnessSwapAC r t '' nonlinearSharpnessBlockA r t i =
      nonlinearSharpnessBlockC r t i := by
  ext x; simp only [nonlinearSharpnessBlockA_def, nonlinearSharpnessBlockC_def, Set.mem_image,
    Set.mem_range]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨Sum.inl (i, j), ⟨j, rfl⟩, rfl⟩

private lemma image_swapAC_blockC (r t : ℕ) (i : Fin t) :
    nonlinearSharpnessSwapAC r t '' nonlinearSharpnessBlockC r t i =
      nonlinearSharpnessBlockA r t i := by
  ext x; simp only [nonlinearSharpnessBlockA_def, nonlinearSharpnessBlockC_def, Set.mem_image,
    Set.mem_range]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨Sum.inr (Sum.inl (i, j)), ⟨j, rfl⟩, rfl⟩

/-- `nonlinearSharpnessSwapAC` preserves hyperedge membership in `\mathcal{H}_{r,t}`. -/
lemma nonlinearSharpness_image_swapAC_mem_edgeSet_iff {r t : ℕ}
    {e : Set (NonlinearSharpnessVert r t)} :
    nonlinearSharpnessSwapAC r t '' e ∈ E(nonlinearSharpnessHypergraph r t) ↔
      e ∈ E(nonlinearSharpnessHypergraph r t) := by
  have key : ∀ {f : Set (NonlinearSharpnessVert r t)},
      f ∈ E(nonlinearSharpnessHypergraph r t) →
      nonlinearSharpnessSwapAC r t '' f ∈ E(nonlinearSharpnessHypergraph r t) := by
    intro f hf
    rw [nonlinearSharpnessHypergraph_edgeSet] at hf ⊢
    rcases hf with ((⟨hfA, hcard⟩ | ⟨hfC, hcard⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨image_swapAC_A r t ▸ Set.image_mono hfA,
        (Set.ncard_image_of_injective _
          (nonlinearSharpnessSwapAC r t).injective).trans hcard⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨image_swapAC_C r t ▸ Set.image_mono hfC,
        (Set.ncard_image_of_injective _
          (nonlinearSharpnessSwapAC r t).injective).trans hcard⟩))
    · refine Or.inr ⟨i, ?_⟩
      dsimp only
      rw [Set.image_union, Set.image_singleton, nonlinearSharpnessSwapAC_b, image_swapAC_blockA]
    · refine Or.inl (Or.inr ⟨i, ?_⟩)
      dsimp only
      rw [Set.image_union, Set.image_singleton, nonlinearSharpnessSwapAC_b, image_swapAC_blockC]
  refine ⟨fun h ↦ ?_, key⟩
  have h2 := key h
  have hcomp : (fun x ↦ nonlinearSharpnessSwapAC r t (nonlinearSharpnessSwapAC r t x)) = id :=
    funext (nonlinearSharpnessSwapAC_apply_self r t)
  rwa [Set.image_image, hcomp, Set.image_id] at h2

/-- Cardinality of `nonlinearSharpnessA r t`. -/
lemma nonlinearSharpness_ncard_A (r t : ℕ) : (nonlinearSharpnessA r t).ncard = t * (r - 1) := by
  rw [nonlinearSharpnessA_def, Set.ncard_range_of_injective Sum.inl_injective,
    Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Each block `A_i` is contained in `A`. -/
lemma nonlinearSharpness_blockA_subset_A (r t : ℕ) (i : Fin t) :
    nonlinearSharpnessBlockA r t i ⊆ nonlinearSharpnessA r t :=
  fun _ ⟨j, hx⟩ ↦ hx ▸ ⟨(i, j), rfl⟩

/-- Each block `C_i` is contained in `C`. -/
lemma nonlinearSharpness_blockC_subset_C (r t : ℕ) (i : Fin t) :
    nonlinearSharpnessBlockC r t i ⊆ nonlinearSharpnessC r t :=
  fun _ ⟨j, hx⟩ ↦ hx ▸ ⟨(i, j), rfl⟩

private lemma ncard_blockA (r t : ℕ) (i : Fin t) :
    (nonlinearSharpnessBlockA r t i).ncard = r - 1 := by
  rw [nonlinearSharpnessBlockA_def,
    Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2), Nat.card_fin]

private lemma ncard_blockC (r t : ℕ) (i : Fin t) :
    (nonlinearSharpnessBlockC r t i).ncard = r - 1 := by
  rw [← image_swapAC_blockA,
    Set.ncard_image_of_injective _ (nonlinearSharpnessSwapAC r t).injective, ncard_blockA]

/-- Membership of `Sum.inl (i, j)` in block `A_k` holds iff `i = k`. -/
lemma nonlinearSharpness_inl_mem_blockA_iff {r t : ℕ} {i k : Fin t} {j : Fin (r - 1)} :
    Sum.inl (i, j) ∈ nonlinearSharpnessBlockA r t k ↔ i = k := by
  rw [nonlinearSharpnessBlockA_def, Set.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ (Prod.mk.inj (Sum.inl.inj h)).1.symm, fun h ↦ h ▸ ⟨j, rfl⟩⟩

private lemma bridgeEdgeA_injective {r t : ℕ} (hr : 2 ≤ r) :
    Function.Injective
      (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i) := by
  intro i₁ i₂ heq
  dsimp only at heq
  let j₀ : Fin (r - 1) := ⟨0, by omega⟩
  have hmem : Sum.inl (i₁, j₀) ∈ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i₁ :=
    Or.inr ⟨j₀, rfl⟩
  rw [heq] at hmem
  rcases hmem with hb | hblk
  · exact nomatch hb
  · exact nonlinearSharpness_inl_mem_blockA_iff.mp hblk

private lemma bridgeEdgeC_injective {r t : ℕ} (hr : 2 ≤ r) :
    Function.Injective
      (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockC r t i) := by
  intro i₁ i₂ heq
  dsimp only at heq
  apply bridgeEdgeA_injective hr
  have himg := congrArg (Set.image (nonlinearSharpnessSwapAC r t)) heq
  simpa only [Set.image_union, Set.image_singleton, nonlinearSharpnessSwapAC_b,
    image_swapAC_blockC] using himg

private lemma disjoint_bridgeA_bridgeC {r t : ℕ} (hr : 2 ≤ r) :
    Disjoint
      (Set.range (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i))
      (Set.range (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockC r t i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨k, heq⟩
  dsimp only at heq
  let j₀ : Fin (r - 1) := ⟨0, by omega⟩
  have hmem : Sum.inl (i, j₀) ∈ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i :=
    Or.inr ⟨j₀, rfl⟩
  rw [← heq] at hmem
  rcases hmem with hb | ⟨_, h⟩
  · exact nomatch hb
  · exact nomatch h

end SymmetryAndVertexSets

section StructuralAndDegrees

/-- The vertex set of `\mathcal{H}_{r,t}` is finite. -/
theorem nonlinearSharpnessHypergraph_finite_vertexSet (r t : ℕ) :
    V(nonlinearSharpnessHypergraph r t).Finite := Set.finite_univ

/-- `\mathcal{H}_{r,t}` is locally finite. -/
theorem nonlinearSharpnessHypergraph_isLocallyFinite (r t : ℕ) :
    IsLocallyFinite (nonlinearSharpnessHypergraph r t) :=
  isLocallyFinite_of_finite_vertexSet (nonlinearSharpnessHypergraph_finite_vertexSet r t)

/-- For `1 ≤ r`, `\mathcal{H}_{r,t}` is `r`-uniform. -/
theorem nonlinearSharpnessHypergraph_isUniform {r t : ℕ} (hr : 1 ≤ r) :
    (nonlinearSharpnessHypergraph r t).IsUniform r := by
  rw [Hypergraph.isUniform_def]
  intro e he
  refine ⟨Set.toFinite e, ?_⟩
  rw [nonlinearSharpnessHypergraph_edgeSet] at he
  rcases he with ((⟨_, hcard⟩ | ⟨_, hcard⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact hcard
  · exact hcard
  · dsimp only
    have hnot : nonlinearSharpnessB r t ∉ nonlinearSharpnessBlockA r t i :=
      fun h ↦ nonlinearSharpness_notMem_A_b r t (nonlinearSharpness_blockA_subset_A r t i h)
    rw [Set.singleton_union, Set.ncard_insert_of_notMem hnot (Set.toFinite _), ncard_blockA]
    omega
  · dsimp only
    have hnot : nonlinearSharpnessB r t ∉ nonlinearSharpnessBlockC r t i :=
      fun h ↦ nonlinearSharpness_notMem_C_b r t (nonlinearSharpness_blockC_subset_C r t i h)
    rw [Set.singleton_union, Set.ncard_insert_of_notMem hnot (Set.toFinite _), ncard_blockC]
    omega

/-- For `1 ≤ r`, `\mathcal{H}_{r,t}` is simple (Sperner). -/
theorem nonlinearSharpnessHypergraph_isSperner {r t : ℕ} (hr : 1 ≤ r) :
    (nonlinearSharpnessHypergraph r t).IsSperner :=
  (nonlinearSharpnessHypergraph_isUniform hr).isSperner

/-- For `3 ≤ r` and `2 ≤ t`, `\mathcal{H}_{r,t}` is nonlinear. -/
theorem nonlinearSharpnessHypergraph_not_isLinear {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    ¬ (nonlinearSharpnessHypergraph r t).IsLinear := by
  classical
  intro hlin
  set AF : Finset (NonlinearSharpnessVert r t) := (nonlinearSharpnessA r t).toFinset
  have hAF : AF.card = t * (r - 1) := by
    rw [← Set.ncard_eq_toFinset_card', nonlinearSharpness_ncard_A]
  have hr1 : r + 1 ≤ AF.card := hAF ▸ (nonlinearSharpness_mul_sub_one_bounds hr ht).1
  obtain ⟨U, hUAF, hUcard⟩ := Finset.exists_subset_card_eq hr1
  obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  let e₁ : Set (NonlinearSharpnessVert r t) := ((U.erase u₁ : Finset _) : Set _)
  let e₂ : Set (NonlinearSharpnessVert r t) := ((U.erase u₂ : Finset _) : Set _)
  have he₁_mem : e₁ ∈ E(nonlinearSharpnessHypergraph r t) := by
    rw [nonlinearSharpnessHypergraph_edgeSet]; left; left; left
    refine ⟨fun x hx ↦ Set.mem_toFinset.mp (hUAF (Finset.erase_subset u₁ U hx)), ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hu₁, hUcard]; omega
  have he₂_mem : e₂ ∈ E(nonlinearSharpnessHypergraph r t) := by
    rw [nonlinearSharpnessHypergraph_edgeSet]; left; left; left
    refine ⟨fun x hx ↦ Set.mem_toFinset.mp (hUAF (Finset.erase_subset u₂ U hx)), ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hu₂, hUcard]; omega
  have he_ne : e₁ ≠ e₂ := fun heq ↦ by
    have hmem1 : u₁ ∈ e₂ := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne12, hu₁⟩)
    rw [← heq] at hmem1
    exact (Finset.mem_erase.mp (Finset.mem_coe.mp hmem1)).1 rfl
  have hsub := hlin.inter_subsingleton he₁_mem he₂_mem he_ne
  let W : Finset (NonlinearSharpnessVert r t) := (U.erase u₁).erase u₂
  have hWcard : 2 ≤ W.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, hu₂⟩),
      Finset.card_erase_of_mem hu₁, hUcard]; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  have hmem_inter : ∀ {w}, w ∈ W → w ∈ e₁ ∩ e₂ := fun hw ↦
    let ⟨hwu₂, hwe₁⟩ := Finset.mem_erase.mp hw
    ⟨hwe₁, Finset.mem_erase.mpr ⟨hwu₂, Finset.erase_subset u₁ U hwe₁⟩⟩
  exact hw_ne (hsub (hmem_inter hw₁) (hmem_inter hw₂))

/-- Degree invariance of `\mathcal{H}_{r,t}` under `nonlinearSharpnessSwapAC`. -/
lemma nonlinearSharpnessHypergraph_degree_swapAC (r t : ℕ) (x : NonlinearSharpnessVert r t) :
    (nonlinearSharpnessHypergraph r t).degree (nonlinearSharpnessSwapAC r t x) =
      (nonlinearSharpnessHypergraph r t).degree x := by
  let H := nonlinearSharpnessHypergraph r t
  have himg : Set.image (nonlinearSharpnessSwapAC r t) '' H.incEdges x =
      H.incEdges (nonlinearSharpnessSwapAC r t x) := by
    ext f; simp only [Set.mem_image, Hypergraph.mem_incEdges_iff]
    refine ⟨fun ⟨e, ⟨he, hxe⟩, hf⟩ ↦ hf ▸
        ⟨nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr he, ⟨x, hxe, rfl⟩⟩,
      fun ⟨hf, hxf⟩ ↦ ⟨nonlinearSharpnessSwapAC r t '' f,
        ⟨nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr hf,
        ⟨nonlinearSharpnessSwapAC r t x, hxf, nonlinearSharpnessSwapAC_apply_self r t x⟩⟩, ?_⟩⟩
    have hcomp : (fun y ↦ nonlinearSharpnessSwapAC r t (nonlinearSharpnessSwapAC r t y)) = id :=
      funext (nonlinearSharpnessSwapAC_apply_self r t)
    rw [Set.image_image, hcomp, Set.image_id]
  rw [Hypergraph.degree_def, Hypergraph.degree_def, ← himg,
    Set.ncard_image_of_injective _
      (Set.image_injective.mpr (nonlinearSharpnessSwapAC r t).injective)]

/-- For `2 ≤ r`, the bridge vertex `b` in `\mathcal{H}_{r,t}` has incidence degree `2 * t`. -/
theorem nonlinearSharpnessHypergraph_degree_b {r t : ℕ} (hr : 2 ≤ r) :
    (nonlinearSharpnessHypergraph r t).degree (nonlinearSharpnessB r t) = 2 * t := by
  let b := nonlinearSharpnessB r t
  let EA := Set.range (fun i : Fin t ↦ {b} ∪ nonlinearSharpnessBlockA r t i)
  let EC := Set.range (fun i : Fin t ↦ {b} ∪ nonlinearSharpnessBlockC r t i)
  have hinc : (nonlinearSharpnessHypergraph r t).incEdges b = EA ∪ EC := by
    ext e; simp only [Hypergraph.mem_incEdges_iff, nonlinearSharpnessHypergraph_edgeSet,
      Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨((⟨heA, _⟩ | ⟨heC, _⟩) | heEA) | heEC, hbe⟩
      · exact False.elim (nonlinearSharpness_notMem_A_b r t (heA hbe))
      · exact False.elim (nonlinearSharpness_notMem_C_b r t (heC hbe))
      · exact Or.inl heEA
      · exact Or.inr heEC
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Or.inl (Or.inr ⟨i, rfl⟩), Or.inl rfl⟩
      · exact ⟨Or.inr ⟨i, rfl⟩, Or.inl rfl⟩
  rw [Hypergraph.degree_def, hinc,
    Set.ncard_union_eq (disjoint_bridgeA_bridgeC hr) (Set.toFinite EA) (Set.toFinite EC),
    Set.ncard_range_of_injective (bridgeEdgeA_injective hr),
    Set.ncard_range_of_injective (bridgeEdgeC_injective hr), Nat.card_fin]
  omega

/-- For `2 ≤ r`, every vertex `x ∈ A ∪ C` in `\mathcal{H}_{r,t}` has incidence degree
`\binom{t (r - 1) - 1}{r - 1} + 1`. -/
theorem nonlinearSharpnessHypergraph_degree_of_mem_A_union_C {r t : ℕ} (hr : 2 ≤ r)
    {x : NonlinearSharpnessVert r t}
    (hx : x ∈ nonlinearSharpnessA r t ∪ nonlinearSharpnessC r t) :
    (nonlinearSharpnessHypergraph r t).degree x =
      (t * (r - 1) - 1).choose (r - 1) + 1 := by
  have hA_case : ∀ {y : NonlinearSharpnessVert r t}, y ∈ nonlinearSharpnessA r t →
      (nonlinearSharpnessHypergraph r t).degree y = (t * (r - 1) - 1).choose (r - 1) + 1 := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    let x₀ : NonlinearSharpnessVert r t := Sum.inl (i, j)
    let e₀ : Set (NonlinearSharpnessVert r t) :=
      {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i
    let S₀ : Set (Set (NonlinearSharpnessVert r t)) :=
      {e | e ⊆ nonlinearSharpnessA r t ∧ e.ncard = r ∧ ({x₀} : Set _) ⊆ e}
    have hinc : (nonlinearSharpnessHypergraph r t).incEdges x₀ = insert e₀ S₀ := by
      ext e; simp only [Hypergraph.mem_incEdges_iff, nonlinearSharpnessHypergraph_edgeSet,
        Set.mem_insert_iff, S₀, Set.singleton_subset_iff, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨((⟨heA, hcard⟩ | ⟨heC, _⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩, hxe⟩
        · exact Or.inr ⟨heA, hcard, hxe⟩
        · exact False.elim
            (Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) ⟨(i, j), rfl⟩ (heC hxe))
        · rcases hxe with hxb | hxk
          · exact nomatch hxb
          · obtain rfl : i = k := nonlinearSharpness_inl_mem_blockA_iff.mp hxk; exact Or.inl rfl
        · rcases hxe with hxb | ⟨_, h⟩
          · exact nomatch hxb
          · exact nomatch h
      · rintro (rfl | ⟨heA, hcard, hxe⟩)
        · exact ⟨Or.inl (Or.inr ⟨i, rfl⟩), Or.inr ⟨j, rfl⟩⟩
        · exact ⟨Or.inl (Or.inl (Or.inl ⟨heA, hcard⟩)), hxe⟩
    have hnot : e₀ ∉ S₀ := fun h ↦ nonlinearSharpness_notMem_A_b r t (h.1 (Or.inl rfl))
    have hS₀ : S₀.ncard = (t * (r - 1) - 1).choose (r - 1) := by
      have hsub : ({x₀} : Set _) ⊆ nonlinearSharpnessA r t :=
        Set.singleton_subset_iff.mpr ⟨(i, j), rfl⟩
      rw [nonlinearSharpness_ncard_subsets_containing hsub r (by simp; omega),
        nonlinearSharpness_ncard_A, Set.ncard_singleton]
    rw [Hypergraph.degree_def, hinc, Set.ncard_insert_of_notMem hnot (Set.toFinite S₀), hS₀,
      add_comm]
  rcases hx with hxA | ⟨p, rfl⟩
  · exact hA_case hxA
  · rw [← nonlinearSharpnessHypergraph_degree_swapAC r t]; exact hA_case ⟨p, rfl⟩

/-- For `3 ≤ r` and `2 ≤ t`, `\mathcal{H}_{r,t}` has minimum incidence degree `2 * t`. -/
theorem nonlinearSharpnessHypergraph_minDegree {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    (nonlinearSharpnessHypergraph r t).minDegree = 2 * t := by
  let H := nonlinearSharpnessHypergraph r t
  have hb_deg : H.degree (nonlinearSharpnessB r t) = 2 * t :=
    nonlinearSharpnessHypergraph_degree_b (by omega)
  apply le_antisymm (hb_deg ▸ H.minDegree_le_degree (Set.mem_univ _))
  obtain ⟨v, _, hv⟩ := Nat.sInf_mem (s := H.degree '' V(H))
    ⟨H.degree (nonlinearSharpnessB r t), nonlinearSharpnessB r t, Set.mem_univ _, rfl⟩
  rw [Hypergraph.minDegree_def, ← hv]
  have hD := nonlinearSharpness_choose_D_ge_sub_one hr ht
  have hb := (nonlinearSharpness_mul_sub_one_bounds hr ht).2.1
  rcases nonlinearSharpness_vert_trichotomy v with hvA | hvC | rfl
  · rw [nonlinearSharpnessHypergraph_degree_of_mem_A_union_C (by omega) (Or.inl hvA)]; omega
  · rw [nonlinearSharpnessHypergraph_degree_of_mem_A_union_C (by omega) (Or.inr hvC)]; omega
  · rw [hb_deg]

end StructuralAndDegrees

section EdgeConnectivity

/-- For `2 ≤ r`, the edge boundary of `A` in `\mathcal{H}_{r,t}` consists precisely of the `t`
bridge hyperedges `{b} ∪ A_i` (`i : Fin t`). -/
theorem nonlinearSharpnessHypergraph_edgeBoundary_A {r t : ℕ} (hr : 2 ≤ r) :
    edgeBoundary (nonlinearSharpnessHypergraph r t) (nonlinearSharpnessA r t) =
      Set.range (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i) := by
  ext e
  rw [mem_edgeBoundary_iff, nonlinearSharpnessHypergraph_vertexSet,
    nonlinearSharpnessHypergraph_edgeSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨((⟨heA, _⟩ | ⟨heC, _⟩) | heEA) | ⟨i, rfl⟩, ⟨x, hxe, hxA⟩, ⟨y, hye, _, hynotA⟩⟩
    · exact False.elim (hynotA (heA hye))
    · exact False.elim (Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) hxA (heC hxe))
    · exact heEA
    · rcases hxe with rfl | hxC
      · exact False.elim (nonlinearSharpness_notMem_A_b r t hxA)
      · exact False.elim (Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) hxA
          (nonlinearSharpness_blockC_subset_C r t i hxC))
  · rintro ⟨i, rfl⟩
    let j₀ : Fin (r - 1) := ⟨0, by omega⟩
    exact ⟨Or.inl (Or.inr ⟨i, rfl⟩), ⟨Sum.inl (i, j₀), Or.inr ⟨j₀, rfl⟩, ⟨(i, j₀), rfl⟩⟩,
      ⟨nonlinearSharpnessB r t, Or.inl rfl, Set.mem_univ _, nonlinearSharpness_notMem_A_b r t⟩⟩

/-- For `3 ≤ r` and `2 ≤ t`, `\lambda(\mathcal{H}_{r,t}) ≤ t`. -/
theorem nonlinearSharpnessHypergraph_edgeConnectivity_le {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    edgeConnectivity (nonlinearSharpnessHypergraph r t) ≤ t := by
  have hA_ne : (nonlinearSharpnessA r t).Nonempty :=
    ⟨Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩), ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), rfl⟩⟩
  have hAc_ne : (V(nonlinearSharpnessHypergraph r t) \ nonlinearSharpnessA r t).Nonempty :=
    ⟨nonlinearSharpnessB r t, Set.mem_univ _, nonlinearSharpness_notMem_A_b r t⟩
  have hle := edgeConnectivity_le_ncard_edgeBoundary (Set.subset_univ _) hA_ne hAc_ne
    (Set.toFinite _)
  rwa [nonlinearSharpnessHypergraph_edgeBoundary_A (by omega),
    Set.ncard_range_of_injective (bridgeEdgeA_injective (by omega)), Nat.card_fin] at hle

/-- Deleting any hyperedge set `F` with `F.ncard < t` leaves `\mathcal{H}_{r,t} - F` connected. -/
theorem nonlinearSharpnessHypergraph_deleteEdges_isConnected {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {F : Set (Set (NonlinearSharpnessVert r t))} (hF : F.ncard < t) :
    ((nonlinearSharpnessHypergraph r t).deleteEdges F).IsConnected := by
  let H := nonlinearSharpnessHypergraph r t
  have hL_ge_t : t ≤ (t * (r - 1) - 2).choose (r - 2) := by
    have hL := nonlinearSharpness_choose_L_ge_sub_two hr ht
    have hb := (nonlinearSharpness_mul_sub_one_bounds hr ht).2.2
    omega
  have hreachA : ∀ {G : Set (Set (NonlinearSharpnessVert r t))}, G.ncard < t →
      ∀ {x y : NonlinearSharpnessVert r t},
        x ∈ nonlinearSharpnessA r t → y ∈ nonlinearSharpnessA r t →
        (H.deleteEdges G).VertReachable x y := by
    intro G hG x y hx hy
    by_cases hxy : x = y
    · subst hxy; exact Hypergraph.VertReachable.refl (Set.mem_univ x)
    · let S : Set (Set (NonlinearSharpnessVert r t)) :=
        {e | e ⊆ nonlinearSharpnessA r t ∧ e.ncard = r ∧ ({x, y} : Set _) ⊆ e}
      have hScard : S.ncard = (t * (r - 1) - 2).choose (r - 2) := by
        rw [nonlinearSharpness_ncard_subsets_containing (Set.pair_subset hx hy) r
            (by rw [Set.ncard_pair hxy]; omega),
          nonlinearSharpness_ncard_A, Set.ncard_pair hxy]
      have hne : (S \ G).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hle := Set.ncard_le_ncard hemp (Set.toFinite G)
        omega
      obtain ⟨e, ⟨heA, hecard, hxye⟩, heG⟩ := hne
      have heH : e ∈ E(H.deleteEdges G) :=
        ⟨by rw [nonlinearSharpnessHypergraph_edgeSet]; exact Or.inl (Or.inl (Or.inl ⟨heA, hecard⟩)),
          heG⟩
      exact Hypergraph.VertReachable.of_mem_edgeSet heH
        (hxye (Set.mem_insert _ _)) (hxye (Set.mem_insert_of_mem _ rfl))
  have hreach_b_A : ∀ {G : Set (Set (NonlinearSharpnessVert r t))}, G.ncard < t →
      ∀ {x : NonlinearSharpnessVert r t}, x ∈ nonlinearSharpnessA r t →
      (H.deleteEdges G).VertReachable (nonlinearSharpnessB r t) x := by
    intro G hG x hx
    let EA := Set.range
      (fun i : Fin t ↦ {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i)
    have hEA : EA.ncard = t := by
      rw [Set.ncard_range_of_injective (bridgeEdgeA_injective (by omega)), Nat.card_fin]
    have hne : (EA \ G).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hle := Set.ncard_le_ncard hemp (Set.toFinite G)
      omega
    obtain ⟨_, ⟨⟨i, rfl⟩, heG⟩⟩ := hne
    have heH : {nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i ∈ E(H.deleteEdges G) :=
      ⟨by rw [nonlinearSharpnessHypergraph_edgeSet]; exact Or.inl (Or.inr ⟨i, rfl⟩), heG⟩
    exact (Hypergraph.VertReachable.of_mem_edgeSet heH (Or.inl rfl)
      (Or.inr ⟨⟨0, by omega⟩, rfl⟩)).trans (hreachA hG ⟨(i, ⟨0, by omega⟩), rfl⟩ hx)
  have hreach_b : ∀ x : NonlinearSharpnessVert r t,
      (H.deleteEdges F).VertReachable (nonlinearSharpnessB r t) x := by
    intro x
    rcases nonlinearSharpness_vert_trichotomy x with hxA | ⟨p, rfl⟩ | rfl
    · exact hreach_b_A hF hxA
    · let F' : Set (Set (NonlinearSharpnessVert r t)) :=
        Set.image (nonlinearSharpnessSwapAC r t) '' F
      have hF' : F'.ncard < t := by
        rwa [Set.ncard_image_of_injective F
          (Set.image_injective.mpr (nonlinearSharpnessSwapAC r t).injective)]
      have hr' := hreach_b_A hF' (x := Sum.inl p) ⟨p, rfl⟩
      have htransfer : ∀ {u v : NonlinearSharpnessVert r t},
          Relation.ReflTransGen (H.deleteEdges F').Adj u v →
          Relation.ReflTransGen (H.deleteEdges F).Adj
            (nonlinearSharpnessSwapAC r t u) (nonlinearSharpnessSwapAC r t v) := by
        intro u v hrel
        induction hrel with
        | refl => exact .refl
        | @tail w z _ hadj ih =>
          obtain ⟨e, ⟨heH, heF'⟩, hwe, hze⟩ := hadj
          refine ih.tail ⟨nonlinearSharpnessSwapAC r t '' e,
            ⟨nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr heH, fun hmem ↦ heF' ?_⟩,
            ⟨w, hwe, rfl⟩, ⟨z, hze, rfl⟩⟩
          have h2 : Set.image (nonlinearSharpnessSwapAC r t)
              (nonlinearSharpnessSwapAC r t '' e) ∈ F' :=
            ⟨nonlinearSharpnessSwapAC r t '' e, hmem, rfl⟩
          rwa [Set.image_image,
            show (fun y ↦ nonlinearSharpnessSwapAC r t (nonlinearSharpnessSwapAC r t y)) = id from
              funext (nonlinearSharpnessSwapAC_apply_self r t), Set.image_id] at h2
      exact ⟨Set.mem_univ _, Set.mem_univ _, htransfer hr'.2.2⟩
    · exact Hypergraph.VertReachable.refl (Set.mem_univ _)
  rw [Hypergraph.isConnected_def]
  exact ⟨⟨nonlinearSharpnessB r t, Set.mem_univ _⟩,
    fun u _ v _ ↦ (hreach_b u).symm.trans (hreach_b v)⟩

/-- For `3 ≤ r` and `2 ≤ t`, `\mathcal{H}_{r,t}` is connected. -/
theorem nonlinearSharpnessHypergraph_isConnected {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    (nonlinearSharpnessHypergraph r t).IsConnected := by
  have h := nonlinearSharpnessHypergraph_deleteEdges_isConnected hr ht (F := ∅) (by simp; omega)
  rwa [Hypergraph.deleteEdges_empty] at h

/-- For `3 ≤ r` and `2 ≤ t`, `\mathcal{H}_{r,t}` has edge-connectivity `t`. -/
theorem nonlinearSharpnessHypergraph_edgeConnectivity {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    edgeConnectivity (nonlinearSharpnessHypergraph r t) = t := by
  apply le_antisymm (nonlinearSharpnessHypergraph_edgeConnectivity_le hr ht)
  have h2 : 2 ≤ V(nonlinearSharpnessHypergraph r t).encard := by
    let a₀ : NonlinearSharpnessVert r t := Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hne : a₀ ≠ nonlinearSharpnessB r t := fun h ↦ nomatch h
    exact (Set.encard_pair hne).symm.trans_le (Set.encard_le_encard (Set.subset_univ _))
  rw [le_edgeConnectivity_iff_deleteEdges_isConnected
    (nonlinearSharpnessHypergraph_isLocallyFinite r t)
    (nonlinearSharpnessHypergraph_isConnected hr ht) h2]
  exact fun F _ _ hF ↦ nonlinearSharpnessHypergraph_deleteEdges_isConnected hr ht hF

/-- For `3 ≤ r` and `2 ≤ t`, `\lambda(\mathcal{H}_{r,t}) = \delta(\mathcal{H}_{r,t}) - t`. -/
theorem nonlinearSharpnessHypergraph_edgeConnectivity_eq_minDegree_sub {r t : ℕ}
    (hr : 3 ≤ r) (ht : 2 ≤ t) :
    edgeConnectivity (nonlinearSharpnessHypergraph r t) =
      (nonlinearSharpnessHypergraph r t).minDegree - t := by
  rw [nonlinearSharpnessHypergraph_edgeConnectivity hr ht,
    nonlinearSharpnessHypergraph_minDegree hr ht]
  omega

end EdgeConnectivity

end Papers.arxiv_2608_06029

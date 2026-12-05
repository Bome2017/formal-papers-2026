module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Gutowski, Mikołaj Rams, "A Note on
   the Complexity of Directed Clique", arXiv:2602.11773 (v1), https://arxiv.org/abs/2602.11773v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11773.BinaryGadget

/-!
# Copy Gadget for the Directed Clique Reduction

This module formalizes the copy gadget $G_{x_i}^{(k,\ell)}$ from Section 2 ("Main Result",
paragraph "Copy Gadget" and Figure 2) of Grzegorz Gutowski and Mikołaj Rams, *"A Note on the
Complexity of Directed Clique"* (`arXiv:2602.11773v1`), under standard Lean axioms:

1. **Copy gadget carrier and digraph (`CopyIntVertex`, `CopyGadgetVertex`, `copyGadgetGraph`)**:
   couples two outer binary gadgets via an internal block `CopyIntVertex t` consisting of a middle
   binary gadget `mid` and four `Q_{t-3}` cliques `a1`–`a4` (`7 * t - 12` internal vertices when
   `3 ≤ t`), with arcs matching `figures/copy_gadget.tex`.
2. **Soundness (`claim_copy_gadget`, `copyGadget_embedded_sound`,
   `copyGadget_embedded_sound_lt`)**:
   when the backedge graph of the combined copy gadget is `(t + 1)`-clique-free (`3 ≤ t`), the
   outer port backedges `{x, xF}` and `{x, xT}` agree across the left and right binary gadgets
   even when additional cross-clause edges exist between the two outer binary gadgets.
3. **Completeness orderings and internal exclusion (`copyIntOrder`,
   `copyInt_strictInternal_not_mem_clique`, `copyInt_midPort_not_mem_clique`)**:
   excludes all strict-internal vertices (`3 ≤ t`) and all middle-port vertices (`9 ≤ t`) from
   every `(t + 1)`-clique of the full reduction's backedge graph.
4. **Typographical superscript witness (`claim_copy_gadget_literal_counterexample`)**:
   verifies at `c = 7, t = 2 * c - 1 = 13` (`c > 6`) that assuming `(t + 1)`-clique-freeness only
   on the induced left binary gadget $G_{x_i}^{(k)\ll}$ (printed in `directed_clique.tex` line 303)
   rather than on $G_{x_i}^{(k,\ell)\ll}$ does not force agreement of `{x, xF}` across the two
   outer binary gadgets.

## Main declarations

- `Papers.arxiv_2602_11773.CopyIntVertex`
- `Papers.arxiv_2602_11773.CopyGadgetVertex`
- `Papers.arxiv_2602_11773.copyGadgetGraph`
- `Papers.arxiv_2602_11773.claim_copy_gadget`
- `Papers.arxiv_2602_11773.copyGadget_embedded_sound`
- `Papers.arxiv_2602_11773.copyIntOrder`
- `Papers.arxiv_2602_11773.copyInt_strictInternal_not_mem_clique`
- `Papers.arxiv_2602_11773.copyInt_midPort_not_mem_clique`
- `Papers.arxiv_2602_11773.claim_copy_gadget_literal_counterexample`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`, Section 2, paragraph
  "Copy Gadget", and paragraph "Completeness") and
  `figures/copy_gadget.tex`:
  - `\label{fig:copy_gadget}`: `CopyIntVertex`, `CopyGadgetVertex`, `copyGadgetGraph`.
  - `\label{clm:copy_gadget}`: `claim_copy_gadget`, `copyGadget_embedded_sound`,
    `claim_copy_gadget_literal_counterexample`.
  - Copy-gadget completeness orderings (L369–380): `copyIntOrder`,
    `copyInt_strictInternal_not_mem_clique`, `copyInt_midPort_not_mem_clique`.

## Formalization Notes

- In `arXiv:2602.11773v1`, `\label{clm:copy_gadget}` (`directed_clique.tex:302-305`) prints the
  hypothesis superscript as "$G_{x_i}^{(k)\ll}$ is $K_{2c}$-free" instead of
  "$G_{x_i}^{(k,\ell)\ll}$ is $K_{2c}$-free" (the combined copy-gadget subgraph on
  $G_{x_i}^{(k)}$, $G_{x_i}^{(\ell)}$, and $G_{x_i}^{(k,\ell)}$ used throughout lines 307–316).
  The theorem `claim_copy_gadget_literal_counterexample` exhibits a concrete linear order at
  `c = 7, t = 13` whose induced backedge graph on $G_{x_i}^{(k)}$ (and on $G_{x_i}^{(\ell)}$) is
  $K_{14}$-free while `{x, xF}` lies in the backedge graph on the left binary gadget and not on
  the right; `claim_copy_gadget` states the intended hypothesis on `copyGadgetGraph t`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2602_11773

private lemma backedgeGraph_adj_of_symm_map {V W : Type*} {D : Digraph V} {G : Digraph W}
    {lG : LinearOrder W} (ι : V → W) (hι : Function.Injective ι)
    (hmap : ∀ u v : V, D.Adj u v → G.Adj (ι u) (ι v)) {u v : V} (huv : u ≠ v)
    (h1 : D.Adj u v) (h2 : D.Adj v u) : (G.backedgeGraph lG).Adj (ι u) (ι v) := by
  rw [Digraph.backedgeGraph_adj]
  rcases @lt_or_gt_of_ne W lG (ι u) (ι v) (hι.ne huv) with hlt | hgt
  · exact .inl ⟨hlt, hmap v u h2⟩
  · exact .inr ⟨hgt, hmap u v h1⟩

private lemma backedgeGraph_adj_of_arc_lt {V W : Type*} {D : Digraph V} {G : Digraph W}
    {lG : LinearOrder W} (ι : V → W) (hmap : ∀ u v : V, D.Adj u v → G.Adj (ι u) (ι v))
    {u v : V} (harc : D.Adj u v) (hlt : lG.lt (ι v) (ι u)) :
    (G.backedgeGraph lG).Adj (ι u) (ι v) :=
  (Digraph.backedgeGraph_adj G lG (ι u) (ι v)).mpr (.inr ⟨hlt, hmap u v harc⟩)

private lemma not_cliqueFree_of_image_isClique {V W : Type*}
    {G : Digraph W} {lG : LinearOrder W} (ι : V → W) (hι : Function.Injective ι)
    {S : Finset V} {k : ℕ} (hcard : S.card = k)
    (hcliq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.backedgeGraph lG).Adj (ι u) (ι v)) :
    ¬ (G.backedgeGraph lG).CliqueFree k := by
  classical
  intro hcf
  refine hcf (S.image ι) ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hcliq u hu v hv fun heq ↦ hab (congrArg ι heq)
  · rw [Finset.card_image_of_injective S hι, hcard]

/-- Internal vertex block of the copy gadget: a middle binary gadget `mid` together with four
`Q_{t-3}` cliques `a1`, `a2`, `a3`, `a4`. -/
inductive CopyIntVertex (t : ℕ) : Type
  | mid (v : BinaryVertex t)
  | a1 (i : Fin (t - 3))
  | a2 (i : Fin (t - 3))
  | a3 (i : Fin (t - 3))
  | a4 (i : Fin (t - 3))
  deriving DecidableEq

/-- Canonical equivalence between `CopyIntVertex t` and a disjoint sum. -/
def copyIntVertex_equiv_sum (t : ℕ) :
    CopyIntVertex t ≃
      BinaryVertex t ⊕ Fin (t - 3) ⊕ Fin (t - 3) ⊕ Fin (t - 3) ⊕ Fin (t - 3) where
  toFun
    | .mid v => .inl v
    | .a1 i => .inr (.inl i)
    | .a2 i => .inr (.inr (.inl i))
    | .a3 i => .inr (.inr (.inr (.inl i)))
    | .a4 i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl v => .mid v
    | .inr (.inl i) => .a1 i
    | .inr (.inr (.inl i)) => .a2 i
    | .inr (.inr (.inr (.inl i))) => .a3 i
    | .inr (.inr (.inr (.inr i))) => .a4 i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with v | i | i | i | i <;> rfl

/-- Finite enumeration instance on `CopyIntVertex t`. -/
instance instFintypeCopyIntVertex (t : ℕ) : Fintype (CopyIntVertex t) :=
  Fintype.ofEquiv _ (copyIntVertex_equiv_sum t).symm

/-- Finiteness instance on `CopyIntVertex t`. -/
instance instFiniteCopyIntVertex (t : ℕ) : Finite (CopyIntVertex t) := Finite.of_fintype _

/-- When `3 ≤ t`, the internal copy-gadget block `CopyIntVertex t` has `7 * t - 12` vertices. -/
theorem card_copyIntVertex {t : ℕ} (ht : 3 ≤ t) : Fintype.card (CopyIntVertex t) = 7 * t - 12 := by
  rw [Fintype.card_congr (copyIntVertex_equiv_sum t)]
  simp only [Fintype.card_sum, Fintype.card_fin, card_binaryVertex (by omega : 2 ≤ t)]
  omega

/-- Strict internal vertices of `CopyIntVertex t`: the four `a1`–`a4` cliques plus internal
vertices of the middle binary gadget `mid`. -/
def CopyIntVertex.IsStrictInternal {t : ℕ} : CopyIntVertex t → Prop
  | .mid v => v.IsInternal
  | .a1 _ | .a2 _ | .a3 _ | .a4 _ => True

/-- Definitional unfolding of `CopyIntVertex.IsStrictInternal`. -/
lemma CopyIntVertex.isStrictInternal_def {t : ℕ} (u : CopyIntVertex t) :
    u.IsStrictInternal = match u with
      | .mid v => v.IsInternal
      | .a1 _ | .a2 _ | .a3 _ | .a4 _ => True := rfl

/-- Decidability of `CopyIntVertex.IsStrictInternal`. -/
instance instDecidablePredIsStrictInternal (t : ℕ) :
    DecidablePred (CopyIntVertex.IsStrictInternal (t := t))
  | .mid v => inferInstanceAs (Decidable v.IsInternal)
  | .a1 _ | .a2 _ | .a3 _ | .a4 _ => isTrue trivial

@[simp] lemma CopyIntVertex.isStrictInternal_mid {t : ℕ} (v : BinaryVertex t) :
    (CopyIntVertex.mid v).IsStrictInternal ↔ v.IsInternal := .rfl
@[simp] lemma CopyIntVertex.isStrictInternal_a1 {t : ℕ} (i : Fin (t - 3)) :
    (CopyIntVertex.a1 i).IsStrictInternal := trivial
@[simp] lemma CopyIntVertex.isStrictInternal_a2 {t : ℕ} (i : Fin (t - 3)) :
    (CopyIntVertex.a2 i).IsStrictInternal := trivial
@[simp] lemma CopyIntVertex.isStrictInternal_a3 {t : ℕ} (i : Fin (t - 3)) :
    (CopyIntVertex.a3 i).IsStrictInternal := trivial
@[simp] lemma CopyIntVertex.isStrictInternal_a4 {t : ℕ} (i : Fin (t - 3)) :
    (CopyIntVertex.a4 i).IsStrictInternal := trivial

/-- Predicate identifying the three middle port vertices `.mid .x`, `.mid .xF`, `.mid .xT` in
`CopyIntVertex t`. -/
def CopyIntVertex.IsMidPort {t : ℕ} : CopyIntVertex t → Prop
  | .mid v => v.IsPort
  | .a1 _ | .a2 _ | .a3 _ | .a4 _ => False

/-- Definitional unfolding of `CopyIntVertex.IsMidPort`. -/
lemma CopyIntVertex.isMidPort_def {t : ℕ} (u : CopyIntVertex t) :
    u.IsMidPort = match u with
      | .mid v => v.IsPort
      | .a1 _ | .a2 _ | .a3 _ | .a4 _ => False := rfl

/-- Decidability of `CopyIntVertex.IsMidPort`. -/
instance instDecidablePredIsMidPort (t : ℕ) :
    DecidablePred (CopyIntVertex.IsMidPort (t := t))
  | .mid v => inferInstanceAs (Decidable v.IsPort)
  | .a1 _ | .a2 _ | .a3 _ | .a4 _ => isFalse id

@[simp] lemma CopyIntVertex.isMidPort_mid {t : ℕ} (v : BinaryVertex t) :
    (CopyIntVertex.mid v).IsMidPort ↔ v.IsPort := .rfl
@[simp] lemma CopyIntVertex.isMidPort_a1 {t : ℕ} (i : Fin (t - 3)) :
    ¬ (CopyIntVertex.a1 i).IsMidPort := id
@[simp] lemma CopyIntVertex.isMidPort_a2 {t : ℕ} (i : Fin (t - 3)) :
    ¬ (CopyIntVertex.a2 i).IsMidPort := id
@[simp] lemma CopyIntVertex.isMidPort_a3 {t : ℕ} (i : Fin (t - 3)) :
    ¬ (CopyIntVertex.a3 i).IsMidPort := id
@[simp] lemma CopyIntVertex.isMidPort_a4 {t : ℕ} (i : Fin (t - 3)) :
    ¬ (CopyIntVertex.a4 i).IsMidPort := id

/-- A vertex of `CopyIntVertex t` is a middle port iff it is not strict-internal. -/
@[grind =] theorem CopyIntVertex.isMidPort_iff_not_isStrictInternal {t : ℕ}
    (u : CopyIntVertex t) : u.IsMidPort ↔ ¬ u.IsStrictInternal := by
  cases u with
  | mid v => simp [BinaryVertex.isPort_iff_not_isInternal]
  | a1 _ | a2 _ | a3 _ | a4 _ => simp

/-- Every non-strict-internal vertex of `CopyIntVertex t` is one of `.mid .x`, `.mid .xF`, or
`.mid .xT`. -/
theorem CopyIntVertex.eq_mid_port_of_not_isStrictInternal {t : ℕ} {u : CopyIntVertex t}
    (hu : ¬ u.IsStrictInternal) : u = .mid .x ∨ u = .mid .xF ∨ u = .mid .xT := by
  cases u with
  | mid v =>
    rcases BinaryVertex.eq_x_or_xF_or_xT_of_not_isInternal hu with rfl | rfl | rfl <;> simp
  | a1 _ | a2 _ | a3 _ | a4 _ => exact (hu trivial).elim

/-- Vertex type of the full copy gadget combining left (`BinaryVertex t`), right
(`BinaryVertex t`), and internal (`CopyIntVertex t`) layers. -/
abbrev CopyGadgetVertex (t : ℕ) : Type :=
  BinaryVertex t ⊕ BinaryVertex t ⊕ CopyIntVertex t

/-- Combine embeddings of the left binary gadget, right binary gadget, and internal copy block
into a map on `CopyGadgetVertex t`. -/
def copyGadgetMap {t : ℕ} {W : Type*} (ι₁ ι₂ : BinaryVertex t → W)
    (ιₘ : CopyIntVertex t → W) : CopyGadgetVertex t → W :=
  Sum.elim ι₁ (Sum.elim ι₂ ιₘ)

/-- Injectivity of `copyGadgetMap` from pairwise disjoint injective component maps. -/
lemma copyGadgetMap_injective {t : ℕ} {W : Type*} {ι₁ ι₂ : BinaryVertex t → W}
    {ιₘ : CopyIntVertex t → W} (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂)
    (hιₘ : Function.Injective ιₘ) (hd₁₂ : Disjoint (Set.range ι₁) (Set.range ι₂))
    (hd₁ₘ : Disjoint (Set.range ι₁) (Set.range ιₘ))
    (hd₂ₘ : Disjoint (Set.range ι₂) (Set.range ιₘ)) :
    Function.Injective (copyGadgetMap ι₁ ι₂ ιₘ) := by
  intro u v huv
  rcases u with u | u | u <;> rcases v with v | v | v <;>
    simp only [copyGadgetMap, Sum.elim_inl, Sum.elim_inr] at huv
  · exact congrArg Sum.inl (hι₁ huv)
  · exact (Set.disjoint_left.mp hd₁₂ ⟨u, rfl⟩ ⟨v, huv.symm⟩).elim
  · exact (Set.disjoint_left.mp hd₁ₘ ⟨u, rfl⟩ ⟨v, huv.symm⟩).elim
  · exact (Set.disjoint_left.mp hd₁₂ ⟨v, rfl⟩ ⟨u, huv⟩).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (hι₂ huv)
  · exact (Set.disjoint_left.mp hd₂ₘ ⟨u, rfl⟩ ⟨v, huv.symm⟩).elim
  · exact (Set.disjoint_left.mp hd₁ₘ ⟨v, rfl⟩ ⟨u, huv⟩).elim
  · exact (Set.disjoint_left.mp hd₂ₘ ⟨v, rfl⟩ ⟨u, huv⟩).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (hιₘ huv)

/-- The 7 bidirected port pairs between an outer binary gadget and the middle binary gadget,
omitting `(xF, yF)` and `(xT, yT)`. -/
def copyPortMidAdj {t : ℕ} : BinaryVertex t → BinaryVertex t → Bool
  | .x, .x => true
  | .x, .xF => true
  | .x, .xT => true
  | .xF, .x => true
  | .xF, .xT => true
  | .xT, .x => true
  | .xT, .xF => true
  | _, _ => false

/-- Adjacency between the left binary gadget and `CopyIntVertex t`. -/
def copyLeftIntAdj {t : ℕ} : BinaryVertex t → CopyIntVertex t → Bool
  | u, .mid v => copyPortMidAdj u v
  | .x, .a1 _ | .xF, .a1 _ => true
  | .x, .a2 _ | .xT, .a2 _ => true
  | _, _ => false

/-- Adjacency between the right binary gadget and `CopyIntVertex t`. -/
def copyRightIntAdj {t : ℕ} : BinaryVertex t → CopyIntVertex t → Bool
  | u, .mid v => copyPortMidAdj u v
  | .x, .a3 _ | .xF, .a3 _ => true
  | .x, .a4 _ | .xT, .a4 _ => true
  | _, _ => false

/-- Adjacency inside `CopyIntVertex t`. -/
def copyIntAdj {t : ℕ} : CopyIntVertex t → CopyIntVertex t → Bool
  | .mid u, .mid v => binaryAdj u v
  | .a1 i, .a1 j | .a2 i, .a2 j | .a3 i, .a3 j | .a4 i, .a4 j => i != j
  | .mid .x, .a1 _ | .mid .xT, .a1 _ | .a1 _, .mid .x | .a1 _, .mid .xT => true
  | .mid .x, .a2 _ | .mid .xF, .a2 _ | .a2 _, .mid .x | .a2 _, .mid .xF => true
  | .mid .x, .a3 _ | .mid .xT, .a3 _ | .a3 _, .mid .x | .a3 _, .mid .xT => true
  | .mid .x, .a4 _ | .mid .xF, .a4 _ | .a4 _, .mid .x | .a4 _, .mid .xF => true
  | _, _ => false

/-- Boolean adjacency specification for `copyGadgetGraph t`. -/
def copyAdjSpec {t : ℕ} : CopyGadgetVertex t → CopyGadgetVertex t → Bool
  | .inl u, .inl v => binaryAdj u v
  | .inr (.inl u), .inr (.inl v) => binaryAdj u v
  | .inl u, .inr (.inr v) => copyLeftIntAdj u v
  | .inr (.inr v), .inl u => copyLeftIntAdj u v
  | .inr (.inl u), .inr (.inr v) => copyRightIntAdj u v
  | .inr (.inr v), .inr (.inl u) => copyRightIntAdj u v
  | .inr (.inr u), .inr (.inr v) => copyIntAdj u v
  | _, _ => false

/-- The copy gadget digraph on `CopyGadgetVertex t`. -/
def copyGadgetGraph (t : ℕ) : Digraph (CopyGadgetVertex t) where
  Adj u v := copyAdjSpec u v = true

/-- Decidability of adjacency in `copyGadgetGraph t`. -/
instance instDecidableRelCopyGadgetGraphAdj (t : ℕ) : DecidableRel (copyGadgetGraph t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (copyAdjSpec u v = true))

/-- Definitional adjacency characterization of `copyGadgetGraph t`. -/
lemma copyGadgetGraph_adj_def {t : ℕ} (u v : CopyGadgetVertex t) :
    (copyGadgetGraph t).Adj u v = (copyAdjSpec u v = true) := rfl

/-- The copy gadget `copyGadgetGraph t` is loopless. -/
theorem copyGadgetGraph_isLoopless (t : ℕ) : (copyGadgetGraph t).IsLoopless := by
  intro v hv
  rcases v with v | v | v
  · cases v <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def] at hv
  · cases v <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def] at hv
  · cases v with
    | mid v =>
      cases v <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, binaryAdj_def] at hv
    | a1 _ | a2 _ | a3 _ | a4 _ =>
      simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hv

private lemma copyGadget_forbid_box {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 3 ≤ t) (ι : CopyGadgetVertex t → W) (hι : Function.Injective ι)
    (hmap : ∀ u v : CopyGadgetVertex t, (copyGadgetGraph t).Adj u v → G.Adj (ι u) (ι v))
    (hcf : (G.backedgeGraph lG).CliqueFree (t + 1))
    (p₁ p₂ q₁ q₂ : CopyGadgetVertex t) (ak : Fin (t - 3) → CopyGadgetVertex t)
    (hp₁₂ : p₁ ≠ p₂) (hq₁₂ : q₁ ≠ q₂)
    (hp₁q₁ : p₁ ≠ q₁) (hp₁q₂ : p₁ ≠ q₂) (hp₂q₁ : p₂ ≠ q₁) (hp₂q₂ : p₂ ≠ q₂)
    (hak_inj : Function.Injective ak)
    (hak_ne : ∀ j, p₁ ≠ ak j ∧ p₂ ≠ ak j ∧ q₁ ≠ ak j ∧ q₂ ≠ ak j)
    (hp : (G.backedgeGraph lG).Adj (ι p₁) (ι p₂))
    (hq : (G.backedgeGraph lG).Adj (ι q₁) (ι q₂))
    (hcross : ∀ a ∈ ({p₁, p₂} : Finset (CopyGadgetVertex t)),
      ∀ b ∈ ({q₁, q₂} : Finset (CopyGadgetVertex t)),
        (copyGadgetGraph t).Adj a b ∧ (copyGadgetGraph t).Adj b a)
    (hak_ports : ∀ j, ∀ a ∈ ({p₁, p₂, q₁, q₂} : Finset (CopyGadgetVertex t)),
      (copyGadgetGraph t).Adj a (ak j) ∧ (copyGadgetGraph t).Adj (ak j) a)
    (hak_self : ∀ i j, i ≠ j → (copyGadgetGraph t).Adj (ak i) (ak j)) : False := by
  classical
  let S : Finset (CopyGadgetVertex t) :=
    insert p₁ (insert p₂ (insert q₁ (insert q₂ (Finset.univ.image ak))))
  have h1 : p₁ ∉ insert p₂ (insert q₁ (insert q₂ (Finset.univ.image ak))) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨hp₁₂, hp₁q₁, hp₁q₂, fun j ↦ (hak_ne j).1.symm⟩
  have h2 : p₂ ∉ insert q₁ (insert q₂ (Finset.univ.image ak)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨hp₂q₁, hp₂q₂, fun j ↦ (hak_ne j).2.1.symm⟩
  have h3 : q₁ ∉ insert q₂ (Finset.univ.image ak) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨hq₁₂, fun j ↦ (hak_ne j).2.2.1.symm⟩
  have h4 : q₂ ∉ Finset.univ.image ak := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j ↦ (hak_ne j).2.2.2.symm
  have hcard : S.card = t + 1 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_image_of_injective _ hak_inj, Finset.card_univ, Fintype.card_fin]
    omega
  refine not_cliqueFree_of_image_isClique ι hι hcard (fun u hu v hv huv ↦ ?_) hcf
  have hport : ∀ a ∈ ({p₁, p₂, q₁, q₂} : Finset (CopyGadgetVertex t)),
      ∀ b ∈ ({p₁, p₂, q₁, q₂} : Finset (CopyGadgetVertex t)),
        a ≠ b → (G.backedgeGraph lG).Adj (ι a) (ι b) := by
    intro a ha b hb hab
    have hpa : a ∈ ({p₁, p₂} : Finset _) ∨ a ∈ ({q₁, q₂} : Finset _) := by
      simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using ha
    have hpb : b ∈ ({p₁, p₂} : Finset _) ∨ b ∈ ({q₁, q₂} : Finset _) := by
      simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hb
    rcases hpa with ha' | ha' <;> rcases hpb with hb' | hb'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        first | exact (hab rfl).elim | exact hp | exact hp.symm
    · exact backedgeGraph_adj_of_symm_map ι hι hmap hab
        (hcross a ha' b hb').1 (hcross a ha' b hb').2
    · exact (backedgeGraph_adj_of_symm_map ι hι hmap hab.symm
        (hcross b hb' a ha').1 (hcross b hb' a ha').2).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        first | exact (hab rfl).elim | exact hq | exact hq.symm
  have hsplit : ∀ w ∈ S,
      w ∈ ({p₁, p₂, q₁, q₂} : Finset (CopyGadgetVertex t)) ∨ ∃ k, ak k = w := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
    simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hw
  rcases hsplit u hu with hu4 | ⟨i, rfl⟩ <;> rcases hsplit v hv with hv4 | ⟨j, rfl⟩
  · exact hport u hu4 v hv4 huv
  · exact backedgeGraph_adj_of_symm_map ι hι hmap huv
      (hak_ports j u hu4).1 (hak_ports j u hu4).2
  · exact (backedgeGraph_adj_of_symm_map ι hι hmap huv.symm
      (hak_ports i v hv4).1 (hak_ports i v hv4).2).symm
  · have hij : i ≠ j := fun h ↦ huv (congrArg ak h)
    exact backedgeGraph_adj_of_symm_map ι hι hmap huv (hak_self i j hij) (hak_self j i hij.symm)

/-- Embedded order-soundness of the copy gadget (`3 ≤ t`): arbitrary extra edges between
`Set.range ι₁` and `Set.range ι₂` are permitted. -/
theorem copyGadget_embedded_sound_lt {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 3 ≤ t) (ι₁ ι₂ : BinaryVertex t → W) (ιₘ : CopyIntVertex t → W)
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂) (hιₘ : Function.Injective ιₘ)
    (hd₁₂ : Disjoint (Set.range ι₁) (Set.range ι₂))
    (hd₁ₘ : Disjoint (Set.range ι₁) (Set.range ιₘ))
    (hd₂ₘ : Disjoint (Set.range ι₂) (Set.range ιₘ))
    (hmap : ∀ u v : CopyGadgetVertex t, (copyGadgetGraph t).Adj u v →
      G.Adj (copyGadgetMap ι₁ ι₂ ιₘ u) (copyGadgetMap ι₁ ι₂ ιₘ v))
    (hcf : (G.backedgeGraph lG).CliqueFree (t + 1)) :
    (lG.lt (ι₁ .x) (ι₁ .xF) ↔ lG.lt (ι₂ .x) (ι₂ .xF)) ∧
      (lG.lt (ι₁ .xT) (ι₁ .x) ↔ lG.lt (ι₂ .xT) (ι₂ .x)) := by
  let ι := copyGadgetMap ι₁ ι₂ ιₘ
  have hι : Function.Injective ι := copyGadgetMap_injective hι₁ hι₂ hιₘ hd₁₂ hd₁ₘ hd₂ₘ
  have hbg₁ := binaryGadget_embedded_sound (by omega : 2 ≤ t) ι₁ hι₁
    (fun u v h ↦ hmap (.inl u) (.inl v) h) hcf
  have hbg₂ := binaryGadget_embedded_sound (by omega : 2 ≤ t) ι₂ hι₂
    (fun u v h ↦ hmap (.inr (.inl u)) (.inr (.inl v)) h) hcf
  have hbgₘ := binaryGadget_embedded_sound (by omega : 2 ≤ t) (ιₘ ∘ .mid)
    (hιₘ.comp fun _ _ h ↦ CopyIntVertex.mid.inj h)
    (fun u v h ↦ hmap (.inr (.inr (.mid u))) (.inr (.inr (.mid v))) h) hcf
  have ha1 : ¬ (lG.lt (ι₁ .xF) (ι₁ .x) ∧ lG.lt (ιₘ (.mid .x)) (ιₘ (.mid .xT))) := by
    rintro ⟨h1, h2⟩
    refine copyGadget_forbid_box ht ι hι hmap hcf (.inl .x) (.inl .xF) (.inr (.inr (.mid .x)))
      (.inr (.inr (.mid .xT))) (fun j ↦ .inr (.inr (.a1 j)))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ _ h ↦ by cases h; rfl) (fun j ↦ by simp)
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def])
        (show lG.lt (ι (.inl .xF)) (ι (.inl .x)) from h1))
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, binaryAdj_def])
        (show lG.lt (ι (.inr (.inr (.mid .x)))) (ι (.inr (.inr (.mid .xT)))) from h2)).symm
      (fun a ha b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj, copyPortMidAdj])
      (fun j a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj, copyIntAdj])
      (fun i j hij ↦ by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, hij])
  have ha2 : ¬ (lG.lt (ι₁ .x) (ι₁ .xT) ∧ lG.lt (ιₘ (.mid .xF)) (ιₘ (.mid .x))) := by
    rintro ⟨h1, h2⟩
    refine copyGadget_forbid_box ht ι hι hmap hcf (.inl .x) (.inl .xT) (.inr (.inr (.mid .x)))
      (.inr (.inr (.mid .xF))) (fun j ↦ .inr (.inr (.a2 j)))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ _ h ↦ by cases h; rfl) (fun j ↦ by simp)
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def])
        (show lG.lt (ι (.inl .x)) (ι (.inl .xT)) from h1)).symm
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, binaryAdj_def])
        (show lG.lt (ι (.inr (.inr (.mid .xF)))) (ι (.inr (.inr (.mid .x)))) from h2))
      (fun a ha b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj, copyPortMidAdj])
      (fun j a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj, copyIntAdj])
      (fun i j hij ↦ by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, hij])
  have ha3 : ¬ (lG.lt (ι₂ .xF) (ι₂ .x) ∧ lG.lt (ιₘ (.mid .x)) (ιₘ (.mid .xT))) := by
    rintro ⟨h1, h2⟩
    refine copyGadget_forbid_box ht ι hι hmap hcf (.inr (.inl .x)) (.inr (.inl .xF))
      (.inr (.inr (.mid .x))) (.inr (.inr (.mid .xT))) (fun j ↦ .inr (.inr (.a3 j)))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ _ h ↦ by cases h; rfl) (fun j ↦ by simp)
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def])
        (show lG.lt (ι (.inr (.inl .xF))) (ι (.inr (.inl .x))) from h1))
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, binaryAdj_def])
        (show lG.lt (ι (.inr (.inr (.mid .x)))) (ι (.inr (.inr (.mid .xT)))) from h2)).symm
      (fun a ha b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj, copyPortMidAdj])
      (fun j a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj, copyIntAdj])
      (fun i j hij ↦ by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, hij])
  have ha4 : ¬ (lG.lt (ι₂ .x) (ι₂ .xT) ∧ lG.lt (ιₘ (.mid .xF)) (ιₘ (.mid .x))) := by
    rintro ⟨h1, h2⟩
    refine copyGadget_forbid_box ht ι hι hmap hcf (.inr (.inl .x)) (.inr (.inl .xT))
      (.inr (.inr (.mid .x))) (.inr (.inr (.mid .xF))) (fun j ↦ .inr (.inr (.a4 j)))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ _ h ↦ by cases h; rfl) (fun j ↦ by simp)
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def])
        (show lG.lt (ι (.inr (.inl .x))) (ι (.inr (.inl .xT))) from h1)).symm
      (backedgeGraph_adj_of_arc_lt ι hmap
        (by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, binaryAdj_def])
        (show lG.lt (ι (.inr (.inr (.mid .xF)))) (ι (.inr (.inr (.mid .x)))) from h2))
      (fun a ha b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj, copyPortMidAdj])
      (fun j a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj, copyIntAdj])
      (fun i j hij ↦ by simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj, hij])
  rcases hbg₁.2.2.2 with ⟨h1F, h1Tn⟩ | ⟨h1T, h1Fn⟩ <;>
    rcases hbgₘ.2.2.2 with ⟨hmF, hmTn⟩ | ⟨hmT, hmFn⟩ <;>
    rcases hbg₂.2.2.2 with ⟨h2F, h2Tn⟩ | ⟨h2T, h2Fn⟩
  · exact ⟨⟨fun _ ↦ h2F, fun _ ↦ h1F⟩, ⟨fun h ↦ (h1Tn h).elim, fun h ↦ (h2Tn h).elim⟩⟩
  · exact (ha3 ⟨@lt_trans W lG.toPreorder _ _ _ hbg₂.2.2.1 h2T,
      @lt_trans W lG.toPreorder _ _ _ hmF hbgₘ.2.2.1⟩).elim
  · exact (ha2 ⟨@lt_trans W lG.toPreorder _ _ _ h1F hbg₁.2.2.1,
      @lt_trans W lG.toPreorder _ _ _ hbgₘ.2.2.1 hmT⟩).elim
  · exact (ha2 ⟨@lt_trans W lG.toPreorder _ _ _ h1F hbg₁.2.2.1,
      @lt_trans W lG.toPreorder _ _ _ hbgₘ.2.2.1 hmT⟩).elim
  · exact (ha1 ⟨@lt_trans W lG.toPreorder _ _ _ hbg₁.2.2.1 h1T,
      @lt_trans W lG.toPreorder _ _ _ hmF hbgₘ.2.2.1⟩).elim
  · exact (ha1 ⟨@lt_trans W lG.toPreorder _ _ _ hbg₁.2.2.1 h1T,
      @lt_trans W lG.toPreorder _ _ _ hmF hbgₘ.2.2.1⟩).elim
  · exact (ha4 ⟨@lt_trans W lG.toPreorder _ _ _ h2F hbg₂.2.2.1,
      @lt_trans W lG.toPreorder _ _ _ hbgₘ.2.2.1 hmT⟩).elim
  · exact ⟨⟨fun h ↦ (h1Fn h).elim, fun h ↦ (h2Fn h).elim⟩, ⟨fun _ ↦ h2T, fun _ ↦ h1T⟩⟩

private lemma binary_lt_port_iff {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 2 ≤ t) (ι : BinaryVertex t → W) (hι : Function.Injective ι)
    (hmap : ∀ u v : BinaryVertex t, (binaryGadget t).Adj u v → G.Adj (ι u) (ι v))
    (hcf : (G.backedgeGraph lG).CliqueFree (t + 1)) :
    (lG.lt (ι .xF) (ι .x) ↔ lG.lt (ι .xT) (ι .x)) ∧
      (lG.lt (ι .x) (ι .xT) ↔ lG.lt (ι .x) (ι .xF)) := by
  obtain ⟨_, _, hft, hxor⟩ := binaryGadget_embedded_sound ht ι hι hmap hcf
  constructor
  · constructor
    · intro hfx
      rcases hxor with ⟨hxf, _⟩ | ⟨htx, _⟩
      · exact (@lt_asymm W lG.toPreorder _ _ hxf hfx).elim
      · exact htx
    · intro htx
      exact @lt_trans W lG.toPreorder _ _ _ hft htx
  · constructor
    · intro hxt
      rcases hxor with ⟨hxf, _⟩ | ⟨htx, _⟩
      · exact hxf
      · exact (@lt_asymm W lG.toPreorder _ _ htx hxt).elim
    · intro hxf
      exact @lt_trans W lG.toPreorder _ _ _ hxf hft

/-- Embedded soundness of the copy gadget (`3 ≤ t`): when the missing outer port back-arcs are
absent in `G`, `G.backedgeGraph lG` propagates the port backedges `{x, xF}` and `{x, xT}`
between `ι₁` and `ι₂`. -/
theorem copyGadget_embedded_sound {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 3 ≤ t) (ι₁ ι₂ : BinaryVertex t → W) (ιₘ : CopyIntVertex t → W)
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂) (hιₘ : Function.Injective ιₘ)
    (hd₁₂ : Disjoint (Set.range ι₁) (Set.range ι₂))
    (hd₁ₘ : Disjoint (Set.range ι₁) (Set.range ιₘ))
    (hd₂ₘ : Disjoint (Set.range ι₂) (Set.range ιₘ))
    (hmap : ∀ u v : CopyGadgetVertex t, (copyGadgetGraph t).Adj u v →
      G.Adj (copyGadgetMap ι₁ ι₂ ιₘ u) (copyGadgetMap ι₁ ι₂ ιₘ v))
    (hno₁F : ¬ G.Adj (ι₁ .xF) (ι₁ .x)) (hno₁T : ¬ G.Adj (ι₁ .x) (ι₁ .xT))
    (hno₂F : ¬ G.Adj (ι₂ .xF) (ι₂ .x)) (hno₂T : ¬ G.Adj (ι₂ .x) (ι₂ .xT))
    (hcf : (G.backedgeGraph lG).CliqueFree (t + 1)) :
    ((G.backedgeGraph lG).Adj (ι₁ .x) (ι₁ .xF) ↔
        (G.backedgeGraph lG).Adj (ι₂ .x) (ι₂ .xF)) ∧
      ((G.backedgeGraph lG).Adj (ι₁ .x) (ι₁ .xT) ↔
        (G.backedgeGraph lG).Adj (ι₂ .x) (ι₂ .xT)) := by
  have hp₁ := binary_lt_port_iff (by omega : 2 ≤ t) ι₁ hι₁
    (fun u v h ↦ hmap (.inl u) (.inl v) h) hcf
  have hp₂ := binary_lt_port_iff (by omega : 2 ≤ t) ι₂ hι₂
    (fun u v h ↦ hmap (.inr (.inl u)) (.inr (.inl v)) h) hcf
  have hlt := copyGadget_embedded_sound_lt ht ι₁ ι₂ ιₘ hι₁ hι₂ hιₘ hd₁₂ hd₁ₘ hd₂ₘ hmap hcf
  have hadjF : ∀ (a : BinaryVertex t → CopyGadgetVertex t) (f : BinaryVertex t → W),
      (∀ u, copyGadgetMap ι₁ ι₂ ιₘ (a u) = f u) →
      (copyGadgetGraph t).Adj (a .x) (a .xF) → ¬ G.Adj (f .xF) (f .x) →
      ((G.backedgeGraph lG).Adj (f .x) (f .xF) ↔ lG.lt (f .xF) (f .x)) := by
    intro a f hf harc hno
    rw [Digraph.backedgeGraph_adj]
    exact ⟨fun h ↦ h.elim (fun h' ↦ (hno h'.2).elim) And.left,
      fun h ↦ .inr ⟨h, by simpa [hf] using hmap (a .x) (a .xF) harc⟩⟩
  have hadjT : ∀ (a : BinaryVertex t → CopyGadgetVertex t) (f : BinaryVertex t → W),
      (∀ u, copyGadgetMap ι₁ ι₂ ιₘ (a u) = f u) →
      (copyGadgetGraph t).Adj (a .xT) (a .x) → ¬ G.Adj (f .x) (f .xT) →
      ((G.backedgeGraph lG).Adj (f .x) (f .xT) ↔ lG.lt (f .x) (f .xT)) := by
    intro a f hf harc hno
    rw [Digraph.backedgeGraph_adj]
    exact ⟨fun h ↦ h.elim And.left (fun h' ↦ (hno h'.2).elim),
      fun h ↦ .inl ⟨h, by simpa [hf] using hmap (a .xT) (a .x) harc⟩⟩
  have h1F := hadjF .inl ι₁ (fun _ ↦ rfl)
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def]) hno₁F
  have h2F := hadjF (.inr ∘ .inl) ι₂ (fun _ ↦ rfl)
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def]) hno₂F
  have h1T := hadjT .inl ι₁ (fun _ ↦ rfl)
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def]) hno₁T
  have h2T := hadjT (.inr ∘ .inl) ι₂ (fun _ ↦ rfl)
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def]) hno₂T
  exact ⟨h1F.trans (hp₁.1.trans (hlt.2.trans (hp₂.1.symm.trans h2F.symm))),
    h1T.trans (hp₁.2.trans (hlt.1.trans (hp₂.2.symm.trans h2T.symm)))⟩

/-- Soundness of the standalone copy gadget (`3 ≤ t`): any linear order `l` whose backedge
graph `(copyGadgetGraph t).backedgeGraph l` is `(t + 1)`-clique-free equates the port backedges
of the left and right binary gadgets. -/
theorem claim_copy_gadget {t : ℕ} (ht : 3 ≤ t) (l : LinearOrder (CopyGadgetVertex t))
    (hcf : ((copyGadgetGraph t).backedgeGraph l).CliqueFree (t + 1)) :
    (((copyGadgetGraph t).backedgeGraph l).Adj (.inl .x) (.inl .xF) ↔
        ((copyGadgetGraph t).backedgeGraph l).Adj (.inr (.inl .x)) (.inr (.inl .xF))) ∧
      (((copyGadgetGraph t).backedgeGraph l).Adj (.inl .x) (.inl .xT) ↔
        ((copyGadgetGraph t).backedgeGraph l).Adj (.inr (.inl .x)) (.inr (.inl .xT))) := by
  refine copyGadget_embedded_sound ht .inl (.inr ∘ .inl) (.inr ∘ .inr)
    Sum.inl_injective (Sum.inr_injective.comp Sum.inl_injective)
    (Sum.inr_injective.comp Sum.inr_injective) ?_ ?_ ?_ ?_
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def])
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def])
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def])
    (by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def]) hcf
  · rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h
  · rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h
  · rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h
  · intro u v huv
    rcases u with u | u | u <;> rcases v with v | v | v <;> exact huv

/-- Rank map `CopyIntVertex t → ℕ` extending `binaryOrderRank t ν` on `mid` and placing `a1`–`a4`
arbitrarily afterwards. -/
def copyIntOrderRank (t : ℕ) (ν : Bool) : CopyIntVertex t → ℕ
  | .mid v => binaryOrderRank t ν v
  | .a1 i => 4 + (t - 2) + (t - 1) + (t - 1) + i.1
  | .a2 i => 4 + (t - 2) + (t - 1) + (t - 1) + (t - 3) + i.1
  | .a3 i => 4 + (t - 2) + (t - 1) + (t - 1) + 2 * (t - 3) + i.1
  | .a4 i => 4 + (t - 2) + (t - 1) + (t - 1) + 3 * (t - 3) + i.1

/-- Injectivity of `copyIntOrderRank t ν`. -/
lemma copyIntOrderRank_injective (t : ℕ) (ν : Bool) :
    Function.Injective (copyIntOrderRank t ν) := by
  intro u v huv
  cases u with
  | mid u =>
    have := binaryOrderRank_lt_bound t ν u
    cases v with
    | mid v => exact congrArg CopyIntVertex.mid (binaryOrderRank_injective t ν huv)
    | a1 _ | a2 _ | a3 _ | a4 _ => simp [copyIntOrderRank] at huv; omega
  | a1 i | a2 i | a3 i | a4 i =>
    cases v with
    | mid v => have := binaryOrderRank_lt_bound t ν v; simp [copyIntOrderRank] at huv; omega
    | a1 j | a2 j | a3 j | a4 j =>
      simp [copyIntOrderRank] at huv
      first | exact congrArg _ (Fin.ext (by omega)) | omega

/-- Completeness linear order `copyIntOrder t ν` on `CopyIntVertex t`, agreeing with
`binaryGadgetOrder t ν` on `.mid`. -/
@[instance_reducible]
def copyIntOrder (t : ℕ) (ν : Bool) : LinearOrder (CopyIntVertex t) :=
  linearOrderOfRank (copyIntOrderRank t ν) (copyIntOrderRank_injective t ν)

/-- Strict-order characterization of `copyIntOrder t ν`. -/
lemma copyIntOrder_lt_iff (t : ℕ) (ν : Bool) (u v : CopyIntVertex t) :
    (copyIntOrder t ν).lt u v ↔ copyIntOrderRank t ν u < copyIntOrderRank t ν v := .rfl

@[simp] theorem copyIntOrder_lt_mid_iff (t : ℕ) (ν : Bool) (u v : BinaryVertex t) :
    (copyIntOrder t ν).lt (.mid u) (.mid v) ↔ (binaryGadgetOrder t ν).lt u v := .rfl

private lemma embedded_not_adj_ports {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ν : Bool) (ι : BinaryVertex t → W)
    (hadj : ∀ u v : BinaryVertex t, G.Adj (ι u) (ι v) ↔ (binaryGadget t).Adj u v)
    (hord : ∀ u v : BinaryVertex t, (binaryGadgetOrder t ν).lt u v → lG.lt (ι u) (ι v)) :
    (ν = true → ¬ (G.backedgeGraph lG).Adj (ι .x) (ι .xF)) ∧
      (ν = false → ¬ (G.backedgeGraph lG).Adj (ι .x) (ι .xT)) := by
  constructor
  · rintro rfl h
    rw [Digraph.backedgeGraph_adj] at h
    rcases h with ⟨hlt, h21⟩ | ⟨hlt, _⟩
    · have hbad : (binaryGadget t).Adj .xF .x := (hadj .xF .x).mp h21
      simp [binaryGadget_adj_def, binaryAdj_def] at hbad
    · exact @lt_asymm W lG.toPreorder _ _ hlt
        (hord .x .xF (by simp [binaryGadgetOrder_lt_iff, binaryOrderRank_def]))
  · rintro rfl h
    rw [Digraph.backedgeGraph_adj] at h
    rcases h with ⟨hlt, _⟩ | ⟨hlt, h12⟩
    · exact @lt_asymm W lG.toPreorder _ _ hlt
        (hord .xT .x (by simp [binaryGadgetOrder_lt_iff, binaryOrderRank_def]))
    · have hbad : (binaryGadget t).Adj .x .xT := (hadj .x .xT).mp h12
      simp [binaryGadget_adj_def, binaryAdj_def] at hbad

private lemma copyInt_ak_not_mem_clique {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 3 ≤ t) {S : Finset W} (hS : (G.backedgeGraph lG).IsNClique (t + 1) S)
    (p₁ p₂ q₁ q₂ : W) (ak : Fin (t - 3) → W) (i : Fin (t - 3))
    (hnot : ¬ (G.backedgeGraph lG).Adj p₁ p₂ ∨ ¬ (G.backedgeGraph lG).Adj q₁ q₂)
    (hnb : ∀ z ∈ S, (G.backedgeGraph lG).Adj (ak i) z →
      z = p₁ ∨ z = p₂ ∨ z = q₁ ∨ z = q₂ ∨ z ∈ Set.range ak) :
    ak i ∉ S := by
  classical
  intro hiS
  have hall : ∀ z ∈ S, z = p₁ ∨ z = p₂ ∨ z = q₁ ∨ z = q₂ ∨ z ∈ Set.range ak := fun z hz ↦ by
    rcases eq_or_ne z (ak i) with rfl | hne
    · exact .inr (.inr (.inr (.inr ⟨i, rfl⟩)))
    · exact hnb z hz (hS.isClique hiS hz hne.symm)
  have hdrop : ∀ a₁ a₂ b₁ b₂ : W, ¬ (G.backedgeGraph lG).Adj a₁ a₂ →
      (∀ z ∈ S, z = a₁ ∨ z = a₂ ∨ b₁ = z ∨ z = b₂ ∨ z ∈ Set.range ak) → False := by
    intro a₁ a₂ b₁ b₂ hno ha
    have hthree : ∀ c : W, S ⊆ insert c (insert b₁ (insert b₂ (Finset.univ.image ak))) →
        False := fun c hsub ↦ by
      have h1 := Finset.card_le_card hsub
      have c1 := Finset.card_insert_le c (insert b₁ (insert b₂ (Finset.univ.image ak)))
      have c2 := Finset.card_insert_le b₁ (insert b₂ (Finset.univ.image ak))
      have c3 := Finset.card_insert_le b₂ (Finset.univ.image ak)
      have c4 : (Finset.univ.image ak).card ≤ t - 3 := (Finset.card_image_le).trans (by simp)
      rw [hS.card_eq] at h1
      omega
    by_cases ha1 : a₁ ∈ S
    · refine hthree a₁ fun z hz ↦ ?_
      rcases ha z hz with h | h | h | h | ⟨j, h⟩
      · simp [h]
      · by_cases heq : a₁ = a₂
        · simp [h, ← heq]
        · exact (hno (hS.isClique ha1 (h ▸ hz) heq)).elim
      · simp [← h]
      · simp [h]
      · simp [← h]
    · refine hthree a₂ fun z hz ↦ ?_
      rcases ha z hz with h | h | h | h | ⟨j, h⟩
      · exact (ha1 (h ▸ hz)).elim
      · simp [h]
      · simp [← h]
      · simp [h]
      · simp [← h]
  rcases hnot with hp | hq
  · refine hdrop p₁ p₂ q₁ q₂ hp fun z hz ↦ ?_
    rcases hall z hz with h | h | h | h | h <;> simp [h]
  · refine hdrop q₁ q₂ p₁ p₂ hq fun z hz ↦ ?_
    rcases hall z hz with h | h | h | h | h <;> simp [h]

private lemma copyInt_ak_mem_range_of_spec {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 3 ≤ t) (ι₁ ι₂ : BinaryVertex t → W) (ιₘ : CopyIntVertex t → W)
    (hadjₘ : ∀ u v : CopyIntVertex t,
      G.Adj (ιₘ u) (ιₘ v) ↔ (copyGadgetGraph t).Adj (.inr (.inr u)) (.inr (.inr v)))
    (hadj₁ₘ : ∀ (a : BinaryVertex t) (b : CopyIntVertex t),
      (G.Adj (ι₁ a) (ιₘ b) ↔ (copyGadgetGraph t).Adj (.inl a) (.inr (.inr b))) ∧
      (G.Adj (ιₘ b) (ι₁ a) ↔ (copyGadgetGraph t).Adj (.inr (.inr b)) (.inl a)))
    (hadj₂ₘ : ∀ (a : BinaryVertex t) (b : CopyIntVertex t),
      (G.Adj (ι₂ a) (ιₘ b) ↔ (copyGadgetGraph t).Adj (.inr (.inl a)) (.inr (.inr b))) ∧
      (G.Adj (ιₘ b) (ι₂ a) ↔ (copyGadgetGraph t).Adj (.inr (.inr b)) (.inr (.inl a))))
    (hclosed : ∀ u : CopyIntVertex t, u.IsStrictInternal → ∀ z : W,
      (G.Adj (ιₘ u) z ∨ G.Adj z (ιₘ u)) → z ∈ Set.range ι₁ ∪ Set.range ι₂ ∪ Set.range ιₘ)
    {S : Finset W} (hS : (G.backedgeGraph lG).IsNClique (t + 1) S)
    (ak : Fin (t - 3) → CopyIntVertex t) (hak_int : ∀ j, (ak j).IsStrictInternal)
    (p₁ p₂ q₁ q₂ : CopyGadgetVertex t)
    (hnot : ¬ (G.backedgeGraph lG).Adj (copyGadgetMap ι₁ ι₂ ιₘ p₁) (copyGadgetMap ι₁ ι₂ ιₘ p₂) ∨
      ¬ (G.backedgeGraph lG).Adj (copyGadgetMap ι₁ ι₂ ιₘ q₁) (copyGadgetMap ι₁ ι₂ ιₘ q₂))
    (hak_spec : ∀ i (w : CopyGadgetVertex t),
      ((copyGadgetGraph t).Adj (.inr (.inr (ak i))) w ∨
        (copyGadgetGraph t).Adj w (.inr (.inr (ak i)))) →
      w = p₁ ∨ w = p₂ ∨ w = q₁ ∨ w = q₂ ∨ ∃ j, w = .inr (.inr (ak j)))
    (i : Fin (t - 3)) : ιₘ (ak i) ∉ S := by
  refine copyInt_ak_not_mem_clique ht hS (copyGadgetMap ι₁ ι₂ ιₘ p₁) (copyGadgetMap ι₁ ι₂ ιₘ p₂)
    (copyGadgetMap ι₁ ι₂ ιₘ q₁) (copyGadgetMap ι₁ ι₂ ιₘ q₂) (fun j ↦ ιₘ (ak j)) i hnot ?_
  intro z _ hbz
  rw [Digraph.backedgeGraph_adj] at hbz
  have hGz : G.Adj (ιₘ (ak i)) z ∨ G.Adj z (ιₘ (ak i)) :=
    hbz.elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.2)
  have hcw : ∀ w : CopyGadgetVertex t, z = copyGadgetMap ι₁ ι₂ ιₘ w →
      ((copyGadgetGraph t).Adj (.inr (.inr (ak i))) w ∨
        (copyGadgetGraph t).Adj w (.inr (.inr (ak i)))) →
      z = copyGadgetMap ι₁ ι₂ ιₘ p₁ ∨ z = copyGadgetMap ι₁ ι₂ ιₘ p₂ ∨
        z = copyGadgetMap ι₁ ι₂ ιₘ q₁ ∨ z = copyGadgetMap ι₁ ι₂ ιₘ q₂ ∨
        z ∈ Set.range (fun j ↦ ιₘ (ak j)) := fun w hz hw ↦ by
    rcases hak_spec i w hw with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ <;> simp [hz, copyGadgetMap]
  rcases hclosed (ak i) (hak_int i) z hGz with (⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩
  · exact hcw (.inl b) rfl (hGz.elim (fun h ↦ .inl ((hadj₁ₘ b (ak i)).2.mp h))
      (fun h ↦ .inr ((hadj₁ₘ b (ak i)).1.mp h)))
  · exact hcw (.inr (.inl b)) rfl (hGz.elim (fun h ↦ .inl ((hadj₂ₘ b (ak i)).2.mp h))
      (fun h ↦ .inr ((hadj₂ₘ b (ak i)).1.mp h)))
  · exact hcw (.inr (.inr b)) rfl (hGz.elim (fun h ↦ .inl ((hadjₘ (ak i) b).mp h))
      (fun h ↦ .inr ((hadjₘ b (ak i)).mp h)))

/-- Supergraph-safe strict-internal exclusion for the copy gadget (`3 ≤ t`): even with arbitrary
extra edges between `Set.range ι₁` and `Set.range ι₂`, no `(t + 1)`-clique of `G.backedgeGraph lG`
can contain `ιₘ u` for any `u.IsStrictInternal`. -/
theorem copyInt_strictInternal_not_mem_clique {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 3 ≤ t) (ν : Bool) (ι₁ ι₂ : BinaryVertex t → W) (ιₘ : CopyIntVertex t → W)
    (_hι₁ : Function.Injective ι₁) (_hι₂ : Function.Injective ι₂) (hιₘ : Function.Injective ιₘ)
    (_hd₁₂ : Disjoint (Set.range ι₁) (Set.range ι₂))
    (_hd₁ₘ : Disjoint (Set.range ι₁) (Set.range ιₘ))
    (_hd₂ₘ : Disjoint (Set.range ι₂) (Set.range ιₘ))
    (hadj₁ : ∀ a b : BinaryVertex t, G.Adj (ι₁ a) (ι₁ b) ↔ (binaryGadget t).Adj a b)
    (hadj₂ : ∀ a b : BinaryVertex t, G.Adj (ι₂ a) (ι₂ b) ↔ (binaryGadget t).Adj a b)
    (hadjₘ : ∀ u v : CopyIntVertex t,
      G.Adj (ιₘ u) (ιₘ v) ↔ (copyGadgetGraph t).Adj (.inr (.inr u)) (.inr (.inr v)))
    (hadj₁ₘ : ∀ (a : BinaryVertex t) (b : CopyIntVertex t),
      (G.Adj (ι₁ a) (ιₘ b) ↔ (copyGadgetGraph t).Adj (.inl a) (.inr (.inr b))) ∧
      (G.Adj (ιₘ b) (ι₁ a) ↔ (copyGadgetGraph t).Adj (.inr (.inr b)) (.inl a)))
    (hadj₂ₘ : ∀ (a : BinaryVertex t) (b : CopyIntVertex t),
      (G.Adj (ι₂ a) (ιₘ b) ↔ (copyGadgetGraph t).Adj (.inr (.inl a)) (.inr (.inr b))) ∧
      (G.Adj (ιₘ b) (ι₂ a) ↔ (copyGadgetGraph t).Adj (.inr (.inr b)) (.inr (.inl a))))
    (hord₁ : ∀ u v : BinaryVertex t, (binaryGadgetOrder t ν).lt u v → lG.lt (ι₁ u) (ι₁ v))
    (hord₂ : ∀ u v : BinaryVertex t, (binaryGadgetOrder t ν).lt u v → lG.lt (ι₂ u) (ι₂ v))
    (hordₘ : ∀ u v : CopyIntVertex t, (copyIntOrder t ν).lt u v → lG.lt (ιₘ u) (ιₘ v))
    (hclosed : ∀ u : CopyIntVertex t, u.IsStrictInternal → ∀ z : W,
      (G.Adj (ιₘ u) z ∨ G.Adj z (ιₘ u)) → z ∈ Set.range ι₁ ∪ Set.range ι₂ ∪ Set.range ιₘ)
    {S : Finset W} (hS : (G.backedgeGraph lG).IsNClique (t + 1) S)
    {u : CopyIntVertex t} (hu : u.IsStrictInternal) : ιₘ u ∉ S := by
  have h1p := embedded_not_adj_ports ν ι₁ hadj₁ hord₁
  have h2p := embedded_not_adj_ports ν ι₂ hadj₂ hord₂
  have hmp := embedded_not_adj_ports ν (ιₘ ∘ .mid)
    (fun a b ↦ hadjₘ (.mid a) (.mid b)) (fun a b h ↦ hordₘ (.mid a) (.mid b) h)
  have hak := copyInt_ak_mem_range_of_spec ht ι₁ ι₂ ιₘ hadjₘ hadj₁ₘ hadj₂ₘ hclosed hS
  cases u with
  | mid v =>
    refine binaryGadget_internal_not_mem_clique (by omega : 2 ≤ t) ν (ιₘ ∘ .mid)
      (hιₘ.comp fun _ _ h ↦ CopyIntVertex.mid.inj h)
      (fun a b ↦ hadjₘ (.mid a) (.mid b)) (fun a b h ↦ hordₘ (.mid a) (.mid b) h) ?_ hS hu
    intro a ha z hGz
    have hno_mid : ∀ b : BinaryVertex t, copyPortMidAdj b a = true → False := fun b hb ↦ by
      cases a with
      | x | xF | xT => exact ha
      | w | aPrime _ | aF _ | aT _ => cases b <;> simp [copyPortMidAdj] at hb
    rcases hclosed (.mid a) ha z hGz with (⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩
    · exfalso; rcases hGz with h | h
      · exact hno_mid b ((hadj₁ₘ b (.mid a)).2.mp h)
      · exact hno_mid b ((hadj₁ₘ b (.mid a)).1.mp h)
    · exfalso; rcases hGz with h | h
      · exact hno_mid b ((hadj₂ₘ b (.mid a)).2.mp h)
      · exact hno_mid b ((hadj₂ₘ b (.mid a)).1.mp h)
    · cases b with
      | mid c => exact ⟨c, rfl⟩
      | a1 _ | a2 _ | a3 _ | a4 _ =>
        exfalso
        rcases hGz with h | h <;> dsimp only [Function.comp_apply] at h <;> rw [hadjₘ] at h <;>
          cases a <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at ha h
  | a1 i =>
    refine hak CopyIntVertex.a1 (fun _ ↦ trivial) (.inl .x) (.inl .xF)
      (.inr (.inr (.mid .x))) (.inr (.inr (.mid .xT)))
      (by cases ν with | false => exact .inr (hmp.2 rfl) | true => exact .inl (h1p.1 rfl))
      (fun _ b hb ↦ by
        rcases b with b | b | b
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj] at hb <;>
            first | exact .inl rfl | exact .inr (.inl rfl)
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj] at hb
        · rcases b with b | j | j | j | j
          · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb <;>
              first | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr ⟨j, rfl⟩)))
          all_goals simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb) i
  | a2 i =>
    refine hak CopyIntVertex.a2 (fun _ ↦ trivial) (.inl .x) (.inl .xT)
      (.inr (.inr (.mid .x))) (.inr (.inr (.mid .xF)))
      (by cases ν with | false => exact .inl (h1p.2 rfl) | true => exact .inr (hmp.1 rfl))
      (fun _ b hb ↦ by
        rcases b with b | b | b
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj] at hb <;>
            first | exact .inl rfl | exact .inr (.inl rfl)
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj] at hb
        · rcases b with b | j | j | j | j
          · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb <;>
              first | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl)))
          · simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb
          · exact .inr (.inr (.inr (.inr ⟨j, rfl⟩)))
          all_goals simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb) i
  | a3 i =>
    refine hak CopyIntVertex.a3 (fun _ ↦ trivial) (.inr (.inl .x)) (.inr (.inl .xF))
      (.inr (.inr (.mid .x))) (.inr (.inr (.mid .xT)))
      (by cases ν with | false => exact .inr (hmp.2 rfl) | true => exact .inl (h2p.1 rfl))
      (fun _ b hb ↦ by
        rcases b with b | b | b
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj] at hb
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj] at hb <;>
            first | exact .inl rfl | exact .inr (.inl rfl)
        · rcases b with b | j | j | j | j
          · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb <;>
              first | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl)))
          all_goals simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb
          · exact .inr (.inr (.inr (.inr ⟨j, rfl⟩)))) i
  | a4 i =>
    refine hak CopyIntVertex.a4 (fun _ ↦ trivial) (.inr (.inl .x)) (.inr (.inl .xT))
      (.inr (.inr (.mid .x))) (.inr (.inr (.mid .xF)))
      (by cases ν with | false => exact .inl (h2p.2 rfl) | true => exact .inr (hmp.1 rfl))
      (fun _ b hb ↦ by
        rcases b with b | b | b
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyLeftIntAdj] at hb
        · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyRightIntAdj] at hb <;>
            first | exact .inl rfl | exact .inr (.inl rfl)
        · rcases b with b | j | j | j | j
          · cases b <;> simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb <;>
              first | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl)))
          all_goals simp [copyGadgetGraph_adj_def, copyAdjSpec, copyIntAdj] at hb
          · exact .inr (.inr (.inr (.inr ⟨j, rfl⟩)))) i

/-- Middle-port exclusion for the copy gadget (`9 ≤ t`): if every neighbor of `ιₘ (.mid p)`
(`p.IsPort`) inside a `(t + 1)`-clique `S` of `G.backedgeGraph lG` lies among the 9 port vertices
`{ιₘ (.mid .x), ιₘ (.mid .xF), ιₘ (.mid .xT), ι₁ .x, ι₁ .xF, ι₁ .xT, ι₂ .x, ι₂ .xF, ι₂ .xT}`,
then `ιₘ (.mid p) ∉ S`. -/
theorem copyInt_midPort_not_mem_clique {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 9 ≤ t) (ι₁ ι₂ : BinaryVertex t → W) (ιₘ : CopyIntVertex t → W)
    {p : BinaryVertex t} (hp : p.IsPort) {S : Finset W}
    (hS : (G.backedgeGraph lG).IsNClique (t + 1) S)
    (hnb : ∀ z ∈ S, (G.backedgeGraph lG).Adj (ιₘ (.mid p)) z →
      z ∈ ({ιₘ (.mid .x), ιₘ (.mid .xF), ιₘ (.mid .xT),
        ι₁ .x, ι₁ .xF, ι₁ .xT, ι₂ .x, ι₂ .xF, ι₂ .xT} : Set W)) :
    ιₘ (.mid p) ∉ S := by
  classical
  intro hpS
  let P : Finset W :=
    {ιₘ (.mid .x), ιₘ (.mid .xF), ιₘ (.mid .xT),
      ι₁ .x, ι₁ .xF, ι₁ .xT, ι₂ .x, ι₂ .xF, ι₂ .xT}
  have hsub : S ⊆ P := by
    intro z hz
    rcases eq_or_ne z (ιₘ (.mid p)) with rfl | hne
    · rcases BinaryVertex.eq_x_or_xF_or_xT_of_not_isInternal
          ((BinaryVertex.isPort_iff_not_isInternal p).mp hp) with rfl | rfl | rfl <;>
        simp [P]
    · simpa [P] using hnb z hz (hS.isClique hpS hz hne.symm)
  have hcardP : P.card ≤ 9 := by
    dsimp [P]
    repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hle := Finset.card_le_card hsub
  rw [hS.card_eq] at hle
  omega

private def mismatchCopyRank (t : ℕ) : CopyGadgetVertex t → ℕ
  | .inl u => binaryOrderRank t false u
  | .inr (.inl u) => 3 * t + 4 + binaryOrderRank t true u
  | .inr (.inr u) => 6 * t + 8 + copyIntOrderRank t false u

private lemma mismatchCopyRank_injective {t : ℕ} (ht : 2 ≤ t) :
    Function.Injective (mismatchCopyRank t) := by
  intro u v huv
  rcases u with u | u | u <;> rcases v with v | v | v
  · exact congrArg Sum.inl (binaryOrderRank_injective t false huv)
  · have := binaryOrderRank_lt_bound t false u
    simp [mismatchCopyRank] at huv; omega
  · have := binaryOrderRank_lt_bound t false u
    simp [mismatchCopyRank] at huv; omega
  · have := binaryOrderRank_lt_bound t false v
    simp [mismatchCopyRank] at huv; omega
  · simp only [mismatchCopyRank, Nat.add_left_cancel_iff] at huv
    exact congrArg (Sum.inr ∘ Sum.inl) (binaryOrderRank_injective t true huv)
  · have := binaryOrderRank_lt_bound t true u
    simp [mismatchCopyRank] at huv; omega
  · have := binaryOrderRank_lt_bound t false v
    simp [mismatchCopyRank] at huv; omega
  · have := binaryOrderRank_lt_bound t true v
    simp [mismatchCopyRank] at huv; omega
  · simp only [mismatchCopyRank, Nat.add_left_cancel_iff] at huv
    exact congrArg (Sum.inr ∘ Sum.inr) (copyIntOrderRank_injective t false huv)

/-- At `c = 7, t = 2 * c - 1 = 13` (satisfying `c > 6`), there exists a linear order `l` on
`CopyGadgetVertex 13` for which the induced backedge graphs on both outer binary gadgets
`Set.range Sum.inl` and `Set.range (Sum.inr ∘ Sum.inl)` are `14`-clique-free, yet `{x, xF}` lies
in `(copyGadgetGraph 13).backedgeGraph l` on the left binary gadget and not on the right. -/
theorem claim_copy_gadget_literal_counterexample :
    ∃ l : LinearOrder (CopyGadgetVertex 13),
      (((copyGadgetGraph 13).induce (Set.range Sum.inl)).backedgeGraph
        (@Subtype.instLinearOrder _ l _)).CliqueFree 14 ∧
      (((copyGadgetGraph 13).induce (Set.range (Sum.inr ∘ Sum.inl))).backedgeGraph
        (@Subtype.instLinearOrder _ l _)).CliqueFree 14 ∧
      ((copyGadgetGraph 13).backedgeGraph l).Adj (.inl .x) (.inl .xF) ∧
      ¬ ((copyGadgetGraph 13).backedgeGraph l).Adj (.inr (.inl .x)) (.inr (.inl .xF)) := by
  let l : LinearOrder (CopyGadgetVertex 13) :=
    linearOrderOfRank (mismatchCopyRank 13) (mismatchCopyRank_injective (by decide))
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro S hS
    let f : ↥(Set.range (Sum.inl : BinaryVertex 13 → CopyGadgetVertex 13)) → BinaryVertex 13 :=
      fun z ↦ z.2.choose
    have hf_spec : ∀ z, Sum.inl (f z) = z.1 := fun z ↦ z.2.choose_spec
    have hf_inj : Function.Injective f := by
      intro a b hab
      exact Subtype.ext ((hf_spec a).symm.trans ((congrArg Sum.inl hab).trans (hf_spec b)))
    refine binaryGadgetOrder_cliqueFree (t := 13) (by decide) false (S.image f) ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      have huv : u ≠ v := fun h ↦ hab (congrArg f h)
      have hadj := hS.isClique hu hv huv
      rw [Digraph.backedgeGraph_adj] at hadj ⊢
      rcases hadj with ⟨hlt, h21⟩ | ⟨hlt, h12⟩
      · refine .inl ⟨?_, ?_⟩
        · change mismatchCopyRank 13 u.1 < mismatchCopyRank 13 v.1 at hlt
          rw [← hf_spec u, ← hf_spec v] at hlt
          exact hlt
        · rw [Digraph.induce_adj, ← hf_spec u, ← hf_spec v] at h21
          exact h21
      · refine .inr ⟨?_, ?_⟩
        · change mismatchCopyRank 13 v.1 < mismatchCopyRank 13 u.1 at hlt
          rw [← hf_spec u, ← hf_spec v] at hlt
          exact hlt
        · rw [Digraph.induce_adj, ← hf_spec u, ← hf_spec v] at h12
          exact h12
    · rw [Finset.card_image_of_injective S hf_inj, hS.card_eq]
  · intro S hS
    let g : ↥(Set.range ((Sum.inr ∘ Sum.inl) : BinaryVertex 13 → CopyGadgetVertex 13)) →
        BinaryVertex 13 := fun z ↦ z.2.choose
    have hg_spec : ∀ z, Sum.inr (Sum.inl (g z)) = z.1 := fun z ↦ z.2.choose_spec
    have hg_inj : Function.Injective g := by
      intro a b hab
      exact Subtype.ext
        ((hg_spec a).symm.trans ((congrArg (Sum.inr ∘ Sum.inl) hab).trans (hg_spec b)))
    refine binaryGadgetOrder_cliqueFree (t := 13) (by decide) true (S.image g) ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      have huv : u ≠ v := fun h ↦ hab (congrArg g h)
      have hadj := hS.isClique hu hv huv
      rw [Digraph.backedgeGraph_adj] at hadj ⊢
      rcases hadj with ⟨hlt, h21⟩ | ⟨hlt, h12⟩
      · refine .inl ⟨?_, ?_⟩
        · change mismatchCopyRank 13 u.1 < mismatchCopyRank 13 v.1 at hlt
          rw [← hg_spec u, ← hg_spec v] at hlt
          simp only [mismatchCopyRank, Nat.add_lt_add_iff_left] at hlt
          exact hlt
        · rw [Digraph.induce_adj, ← hg_spec u, ← hg_spec v] at h21
          exact h21
      · refine .inr ⟨?_, ?_⟩
        · change mismatchCopyRank 13 v.1 < mismatchCopyRank 13 u.1 at hlt
          rw [← hg_spec u, ← hg_spec v] at hlt
          simp only [mismatchCopyRank, Nat.add_lt_add_iff_left] at hlt
          exact hlt
        · rw [Digraph.induce_adj, ← hg_spec u, ← hg_spec v] at h12
          exact h12
    · rw [Finset.card_image_of_injective S hg_inj, hS.card_eq]
  · rw [Digraph.backedgeGraph_adj]
    refine .inr ⟨?_, by simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def]⟩
    change mismatchCopyRank 13 (.inl .xF) < mismatchCopyRank 13 (.inl .x)
    simp [mismatchCopyRank, binaryOrderRank_def]
  · rw [Digraph.backedgeGraph_adj]
    rintro (⟨hlt, h21⟩ | ⟨hlt, _⟩)
    · simp [copyGadgetGraph_adj_def, copyAdjSpec, binaryAdj_def] at h21
    · change mismatchCopyRank 13 (.inr (.inl .xF)) < mismatchCopyRank 13 (.inr (.inl .x)) at hlt
      simp [mismatchCopyRank, binaryOrderRank_def] at hlt

end Papers.arxiv_2602_11773

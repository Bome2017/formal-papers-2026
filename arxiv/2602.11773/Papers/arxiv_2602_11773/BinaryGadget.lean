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

public import PaperLib.Combinatorics.Digraph.DirectedClique

import Mathlib.Data.Fintype.Sum

/-!
# Binary Gadget for the Directed Clique Reduction

This module formalizes the binary gadget $G_{x_i}^{(k)}$ from Section 2 ("Main Result", paragraph
"Binary Gadget" and Figure 1) of Grzegorz Gutowski and Mikołaj Rams, *"A Note on the Complexity of
Directed Clique"* (`arXiv:2602.11773v1`), under standard Lean axioms:

1. **Binary gadget carrier and digraph (`BinaryVertex`, `binaryGadget`)**:
   the `3 * t`-vertex gadget `binaryGadget t` (`2 ≤ t`), partitioning vertices into three external
   ports (`IsPort`: `x`, `xF`, `xT`) and `3 * t - 3` internal vertices (`IsInternal`: `w`,
   `aPrime`, `aF`, `aT`) with arcs matching `figures/binary_gadget.tex`.
2. **Soundness (`claim_binary_gadget`, `binaryGadget_embedded_sound`,
   `binaryGadget_embedded_sound_adj`)**:
   any linear ordering whose backedge graph is `(t + 1)`-clique-free orders `xF < w < xT` and
   leaves **exclusive-or** one of the red port backedges `{x, xF}` or `{x, xT}`.
3. **Completeness orderings and supergraph-safe internal exclusion (`binaryGadgetOrder`,
   `binaryGadgetOrder_cliqueFree`, `binaryGadget_internal_not_mem_clique`)**:
   the canonical valuation-induced linear ordering `binaryGadgetOrder t ν` realizes `{x, xT}` iff
   `ν = true` and `{x, xF}` iff `ν = false`, keeps the induced binary gadget `(t + 1)`-clique-free,
   and prevents every internal vertex from participating in any `(t + 1)`-clique of any supergraph
   backedge graph when internal vertices have no external arcs.

## Main declarations

- `Papers.arxiv_2602_11773.BinaryVertex`
- `Papers.arxiv_2602_11773.binaryGadget`
- `Papers.arxiv_2602_11773.claim_binary_gadget`
- `Papers.arxiv_2602_11773.binaryGadget_embedded_sound`
- `Papers.arxiv_2602_11773.binaryGadget_embedded_sound_adj`
- `Papers.arxiv_2602_11773.binaryGadgetOrder`
- `Papers.arxiv_2602_11773.binaryGadgetOrder_cliqueFree`
- `Papers.arxiv_2602_11773.binaryGadget_internal_not_mem_clique`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`, Section 2, paragraph
  "Binary Gadget", and paragraph "Completeness") and
  `figures/binary_gadget.tex`:
  - `\label{fig:binary_gadget}`: `BinaryVertex`, `binaryAdj`, `binaryGadget`.
  - `\label{clm:binary_gadget}`: `claim_binary_gadget`, `binaryGadget_embedded_sound`,
    `binaryGadget_embedded_sound_adj`.
  - Binary-gadget completeness orderings (L355–367): `binaryGadgetOrder`,
    `binaryGadget_backedgeGraph_adj_x_xT_iff`, `binaryGadget_backedgeGraph_adj_x_xF_iff`,
    `binaryGadgetOrder_cliqueFree`, `binaryGadget_internal_not_mem_clique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_11773

/-- Vertex type of the binary gadget parameterized by `t : ℕ` (having `3 * t` vertices when
`2 ≤ t`). Ports are `x`, `xF`, `xT`, and internal vertices are `w`, `aPrime`, `aF`, `aT`. -/
inductive BinaryVertex (t : ℕ) : Type
  | x
  | xF
  | xT
  | w
  | aPrime (i : Fin (t - 2))
  | aF (i : Fin (t - 1))
  | aT (i : Fin (t - 1))
  deriving DecidableEq

/-- Canonical equivalence between `BinaryVertex t` and an explicit disjoint sum of finite
types. -/
def binaryVertex_equiv_sum (t : ℕ) :
    BinaryVertex t ≃
      Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin (t - 2) ⊕ Fin (t - 1) ⊕ Fin (t - 1) where
  toFun
    | .x => .inl ()
    | .xF => .inr (.inl ())
    | .xT => .inr (.inr (.inl ()))
    | .w => .inr (.inr (.inr (.inl ())))
    | .aPrime i => .inr (.inr (.inr (.inr (.inl i))))
    | .aF i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .aT i => .inr (.inr (.inr (.inr (.inr (.inr i)))))
  invFun
    | .inl () => .x
    | .inr (.inl ()) => .xF
    | .inr (.inr (.inl ())) => .xT
    | .inr (.inr (.inr (.inl ()))) => .w
    | .inr (.inr (.inr (.inr (.inl i)))) => .aPrime i
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .aF i
    | .inr (.inr (.inr (.inr (.inr (.inr i))))) => .aT i
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | i | i <;> rfl

/-- Finite enumeration instance on `BinaryVertex t`. -/
instance instFintypeBinaryVertex (t : ℕ) : Fintype (BinaryVertex t) :=
  Fintype.ofEquiv _ (binaryVertex_equiv_sum t).symm

/-- Finiteness instance on `BinaryVertex t`. -/
instance instFiniteBinaryVertex (t : ℕ) : Finite (BinaryVertex t) := Finite.of_fintype _

/-- When `2 ≤ t`, the binary gadget on parameter `t` has `3 * t` vertices. -/
theorem card_binaryVertex {t : ℕ} (ht : 2 ≤ t) : Fintype.card (BinaryVertex t) = 3 * t := by
  rw [Fintype.card_congr (binaryVertex_equiv_sum t)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Predicate identifying the internal vertices `w`, `aPrime`, `aF`, `aT` of `BinaryVertex t`. -/
def BinaryVertex.IsInternal {t : ℕ} : BinaryVertex t → Prop
  | .x | .xF | .xT => False
  | .w | .aPrime _ | .aF _ | .aT _ => True

/-- Definitional unfolding of `BinaryVertex.IsInternal`. -/
lemma BinaryVertex.isInternal_def {t : ℕ} (v : BinaryVertex t) :
    v.IsInternal = match v with
      | .x | .xF | .xT => False
      | .w | .aPrime _ | .aF _ | .aT _ => True := rfl

/-- Decidability of `BinaryVertex.IsInternal`. -/
instance instDecidablePredIsInternal (t : ℕ) : DecidablePred (BinaryVertex.IsInternal (t := t))
  | .x | .xF | .xT => isFalse id
  | .w | .aPrime _ | .aF _ | .aT _ => isTrue trivial

@[simp] lemma BinaryVertex.isInternal_x {t : ℕ} : ¬ (BinaryVertex.x (t := t)).IsInternal := id
@[simp] lemma BinaryVertex.isInternal_xF {t : ℕ} : ¬ (BinaryVertex.xF (t := t)).IsInternal := id
@[simp] lemma BinaryVertex.isInternal_xT {t : ℕ} : ¬ (BinaryVertex.xT (t := t)).IsInternal := id
@[simp] lemma BinaryVertex.isInternal_w {t : ℕ} : (BinaryVertex.w (t := t)).IsInternal := trivial
@[simp] lemma BinaryVertex.isInternal_aPrime {t : ℕ} (i : Fin (t - 2)) :
    (BinaryVertex.aPrime i).IsInternal := trivial
@[simp] lemma BinaryVertex.isInternal_aF {t : ℕ} (i : Fin (t - 1)) :
    (BinaryVertex.aF i).IsInternal := trivial
@[simp] lemma BinaryVertex.isInternal_aT {t : ℕ} (i : Fin (t - 1)) :
    (BinaryVertex.aT i).IsInternal := trivial

/-- Predicate identifying the external port vertices `x`, `xF`, `xT` of `BinaryVertex t`. -/
def BinaryVertex.IsPort {t : ℕ} : BinaryVertex t → Prop
  | .x | .xF | .xT => True
  | .w | .aPrime _ | .aF _ | .aT _ => False

/-- Definitional unfolding of `BinaryVertex.IsPort`. -/
lemma BinaryVertex.isPort_def {t : ℕ} (v : BinaryVertex t) :
    v.IsPort = match v with
      | .x | .xF | .xT => True
      | .w | .aPrime _ | .aF _ | .aT _ => False := rfl

/-- Decidability of `BinaryVertex.IsPort`. -/
instance instDecidablePredIsPort (t : ℕ) : DecidablePred (BinaryVertex.IsPort (t := t))
  | .x | .xF | .xT => isTrue trivial
  | .w | .aPrime _ | .aF _ | .aT _ => isFalse id

@[simp] lemma BinaryVertex.isPort_x {t : ℕ} : (BinaryVertex.x (t := t)).IsPort := trivial
@[simp] lemma BinaryVertex.isPort_xF {t : ℕ} : (BinaryVertex.xF (t := t)).IsPort := trivial
@[simp] lemma BinaryVertex.isPort_xT {t : ℕ} : (BinaryVertex.xT (t := t)).IsPort := trivial
@[simp] lemma BinaryVertex.isPort_w {t : ℕ} : ¬ (BinaryVertex.w (t := t)).IsPort := id
@[simp] lemma BinaryVertex.isPort_aPrime {t : ℕ} (i : Fin (t - 2)) :
    ¬ (BinaryVertex.aPrime i).IsPort := id
@[simp] lemma BinaryVertex.isPort_aF {t : ℕ} (i : Fin (t - 1)) :
    ¬ (BinaryVertex.aF i).IsPort := id
@[simp] lemma BinaryVertex.isPort_aT {t : ℕ} (i : Fin (t - 1)) :
    ¬ (BinaryVertex.aT i).IsPort := id

/-- A vertex of `BinaryVertex t` is a port iff it is not internal. -/
@[grind =] theorem BinaryVertex.isPort_iff_not_isInternal {t : ℕ} (v : BinaryVertex t) :
    v.IsPort ↔ ¬ v.IsInternal := by
  cases v <;> simp

/-- Every non-internal vertex of `BinaryVertex t` is one of the three ports `x`, `xF`, or `xT`. -/
theorem BinaryVertex.eq_x_or_xF_or_xT_of_not_isInternal {t : ℕ} {v : BinaryVertex t}
    (hv : ¬ v.IsInternal) : v = .x ∨ v = .xF ∨ v = .xT := by
  cases v <;> simp at hv ⊢

/-- Boolean adjacency specification for the binary gadget `binaryGadget t`. -/
def binaryAdj {t : ℕ} : BinaryVertex t → BinaryVertex t → Bool
  | .x, .xF => true
  | .xT, .x => true
  | .xF, .w => true
  | .w, .xT => true
  | .xF, .xT => true
  | .xT, .xF => true
  | .aPrime _, .x => true
  | .x, .aPrime _ => true
  | .aPrime _, .xF => true
  | .xF, .aPrime _ => true
  | .aPrime _, .xT => true
  | .xT, .aPrime _ => true
  | .aPrime i, .aPrime j => i != j
  | .aF _, .xF => true
  | .xF, .aF _ => true
  | .aF _, .w => true
  | .w, .aF _ => true
  | .aF i, .aF j => i != j
  | .aT _, .xT => true
  | .xT, .aT _ => true
  | .aT _, .w => true
  | .w, .aT _ => true
  | .aT i, .aT j => i != j
  | _, _ => false

/-- Definitional unfolding of `binaryAdj`. -/
lemma binaryAdj_def {t : ℕ} (u v : BinaryVertex t) :
    binaryAdj u v = match u, v with
      | .x, .xF => true | .xT, .x => true | .xF, .w => true | .w, .xT => true
      | .xF, .xT => true | .xT, .xF => true
      | .aPrime _, .x => true | .x, .aPrime _ => true
      | .aPrime _, .xF => true | .xF, .aPrime _ => true
      | .aPrime _, .xT => true | .xT, .aPrime _ => true
      | .aPrime i, .aPrime j => i != j
      | .aF _, .xF => true | .xF, .aF _ => true
      | .aF _, .w => true | .w, .aF _ => true
      | .aF i, .aF j => i != j
      | .aT _, .xT => true | .xT, .aT _ => true
      | .aT _, .w => true | .w, .aT _ => true
      | .aT i, .aT j => i != j
      | _, _ => false := by cases u <;> cases v <;> rfl

/-- The binary gadget digraph on `BinaryVertex t`. -/
def binaryGadget (t : ℕ) : Digraph (BinaryVertex t) where
  Adj u v := binaryAdj u v = true

/-- Decidability of adjacency in `binaryGadget t`. -/
instance instDecidableRelBinaryGadgetAdj (t : ℕ) : DecidableRel (binaryGadget t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (binaryAdj u v = true))

/-- Definitional adjacency characterization of `binaryGadget t`. -/
lemma binaryGadget_adj_def {t : ℕ} (u v : BinaryVertex t) :
    (binaryGadget t).Adj u v = (binaryAdj u v = true) := rfl

/-- The binary gadget `binaryGadget t` has no self-loops. -/
theorem binaryGadget_isLoopless (t : ℕ) : (binaryGadget t).IsLoopless := by
  intro v hv
  cases v <;> simp [binaryGadget_adj_def, binaryAdj] at hv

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

/-- Embedded soundness of the binary gadget (`2 ≤ t`): whenever `ι : BinaryVertex t → W`
injectively preserves arcs of `binaryGadget t` into `G` and `G.backedgeGraph lG` is
`(t + 1)`-clique-free, `lG` orders `ι .xF < ι .w < ι .xT` and satisfies either
`ι .x < ι .xF` or `ι .xT < ι .x` exclusively. -/
theorem binaryGadget_embedded_sound {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 2 ≤ t) (ι : BinaryVertex t → W) (hι : Function.Injective ι)
    (hmap : ∀ u v : BinaryVertex t, (binaryGadget t).Adj u v → G.Adj (ι u) (ι v))
    (hcf : (G.backedgeGraph lG).CliqueFree (t + 1)) :
    lG.lt (ι .xF) (ι .w) ∧ lG.lt (ι .w) (ι .xT) ∧ lG.lt (ι .xF) (ι .xT) ∧
      Xor (lG.lt (ι .x) (ι .xF)) (lG.lt (ι .xT) (ι .x)) := by
  classical
  have hpair_lt : ∀ (p₁ p₂ : BinaryVertex t) (a : Fin (t - 1) → BinaryVertex t),
      p₁ ≠ p₂ → Function.Injective a → (∀ j, p₁ ≠ a j ∧ p₂ ≠ a j) →
      (binaryGadget t).Adj p₁ p₂ →
      (∀ j, (binaryGadget t).Adj p₁ (a j) ∧ (binaryGadget t).Adj (a j) p₁ ∧
        (binaryGadget t).Adj p₂ (a j) ∧ (binaryGadget t).Adj (a j) p₂) →
      (∀ i j, i ≠ j → (binaryGadget t).Adj (a i) (a j)) → lG.lt (ι p₁) (ι p₂) := by
    intro p₁ p₂ a hp₁₂ ha_inj hpa_ne harc hpa_symm ha_self
    rcases @lt_or_gt_of_ne W lG (ι p₁) (ι p₂) (hι.ne hp₁₂) with hlt | hgt
    · exact hlt
    · exfalso
      let S : Finset (BinaryVertex t) := insert p₁ (insert p₂ (Finset.univ.image a))
      have h1 : p₁ ∉ insert p₂ (Finset.univ.image a) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
          not_exists]
        exact ⟨hp₁₂, fun j ↦ (hpa_ne j).1.symm⟩
      have h2 : p₂ ∉ Finset.univ.image a := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun j ↦ (hpa_ne j).2.symm
      have hcard : S.card = t + 1 := by
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
        omega
      refine not_cliqueFree_of_image_isClique ι hι hcard (fun u hu v hv huv ↦ ?_) hcf
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      rcases hu with rfl | rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | rfl | ⟨j, rfl⟩
      · exact (huv rfl).elim
      · exact backedgeGraph_adj_of_arc_lt ι hmap harc hgt
      · exact backedgeGraph_adj_of_symm_map ι hι hmap huv (hpa_symm j).1 (hpa_symm j).2.1
      · exact (backedgeGraph_adj_of_arc_lt ι hmap harc hgt).symm
      · exact (huv rfl).elim
      · exact backedgeGraph_adj_of_symm_map ι hι hmap huv (hpa_symm j).2.2.1 (hpa_symm j).2.2.2
      · exact (backedgeGraph_adj_of_symm_map ι hι hmap huv.symm
          (hpa_symm i).1 (hpa_symm i).2.1).symm
      · exact (backedgeGraph_adj_of_symm_map ι hι hmap huv.symm
          (hpa_symm i).2.2.1 (hpa_symm i).2.2.2).symm
      · have hij : i ≠ j := fun h ↦ huv (congrArg a h)
        exact backedgeGraph_adj_of_symm_map ι hι hmap huv (ha_self i j hij) (ha_self j i hij.symm)
  have hxw : lG.lt (ι .xF) (ι .w) := hpair_lt .xF .w BinaryVertex.aF (by simp)
    (fun _ _ h ↦ BinaryVertex.aF.inj h) (fun _ ↦ by simp)
    (by simp [binaryGadget_adj_def, binaryAdj])
    (fun _ ↦ by simp [binaryGadget_adj_def, binaryAdj])
    (fun i j hij ↦ by simp [binaryGadget_adj_def, binaryAdj, hij])
  have hwt : lG.lt (ι .w) (ι .xT) := hpair_lt .w .xT BinaryVertex.aT (by simp)
    (fun _ _ h ↦ BinaryVertex.aT.inj h) (fun _ ↦ by simp)
    (by simp [binaryGadget_adj_def, binaryAdj])
    (fun _ ↦ by simp [binaryGadget_adj_def, binaryAdj])
    (fun i j hij ↦ by simp [binaryGadget_adj_def, binaryAdj, hij])
  have hft : lG.lt (ι .xF) (ι .xT) := @lt_trans W lG.toPreorder _ _ _ hxw hwt
  have hnot_mid : ¬ (lG.lt (ι .xF) (ι .x) ∧ lG.lt (ι .x) (ι .xT)) := by
    rintro ⟨hfx, hxt⟩
    let S : Finset (BinaryVertex t) :=
      insert .x (insert .xF (insert .xT (Finset.univ.image BinaryVertex.aPrime)))
    have hcard : S.card = t + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ BinaryVertex.aPrime.inj h),
        Finset.card_univ, Fintype.card_fin]
      omega
    refine not_cliqueFree_of_image_isClique ι hι hcard (fun u hu v hv huv ↦ ?_) hcf
    have hsplit : ∀ y ∈ S,
        y ∈ ({BinaryVertex.x, .xF, .xT} : Finset _) ∨ ∃ k, BinaryVertex.aPrime k = y := by
      intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
      simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hy
    rcases hsplit u hu with hu3 | ⟨i, rfl⟩ <;> rcases hsplit v hv with hv3 | ⟨j, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 hv3
      rcases hu3 with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl <;> first
        | exact (huv rfl).elim
        | exact backedgeGraph_adj_of_arc_lt ι hmap (by simp [binaryGadget_adj_def, binaryAdj]) hfx
        | exact backedgeGraph_adj_of_arc_lt ι hmap (by simp [binaryGadget_adj_def, binaryAdj]) hxt
        | exact (backedgeGraph_adj_of_arc_lt ι hmap
            (by simp [binaryGadget_adj_def, binaryAdj]) hfx).symm
        | exact (backedgeGraph_adj_of_arc_lt ι hmap
            (by simp [binaryGadget_adj_def, binaryAdj]) hxt).symm
        | exact backedgeGraph_adj_of_symm_map ι hι hmap huv
            (by simp [binaryGadget_adj_def, binaryAdj]) (by simp [binaryGadget_adj_def, binaryAdj])
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
      rcases hu3 with rfl | rfl | rfl <;> exact backedgeGraph_adj_of_symm_map ι hι hmap huv
        (by simp [binaryGadget_adj_def, binaryAdj]) (by simp [binaryGadget_adj_def, binaryAdj])
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
      rcases hv3 with rfl | rfl | rfl <;> exact backedgeGraph_adj_of_symm_map ι hι hmap huv
        (by simp [binaryGadget_adj_def, binaryAdj]) (by simp [binaryGadget_adj_def, binaryAdj])
    · have hij : i ≠ j := fun h ↦ huv (congrArg BinaryVertex.aPrime h)
      exact backedgeGraph_adj_of_symm_map ι hι hmap huv
        (by simp [binaryGadget_adj_def, binaryAdj, hij])
        (by simp [binaryGadget_adj_def, binaryAdj, hij.symm])
  refine ⟨hxw, hwt, hft, ?_⟩
  rcases @lt_or_gt_of_ne W lG (ι .x) (ι .xF) (hι.ne (by simp)) with hxf | hfx
  · exact .inl ⟨hxf, fun htx ↦ @lt_asymm W lG.toPreorder _ _ hft
      (@lt_trans W lG.toPreorder _ _ _ htx hxf)⟩
  · rcases @lt_or_gt_of_ne W lG (ι .x) (ι .xT) (hι.ne (by simp)) with hxt | htx
    · exact (hnot_mid ⟨hfx, hxt⟩).elim
    · exact .inr ⟨htx, fun hxf ↦ @lt_asymm W lG.toPreorder _ _ hxf hfx⟩

/-- Embedded port-edge soundness of the binary gadget (`2 ≤ t`): when the two missing port
back-arcs `ι .xF → ι .x` and `ι .x → ι .xT` are absent in `G`, `G.backedgeGraph lG` contains
exclusive-or one of `{ι .x, ι .xF}` or `{ι .x, ι .xT}`. -/
theorem binaryGadget_embedded_sound_adj {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 2 ≤ t) (ι : BinaryVertex t → W) (hι : Function.Injective ι)
    (hmap : ∀ u v : BinaryVertex t, (binaryGadget t).Adj u v → G.Adj (ι u) (ι v))
    (hnoF : ¬ G.Adj (ι .xF) (ι .x)) (hnoT : ¬ G.Adj (ι .x) (ι .xT))
    (hcf : (G.backedgeGraph lG).CliqueFree (t + 1)) :
    (lG.lt (ι .xF) (ι .w) ∧ lG.lt (ι .w) (ι .xT) ∧ lG.lt (ι .xF) (ι .xT)) ∧
      Xor ((G.backedgeGraph lG).Adj (ι .x) (ι .xF))
        ((G.backedgeGraph lG).Adj (ι .x) (ι .xT)) := by
  obtain ⟨hxw, hwt, hft, hxor⟩ := binaryGadget_embedded_sound ht ι hι hmap hcf
  have hadjF : (G.backedgeGraph lG).Adj (ι .x) (ι .xF) ↔ lG.lt (ι .xF) (ι .x) := by
    rw [Digraph.backedgeGraph_adj]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ (hnoF h1.2).elim) And.left,
      fun h ↦ .inr ⟨h, hmap .x .xF (by simp [binaryGadget_adj_def, binaryAdj])⟩⟩
  have hadjT : (G.backedgeGraph lG).Adj (ι .x) (ι .xT) ↔ lG.lt (ι .x) (ι .xT) := by
    rw [Digraph.backedgeGraph_adj]
    refine ⟨fun h ↦ h.elim And.left (fun h2 ↦ (hnoT h2.2).elim),
      fun h ↦ .inl ⟨h, hmap .xT .x (by simp [binaryGadget_adj_def, binaryAdj])⟩⟩
  refine ⟨⟨hxw, hwt, hft⟩, ?_⟩
  rw [hadjF, hadjT]
  rcases hxor with ⟨hxf, _⟩ | ⟨htx, _⟩
  · exact .inr ⟨@lt_trans W lG.toPreorder _ _ _ hxf hft,
      fun hfx ↦ @lt_asymm W lG.toPreorder _ _ hxf hfx⟩
  · exact .inl ⟨@lt_trans W lG.toPreorder _ _ _ hft htx,
      fun hxt ↦ @lt_asymm W lG.toPreorder _ _ hxt htx⟩

/-- Soundness of the standalone binary gadget (`2 ≤ t`): any linear order `l` whose backedge
graph `(binaryGadget t).backedgeGraph l` is `(t + 1)`-clique-free satisfies
`xF < w < xT` and contains exclusive-or one of the port backedges `{x, xF}` or `{x, xT}`. -/
theorem claim_binary_gadget {t : ℕ} (ht : 2 ≤ t) (l : LinearOrder (BinaryVertex t))
    (hcf : ((binaryGadget t).backedgeGraph l).CliqueFree (t + 1)) :
    (l.lt .xF .w ∧ l.lt .w .xT ∧ l.lt .xF .xT) ∧
      Xor (((binaryGadget t).backedgeGraph l).Adj .x .xF)
        (((binaryGadget t).backedgeGraph l).Adj .x .xT) :=
  binaryGadget_embedded_sound_adj ht id Function.injective_id (fun _ _ h ↦ h)
    (by simp [binaryGadget_adj_def, binaryAdj])
    (by simp [binaryGadget_adj_def, binaryAdj]) hcf

/-- Rank map `BinaryVertex t → ℕ` realizing `x < xF < w < xT < internal` when `ν = true` and
`xF < w < xT < x < internal` when `ν = false`. -/
def binaryOrderRank (t : ℕ) (ν : Bool) : BinaryVertex t → ℕ
  | .x => if ν then 0 else 3
  | .xF => if ν then 1 else 0
  | .w => if ν then 2 else 1
  | .xT => if ν then 3 else 2
  | .aPrime i => 4 + i.1
  | .aF i => 4 + (t - 2) + i.1
  | .aT i => 4 + (t - 2) + (t - 1) + i.1

/-- Definitional unfolding of `binaryOrderRank`. -/
lemma binaryOrderRank_def (t : ℕ) (ν : Bool) (v : BinaryVertex t) :
    binaryOrderRank t ν v = match v with
      | .x => if ν then 0 else 3
      | .xF => if ν then 1 else 0
      | .w => if ν then 2 else 1
      | .xT => if ν then 3 else 2
      | .aPrime i => 4 + i.1
      | .aF i => 4 + (t - 2) + i.1
      | .aT i => 4 + (t - 2) + (t - 1) + i.1 := by cases v <;> rfl

/-- Injectivity of `binaryOrderRank t ν`. -/
lemma binaryOrderRank_injective (t : ℕ) (ν : Bool) :
    Function.Injective (binaryOrderRank t ν) := by
  intro u v huv
  cases ν <;> cases u <;> cases v <;> simp [binaryOrderRank] at huv <;>
    first | rfl | exact congrArg _ (Fin.ext (by omega)) | omega

/-- Upper bound on `binaryOrderRank t ν v`. -/
lemma binaryOrderRank_lt_bound (t : ℕ) (ν : Bool) (v : BinaryVertex t) :
    binaryOrderRank t ν v < 4 + (t - 2) + (t - 1) + (t - 1) := by
  cases ν <;> cases v <;> simp [binaryOrderRank] <;> omega

/-- Build a computable `LinearOrder α` by pulling back `ℕ` along an injective rank map. -/
@[instance_reducible]
def linearOrderOfRank {α : Type*} (f : α → ℕ) (hf : Function.Injective f) :
    LinearOrder α where
  le a b := f a ≤ f b
  lt a b := f a < f b
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := hf (Nat.le_antisymm h1 h2)
  le_total a b := Nat.le_total (f a) (f b)
  toDecidableLE a b := Nat.decLe (f a) (f b)

/-- Completeness linear order `binaryGadgetOrder t ν` on `BinaryVertex t` encoding truth value
`ν : Bool`. -/
@[instance_reducible]
def binaryGadgetOrder (t : ℕ) (ν : Bool) : LinearOrder (BinaryVertex t) :=
  linearOrderOfRank (binaryOrderRank t ν) (binaryOrderRank_injective t ν)

/-- Strict-order characterization of `binaryGadgetOrder t ν`. -/
lemma binaryGadgetOrder_lt_iff (t : ℕ) (ν : Bool) (u v : BinaryVertex t) :
    (binaryGadgetOrder t ν).lt u v ↔ binaryOrderRank t ν u < binaryOrderRank t ν v := .rfl

/-- Under `binaryGadgetOrder t ν`, the port edge `{x, xT}` lies in the backedge graph iff
`ν = true`. -/
theorem binaryGadget_backedgeGraph_adj_x_xT_iff (t : ℕ) (ν : Bool) :
    ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).Adj .x .xT ↔ ν = true := by
  rw [Digraph.backedgeGraph_adj, binaryGadgetOrder_lt_iff, binaryGadgetOrder_lt_iff]
  cases ν <;> simp [binaryOrderRank, binaryGadget_adj_def, binaryAdj]

/-- Under `binaryGadgetOrder t ν`, the port edge `{x, xF}` lies in the backedge graph iff
`ν = false`. -/
theorem binaryGadget_backedgeGraph_adj_x_xF_iff (t : ℕ) (ν : Bool) :
    ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).Adj .x .xF ↔ ν = false := by
  rw [Digraph.backedgeGraph_adj, binaryGadgetOrder_lt_iff, binaryGadgetOrder_lt_iff]
  cases ν <;> simp [binaryOrderRank, binaryGadget_adj_def, binaryAdj]

private lemma binaryGadgetOrder_not_adj_xF_w (t : ℕ) (ν : Bool) :
    ¬ ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).Adj .xF .w := by
  rw [Digraph.backedgeGraph_adj, binaryGadgetOrder_lt_iff, binaryGadgetOrder_lt_iff]
  cases ν <;> simp [binaryOrderRank, binaryGadget_adj_def, binaryAdj]

private lemma binaryGadgetOrder_not_adj_w_xT (t : ℕ) (ν : Bool) :
    ¬ ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).Adj .w .xT := by
  rw [Digraph.backedgeGraph_adj, binaryGadgetOrder_lt_iff, binaryGadgetOrder_lt_iff]
  cases ν <;> simp [binaryOrderRank, binaryGadget_adj_def, binaryAdj]

private lemma binary_one_port_contra {t : ℕ} (ht : 2 ≤ t) {ν : Bool} {S : Finset (BinaryVertex t)}
    (hS : ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).IsNClique (t + 1) S)
    (p₁ p₂ : BinaryVertex t) (a : Fin (t - 1) → BinaryVertex t)
    (hnot : ¬ ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).Adj p₁ p₂)
    (hsub : ∀ v ∈ S, v = p₁ ∨ v = p₂ ∨ v ∈ Set.range a) : False := by
  classical
  have h1 : ∀ p : BinaryVertex t, S ⊆ insert p (Finset.univ.image a) → False := fun p hp ↦ by
    have c1 := Finset.card_le_card hp
    have c2 := Finset.card_insert_le p (Finset.univ.image a)
    have c3 : (Finset.univ.image a).card ≤ t - 1 := (Finset.card_image_le).trans (by simp)
    rw [hS.card_eq] at c1
    omega
  by_cases hp1 : p₁ ∈ S
  · refine h1 p₁ fun v hv ↦ ?_
    rcases hsub v hv with h | h | ⟨j, h⟩
    · simp [h]
    · by_cases hpeq : p₁ = p₂
      · simp [h, ← hpeq]
      · exact (hnot (hS.isClique hp1 (h ▸ hv) hpeq)).elim
    · simp [← h]
  · refine h1 p₂ fun v hv ↦ ?_
    rcases hsub v hv with h | h | ⟨j, h⟩
    · exact (hp1 (h ▸ hv)).elim
    · simp [h]
    · simp [← h]

private lemma binary_two_port_contra {t : ℕ} (ht : 2 ≤ t) {ν : Bool} {S : Finset (BinaryVertex t)}
    (hS : ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).IsNClique (t + 1) S)
    (p₁ p₂ q : BinaryVertex t)
    (hnot : ¬ ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).Adj p₁ p₂)
    (hsub : ∀ v ∈ S, v = p₁ ∨ v = p₂ ∨ v = q ∨ v ∈ Set.range BinaryVertex.aPrime) : False := by
  classical
  have h2 : ∀ p : BinaryVertex t,
      S ⊆ insert p (insert q (Finset.univ.image BinaryVertex.aPrime)) → False := fun p hp ↦ by
    have c1 := Finset.card_le_card hp
    have c2 := Finset.card_insert_le p (insert q (Finset.univ.image BinaryVertex.aPrime))
    have c3 := Finset.card_insert_le q (Finset.univ.image BinaryVertex.aPrime)
    have c4 : (Finset.univ.image (BinaryVertex.aPrime (t := t))).card ≤ t - 2 :=
      (Finset.card_image_le).trans (by simp)
    rw [hS.card_eq] at c1
    omega
  by_cases hp1 : p₁ ∈ S
  · refine h2 p₁ fun v hv ↦ ?_
    rcases hsub v hv with h | h | h | ⟨j, h⟩
    · simp [h]
    · by_cases hpeq : p₁ = p₂
      · simp [h, ← hpeq]
      · exact (hnot (hS.isClique hp1 (h ▸ hv) hpeq)).elim
    · simp [h]
    · simp [← h]
  · refine h2 p₂ fun v hv ↦ ?_
    rcases hsub v hv with h | h | h | ⟨j, h⟩
    · exact (hp1 (h ▸ hv)).elim
    · simp [h]
    · simp [h]
    · simp [← h]

/-- Under `binaryGadgetOrder t ν` (`2 ≤ t`), no `(t + 1)`-clique of the binary gadget's backedge
graph contains any internal vertex. -/
theorem binaryGadgetOrder_internal_not_mem_clique {t : ℕ} (ht : 2 ≤ t) (ν : Bool)
    {S : Finset (BinaryVertex t)}
    (hS : ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).IsNClique (t + 1) S)
    {u : BinaryVertex t} (hu : u.IsInternal) : u ∉ S := by
  classical
  intro huS
  have hadj_mem : ∀ v ∈ S, v ≠ u →
      ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).Adj u v :=
    fun v hv hvu ↦ hS.isClique huS hv hvu.symm
  have hbg_of : ∀ {v : BinaryVertex t},
      v ∈ S → v ≠ u → (binaryGadget t).Adj u v ∨ (binaryGadget t).Adj v u := fun {v} hv hvu ↦ by
    have h := hadj_mem v hv hvu; rw [Digraph.backedgeGraph_adj] at h
    exact h.elim (fun x ↦ .inr x.2) (fun x ↦ .inl x.2)
  cases u with
  | x | xF | xT => simp at hu
  | w =>
    have hnb : ∀ v ∈ S, v = .w ∨ (∃ i, v = .aF i) ∨ (∃ i, v = .aT i) := fun v hv ↦ by
      rcases eq_or_ne v .w with rfl | hvw
      · exact .inl rfl
      · have hbg := hbg_of hv hvw
        cases v with
        | x | aPrime _ => simp [binaryGadget_adj_def, binaryAdj] at hbg
        | xF => exact (binaryGadgetOrder_not_adj_xF_w t ν (hadj_mem .xF hv (by simp)).symm).elim
        | xT => exact (binaryGadgetOrder_not_adj_w_xT t ν (hadj_mem .xT hv (by simp))).elim
        | w => exact (hvw rfl).elim
        | aF j => exact .inr (.inl ⟨j, rfl⟩)
        | aT j => exact .inr (.inr ⟨j, rfl⟩)
    have hcard : ∀ (a : Fin (t - 1) → BinaryVertex t),
        S ⊆ insert .w (Finset.univ.image a) → False := fun a ha ↦ by
      have c1 := Finset.card_le_card ha
      have c2 := Finset.card_insert_le (BinaryVertex.w (t := t)) (Finset.univ.image a)
      have c3 : (Finset.univ.image a).card ≤ t - 1 := (Finset.card_image_le).trans (by simp)
      rw [hS.card_eq] at c1; omega
    by_cases hAF : ∃ i, BinaryVertex.aF i ∈ S
    · obtain ⟨i, hiS⟩ := hAF
      refine hcard BinaryVertex.aF fun v hv ↦ ?_
      rcases hnb v hv with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp
      · simp
      · exfalso
        have hft := hS.isClique hiS hv (by simp)
        rw [Digraph.backedgeGraph_adj] at hft
        rcases hft with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [binaryGadget_adj_def, binaryAdj] at h
    · refine hcard BinaryVertex.aT fun v hv ↦ ?_
      rcases hnb v hv with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp
      · exact (hAF ⟨j, hv⟩).elim
      · simp
  | aF i =>
    refine binary_one_port_contra ht hS .xF .w BinaryVertex.aF
      (binaryGadgetOrder_not_adj_xF_w t ν) fun v hv ↦ ?_
    rcases eq_or_ne v (.aF i) with rfl | hva
    · exact .inr (.inr ⟨i, rfl⟩)
    · have hbg := hbg_of hv hva
      cases v with
      | x | xT | aPrime _ | aT _ => simp [binaryGadget_adj_def, binaryAdj] at hbg
      | xF => exact .inl rfl
      | w => exact .inr (.inl rfl)
      | aF j => exact .inr (.inr ⟨j, rfl⟩)
  | aT i =>
    refine binary_one_port_contra ht hS .w .xT BinaryVertex.aT
      (binaryGadgetOrder_not_adj_w_xT t ν) fun v hv ↦ ?_
    rcases eq_or_ne v (.aT i) with rfl | hva
    · exact .inr (.inr ⟨i, rfl⟩)
    · have hbg := hbg_of hv hva
      cases v with
      | x | xF | aPrime _ | aF _ => simp [binaryGadget_adj_def, binaryAdj] at hbg
      | xT => exact .inr (.inl rfl)
      | w => exact .inl rfl
      | aT j => exact .inr (.inr ⟨j, rfl⟩)
  | aPrime i =>
    have hsub : ∀ v ∈ S,
        v = .x ∨ v = .xF ∨ v = .xT ∨ v ∈ Set.range BinaryVertex.aPrime := fun v hv ↦ by
      rcases eq_or_ne v (.aPrime i) with rfl | hva
      · exact .inr (.inr (.inr ⟨i, rfl⟩))
      · have hbg := hbg_of hv hva
        cases v with
        | x => exact .inl rfl
        | xF => exact .inr (.inl rfl)
        | xT => exact .inr (.inr (.inl rfl))
        | w | aF _ | aT _ => simp [binaryGadget_adj_def, binaryAdj] at hbg
        | aPrime j => exact .inr (.inr (.inr ⟨j, rfl⟩))
    cases ν with
    | false =>
      exact binary_two_port_contra ht hS .x .xT .xF
        (by rw [binaryGadget_backedgeGraph_adj_x_xT_iff]; decide) fun v hv ↦ by
        rcases hsub v hv with rfl | rfl | rfl | h
        · exact .inl rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr h))
    | true =>
      exact binary_two_port_contra ht hS .x .xF .xT
        (by rw [binaryGadget_backedgeGraph_adj_x_xF_iff]; decide) hsub

/-- Standalone `(t + 1)`-clique-freeness of `(binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)`
whenever `3 ≤ t` (so `t + 1 > 3`, preventing the three ports alone from spanning a
`(t + 1)`-clique). -/
theorem binaryGadgetOrder_cliqueFree {t : ℕ} (ht : 3 ≤ t) (ν : Bool) :
    ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).CliqueFree (t + 1) := by
  classical
  intro S hS
  have hsub : S ⊆ {.x, .xF, .xT} := by
    intro u hu
    have hnot : ¬ u.IsInternal :=
      fun hi ↦ binaryGadgetOrder_internal_not_mem_clique (by omega) ν hS hi hu
    rcases BinaryVertex.eq_x_or_xF_or_xT_of_not_isInternal hnot with rfl | rfl | rfl <;> simp
  have hcard : S.card ≤ 3 := (Finset.card_le_card hsub).trans Finset.card_le_three
  rw [hS.card_eq] at hcard
  omega

/-- Supergraph-safe internal exclusion for `binaryGadget t` (`2 ≤ t`): if `ι : BinaryVertex t → W`
is an induced embedding of `binaryGadget t` into `G` respecting `binaryGadgetOrder t ν` on `lG`,
and every `G`-neighbor of `ι u` (`u.IsInternal`) lies in `Set.range ι`, then no `(t + 1)`-clique
of `G.backedgeGraph lG` contains `ι u`. -/
theorem binaryGadget_internal_not_mem_clique {W : Type*} {G : Digraph W} {lG : LinearOrder W}
    {t : ℕ} (ht : 2 ≤ t) (ν : Bool) (ι : BinaryVertex t → W) (hι : Function.Injective ι)
    (hadj : ∀ u v : BinaryVertex t, G.Adj (ι u) (ι v) ↔ (binaryGadget t).Adj u v)
    (hord : ∀ u v : BinaryVertex t,
      (binaryGadgetOrder t ν).lt u v → lG.lt (ι u) (ι v))
    (hclosed : ∀ u : BinaryVertex t, u.IsInternal →
      ∀ z : W, (G.Adj (ι u) z ∨ G.Adj z (ι u)) → z ∈ Set.range ι)
    {S : Finset W} (hS : (G.backedgeGraph lG).IsNClique (t + 1) S)
    {u : BinaryVertex t} (hu : u.IsInternal) : ι u ∉ S := by
  classical
  intro huS
  have hS_sub : ∀ z ∈ S, z ∈ Set.range ι := by
    intro z hz
    rcases eq_or_ne z (ι u) with rfl | hzu
    · exact ⟨u, rfl⟩
    · have hadj_uz := hS.isClique huS hz hzu.symm
      rw [Digraph.backedgeGraph_adj] at hadj_uz
      exact hclosed u hu z (hadj_uz.elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.2))
  let S' : Finset (BinaryVertex t) := Finset.univ.filter fun v ↦ ι v ∈ S
  have hS'_img : S'.image ι = S := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S']
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hz; obtain ⟨v, rfl⟩ := hS_sub z hz; exact ⟨v, hz, rfl⟩
  have hS'_card : S'.card = t + 1 := by
    rw [← Finset.card_image_of_injective S' hι, hS'_img, hS.card_eq]
  have hS'_cliq :
      ((binaryGadget t).backedgeGraph (binaryGadgetOrder t ν)).IsClique (S' : Set _) := by
    intro a ha b hb hab
    have hG := hS.isClique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (hι.ne hab)
    rw [Digraph.backedgeGraph_adj] at hG ⊢
    rcases hG with ⟨hlt, h21⟩ | ⟨hlt, h12⟩
    · refine .inl ⟨?_, (hadj b a).mp h21⟩
      rcases @lt_trichotomy (BinaryVertex t) (binaryGadgetOrder t ν) a b with h | rfl | h
      · exact h
      · exact (hab rfl).elim
      · exact (@lt_asymm W lG.toPreorder _ _ hlt (hord b a h)).elim
    · refine .inr ⟨?_, (hadj a b).mp h12⟩
      rcases @lt_trichotomy (BinaryVertex t) (binaryGadgetOrder t ν) b a with h | rfl | h
      · exact h
      · exact (hab rfl).elim
      · exact (@lt_asymm W lG.toPreorder _ _ hlt (hord a b h)).elim
  exact binaryGadgetOrder_internal_not_mem_clique ht ν ⟨hS'_cliq, hS'_card⟩ hu
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩)

/-- Concrete non-vacuity check at `t = 4` for `binaryGadget`: vertex count, looplessness,
`5`-clique-freeness under `binaryGadgetOrder 4 ν`, and exact port backedges. -/
theorem binaryGadget_nonvacuity_t4 :
    Fintype.card (BinaryVertex 4) = 12 ∧
      (binaryGadget 4).IsLoopless ∧
      ((binaryGadget 4).backedgeGraph (binaryGadgetOrder 4 true)).CliqueFree 5 ∧
      ((binaryGadget 4).backedgeGraph (binaryGadgetOrder 4 true)).Adj .x .xT ∧
      ¬ ((binaryGadget 4).backedgeGraph (binaryGadgetOrder 4 true)).Adj .x .xF ∧
      ((binaryGadget 4).backedgeGraph (binaryGadgetOrder 4 false)).Adj .x .xF ∧
      ¬ ((binaryGadget 4).backedgeGraph (binaryGadgetOrder 4 false)).Adj .x .xT := by
  refine ⟨card_binaryVertex (by decide), binaryGadget_isLoopless 4,
    binaryGadgetOrder_cliqueFree (by decide) true, ?_, ?_, ?_, ?_⟩
  · rw [binaryGadget_backedgeGraph_adj_x_xT_iff]
  · rw [binaryGadget_backedgeGraph_adj_x_xF_iff]; decide
  · rw [binaryGadget_backedgeGraph_adj_x_xF_iff]
  · rw [binaryGadget_backedgeGraph_adj_x_xT_iff]; decide

end Papers.arxiv_2602_11773

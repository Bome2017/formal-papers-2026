module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Li, Yangjing Long, "An Explicit
   $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters",
   arXiv:2606.06905, https://arxiv.org/abs/2606.06905. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.UnrootedPhylogeny.CharacterThreshold

import PaperLib.Combinatorics.SimpleGraph.TreeGluing
import Papers.arxiv_2606_06905.Domination

/-!
# Snowflake Obstruction and the Lower Bound `3r + 1 ≤ n_r` (`prop:lower`)

This module formalizes Section 6 of Peng Li and Yangjing Long,
*An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State
Characters* (`arXiv:2606.06905`, 2026-06-05 manuscript), purely under standard Lean axioms (zero
external megatheorems):

1. **Internal snowflakes and cyclic subtree rewiring (`IsInternalSnowflake`, `snowflakeRewire`)**:
   an internal snowflake consists of ten pairwise distinct non-terminal vertices
   `(c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅)` with `c` adjacent to `u₀, u₁, u₂` and each `uᵢ`
   adjacent to `w_{2i}, w_{2i+1}`. Rewiring deletes `{s(u₀, w₁), s(u₁, w₃), s(u₂, w₅)}` and adds
   `{s(u₂, w₁), s(u₀, w₃), s(u₁, w₅)}`, preserving binary phylogenetic tree structure while changing
   displayed quartets (`not_nonempty_xTreeIso_snowflakeRewire`) and preserving convexity of any
   character separating `{s(c, u₀), s(u₁, w₃), s(u₂, w₄)}` (`isConvexCharacter_snowflakeRewire`).
2. **Snowflake obstruction (`not_definesByBinaryCharacters_of_snowflake`)**:
   no collection of at most `3` characters defines a finite binary phylogenetic tree containing an
   internal snowflake (even among binary trees), proved directly from edge-separation matching and
   cyclic rewiring without external axioms.
3. **Twelve-leaf snowflake tree and extension (`snowflake12`,
   `exists_binaryTree_snowflake_of_twelve_le`)**:
   explicit `12`-leaf binary phylogenetic tree on `Fin 22` containing an internal snowflake,
   extended inductively via `SimpleGraph.glueTrees` with `SimpleGraph.clawGraph 3` to every
   `n ≥ 12`.
4. **Threshold lower bound (`four_le_extremalDefiningCharacters_three_mul`,
   `three_mul_add_one_le_of_eventually_attains`, `prop_lower_conditional`)**:
   for `4 ≤ r`, `4 ≤ extremalDefiningCharacters r (3 * r)` and any attainment threshold
   `N` satisfies `3 * r + 1 ≤ N`.

## Main declarations

* `Papers.arxiv_2606_06905.IsInternalSnowflake`,
  `Papers.arxiv_2606_06905.isInternalSnowflake_def`
* `Papers.arxiv_2606_06905.snowflakeRewire`,
  `Papers.arxiv_2606_06905.snowflakeRewire_def`,
  `Papers.arxiv_2606_06905.snowflakeRewire_adj`,
  `Papers.arxiv_2606_06905.isTree_snowflakeRewire`,
  `Papers.arxiv_2606_06905.isBinaryPhylogeneticXTree_snowflakeRewire`,
  `Papers.arxiv_2606_06905.not_nonempty_xTreeIso_snowflakeRewire`,
  `Papers.arxiv_2606_06905.isConvexCharacter_snowflakeRewire`
* `Papers.arxiv_2606_06905.not_definesByBinaryCharacters_of_snowflake`,
  `Papers.arxiv_2606_06905.not_definesByCharacters_of_snowflake`
* `Papers.arxiv_2606_06905.snowflake12`, `Papers.arxiv_2606_06905.snowflake12_def`,
  `Papers.arxiv_2606_06905.snowflake12Leaf`,
  `Papers.arxiv_2606_06905.isBinaryPhylogeneticXTree_snowflake12`,
  `Papers.arxiv_2606_06905.isInternalSnowflake_snowflake12`,
  `Papers.arxiv_2606_06905.exists_binaryTree_snowflake_of_twelve_le`
* `Papers.arxiv_2606_06905.exists_binaryTree_four_le_minDefiningCharacters`,
  `Papers.arxiv_2606_06905.four_le_extremalDefiningCharacters_three_mul`,
  `Papers.arxiv_2606_06905.three_mul_add_one_le_of_eventually_attains`,
  `Papers.arxiv_2606_06905.prop_lower_conditional`

## Source correspondence

* `2026-06-05_v39_SIAMDM_orlogr_article.tex`:
  * Section 6 (`\label{prop:lower}`, lines 375–388):
    `not_definesByBinaryCharacters_of_snowflake`, `exists_binaryTree_snowflake_of_twelve_le`,
    `exists_binaryTree_four_le_minDefiningCharacters`,
    `four_le_extremalDefiningCharacters_three_mul`,
    `three_mul_add_one_le_of_eventually_attains`, `prop_lower_conditional`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06905

open SimpleGraph

/-! ### 1. Internal Snowflakes and Cyclic Subtree Rewiring -/

section SnowflakeAndRewiring

variable {V X : Type*}

/-- Ten vertices `(c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅)` form an *internal snowflake* in `T`
if they are pairwise distinct non-terminal vertices with `c` adjacent to `u₀, u₁, u₂` and each
`uᵢ` adjacent to `w_{2i}, w_{2i+1}`. -/
@[expose] def IsInternalSnowflake (T : SimpleGraph V) (c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V) :
    Prop :=
  ([c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅] : List V).Nodup ∧
    ¬T.IsTerminalVertex c ∧ ¬T.IsTerminalVertex u₀ ∧ ¬T.IsTerminalVertex u₁ ∧
    ¬T.IsTerminalVertex u₂ ∧ ¬T.IsTerminalVertex w₀ ∧ ¬T.IsTerminalVertex w₁ ∧
    ¬T.IsTerminalVertex w₂ ∧ ¬T.IsTerminalVertex w₃ ∧ ¬T.IsTerminalVertex w₄ ∧
    ¬T.IsTerminalVertex w₅ ∧
    T.Adj c u₀ ∧ T.Adj c u₁ ∧ T.Adj c u₂ ∧
    T.Adj u₀ w₀ ∧ T.Adj u₀ w₁ ∧ T.Adj u₁ w₂ ∧ T.Adj u₁ w₃ ∧ T.Adj u₂ w₄ ∧ T.Adj u₂ w₅

theorem isInternalSnowflake_def (T : SimpleGraph V)
    (c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V) :
    IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ ↔
      ([c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅] : List V).Nodup ∧
        ¬T.IsTerminalVertex c ∧ ¬T.IsTerminalVertex u₀ ∧ ¬T.IsTerminalVertex u₁ ∧
        ¬T.IsTerminalVertex u₂ ∧ ¬T.IsTerminalVertex w₀ ∧ ¬T.IsTerminalVertex w₁ ∧
        ¬T.IsTerminalVertex w₂ ∧ ¬T.IsTerminalVertex w₃ ∧ ¬T.IsTerminalVertex w₄ ∧
        ¬T.IsTerminalVertex w₅ ∧
        T.Adj c u₀ ∧ T.Adj c u₁ ∧ T.Adj c u₂ ∧
        T.Adj u₀ w₀ ∧ T.Adj u₀ w₁ ∧ T.Adj u₁ w₂ ∧ T.Adj u₁ w₃ ∧
        T.Adj u₂ w₄ ∧ T.Adj u₂ w₅ :=
  Iff.rfl

private theorem IsInternalSnowflake.cycle {T : SimpleGraph V}
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (h : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    IsInternalSnowflake T c u₁ u₂ u₀ w₂ w₃ w₄ w₅ w₀ w₁ := by
  rcases h with ⟨hnd, hc, hu₀, hu₁, hu₂, hw₀, hw₁, hw₂, hw₃, hw₄, hw₅,
    hcu₀, hcu₁, hcu₂, hu₀w₀, hu₀w₁, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅⟩
  have hpu : List.Perm [u₁, u₂, u₀] [u₀, u₁, u₂] :=
    (List.Perm.cons u₁ (List.Perm.swap u₀ u₂ [])).trans (List.Perm.swap u₁ u₀ [u₂]).symm
  have hpw : List.Perm [w₂, w₃, w₄, w₅, w₀, w₁] [w₀, w₁, w₂, w₃, w₄, w₅] :=
    List.perm_append_comm (l₁ := [w₂, w₃, w₄, w₅]) (l₂ := [w₀, w₁])
  have hperm : List.Perm [c, u₁, u₂, u₀, w₂, w₃, w₄, w₅, w₀, w₁]
      [c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅] :=
    List.Perm.cons c (hpu.append hpw)
  exact ⟨hperm.nodup_iff.mpr hnd, hc, hu₁, hu₂, hu₀, hw₂, hw₃, hw₄, hw₅, hw₀, hw₁,
    hcu₁, hcu₂, hcu₀, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅, hu₀w₀, hu₀w₁⟩

private theorem IsInternalSnowflake.swap_w01 {T : SimpleGraph V}
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (h : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    IsInternalSnowflake T c u₀ u₁ u₂ w₁ w₀ w₂ w₃ w₄ w₅ := by
  rcases h with ⟨hnd, hc, hu₀, hu₁, hu₂, hw₀, hw₁, hw₂, hw₃, hw₄, hw₅,
    hcu₀, hcu₁, hcu₂, hu₀w₀, hu₀w₁, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅⟩
  have hperm : List.Perm [c, u₀, u₁, u₂, w₁, w₀, w₂, w₃, w₄, w₅]
      [c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅] :=
    List.Perm.cons c (List.Perm.cons u₀ (List.Perm.cons u₁ (List.Perm.cons u₂
      (List.Perm.swap w₀ w₁ _))))
  exact ⟨hperm.nodup_iff.mpr hnd, hc, hu₀, hu₁, hu₂, hw₁, hw₀, hw₂, hw₃, hw₄, hw₅,
    hcu₀, hcu₁, hcu₂, hu₀w₁, hu₀w₀, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅⟩

private theorem IsInternalSnowflake.swap_w23 {T : SimpleGraph V}
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (h : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₃ w₂ w₄ w₅ :=
  h.cycle.swap_w01.cycle.cycle

private theorem IsInternalSnowflake.swap_w45 {T : SimpleGraph V}
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (h : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₅ w₄ :=
  h.cycle.cycle.swap_w01.cycle

private theorem nodup_ten_injective {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : V}
    (h : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V).Nodup) :
    Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] := by
  intro i j hij
  have hget : ∀ k : Fin 10,
      ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] k =
        [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉].get ⟨k.1, by simp⟩ := fun k ↦ by
    fin_cases k <;> rfl
  rw [hget i, hget j] at hij
  exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp h) hij))

/-- Cyclic subtree rewiring on an internal snowflake: deletes `{s(u₀, w₁), s(u₁, w₃), s(u₂, w₅)}`
and inserts `{s(u₂, w₁), s(u₀, w₃), s(u₁, w₅)}`. -/
@[expose] def snowflakeRewire (T : SimpleGraph V) (u₀ u₁ u₂ w₁ w₃ w₅ : V) : SimpleGraph V :=
  T.deleteEdges {s(u₀, w₁), s(u₁, w₃), s(u₂, w₅)} ⊔
    fromEdgeSet {s(u₂, w₁), s(u₀, w₃), s(u₁, w₅)}

theorem snowflakeRewire_def (T : SimpleGraph V) (u₀ u₁ u₂ w₁ w₃ w₅ : V) :
    snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅ =
      T.deleteEdges {s(u₀, w₁), s(u₁, w₃), s(u₂, w₅)} ⊔
        fromEdgeSet {s(u₂, w₁), s(u₀, w₃), s(u₁, w₅)} :=
  rfl

@[simp, grind =]
theorem snowflakeRewire_adj {T : SimpleGraph V} {u₀ u₁ u₂ w₁ w₃ w₅ x y : V} :
    (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).Adj x y ↔
      (T.Adj x y ∧ s(x, y) ≠ s(u₀, w₁) ∧ s(x, y) ≠ s(u₁, w₃) ∧ s(x, y) ≠ s(u₂, w₅)) ∨
        ((s(x, y) = s(u₂, w₁) ∨ s(x, y) = s(u₀, w₃) ∨ s(x, y) = s(u₁, w₅)) ∧ x ≠ y) := by
  rw [snowflakeRewire_def, sup_adj, deleteEdges_adj, fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

private theorem snowflakeRewire_cycle (T : SimpleGraph V) (u₀ u₁ u₂ w₁ w₃ w₅ : V) :
    snowflakeRewire T u₁ u₂ u₀ w₃ w₅ w₁ = snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅ := by
  ext x y; simp only [snowflakeRewire_adj]; tauto

private theorem notMem_sym2_of_ne {a b c : V} (hab : a ≠ b) (hac : a ≠ c) : a ∉ s(b, c) := by
  rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact hab rfl; exact hac rfl]

private theorem sym2_ne_of_notMem {x y : V} {e : Sym2 V} (hx : x ∉ e) : s(x, y) ≠ e :=
  fun h ↦ hx (h ▸ Sym2.mem_mk_left x y)

private theorem sym2_ne_of_ne {x y a b : V} (hxa : x ≠ a) (hxb : x ≠ b) : s(x, y) ≠ s(a, b) :=
  sym2_ne_of_notMem (notMem_sym2_of_ne hxa hxb)

private theorem sym2_eq_left_iff {a b c : V} : s(a, b) = s(a, c) ↔ b = c :=
  ⟨fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl, fun h ↦ h ▸ rfl⟩

private theorem snowflakeRewire_adj_of_not_mem {T : SimpleGraph V} {u₀ u₁ u₂ w₁ w₃ w₅ x y : V}
    (hxy : T.Adj x y) (h0 : x ≠ u₀) (h1 : x ≠ u₁) (h2 : x ≠ u₂)
    (h3 : x ≠ w₁) (h4 : x ≠ w₃) (h5 : x ≠ w₅) :
    (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).Adj x y :=
  snowflakeRewire_adj.mpr (Or.inl ⟨hxy, sym2_ne_of_ne h0 h3, sym2_ne_of_ne h1 h4,
    sym2_ne_of_ne h2 h5⟩)

private theorem splitSide_adj_subset' {T : SimpleGraph V} (hT : T.IsTree) {r p c : V}
    (hrp : T.Adj r p) (hrc : T.Adj r c) (hcp : c ≠ p) :
    hT.splitSide c r ⊆ hT.splitSide r p := fun _ hw ↦ by
  rw [← hT.compl_splitSide hrp.symm, Set.mem_compl_iff]
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
    ⟨hrc, hT.isAncestor_root r c⟩ ⟨hrp, hT.isAncestor_root r p⟩ hcp) hw

private theorem neighborSet_eq_triple_of_isBinary {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) {v x y z : V} (hv : ¬T.IsTerminalVertex v)
    (hvx : T.Adj v x) (hvy : T.Adj v y) (hvz : T.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    T.neighborSet v = {x, y, z} := by
  have hsub : ({x, y, z} : Set V) ⊆ T.neighborSet v := by
    rintro w (rfl | rfl | rfl) <;> assumption
  have hfin : (T.neighborSet v).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hT.ncard_neighborSet_eq_three_of_not_terminal v hv]; decide)
  have hcard3 : ({x, y, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
  exact (Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard3, hT.ncard_neighborSet_eq_three_of_not_terminal v hv]) hfin).symm

private theorem snowflake_nonadj {T : SimpleGraph V} (hT : T.IsTree)
    {c u₀ u₂ w₁ : V} (hcu₀ : T.Adj c u₀) (hcu₂ : T.Adj c u₂)
    (hu₀w₁ : T.Adj u₀ w₁) (hw₁c : w₁ ≠ c) (hu₀₂ : u₀ ≠ u₂) :
    ¬T.Adj u₂ w₁ := by
  have hsub1 : hT.splitSide w₁ u₀ ⊆ hT.splitSide u₀ c :=
    splitSide_adj_subset' hT hcu₀.symm hu₀w₁ hw₁c
  have hdisj := hT.disjoint_sector_of_isChild_ne (o := c)
    ⟨hcu₀, hT.isAncestor_root c u₀⟩ ⟨hcu₂, hT.isAncestor_root c u₂⟩ hu₀₂
  intro hadj
  have h1 : u₂ ∈ hT.splitSide u₀ c := by
    by_contra hu₂_not
    rw [← Set.mem_compl_iff, hT.compl_splitSide hcu₀.symm] at hu₂_not
    have heq := hT.eq_endpoints_of_adj_of_mem_splitSide hcu₀.symm hadj.symm
      (hsub1 (hT.self_mem_splitSide w₁ u₀)) hu₂_not
    exact hu₀w₁.ne heq.1.symm
  exact Set.disjoint_left.mp hdisj h1 (hT.self_mem_splitSide u₂ c)

private theorem snowflakeRewire_adj_u₀ [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) (z : V) :
    (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).Adj u₀ (Equiv.swap w₁ w₃ z) ↔ T.Adj u₀ z := by
  rcases hs with ⟨hnd, -, -, -, -, -, -, -, -, -, -,
    hcu₀, hcu₁, -, -, hu₀w₁, -, hu₁w₃, -, -⟩
  have hinj := nodup_ten_injective hnd
  have hnu₀w₃ : ¬T.Adj u₀ w₃ := snowflake_nonadj hT hcu₁ hcu₀ hu₁w₃
    (hinj.ne (by decide : (7 : Fin 10) ≠ 0)) (hinj.ne (by decide : (2 : Fin 10) ≠ 1))
  rw [snowflakeRewire_adj]
  by_cases hzw₁ : z = w₁
  · subst hzw₁; rw [Equiv.swap_apply_left]
    exact iff_of_true (Or.inr ⟨Or.inr (Or.inl rfl), hinj.ne (by decide : (1 : Fin 10) ≠ 7)⟩) hu₀w₁
  · by_cases hzw₃ : z = w₃
    · subst hzw₃; rw [Equiv.swap_apply_right]
      refine iff_of_false ?_ hnu₀w₃
      rintro (⟨_, hne, -, -⟩ | ⟨h | h | h, -⟩)
      · exact hne rfl
      · exact sym2_ne_of_ne (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
          (hinj.ne (by decide : (1 : Fin 10) ≠ 5)) h
      · exact hinj.ne (by decide : (5 : Fin 10) ≠ 7) (sym2_eq_left_iff.mp h)
      · exact sym2_ne_of_ne (hinj.ne (by decide : (1 : Fin 10) ≠ 2))
          (hinj.ne (by decide : (1 : Fin 10) ≠ 9)) h
    · rw [Equiv.swap_apply_of_ne_of_ne hzw₁ hzw₃]
      refine ⟨?_, fun hxz ↦ Or.inl ⟨hxz, fun h ↦ hzw₁ (sym2_eq_left_iff.mp h),
        sym2_ne_of_ne (hinj.ne (by decide : (1 : Fin 10) ≠ 2))
          (hinj.ne (by decide : (1 : Fin 10) ≠ 7)),
        sym2_ne_of_ne (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
          (hinj.ne (by decide : (1 : Fin 10) ≠ 9))⟩⟩
      rintro (⟨hxz, -⟩ | ⟨h | h | h, -⟩)
      · exact hxz
      · exact (sym2_ne_of_ne (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
          (hinj.ne (by decide : (1 : Fin 10) ≠ 5)) h).elim
      · exact (hzw₃ (sym2_eq_left_iff.mp h)).elim
      · exact (sym2_ne_of_ne (hinj.ne (by decide : (1 : Fin 10) ≠ 2))
          (hinj.ne (by decide : (1 : Fin 10) ≠ 9)) h).elim

private theorem snowflakeRewire_adj_w₁ [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) (z : V) :
    (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).Adj w₁ (Equiv.swap u₀ u₂ z) ↔ T.Adj w₁ z := by
  rcases hs with ⟨hnd, -, -, -, -, -, -, -, -, -, -,
    hcu₀, -, hcu₂, -, hu₀w₁, -, -, -, -⟩
  have hinj := nodup_ten_injective hnd
  have hnu₂w₁ : ¬T.Adj u₂ w₁ := snowflake_nonadj hT hcu₀ hcu₂ hu₀w₁
    (hinj.ne (by decide : (5 : Fin 10) ≠ 0)) (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
  rw [snowflakeRewire_adj]
  by_cases hzu₀ : z = u₀
  · subst hzu₀; rw [Equiv.swap_apply_left]
    exact iff_of_true (Or.inr ⟨Or.inl Sym2.eq_swap, hinj.ne (by decide : (5 : Fin 10) ≠ 3)⟩)
      hu₀w₁.symm
  · by_cases hzu₂ : z = u₂
    · subst hzu₂; rw [Equiv.swap_apply_right]
      refine iff_of_false ?_ (fun h ↦ hnu₂w₁ h.symm)
      rintro (⟨_, hne, -, -⟩ | ⟨h | h | h, -⟩)
      · exact hne Sym2.eq_swap
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hinj.ne (by decide : (1 : Fin 10) ≠ 5) h2
        · exact hinj.ne (by decide : (1 : Fin 10) ≠ 3) h2
      · exact sym2_ne_of_ne (hinj.ne (by decide : (5 : Fin 10) ≠ 1))
          (hinj.ne (by decide : (5 : Fin 10) ≠ 7)) h
      · exact sym2_ne_of_ne (hinj.ne (by decide : (5 : Fin 10) ≠ 2))
          (hinj.ne (by decide : (5 : Fin 10) ≠ 9)) h
    · rw [Equiv.swap_apply_of_ne_of_ne hzu₀ hzu₂]
      refine ⟨?_, fun hxz ↦ Or.inl ⟨hxz, fun h ↦ hzu₀ (sym2_eq_left_iff.mp (h.trans Sym2.eq_swap)),
        sym2_ne_of_ne (hinj.ne (by decide : (5 : Fin 10) ≠ 2))
          (hinj.ne (by decide : (5 : Fin 10) ≠ 7)),
        sym2_ne_of_ne (hinj.ne (by decide : (5 : Fin 10) ≠ 3))
          (hinj.ne (by decide : (5 : Fin 10) ≠ 9))⟩⟩
      rintro (⟨hxz, -⟩ | ⟨h | h | h, -⟩)
      · exact hxz
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hinj.ne (by decide : (5 : Fin 10) ≠ 3) h1).elim
        · exact (hzu₂ h2).elim
      · exact (sym2_ne_of_ne (hinj.ne (by decide : (5 : Fin 10) ≠ 1))
          (hinj.ne (by decide : (5 : Fin 10) ≠ 7)) h).elim
      · exact (sym2_ne_of_ne (hinj.ne (by decide : (5 : Fin 10) ≠ 2))
          (hinj.ne (by decide : (5 : Fin 10) ≠ 9)) h).elim

private noncomputable def snowflakeRewireNeighborEquiv {T : SimpleGraph V} (hT : T.IsTree)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) (x : V) :
    T.neighborSet x ≃ (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).neighborSet x := by
  classical
  let f : V → V :=
    if x = u₀ then Equiv.swap w₁ w₃
    else if x = u₁ then Equiv.swap w₃ w₅
    else if x = u₂ then Equiv.swap w₅ w₁
    else if x = w₁ then Equiv.swap u₀ u₂
    else if x = w₃ then Equiv.swap u₁ u₀
    else if x = w₅ then Equiv.swap u₂ u₁
    else id
  have hf_inv : ∀ z, f (f z) = z := fun z ↦ by dsimp [f]; split_ifs <;> simp
  have hadj_iff : ∀ z, (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).Adj x (f z) ↔ T.Adj x z := fun z ↦ by
    dsimp [f]
    split_ifs with hx0 hx1 hx2 hx3 hx4 hx5
    · rw [hx0]; exact snowflakeRewire_adj_u₀ hT hs z
    · rw [hx1, ← snowflakeRewire_cycle]; exact snowflakeRewire_adj_u₀ hT hs.cycle z
    · rw [hx2, ← snowflakeRewire_cycle, ← snowflakeRewire_cycle]
      exact snowflakeRewire_adj_u₀ hT hs.cycle.cycle z
    · rw [hx3]; exact snowflakeRewire_adj_w₁ hT hs z
    · rw [hx4, ← snowflakeRewire_cycle]; exact snowflakeRewire_adj_w₁ hT hs.cycle z
    · rw [hx5, ← snowflakeRewire_cycle, ← snowflakeRewire_cycle]
      exact snowflakeRewire_adj_w₁ hT hs.cycle.cycle z
    · simp only [id_eq, snowflakeRewire_adj]
      refine ⟨?_, fun hxz ↦ Or.inl ⟨hxz, sym2_ne_of_ne hx0 hx3, sym2_ne_of_ne hx1 hx4,
        sym2_ne_of_ne hx2 hx5⟩⟩
      rintro (⟨hxz, -⟩ | ⟨h | h | h, -⟩)
      · exact hxz
      · exact (sym2_ne_of_ne hx2 hx3 h).elim
      · exact (sym2_ne_of_ne hx0 hx4 h).elim
      · exact (sym2_ne_of_ne hx1 hx5 h).elim
  exact
    { toFun := fun ⟨z, hz⟩ ↦ ⟨f z, (hadj_iff z).mpr hz⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨f z, (hadj_iff (f z)).mp (by simpa [hf_inv z] using hz)⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (hf_inv z)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (hf_inv z) }

/-- Cyclic snowflake rewiring on a finite tree produces a tree. -/
theorem isTree_snowflakeRewire [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).IsTree := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hs' := hs
  rcases hs with ⟨hnd, -, -, -, -, -, -, -, -, -, -,
    hcu₀, hcu₁, hcu₂, -, hu₀w₁, -, hu₁w₃, -, hu₂w₅⟩
  have hinj := nodup_ten_injective hnd
  let G' := snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅
  have hc_adj : ∀ {y : V}, T.Adj c y → G'.Adj c y := fun hcy ↦
    snowflakeRewire_adj_of_not_mem hcy
      (hinj.ne (by decide : (0 : Fin 10) ≠ 1)) (hinj.ne (by decide : (0 : Fin 10) ≠ 2))
      (hinj.ne (by decide : (0 : Fin 10) ≠ 3)) (hinj.ne (by decide : (0 : Fin 10) ≠ 5))
      (hinj.ne (by decide : (0 : Fin 10) ≠ 7)) (hinj.ne (by decide : (0 : Fin 10) ≠ 9))
  have hG'_cu₀ : G'.Adj c u₀ := hc_adj hcu₀
  have hG'_cu₁ : G'.Adj c u₁ := hc_adj hcu₁
  have hG'_cu₂ : G'.Adj c u₂ := hc_adj hcu₂
  have hG'_u₂w₁ : G'.Adj u₂ w₁ :=
    snowflakeRewire_adj.mpr (Or.inr ⟨Or.inl rfl, hinj.ne (by decide : (3 : Fin 10) ≠ 5)⟩)
  have hG'_u₀w₃ : G'.Adj u₀ w₃ :=
    snowflakeRewire_adj.mpr (Or.inr ⟨Or.inr (Or.inl rfl), hinj.ne (by decide : (1 : Fin 10) ≠ 7)⟩)
  have hG'_u₁w₅ : G'.Adj u₁ w₅ :=
    snowflakeRewire_adj.mpr (Or.inr ⟨Or.inr (Or.inr rfl), hinj.ne (by decide : (2 : Fin 10) ≠ 9)⟩)
  have hreach_sym2 : ∀ {x y a b : V}, s(x, y) = s(a, b) → G'.Reachable a b → G'.Reachable x y :=
    fun h hr ↦ by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hr; exact hr.symm]
  have hadj_reach : ∀ {x y : V}, T.Adj x y → G'.Reachable x y := fun {x y} hxy ↦ by
    by_cases h1 : s(x, y) = s(u₀, w₁)
    · exact hreach_sym2 h1
        (hG'_cu₀.symm.reachable.trans (hG'_cu₂.reachable.trans hG'_u₂w₁.reachable))
    · by_cases h2 : s(x, y) = s(u₁, w₃)
      · exact hreach_sym2 h2
          (hG'_cu₁.symm.reachable.trans (hG'_cu₀.reachable.trans hG'_u₀w₃.reachable))
      · by_cases h3 : s(x, y) = s(u₂, w₅)
        · exact hreach_sym2 h3
            (hG'_cu₂.symm.reachable.trans (hG'_cu₁.reachable.trans hG'_u₁w₅.reachable))
        · exact (snowflakeRewire_adj.mpr (Or.inl ⟨hxy, h1, h2, h3⟩)).reachable
  have hconn : G'.Connected := (connected_iff G').mpr ⟨fun x y ↦ by
    obtain ⟨w⟩ := hT.connected x y
    induction w with
    | nil => exact Reachable.rfl
    | cons h _ ih => exact (hadj_reach h).trans ih, ⟨c⟩⟩
  refine isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  have hdeg : ∀ w : V, G'.degree w = T.degree w := fun w ↦ by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact (Fintype.card_congr (snowflakeRewireNeighborEquiv hT hs' w)).symm
  have hsumG' := G'.sum_degrees_eq_twice_card_edges
  have hsumT := T.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsumG'
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  have hedge : G'.edgeFinset.card = T.edgeFinset.card := by omega
  rw [hedge, edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact hT.ncard_edgeSet_add_one

/-- Cyclic snowflake rewiring preserves binary phylogenetic `X`-tree structure with the same
leaf embedding. -/
theorem isBinaryPhylogeneticXTree_snowflakeRewire [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).IsBinaryPhylogeneticXTree leaf := by
  classical
  let G' := snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅
  have htree := isTree_snowflakeRewire hT.isTree hs
  have hnc : ∀ w : V, (G'.neighborSet w).ncard = (T.neighborSet w).ncard := fun w ↦ by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (snowflakeRewireNeighborEquiv hT.isTree hs w)).symm
  have hterm : ∀ w : V, G'.IsTerminalVertex w ↔ T.IsTerminalVertex w := fun w ↦ by
    have heq := snowflakeRewireNeighborEquiv hT.isTree hs w
    constructor
    · rintro ⟨z, hz, huniq⟩
      refine ⟨(heq.symm ⟨z, hz⟩).1, (heq.symm ⟨z, hz⟩).2, fun z' hz' ↦ ?_⟩
      have he : heq ⟨z', hz'⟩ = ⟨z, hz⟩ := Subtype.ext (huniq _ (heq ⟨z', hz'⟩).2)
      simpa [he] using congrArg Subtype.val (heq.symm_apply_apply ⟨z', hz'⟩).symm
    · rintro ⟨z, hz, huniq⟩
      refine ⟨(heq ⟨z, hz⟩).1, (heq ⟨z, hz⟩).2, fun z' hz' ↦ ?_⟩
      have he : heq.symm ⟨z', hz'⟩ = ⟨z, hz⟩ := Subtype.ext (huniq _ (heq.symm ⟨z', hz'⟩).2)
      simpa [he] using congrArg Subtype.val (heq.apply_symm_apply ⟨z', hz'⟩).symm
  refine ⟨⟨htree, fun w ↦ ?_, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩
  · rw [hterm, hT.isTerminalVertex_iff_mem_range]
  · rw [hterm] at hw; rw [hnc]; exact hT.three_le_ncard_neighborSet_of_not_terminal w hw
  · rw [hterm] at hw; rw [hnc]; exact hT.ncard_neighborSet_eq_three_of_not_terminal w hw

private theorem connected_induce_splitSide' {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : (T.induce (hT.splitSide u v)).Connected := by
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u, hT.self_mem_splitSide u v⟩⟩⟩
  have hreach : ∀ z : hT.splitSide u v,
      (T.induce (hT.splitSide u v)).Reachable ⟨u, hT.self_mem_splitSide u v⟩ z := fun z ↦
    ⟨(hT.uniquePath u z.1).induce (hT.splitSide u v) fun w hw ↦ by
      have hw_sup : w ∈ (hT.uniquePath v z.1).support := by
        rw [← hT.uniquePath_append_of_mem_support z.2]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hw)
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_sup
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
      have h3 : T.dist z.1 u < T.dist z.1 v := (hT.mem_splitSide_iff_dist_lt hadj).mp z.2
      rw [T.dist_comm (u := z.1), T.dist_comm (u := z.1)] at h3
      rw [hT.mem_splitSide_iff_dist_lt hadj, T.dist_comm (u := w), T.dist_comm (u := w)]
      omega⟩
  exact (hreach x).symm.trans (hreach y)

/-- Cyclic snowflake rewiring alters displayed quartets, so it is never `X`-tree isomorphic to
the original binary phylogenetic tree. -/
theorem not_nonempty_xTreeIso_snowflakeRewire [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    ¬Nonempty (XTreeIso T leaf (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅) leaf) := by
  classical
  have hs' := hs
  rcases hs with ⟨hnd, _, hu₀_nt, _, _, _, _, _, _, _, _,
    hcu₀, hcu₁, hcu₂, hu₀w₀, hu₀w₁, hu₁w₂, hu₁w₃, _, hu₂w₅⟩
  have hinj := nodup_ten_injective hnd
  have htree := hT.isTree
  let G' := snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅
  have hG'_tree : G'.IsTree := isTree_snowflakeRewire htree hs'
  obtain ⟨a₀, ha₀⟩ := hT.toIsPhylogeneticXTree.exists_leaf_mem_splitSide hu₀w₀.symm
  obtain ⟨b₀, hb₀⟩ := hT.toIsPhylogeneticXTree.exists_leaf_mem_splitSide hu₀w₁.symm
  obtain ⟨a₁, ha₁⟩ := hT.toIsPhylogeneticXTree.exists_leaf_mem_splitSide hu₁w₂.symm
  obtain ⟨b₁, hb₁⟩ := hT.toIsPhylogeneticXTree.exists_leaf_mem_splitSide hu₁w₃.symm
  have hdisj_ch : ∀ {r a b : V}, T.Adj r a → T.Adj r b → a ≠ b →
      Disjoint (htree.splitSide a r) (htree.splitSide b r) := fun {r a b} hra hrb hab ↦
    htree.disjoint_sector_of_isChild_ne ⟨hra, htree.isAncestor_root r a⟩
      ⟨hrb, htree.isAncestor_root r b⟩ hab
  have hne0 : ∀ i : Fin 10, i ≠ 0 →
      ![c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅] i ≠ c := fun i hi ↦ hinj.ne hi
  have hdw₀₁ := hdisj_ch hu₀w₀ hu₀w₁ (hinj.ne (by decide : (4 : Fin 10) ≠ 5))
  have hdw₂₃ := hdisj_ch hu₁w₂ hu₁w₃ (hinj.ne (by decide : (6 : Fin 10) ≠ 7))
  have hdu₀₁ := hdisj_ch hcu₀ hcu₁ (hinj.ne (by decide : (1 : Fin 10) ≠ 2))
  have hdu₁₂ := hdisj_ch hcu₁ hcu₂ (hinj.ne (by decide : (2 : Fin 10) ≠ 3))
  have hdu₀₂ := hdisj_ch hcu₀ hcu₂ (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
  have hw₀_sub := splitSide_adj_subset' htree hcu₀.symm hu₀w₀ (hne0 4 (by decide))
  have hw₁_sub := splitSide_adj_subset' htree hcu₀.symm hu₀w₁ (hne0 5 (by decide))
  have hw₂_sub := splitSide_adj_subset' htree hcu₁.symm hu₁w₂ (hne0 6 (by decide))
  have hw₃_sub := splitSide_adj_subset' htree hcu₁.symm hu₁w₃ (hne0 7 (by decide))
  have hw₅_sub := splitSide_adj_subset' htree hcu₂.symm hu₂w₅ (hne0 9 (by decide))
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdw₀₁ ha₀ (h ▸ hb₀)
  have ha₁b₁ : a₁ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdw₂₃ ha₁ (h ▸ hb₁)
  have ha₀a₁ : a₀ ≠ a₁ := fun h ↦ Set.disjoint_left.mp hdu₀₁ (hw₀_sub ha₀) (hw₂_sub (h ▸ ha₁))
  have ha₀b₁ : a₀ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdu₀₁ (hw₀_sub ha₀) (hw₃_sub (h ▸ hb₁))
  have hb₀a₁ : b₀ ≠ a₁ := fun h ↦ Set.disjoint_left.mp hdu₀₁ (hw₁_sub hb₀) (hw₂_sub (h ▸ ha₁))
  have hb₀b₁ : b₀ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdu₀₁ (hw₁_sub hb₀) (hw₃_sub (h ▸ hb₁))
  let q := Quartet.ofFour a₀ b₀ a₁ b₁ ha₀b₀ ha₁b₁ ha₀a₁ ha₀b₁ hb₀a₁ hb₀b₁
  have hT_disp : T.DisplaysQuartet leaf q := by
    rw [displaysQuartet_iff_of_eq (Quartet.toSym2_ofFour a₀ b₀ a₁ b₁
      ha₀b₀ ha₁b₁ ha₀a₁ ha₀b₁ hb₀a₁ hb₀b₁)]
    have hSideHull : ∀ {p : V} {a b : X}, T.Adj p c →
        leaf a ∈ htree.splitSide p c → leaf b ∈ htree.splitSide p c →
        (T.subtreeHull (leaf '' (s(a, b) : Set X))).verts ⊆ htree.splitSide p c :=
      fun {p a b} hpc ha hb ↦ by
        let H : T.Subgraph := (⊤ : T.Subgraph).induce (htree.splitSide p c)
        have hH : H.IsSubtree := by
          rw [Subgraph.isSubtree_def, ← induce_eq_coe_induce_top]
          exact ⟨connected_induce_splitSide' htree hpc, htree.isAcyclic.induce _⟩
        refine (subtreeHull_le_of_isSubtree hH ?_).1
        rintro _ ⟨x, hx, rfl⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    exact Set.disjoint_of_subset (hSideHull hcu₀.symm (hw₀_sub ha₀) (hw₁_sub hb₀))
      (hSideHull hcu₁.symm (hw₂_sub ha₁) (hw₃_sub hb₁)) hdu₀₁
  let L : Set V := htree.splitSide w₀ u₀ ∪ {u₀} ∪ htree.splitSide w₃ u₁
  have hNu₀ : T.neighborSet u₀ = {c, w₀, w₁} :=
    neighborSet_eq_triple_of_isBinary hT hu₀_nt hcu₀.symm hu₀w₀ hu₀w₁
      (hinj.ne (by decide : (0 : Fin 10) ≠ 4)) (hinj.ne (by decide : (0 : Fin 10) ≠ 5))
      (hinj.ne (by decide : (4 : Fin 10) ≠ 5))
  have hu₁_nL : u₁ ∉ L := by
    rintro ((h1 | rfl) | h3)
    · exact Set.disjoint_left.mp hdu₀₁ (hw₀_sub h1) (htree.self_mem_splitSide u₁ c)
    · exact hinj.ne (by decide : (2 : Fin 10) ≠ 1) rfl
    · exact htree.notMem_splitSide_of_adj hu₁w₃.symm h3
  have hu₂_nL : u₂ ∉ L := by
    rintro ((h1 | rfl) | h3)
    · exact Set.disjoint_left.mp hdu₀₂ (hw₀_sub h1) (htree.self_mem_splitSide u₂ c)
    · exact hinj.ne (by decide : (3 : Fin 10) ≠ 1) rfl
    · exact Set.disjoint_left.mp hdu₁₂ (hw₃_sub h3) (htree.self_mem_splitSide u₂ c)
  have hw₁_notL : w₁ ∉ L := by
    rintro ((h1 | h2) | h3)
    · exact Set.disjoint_left.mp hdw₀₁ h1 (htree.self_mem_splitSide w₁ u₀)
    · exact hu₀w₁.ne (Set.mem_singleton_iff.mp h2).symm
    · exact Set.disjoint_left.mp hdu₀₁ (hw₁_sub (htree.self_mem_splitSide w₁ u₀)) (hw₃_sub h3)
  have hw₅_notL : w₅ ∉ L := by
    rintro ((h1 | h2) | h3)
    · exact Set.disjoint_left.mp hdu₀₂ (hw₀_sub h1) (hw₅_sub (htree.self_mem_splitSide w₅ u₂))
    · exact hinj.ne (by decide : (9 : Fin 10) ≠ 1) (Set.mem_singleton_iff.mp h2)
    · exact Set.disjoint_left.mp hdu₁₂ (hw₃_sub h3) (hw₅_sub (htree.self_mem_splitSide w₅ u₂))
  have hstepL_dir : ∀ {x y : V}, (G'.deleteEdges {s(u₀, c)}).Adj x y → x ∈ L → y ∈ L := by
    intro x y hadj hxL
    rw [deleteEdges_adj, Set.mem_singleton_iff, snowflakeRewire_adj] at hadj
    rcases hadj with ⟨⟨hxy, h1, h2, _⟩ | ⟨h4 | h5 | h6, _⟩, hne_uc⟩
    · rcases hxL with (hx0 | hx_eq) | hx3
      · by_cases hy0 : y ∈ htree.splitSide w₀ u₀
        · exact Or.inl (Or.inl hy0)
        · rw [← Set.mem_compl_iff, htree.compl_splitSide hu₀w₀.symm] at hy0
          obtain ⟨-, rfl⟩ := htree.eq_endpoints_of_adj_of_mem_splitSide hu₀w₀.symm hxy hx0 hy0
          exact Or.inl (Or.inr rfl)
      · have hyN : y ∈ T.neighborSet u₀ := hx_eq ▸ hxy
        rw [hNu₀] at hyN
        rcases hyN with rfl | rfl | rfl
        · exact (hne_uc (by rw [hx_eq])).elim
        · exact Or.inl (Or.inl (htree.self_mem_splitSide y u₀))
        · exact (h1 (by rw [hx_eq])).elim
      · by_cases hy3 : y ∈ htree.splitSide w₃ u₁
        · exact Or.inr hy3
        · rw [← Set.mem_compl_iff, htree.compl_splitSide hu₁w₃.symm] at hy3
          obtain ⟨rfl, rfl⟩ := htree.eq_endpoints_of_adj_of_mem_splitSide hu₁w₃.symm hxy hx3 hy3
          exact (h2 Sym2.eq_swap).elim
    · rcases Sym2.eq_iff.mp h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hu₂_nL hxL).elim
      · exact (hw₁_notL hxL).elim
    · rcases Sym2.eq_iff.mp h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (htree.self_mem_splitSide _ u₁)
      · exact Or.inl (Or.inr rfl)
    · rcases Sym2.eq_iff.mp h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hu₁_nL hxL).elim
      · exact (hw₅_notL hxL).elim
  have hwalkL : ∀ {x y : V}, (G'.deleteEdges {s(u₀, c)}).Reachable x y → (x ∈ L ↔ y ∈ L) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (Iff.intro (hstepL_dir hadj) (hstepL_dir hadj.symm)).trans ih
  have ha₀L : leaf a₀ ∈ L := Or.inl (Or.inl ha₀)
  have hb₁L : leaf b₁ ∈ L := Or.inr hb₁
  have hb₀_notL : leaf b₀ ∉ L := by
    rintro ((h1 | h2) | h3)
    · exact Set.disjoint_left.mp hdw₀₁ h1 hb₀
    · exact hu₀_nt (h2 ▸ hT.isTerminalVertex_leaf b₀)
    · exact Set.disjoint_left.mp hdu₀₁ (hw₁_sub hb₀) (hw₃_sub h3)
  have ha₁_notL : leaf a₁ ∉ L := by
    rintro ((h1 | h2) | h3)
    · exact Set.disjoint_left.mp hdu₀₁ (hw₀_sub h1) (hw₂_sub ha₁)
    · exact hu₀_nt (h2 ▸ hT.isTerminalVertex_leaf a₁)
    · exact Set.disjoint_left.mp hdw₂₃ ha₁ h3
  have hu₀_in : ∀ {a b : X}, a ≠ b → leaf a ∈ L → leaf b ∉ L →
      u₀ ∈ (G'.subtreeHull (leaf '' (s(a, b) : Set X))).verts := fun {a b} hab ha hb ↦ by
    have himg : leaf '' (s(a, b) : Set X) = {leaf a, leaf b} := by ext v; simp [Sym2.coe_mk]
    have hnt : ({leaf a, leaf b} : Set V).Nontrivial :=
      ⟨leaf a, Set.mem_insert _ _, leaf b, by simp, fun h ↦ hab (leaf.injective h)⟩
    have hdiff : ({leaf a, leaf b} : Set V) \ {leaf a} = {leaf b} := by
      ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, hza⟩ ↦ hz.elim (fun h ↦ (hza h).elim) id,
        fun hz ↦ ⟨Or.inr hz, hz ▸ fun h ↦ hab (leaf.injective h.symm)⟩⟩
    rw [himg, hG'_tree.verts_subtreeHull_eq_biUnion_diff hnt (Set.mem_insert _ _), hdiff,
      Set.biUnion_singleton, IsTree.mem_verts_pathSubgraph_iff]
    exact Walk.fst_mem_support_of_mem_edges (hG'_tree.uniquePath (leaf a) (leaf b))
      ((hG'_tree.uniquePath (leaf a) (leaf b)).mem_edges_of_not_reachable_deleteEdges
        fun hr ↦ hb ((hwalkL hr).mp ha))
  rintro ⟨iso⟩
  have hdisj := (iso.displaysQuartet_iff (q := q)).mp hT_disp s(a₀, b₀) s(a₁, b₁)
    (Quartet.toSym2_ofFour a₀ b₀ a₁ b₁ ha₀b₀ ha₁b₁ ha₀a₁ ha₀b₁ hb₀a₁ hb₀b₁)
  exact Set.disjoint_left.mp hdisj (hu₀_in ha₀b₀ ha₀L hb₀_notL)
    (Sym2.eq_swap (a := a₁) (b := b₁) ▸ hu₀_in ha₁b₁.symm hb₁L ha₁_notL)

private theorem separatedInternalEdges_elim [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} {χ : Finpartition (Finset.univ : Finset X)}
    {x y : V} (h : s(x, y) ∈ separatedInternalEdges T leaf χ) :
    ∃ A ∈ χ.parts, ∃ B ∈ χ.parts, A ≠ B ∧
      x ∈ (T.subtreeHull (leaf '' (A : Set X))).verts ∧
      y ∈ (T.subtreeHull (leaf '' (B : Set X))).verts := by
  rcases mem_separatedInternalEdges_iff.mp h with
    ⟨_, u, v, heq, A, hA, B, hB, hAB, hu, hv⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨A, hA, B, hB, hAB, hu, hv⟩
  · exact ⟨B, hB, A, hA, hAB.symm, hv, hu⟩

private theorem sym2_ne_of_fst_ne {x y a b : V} (hxa : x ≠ a) (hya : y ≠ a) :
    s(x, y) ≠ s(a, b) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact hxa rfl
  · exact hya rfl

private theorem splitSide_subset_of_adj' [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ)
    {x y : V} (hxy : T.Adj x y) {A B : Finset X} (hA : A ∈ χ.parts) (hB : B ∈ χ.parts)
    (hAB : A ≠ B) (hx : x ∈ (T.subtreeHull (leaf '' (A : Set X))).verts)
    (hy : y ∈ (T.subtreeHull (leaf '' (B : Set X))).verts) :
    (T.subtreeHull (leaf '' (A : Set X))).verts ⊆ hT.splitSide x y := by
  obtain ⟨a, ha⟩ := χ.nonempty_of_mem_parts hA
  have hsub := hT.isSubtree_subtreeHull (A := leaf '' (A : Set X)) ⟨leaf a, a, ha, rfl⟩
  intro w hw
  by_contra hw_not
  rw [← Set.mem_compl_iff, hT.compl_splitSide hxy] at hw_not
  obtain ⟨p⟩ := hsub.connected ⟨x, hx⟩ ⟨w, hw⟩
  have hcross : ∀ {p₁ p₂ : (T.subtreeHull (leaf '' (A : Set X))).verts}
      (q : (T.subtreeHull (leaf '' (A : Set X))).coe.Walk p₁ p₂),
      p₁.1 ∈ hT.splitSide x y → p₂.1 ∈ hT.splitSide y x →
      y ∈ (T.subtreeHull (leaf '' (A : Set X))).verts := fun q h1 h2 ↦ by
    induction q with
    | nil => exact (Set.disjoint_left.mp (hT.disjoint_splitSide hxy) h1 h2).elim
    | @cons u v _ huv _ ih =>
      by_cases hv : v.1 ∈ hT.splitSide x y
      · exact ih hv h2
      · rw [← Set.mem_compl_iff, hT.compl_splitSide hxy] at hv
        obtain ⟨-, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hxy
          ((T.subtreeHull _).adj_sub huv) h1 hv
        exact v.2
  exact Set.disjoint_left.mp (hχ hA hB hAB) (hcross p (hT.self_mem_splitSide x y) hw_not) hy

private theorem mem_walk_support_of_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {p q a b : V} (hpq : T.Adj p q) (w : T.Walk a b)
    (ha : a ∈ hT.splitSide q p) (hb : b ∈ hT.splitSide p q) :
    q ∈ w.support := by
  have hdisj := hT.disjoint_splitSide hpq.symm
  induction w with
  | nil => exact (Set.disjoint_left.mp hdisj ha hb).elim
  | @cons x y _ hxy _ ih =>
    by_cases hy : y ∈ hT.splitSide q p
    · exact List.mem_cons_of_mem x (ih hy hb)
    · rw [← Set.mem_compl_iff, hT.compl_splitSide hpq.symm] at hy
      obtain ⟨rfl, -⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hpq.symm hxy ha hy
      exact List.mem_cons_self

private theorem pathInBranch_reachable {T : SimpleGraph V} (hT : T.IsTree)
    {H : T.Subgraph} (hH : H.IsSubtree) {p q z : V} (hpq : T.Adj p q)
    (hp : p ∈ H.verts) (hzH : z ∈ H.verts) (hz_side : z ∈ hT.splitSide q p) :
    ∃ hq : q ∈ H.verts ∩ hT.splitSide q p,
      (T.induce (H.verts ∩ hT.splitSide q p)).Reachable ⟨q, hq⟩ ⟨z, hzH, hz_side⟩ := by
  have hq_mem_pz : q ∈ (hT.pathSubgraph p z).verts := by
    rw [IsTree.mem_verts_pathSubgraph_iff, ← hT.uniquePath_reverse z p, Walk.support_reverse,
      List.mem_reverse]
    exact mem_walk_support_of_splitSide hT hpq (hT.uniquePath z p) hz_side
      (hT.self_mem_splitSide p q)
  have hqH : q ∈ H.verts := (hT.pathSubgraph_le_of_isSubtree hH hp hzH).1 hq_mem_pz
  have hsub_H : hT.pathSubgraph q z ≤ H := hT.pathSubgraph_le_of_isSubtree hH hqH hzH
  let Ssub : T.Subgraph := (⊤ : T.Subgraph).induce (hT.splitSide q p)
  have hSsub : Ssub.IsSubtree := by
    rw [Subgraph.isSubtree_def, ← induce_eq_coe_induce_top]
    exact ⟨connected_induce_splitSide' hT hpq.symm, hT.isAcyclic.induce _⟩
  have hsub_S : hT.pathSubgraph q z ≤ Ssub :=
    hT.pathSubgraph_le_of_isSubtree hSsub (hT.self_mem_splitSide q p) hz_side
  refine ⟨⟨hqH, hT.self_mem_splitSide q p⟩, ?_⟩
  obtain ⟨w⟩ := (hT.isSubtree_pathSubgraph q z).connected
    ⟨q, hT.left_mem_verts_pathSubgraph q z⟩ ⟨z, hT.right_mem_verts_pathSubgraph q z⟩
  let f : (hT.pathSubgraph q z).coe →g T.induce (H.verts ∩ hT.splitSide q p) :=
    { toFun := fun v ↦ ⟨v.1, hsub_H.1 v.2, hsub_S.1 v.2⟩
      map_rel' := fun hadj ↦ (hT.pathSubgraph q z).adj_sub hadj }
  exact ⟨w.map f⟩

/-- **Convexity preservation under cyclic rewiring**: if `χ` is convex on `T` and separates
`s(c, u₀)`, `s(u₁, w₃)`, and `s(u₂, w₄)`, then `χ` remains convex on
`snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅`. -/
theorem isConvexCharacter_snowflakeRewire [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅)
    {χ : Finpartition (Finset.univ : Finset X)} (hχ : T.IsConvexCharacter leaf χ)
    (he₀ : s(c, u₀) ∈ separatedInternalEdges T leaf χ)
    (hf₃ : s(u₁, w₃) ∈ separatedInternalEdges T leaf χ)
    (hf₄ : s(u₂, w₄) ∈ separatedInternalEdges T leaf χ) :
    (snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅).IsConvexCharacter leaf χ := by
  classical
  have hs' := hs
  rcases hs with ⟨hnd, hc_nt, _, hu₁_nt, hu₂_nt, _, _, _, _, _, _,
    hcu₀, hcu₁, hcu₂, _, hu₀w₁, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅⟩
  have hinj := nodup_ten_injective hnd
  have htree := hT.isTree
  let G' := snowflakeRewire T u₀ u₁ u₂ w₁ w₃ w₅
  have hG'_tree : G'.IsTree := isTree_snowflakeRewire htree hs'
  let S : Finset X → Set V := fun P ↦ (T.subtreeHull (leaf '' (P : Set X))).verts
  have he₀' : s(u₀, c) ∈ separatedInternalEdges T leaf χ := by rwa [Sym2.eq_swap]
  obtain ⟨A₀, hA₀, B₀, hB₀, hA₀B₀, hu₀A₀, hcB₀⟩ := separatedInternalEdges_elim he₀'
  have hc_nleaf : c ∉ Set.range leaf := by rwa [← hT.isTerminalVertex_iff_mem_range]
  have hu₁_nleaf : u₁ ∉ Set.range leaf := by rwa [← hT.isTerminalVertex_iff_mem_range]
  have hu₂_nleaf : u₂ ∉ Set.range leaf := by rwa [← hT.isTerminalVertex_iff_mem_range]
  have hNc : T.neighborSet c = {u₀, u₁, u₂} :=
    neighborSet_eq_triple_of_isBinary hT hc_nt hcu₀ hcu₁ hcu₂
      (hinj.ne (by decide : (1 : Fin 10) ≠ 2)) (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
      (hinj.ne (by decide : (2 : Fin 10) ≠ 3))
  have hNc' : T.neighborSet c = {u₀, u₂, u₁} := by
    rw [hNc]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hNu₁ : T.neighborSet u₁ = {c, w₂, w₃} :=
    neighborSet_eq_triple_of_isBinary hT hu₁_nt hcu₁.symm hu₁w₂ hu₁w₃
      (hinj.ne (by decide : (0 : Fin 10) ≠ 6)) (hinj.ne (by decide : (0 : Fin 10) ≠ 7))
      (hinj.ne (by decide : (6 : Fin 10) ≠ 7))
  have hNu₂ : T.neighborSet u₂ = {c, w₄, w₅} :=
    neighborSet_eq_triple_of_isBinary hT hu₂_nt hcu₂.symm hu₂w₄ hu₂w₅
      (hinj.ne (by decide : (0 : Fin 10) ≠ 8)) (hinj.ne (by decide : (0 : Fin 10) ≠ 9))
      (hinj.ne (by decide : (8 : Fin 10) ≠ 9))
  have hu₁B₀ : u₁ ∈ S B₀ :=
    (hχ.exists_adj_mem_hull_of_separated htree hc_nleaf hcu₀ hcu₁ hcu₂
      (hinj.ne (by decide : (2 : Fin 10) ≠ 1)) (hinj.ne (by decide : (3 : Fin 10) ≠ 1))
      (hinj.ne (by decide : (2 : Fin 10) ≠ 3)) hNc hB₀ hA₀ hA₀B₀.symm hcB₀ hu₀A₀).2
  have hu₂B₀ : u₂ ∈ S B₀ :=
    (hχ.exists_adj_mem_hull_of_separated htree hc_nleaf hcu₀ hcu₂ hcu₁
      (hinj.ne (by decide : (3 : Fin 10) ≠ 1)) (hinj.ne (by decide : (2 : Fin 10) ≠ 1))
      (hinj.ne (by decide : (3 : Fin 10) ≠ 2)) hNc' hB₀ hA₀ hA₀B₀.symm hcB₀ hu₀A₀).2
  obtain ⟨P₁, hP₁, Q₃, hQ₃, hPQ₃, hu₁P₁, hw₃Q₃⟩ := separatedInternalEdges_elim hf₃
  have hP₁B₀ : P₁ = B₀ := by_contra fun h ↦ Set.disjoint_left.mp (hχ hP₁ hB₀ h) hu₁P₁ hu₁B₀
  rw [hP₁B₀] at hPQ₃
  obtain ⟨P₂, hP₂, Q₄, hQ₄, hPQ₄, hu₂P₂, hw₄Q₄⟩ := separatedInternalEdges_elim hf₄
  have hP₂B₀ : P₂ = B₀ := by_contra fun h ↦ Set.disjoint_left.mp (hχ hP₂ hB₀ h) hu₂P₂ hu₂B₀
  rw [hP₂B₀] at hPQ₄
  have hSA₀_side : S A₀ ⊆ htree.splitSide u₀ c :=
    splitSide_subset_of_adj' htree hχ hcu₀.symm hA₀ hB₀ hA₀B₀ hu₀A₀ hcB₀
  have hSB₀_c : S B₀ ⊆ htree.splitSide c u₀ :=
    splitSide_subset_of_adj' htree hχ hcu₀ hB₀ hA₀ hA₀B₀.symm hcB₀ hu₀A₀
  have hSB₀_u₁ : S B₀ ⊆ htree.splitSide u₁ w₃ :=
    splitSide_subset_of_adj' htree hχ hu₁w₃ hB₀ hQ₃ hPQ₃ hu₁B₀ hw₃Q₃
  have hSB₀_u₂ : S B₀ ⊆ htree.splitSide u₂ w₄ :=
    splitSide_subset_of_adj' htree hχ hu₂w₄ hB₀ hQ₄ hPQ₄ hu₂B₀ hw₄Q₄
  obtain ⟨_, _, _, hpart_c, _⟩ := htree.splitSide_three_partition hcu₀ hcu₁ hcu₂
    (hinj.ne (by decide : (1 : Fin 10) ≠ 2)) (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
    (hinj.ne (by decide : (2 : Fin 10) ≠ 3)) hNc
  obtain ⟨_, _, _, hpart_u₁, _⟩ := htree.splitSide_three_partition hcu₁.symm hu₁w₂ hu₁w₃
    (hinj.ne (by decide : (0 : Fin 10) ≠ 6)) (hinj.ne (by decide : (0 : Fin 10) ≠ 7))
    (hinj.ne (by decide : (6 : Fin 10) ≠ 7)) hNu₁
  obtain ⟨_, _, _, hpart_u₂, _⟩ := htree.splitSide_three_partition hcu₂.symm hu₂w₄ hu₂w₅
    (hinj.ne (by decide : (0 : Fin 10) ≠ 8)) (hinj.ne (by decide : (0 : Fin 10) ≠ 9))
    (hinj.ne (by decide : (8 : Fin 10) ≠ 9)) hNu₂
  have hB₀_leaves : ∀ b ∈ B₀,
      leaf b ∈ htree.splitSide w₂ u₁ ∨ leaf b ∈ htree.splitSide w₅ u₂ := fun b hb ↦ by
    have hbS : leaf b ∈ S B₀ := subset_verts_subtreeHull T _ ⟨b, hb, rfl⟩
    have hb_c : leaf b ∈ htree.splitSide c u₀ := hSB₀_c hbS
    rw [hpart_c] at hb_c
    rcases hb_c with hbc | (hb1 | hb2)
    · exact (hc_nleaf ⟨b, hbc⟩).elim
    · rw [hpart_u₁] at hb1
      rcases hb1 with hbu₁ | (hbw₂ | hbw₃)
      · exact (hu₁_nleaf ⟨b, hbu₁⟩).elim
      · exact Or.inl hbw₂
      · exact (Set.disjoint_left.mp (htree.disjoint_splitSide hu₁w₃) (hSB₀_u₁ hbS) hbw₃).elim
    · rw [hpart_u₂] at hb2
      rcases hb2 with hbu₂ | (hbw₄ | hbw₅)
      · exact (hu₂_nleaf ⟨b, hbu₂⟩).elim
      · exact (Set.disjoint_left.mp (htree.disjoint_splitSide hu₂w₄) (hSB₀_u₂ hbS) hbw₄).elim
      · exact Or.inr hbw₅
  let V' : Finset X → Set V := fun P ↦
    if P = A₀ then S A₀ ∪ {c, u₂}
    else if P = B₀ then (S B₀ ∩ htree.splitSide w₂ u₁) ∪ {u₁} ∪
      (S B₀ ∩ htree.splitSide w₅ u₂)
    else S P
  have hV'A₀ : V' A₀ = S A₀ ∪ {c, u₂} := by dsimp only [V']; simp
  have hV'B₀ : V' B₀ =
      (S B₀ ∩ htree.splitSide w₂ u₁) ∪ {u₁} ∪ (S B₀ ∩ htree.splitSide w₅ u₂) := by
    dsimp only [V']; simp [hA₀B₀.symm]
  have hV'R : ∀ {R : Finset X}, R ≠ A₀ → R ≠ B₀ → V' R = S R := fun {R} hRA hRB ↦ by
    dsimp only [V']; simp [hRA, hRB]
  have hdisj_ch : ∀ {r a b : V}, T.Adj r a → T.Adj r b → a ≠ b →
      Disjoint (htree.splitSide a r) (htree.splitSide b r) := fun {r a b} hra hrb hab ↦
    htree.disjoint_sector_of_isChild_ne ⟨hra, htree.isAncestor_root r a⟩
      ⟨hrb, htree.isAncestor_root r b⟩ hab
  have hdu₀₁ := hdisj_ch hcu₀ hcu₁ (hinj.ne (by decide : (1 : Fin 10) ≠ 2))
  have hdu₀₂ := hdisj_ch hcu₀ hcu₂ (hinj.ne (by decide : (1 : Fin 10) ≠ 3))
  have hdu₁₂ := hdisj_ch hcu₁ hcu₂ (hinj.ne (by decide : (2 : Fin 10) ≠ 3))
  have hw₂_sub :=
    splitSide_adj_subset' htree hcu₁.symm hu₁w₂ (hinj.ne (by decide : (6 : Fin 10) ≠ 0))
  have hw₅_sub :=
    splitSide_adj_subset' htree hcu₂.symm hu₂w₅ (hinj.ne (by decide : (9 : Fin 10) ≠ 0))
  have hVB₀_sub : V' B₀ ⊆ S B₀ \ {c, u₂} := fun z hz ↦ by
    rw [hV'B₀] at hz
    have hzS : z ∈ S B₀ := by
      rcases hz with (h1 | rfl) | h2 <;> [exact h1.1; exact hu₁B₀; exact h2.1]
    refine ⟨hzS, ?_⟩
    rintro (hzc | hzu₂)
    · rcases hz with (h1 | h2) | h3
      · exact htree.notMem_splitSide_of_adj hcu₁.symm (hzc ▸ hw₂_sub h1.2)
      · exact hinj.ne (by decide : (0 : Fin 10) ≠ 2) (hzc.symm.trans (Set.mem_singleton_iff.mp h2))
      · exact htree.notMem_splitSide_of_adj hcu₂.symm (hzc ▸ hw₅_sub h3.2)
    · rcases hz with (h1 | h2) | h3
      · exact Set.disjoint_left.mp hdu₁₂ (hw₂_sub h1.2) (hzu₂ ▸ htree.self_mem_splitSide u₂ c)
      · exact hinj.ne (by decide : (3 : Fin 10) ≠ 2) (hzu₂.symm.trans (Set.mem_singleton_iff.mp h2))
      · exact htree.notMem_splitSide_of_adj hu₂w₅.symm (hzu₂ ▸ h3.2)
  have hsub_leaf : ∀ P ∈ χ.parts, leaf '' (P : Set X) ⊆ V' P := fun P hP ↦ by
    by_cases hPA : P = A₀
    · rw [hPA, hV'A₀]; exact (subset_verts_subtreeHull T _).trans Set.subset_union_left
    · by_cases hPB : P = B₀
      · rw [hPB, hV'B₀]
        rintro _ ⟨b, hb, rfl⟩
        rcases hB₀_leaves b hb with h2 | h5
        · exact Or.inl (Or.inl ⟨subset_verts_subtreeHull T _ ⟨b, hb, rfl⟩, h2⟩)
        · exact Or.inr ⟨subset_verts_subtreeHull T _ ⟨b, hb, rfl⟩, h5⟩
      · rw [hV'R hPA hPB]; exact subset_verts_subtreeHull T _
  have hdisj_V' : ∀ P ∈ χ.parts, ∀ Q ∈ χ.parts, P ≠ Q → Disjoint (V' P) (V' Q) := by
    have hdisj_one : ∀ {P Q : Finset X}, P ∈ χ.parts → Q ∈ χ.parts → P ≠ Q →
        P = A₀ → Disjoint (V' P) (V' Q) := by
      intro P Q hP hQ hPQ hPA
      subst hPA
      rw [Set.disjoint_left]
      intro z hzP hzQ
      rw [hV'A₀] at hzP
      have hzVB : Q = B₀ → z ∈ S B₀ \ {c, u₂} := fun hQB ↦ hVB₀_sub (hQB ▸ hzQ)
      rcases hzP with hzSA | hzc2
      · by_cases hQB : Q = B₀
        · exact Set.disjoint_left.mp (hχ hP hQ hPQ) hzSA (hQB ▸ (hzVB hQB).1)
        · rw [hV'R hPQ.symm hQB] at hzQ; exact Set.disjoint_left.mp (hχ hP hQ hPQ) hzSA hzQ
      · by_cases hQB : Q = B₀
        · exact (hzVB hQB).2 hzc2
        · rw [hV'R hPQ.symm hQB] at hzQ
          rcases hzc2 with rfl | rfl
          · exact Set.disjoint_left.mp (hχ hB₀ hQ fun h ↦ hQB h.symm) hcB₀ hzQ
          · exact Set.disjoint_left.mp (hχ hB₀ hQ fun h ↦ hQB h.symm) hu₂B₀ hzQ
    intro P hP Q hQ hPQ
    by_cases hPA : P = A₀
    · exact hdisj_one hP hQ hPQ hPA
    · by_cases hQA : Q = A₀
      · exact (hdisj_one hQ hP hPQ.symm hQA).symm
      · have hsub_PQ : ∀ {R : Finset X}, R ≠ A₀ → V' R ⊆ S R := fun {R} hRA ↦ by
          by_cases hRB : R = B₀
          · exact hRB ▸ hVB₀_sub.trans Set.sdiff_subset
          · rw [hV'R hRA hRB]
        exact (hχ hP hQ hPQ).mono (hsub_PQ hPA) (hsub_PQ hQA)
  have hstep_G' : ∀ {x y : V}, (x ≠ u₀ ∧ x ≠ u₁ ∧ x ≠ u₂) → (y ≠ u₀ ∧ y ≠ u₁ ∧ y ≠ u₂) →
      T.Adj x y → G'.Adj x y := fun hx hy hxy ↦
    snowflakeRewire_adj.mpr (Or.inl ⟨hxy, sym2_ne_of_fst_ne hx.1 hy.1,
      sym2_ne_of_fst_ne hx.2.1 hy.2.1, sym2_ne_of_fst_ne hx.2.2 hy.2.2⟩)
  have hc_adj : ∀ {y : V}, T.Adj c y → G'.Adj c y := fun hcy ↦
    snowflakeRewire_adj_of_not_mem hcy
      (hinj.ne (by decide : (0 : Fin 10) ≠ 1)) (hinj.ne (by decide : (0 : Fin 10) ≠ 2))
      (hinj.ne (by decide : (0 : Fin 10) ≠ 3)) (hinj.ne (by decide : (0 : Fin 10) ≠ 5))
      (hinj.ne (by decide : (0 : Fin 10) ≠ 7)) (hinj.ne (by decide : (0 : Fin 10) ≠ 9))
  have hconn_V' : ∀ P ∈ χ.parts, (G'.induce (V' P)).Connected := fun P hP ↦ by
    have hTconn : (T.induce (S P)).Connected := by
      obtain ⟨a, ha⟩ := χ.nonempty_of_mem_parts hP
      have hsub := htree.isSubtree_subtreeHull (A := leaf '' (P : Set X)) ⟨leaf a, a, ha, rfl⟩
      let f : (T.subtreeHull (leaf '' (P : Set X))).coe →g T.induce (S P) :=
        ⟨fun z ↦ ⟨z.1, z.2⟩, fun h ↦ (T.subtreeHull _).adj_sub h⟩
      exact hsub.isTree.connected.map f fun ⟨z, hz⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
    by_cases hPA : P = A₀
    · rw [hPA, hV'A₀]
      have hG'_u₀c : G'.Adj u₀ c := (hc_adj hcu₀).symm
      have hG'_cu₂ : G'.Adj c u₂ := hc_adj hcu₂
      have hG'_u₂w₁ : G'.Adj u₂ w₁ :=
        snowflakeRewire_adj.mpr (Or.inr ⟨Or.inl rfl, hinj.ne (by decide : (3 : Fin 10) ≠ 5)⟩)
      let W := S A₀ ∪ {c, u₂}
      have hu₀W : u₀ ∈ W := Or.inl hu₀A₀
      have hcW : c ∈ W := Or.inr (Or.inl rfl)
      have hu₂W : u₂ ∈ W := Or.inr (Or.inr rfl)
      have hreach_edge : ∀ {x y : V} (hx : x ∈ S A₀) (hy : y ∈ S A₀), T.Adj x y →
          (G'.induce W).Reachable ⟨x, Or.inl hx⟩ ⟨y, Or.inl hy⟩ := fun {x y} hx hy hxy ↦ by
        have hnot12 : ∀ z ∈ S A₀, z ≠ u₁ ∧ z ≠ u₂ := fun z hz ↦
          ⟨fun h ↦ Set.disjoint_left.mp hdu₀₁ (hSA₀_side hz) (h ▸ htree.self_mem_splitSide u₁ c),
           fun h ↦ Set.disjoint_left.mp hdu₀₂ (hSA₀_side hz) (h ▸ htree.self_mem_splitSide u₂ c)⟩
        by_cases h1 : s(x, y) = s(u₀, w₁)
        · have hw₁W : w₁ ∈ W := by
            rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact Or.inl hy; exact Or.inl hx]
          have hpath : (G'.induce W).Reachable ⟨u₀, hu₀W⟩ ⟨w₁, hw₁W⟩ :=
            (Adj.reachable (show (G'.induce W).Adj ⟨u₀, hu₀W⟩ ⟨c, hcW⟩ from hG'_u₀c)).trans
              ((Adj.reachable (show (G'.induce W).Adj ⟨c, hcW⟩ ⟨u₂, hu₂W⟩ from hG'_cu₂)).trans
                (Adj.reachable (show (G'.induce W).Adj ⟨u₂, hu₂W⟩ ⟨w₁, hw₁W⟩ from hG'_u₂w₁)))
          rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpath
          · exact hpath.symm
        · exact Adj.reachable (snowflakeRewire_adj.mpr (Or.inl ⟨hxy, h1,
            sym2_ne_of_fst_ne (hnot12 x hx).1 (hnot12 y hy).1,
            sym2_ne_of_fst_ne (hnot12 x hx).2 (hnot12 y hy).2⟩))
      have hreach_S : ∀ x y : S A₀,
          (G'.induce W).Reachable ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ := fun x y ↦ by
        obtain ⟨w⟩ := (hPA ▸ hTconn) x y
        induction w with
        | nil => exact Reachable.rfl
        | @cons a b _ hab _ ih => exact (hreach_edge a.2 b.2 hab).trans ih
      refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u₀, hu₀W⟩⟩⟩
      have hbase : ∀ x_pt : W, (G'.induce W).Reachable ⟨u₀, hu₀W⟩ x_pt := fun x_pt ↦ by
        rcases x_pt.2 with hzS | (hzc | hzu₂)
        · exact hreach_S ⟨u₀, hu₀A₀⟩ ⟨x_pt.1, hzS⟩
        · rw [show x_pt = ⟨c, hcW⟩ from Subtype.ext hzc]
          exact Adj.reachable (show (G'.induce W).Adj ⟨u₀, hu₀W⟩ ⟨c, hcW⟩ from hG'_u₀c)
        · rw [show x_pt = ⟨u₂, hu₂W⟩ from Subtype.ext hzu₂]
          exact (Adj.reachable (show (G'.induce W).Adj ⟨u₀, hu₀W⟩ ⟨c, hcW⟩ from hG'_u₀c)).trans
            (Adj.reachable (show (G'.induce W).Adj ⟨c, hcW⟩ ⟨u₂, hu₂W⟩ from hG'_cu₂))
      exact (hbase x).symm.trans (hbase y)
    · by_cases hPB : P = B₀
      · rw [hPB, hV'B₀]
        let W := (S B₀ ∩ htree.splitSide w₂ u₁) ∪ {u₁} ∪ (S B₀ ∩ htree.splitSide w₅ u₂)
        have hu₁W : u₁ ∈ W := Or.inl (Or.inr rfl)
        have hG'_u₁w₂ : G'.Adj u₁ w₂ := (snowflakeRewire_adj_of_not_mem hu₁w₂.symm
          (hinj.ne (by decide : (6 : Fin 10) ≠ 1)) (hinj.ne (by decide : (6 : Fin 10) ≠ 2))
          (hinj.ne (by decide : (6 : Fin 10) ≠ 3)) (hinj.ne (by decide : (6 : Fin 10) ≠ 5))
          (hinj.ne (by decide : (6 : Fin 10) ≠ 7)) (hinj.ne (by decide : (6 : Fin 10) ≠ 9))).symm
        have hG'_u₁w₅ : G'.Adj u₁ w₅ := snowflakeRewire_adj.mpr
          (Or.inr ⟨Or.inr (Or.inr rfl), hinj.ne (by decide : (2 : Fin 10) ≠ 9)⟩)
        obtain ⟨b₀, hb₀⟩ := χ.nonempty_of_mem_parts hB₀
        have hHsub := htree.isSubtree_subtreeHull (A := leaf '' (B₀ : Set X))
          ⟨leaf b₀, b₀, hb₀, rfl⟩
        have hnot_u_w2 : ∀ z ∈ htree.splitSide w₂ u₁, z ≠ u₀ ∧ z ≠ u₁ ∧ z ≠ u₂ := fun z hz ↦
          ⟨fun h ↦ Set.disjoint_left.mp hdu₀₁ (h ▸ htree.self_mem_splitSide u₀ c) (hw₂_sub hz),
           fun h ↦ htree.notMem_splitSide_of_adj hu₁w₂.symm (h ▸ hz),
           fun h ↦ Set.disjoint_left.mp hdu₁₂ (hw₂_sub hz) (h ▸ htree.self_mem_splitSide u₂ c)⟩
        have hnot_u_w5 : ∀ z ∈ htree.splitSide w₅ u₂, z ≠ u₀ ∧ z ≠ u₁ ∧ z ≠ u₂ := fun z hz ↦
          ⟨fun h ↦ Set.disjoint_left.mp hdu₀₂ (h ▸ htree.self_mem_splitSide u₀ c) (hw₅_sub hz),
           fun h ↦ Set.disjoint_left.mp hdu₁₂ (h ▸ htree.self_mem_splitSide u₁ c) (hw₅_sub hz),
           fun h ↦ htree.notMem_splitSide_of_adj hu₂w₅.symm (h ▸ hz)⟩
        refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u₁, hu₁W⟩⟩⟩
        have hbase : ∀ x_pt : W, (G'.induce W).Reachable ⟨u₁, hu₁W⟩ x_pt := fun x_pt ↦ by
          rcases x_pt.2 with (⟨hzS, hz2⟩ | hzu₁) | ⟨hzS, hz5⟩
          · obtain ⟨hw₂_mem, ⟨walk⟩⟩ := pathInBranch_reachable htree hHsub hu₁w₂ hu₁B₀ hzS hz2
            let f : T.induce (S B₀ ∩ htree.splitSide w₂ u₁) →g G'.induce W :=
              ⟨fun v ↦ ⟨v.1, Or.inl (Or.inl v.2)⟩,
                fun {a b} hab ↦ hstep_G' (hnot_u_w2 a.1 a.2.2) (hnot_u_w2 b.1 b.2.2) hab⟩
            exact (Adj.reachable (show (G'.induce W).Adj ⟨u₁, hu₁W⟩
              ⟨w₂, Or.inl (Or.inl hw₂_mem)⟩ from hG'_u₁w₂)).trans ⟨walk.map f⟩
          · exact (show x_pt = ⟨u₁, hu₁W⟩ from Subtype.ext hzu₁) ▸ Reachable.rfl
          · obtain ⟨hw₅_mem, ⟨walk⟩⟩ := pathInBranch_reachable htree hHsub hu₂w₅ hu₂B₀ hzS hz5
            let f : T.induce (S B₀ ∩ htree.splitSide w₅ u₂) →g G'.induce W :=
              ⟨fun v ↦ ⟨v.1, Or.inr v.2⟩,
                fun {a b} hab ↦ hstep_G' (hnot_u_w5 a.1 a.2.2) (hnot_u_w5 b.1 b.2.2) hab⟩
            exact (Adj.reachable (show (G'.induce W).Adj ⟨u₁, hu₁W⟩
              ⟨w₅, Or.inr hw₅_mem⟩ from hG'_u₁w₅)).trans ⟨walk.map f⟩
        exact (hbase x).symm.trans (hbase y)
      · rw [hV'R hPA hPB]
        have hnot_u : ∀ z ∈ S P, z ≠ u₀ ∧ z ≠ u₁ ∧ z ≠ u₂ := fun z hz ↦
          ⟨fun h ↦ Set.disjoint_left.mp (hχ hP hA₀ hPA) hz (h ▸ hu₀A₀),
           fun h ↦ Set.disjoint_left.mp (hχ hP hB₀ hPB) hz (h ▸ hu₁B₀),
           fun h ↦ Set.disjoint_left.mp (hχ hP hB₀ hPB) hz (h ▸ hu₂B₀)⟩
        exact hTconn.map ⟨fun z ↦ z, fun {a b} hab ↦
          hstep_G' (hnot_u a.1 a.2) (hnot_u b.1 b.2) hab⟩ (fun z ↦ ⟨z, rfl⟩)
  intro P hP Q hQ hPQ
  have hsubHull : ∀ R ∈ χ.parts, (G'.subtreeHull (leaf '' (R : Set X))).verts ⊆ V' R :=
    fun R hR ↦ by
      let H : G'.Subgraph := (⊤ : G'.Subgraph).induce (V' R)
      have hH : H.IsSubtree := by
        rw [Subgraph.isSubtree_def, ← induce_eq_coe_induce_top]
        exact ⟨hconn_V' R hR, hG'_tree.isAcyclic.induce _⟩
      exact (subtreeHull_le_of_isSubtree hH (hsub_leaf R hR)).1
  exact Set.disjoint_of_subset (hsubHull P hP) (hsubHull Q hQ) (hdisj_V' P hP Q hQ hPQ)

end SnowflakeAndRewiring

/-! ### 2. Snowflake Obstruction Theorem -/

section SnowflakeObstruction

variable {V X : Type*}

private theorem separated_pair_at_branch [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {C : Finset (Finpartition (Finset.univ : Finset X))}
    (hdef : T.DefinesByBinaryCharacters leaf C)
    {c u a b : V} (hu_nt : ¬T.IsTerminalVertex u)
    (ha_nt : ¬T.IsTerminalVertex a) (hb_nt : ¬T.IsTerminalVertex b)
    (hcu : T.Adj c u) (hua : T.Adj u a) (hub : T.Adj u b)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    {χu χ1 χ2 : Finpartition (Finset.univ : Finset X)}
    (hC_eq : C = {χu, χ1, χ2})
    (hsep_u : s(c, u) ∈ separatedInternalEdges T leaf χu) :
    ∃ a' b' : V, ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
      s(u, a') ∈ separatedInternalEdges T leaf χ1 ∧
      s(u, b') ∈ separatedInternalEdges T leaf χ2 := by
  have mk_int : ∀ {x : V}, T.Adj u x → ¬T.IsTerminalVertex x → s(u, x) ∈ T.internalEdgeSet :=
    fun hux hx ↦ mem_internalEdgeSet_iff.mpr ⟨hux, fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
  obtain ⟨χa, hχa, ha_sep⟩ :=
    exists_mem_separatedInternalEdges_of_definesByBinaryCharacters hT hdef (mk_int hua ha_nt)
  obtain ⟨χb, hχb, hb_sep⟩ :=
    exists_mem_separatedInternalEdges_of_definesByBinaryCharacters hT hdef (mk_int hub hb_nt)
  have hne_u : ∀ {x : V} {χx : Finpartition (Finset.univ : Finset X)},
      χx ∈ C → c ≠ x → s(u, x) ∈ separatedInternalEdges T leaf χx → χx ≠ χu :=
    fun {x χx} hχx hcx hx_sep h ↦ by
      subst h
      have hne : s(u, x) ≠ s(c, u) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨huc, _⟩ | ⟨_, hcx'⟩
        · exact hcu.ne huc.symm
        · exact hcx hcx'.symm
      exact (hdef.1 χx hχx).separatedInternalEdges_disjoint_endpoints hT hx_sep hsep_u hne u
        ⟨Sym2.mem_mk_left u x, Sym2.mem_mk_right c u⟩
  have hχa_ne_u := hne_u hχa hca ha_sep
  have hχb_ne_u := hne_u hχb hcb hb_sep
  have hχa_ne_b : χa ≠ χb := fun h ↦ by
    subst h
    exact (hdef.1 χa hχa).separatedInternalEdges_disjoint_endpoints hT ha_sep hb_sep
      (fun heq ↦ hab (sym2_eq_left_iff.mp heq)) u ⟨Sym2.mem_mk_left u a, Sym2.mem_mk_left u b⟩
  rw [hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hχa hχb
  rcases hχa with rfl | rfl | rfl
  · exact (hχa_ne_u rfl).elim
  · rcases hχb with rfl | rfl | rfl
    · exact (hχb_ne_u rfl).elim
    · exact (hχa_ne_b rfl).elim
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, ha_sep, hb_sep⟩
  · rcases hχb with rfl | rfl | rfl
    · exact (hχb_ne_u rfl).elim
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, hb_sep, ha_sep⟩
    · exact (hχa_ne_b rfl).elim

/-- **Snowflake obstruction**: no finite binary phylogenetic `X`-tree containing an internal
snowflake can be defined (even among binary trees) by at most `3` characters. -/
theorem not_definesByBinaryCharacters_of_snowflake [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅)
    {C : Finset (Finpartition (Finset.univ : Finset X))} (hC : C.card ≤ 3) :
    ¬T.DefinesByBinaryCharacters leaf C := by
  classical
  intro hdef
  have hs0 := hs
  rcases hs with ⟨hnd, hc_nt, hu₀_nt, hu₁_nt, hu₂_nt, hw₀_nt, hw₁_nt, hw₂_nt, hw₃_nt,
    hw₄_nt, hw₅_nt, hcu₀, hcu₁, hcu₂, hu₀w₀, hu₀w₁, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅⟩
  have hinj := nodup_ten_injective hnd
  have mk_int : ∀ {u : V}, T.Adj c u → ¬T.IsTerminalVertex u → s(c, u) ∈ T.internalEdgeSet :=
    fun hcu hu ↦ mem_internalEdgeSet_iff.mpr ⟨hcu, fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
  obtain ⟨χ₀, hχ₀, he₀_sep⟩ := exists_mem_separatedInternalEdges_of_definesByBinaryCharacters
    hT hdef (mk_int hcu₀ hu₀_nt)
  obtain ⟨χ₁, hχ₁, he₁_sep⟩ := exists_mem_separatedInternalEdges_of_definesByBinaryCharacters
    hT hdef (mk_int hcu₁ hu₁_nt)
  obtain ⟨χ₂, hχ₂, he₂_sep⟩ := exists_mem_separatedInternalEdges_of_definesByBinaryCharacters
    hT hdef (mk_int hcu₂ hu₂_nt)
  have hne_c : ∀ {x y : V} {χx χy : Finpartition (Finset.univ : Finset X)},
      χx ∈ C → x ≠ y → s(c, x) ∈ separatedInternalEdges T leaf χx →
      s(c, y) ∈ separatedInternalEdges T leaf χy → χx ≠ χy :=
    fun {x y χx χy} hχx hxy hx hy h ↦ by
      subst h
      exact (hdef.1 χx hχx).separatedInternalEdges_disjoint_endpoints hT hx hy
        (fun heq ↦ hxy (sym2_eq_left_iff.mp heq)) c ⟨Sym2.mem_mk_left c x, Sym2.mem_mk_left c y⟩
  have h01 := hne_c hχ₀ (hinj.ne (by decide : (1 : Fin 10) ≠ 2)) he₀_sep he₁_sep
  have h02 := hne_c hχ₀ (hinj.ne (by decide : (1 : Fin 10) ≠ 3)) he₀_sep he₂_sep
  have h12 := hne_c hχ₁ (hinj.ne (by decide : (2 : Fin 10) ≠ 3)) he₁_sep he₂_sep
  have hC_eq : C = {χ₀, χ₁, χ₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun χ hχ ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hχ
      rcases hχ with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]; exact hC
  obtain ⟨w₀', w₁', hw01_eq, hf₀'_sep, hf₁'_sep⟩ := separated_pair_at_branch hT hdef hu₀_nt
    hw₀_nt hw₁_nt hcu₀ hu₀w₀ hu₀w₁ (hinj.ne (by decide : (0 : Fin 10) ≠ 4))
    (hinj.ne (by decide : (0 : Fin 10) ≠ 5)) (hinj.ne (by decide : (4 : Fin 10) ≠ 5))
    hC_eq he₀_sep
  have hC_eq1 : C = {χ₁, χ₂, χ₀} := by rw [hC_eq]; ext z; simp [or_comm, or_left_comm]
  obtain ⟨w₂', w₃', hw23_eq, hf₂'_sep, hf₃'_sep⟩ := separated_pair_at_branch hT hdef hu₁_nt
    hw₂_nt hw₃_nt hcu₁ hu₁w₂ hu₁w₃ (hinj.ne (by decide : (0 : Fin 10) ≠ 6))
    (hinj.ne (by decide : (0 : Fin 10) ≠ 7)) (hinj.ne (by decide : (6 : Fin 10) ≠ 7))
    hC_eq1 he₁_sep
  have hC_eq2 : C = {χ₂, χ₀, χ₁} := by rw [hC_eq]; ext z; simp [or_comm, or_left_comm]
  obtain ⟨w₄', w₅', hw45_eq, hf₄'_sep, hf₅'_sep⟩ := separated_pair_at_branch hT hdef hu₂_nt
    hw₄_nt hw₅_nt hcu₂ hu₂w₄ hu₂w₅ (hinj.ne (by decide : (0 : Fin 10) ≠ 8))
    (hinj.ne (by decide : (0 : Fin 10) ≠ 9)) (hinj.ne (by decide : (8 : Fin 10) ≠ 9))
    hC_eq2 he₂_sep
  have hs1 : IsInternalSnowflake T c u₀ u₁ u₂ w₀' w₁' w₂ w₃ w₄ w₅ := by
    rcases hw01_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hs0; exact hs0.swap_w01]
  have hs2 : IsInternalSnowflake T c u₀ u₁ u₂ w₀' w₁' w₂' w₃' w₄ w₅ := by
    rcases hw23_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hs1; exact hs1.swap_w23]
  have hs3 : IsInternalSnowflake T c u₀ u₁ u₂ w₀' w₁' w₂' w₃' w₄' w₅' := by
    rcases hw45_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hs2; exact hs2.swap_w45]
  let G' := snowflakeRewire T u₀ u₁ u₂ w₁' w₃' w₅'
  have hG'_bin : G'.IsBinaryPhylogeneticXTree leaf :=
    isBinaryPhylogeneticXTree_snowflakeRewire hT hs3
  have hconv0 : G'.IsConvexCharacter leaf χ₀ :=
    isConvexCharacter_snowflakeRewire hT hs3 (hdef.1 χ₀ hχ₀) he₀_sep hf₃'_sep hf₄'_sep
  have hconv1 : G'.IsConvexCharacter leaf χ₁ := by
    change (snowflakeRewire T u₀ u₁ u₂ w₁' w₃' w₅').IsConvexCharacter leaf χ₁
    rw [← snowflakeRewire_cycle]
    exact isConvexCharacter_snowflakeRewire hT hs3.cycle (hdef.1 χ₁ hχ₁) he₁_sep hf₅'_sep hf₀'_sep
  have hconv2 : G'.IsConvexCharacter leaf χ₂ := by
    change (snowflakeRewire T u₀ u₁ u₂ w₁' w₃' w₅').IsConvexCharacter leaf χ₂
    rw [← snowflakeRewire_cycle, ← snowflakeRewire_cycle]
    exact isConvexCharacter_snowflakeRewire hT hs3.cycle.cycle (hdef.1 χ₂ hχ₂) he₂_sep hf₁'_sep
      hf₂'_sep
  have hG'_conv : ∀ χ ∈ C, G'.IsConvexCharacter leaf χ := fun χ hχ ↦ by
    rw [hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hχ
    rcases hχ with rfl | rfl | rfl <;> assumption
  exact not_nonempty_xTreeIso_snowflakeRewire hT hs3 (hdef.nonempty_xTreeIso hG'_bin hG'_conv)

/-- A finite binary phylogenetic `X`-tree containing an internal snowflake cannot be defined
among all phylogenetic `X`-trees by at most `3` characters. -/
theorem not_definesByCharacters_of_snowflake [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅)
    {C : Finset (Finpartition (Finset.univ : Finset X))} (hC : C.card ≤ 3) :
    ¬T.DefinesByCharacters leaf C := fun hdef ↦
  not_definesByBinaryCharacters_of_snowflake hT hs hC hdef.definesByBinaryCharacters

end SnowflakeObstruction

/-! ### 3. Twelve-Leaf Snowflake Tree and Extension to `n ≥ 12` -/

section SnowflakeConstruction

/-- The canonical 12-leaf snowflake binary tree on `Fin 22`, with internal vertices `0..9`
(`0` adjacent to `1, 2, 3`; `1` to `4, 5`; `2` to `6, 7`; `3` to `8, 9`) and leaves `10..21`
attached in pairs to `4..9`. -/
@[expose] def snowflake12 : SimpleGraph (Fin 22) where
  Adj u v := u ≠ v ∧ ((u.1 - 2) / 2 = v.1 ∨ (v.1 - 2) / 2 = u.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem snowflake12_def (u v : Fin 22) :
    snowflake12.Adj u v ↔ u ≠ v ∧ ((u.1 - 2) / 2 = v.1 ∨ (v.1 - 2) / 2 = u.1) :=
  Iff.rfl

/-- Decidability of adjacency in `snowflake12`. -/
instance instDecidableRelSnowflake12Adj : DecidableRel snowflake12.Adj := fun u v ↦ by
  dsimp [snowflake12]; infer_instance

/-- Leaf embedding `Fin 12 ↪ Fin 22` into `snowflake12` sending `i` to `i + 10`. -/
@[expose] def snowflake12Leaf : Fin 12 ↪ Fin 22 where
  toFun i := ⟨i.1 + 10, by omega⟩
  inj' i j h := Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

@[simp]
theorem snowflake12Leaf_apply (i : Fin 12) : snowflake12Leaf i = ⟨i.1 + 10, by omega⟩ := rfl

private theorem snowflake12_adj_parent {v : Fin 22} (hv : v ≠ 0) :
    snowflake12.Adj v ⟨(v.1 - 2) / 2, by omega⟩ := by
  rw [snowflake12_def]
  exact ⟨fun h ↦ hv (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), Or.inl rfl⟩

private theorem snowflake12_degree_eq (v : Fin 22) :
    snowflake12.degree v = (Finset.univ.filter fun w : Fin 22 ↦ snowflake12.Adj v w).card := by
  rw [← card_neighborFinset_eq_degree]; congr 1; ext w; simp

/-- The canonical 12-leaf snowflake graph `snowflake12` is a tree. -/
theorem isTree_snowflake12 : snowflake12.IsTree := by
  have hreach_zero : ∀ v : Fin 22, snowflake12.Reachable v 0 := fun v ↦ by
    let p : Fin 22 → Fin 22 := fun x ↦ ⟨(x.1 - 2) / 2, by omega⟩
    have hstep : ∀ x : Fin 22, snowflake12.Reachable x (p x) := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.rfl
      · exact (snowflake12_adj_parent hx).reachable
    have hp3 : p (p (p v)) = 0 := Fin.ext (by dsimp [p]; omega)
    exact (hstep v).trans ((hstep (p v)).trans (hp3 ▸ hstep (p (p v))))
  refine isTree_iff_connected_and_card.mpr
    ⟨(connected_iff _).mpr ⟨fun u v ↦ (hreach_zero u).trans (hreach_zero v).symm, ⟨0⟩⟩, ?_⟩
  have hsum : ∑ v : Fin 22,
      (Finset.univ.filter fun w : Fin 22 ↦ snowflake12.Adj v w).card = 42 := by decide
  have htwice := snowflake12.sum_degrees_eq_twice_card_edges
  simp_rw [snowflake12_degree_eq, hsum] at htwice
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  have hV : Nat.card (Fin 22) = 22 := by simp
  omega

private theorem snowflake12_isTerminalVertex_iff (v : Fin 22) :
    snowflake12.IsTerminalVertex v ↔ 10 ≤ v.1 := by
  rw [← mem_leaves_iff_isTerminalVertex, mem_leaves_iff, snowflake12_degree_eq]
  exact (by decide : ∀ u : Fin 22,
    (Finset.univ.filter fun w : Fin 22 ↦ snowflake12.Adj u w).card = 1 ↔ 10 ≤ u.1) v

private theorem ncard_neighborSet_eq_degree' {U : Type} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (v : U) : (H.neighborSet v).ncard = H.degree v := by
  have h := Set.ncard_coe_finset (H.neighborFinset v)
  rwa [H.coe_neighborFinset v, card_neighborFinset_eq_degree] at h

/-- `snowflake12` is a binary phylogenetic `Fin 12`-tree. -/
theorem isBinaryPhylogeneticXTree_snowflake12 :
    snowflake12.IsBinaryPhylogeneticXTree snowflake12Leaf := by
  have hdeg3 : ∀ v : Fin 22, ¬snowflake12.IsTerminalVertex v →
      (snowflake12.neighborSet v).ncard = 3 := fun v hv ↦ by
    rw [ncard_neighborSet_eq_degree', snowflake12_degree_eq]
    rw [snowflake12_isTerminalVertex_iff] at hv
    exact (by decide : ∀ u : Fin 22, ¬10 ≤ u.1 →
      (Finset.univ.filter fun w : Fin 22 ↦ snowflake12.Adj u w).card = 3) v hv
  refine ⟨⟨isTree_snowflake12, fun v ↦ ?_, fun v hv ↦ (hdeg3 v hv).ge⟩, hdeg3⟩
  rw [snowflake12_isTerminalVertex_iff]
  refine ⟨fun hv10 ↦ ⟨⟨v.1 - 10, by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
  rintro ⟨i, rfl⟩; dsimp; omega

/-- Vertices `0..9` form an internal snowflake in `snowflake12`. -/
theorem isInternalSnowflake_snowflake12 :
    IsInternalSnowflake snowflake12 0 1 2 3 4 5 6 7 8 9 := by
  rw [isInternalSnowflake_def]
  simp only [snowflake12_isTerminalVertex_iff]
  decide

private theorem glueClawThree_step {k : ℕ} (hk : 1 ≤ k) {V : Type} [Finite V]
    {T : SimpleGraph V} {leaf : Fin k ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V}
    (hs : IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅) :
    ∃ (V' : Type) (_ : Fintype V') (T' : SimpleGraph V') (leaf' : Fin (k + 1) ↪ V')
      (c' u₀' u₁' u₂' w₀' w₁' w₂' w₃' w₄' w₅' : V'),
      T'.IsBinaryPhylogeneticXTree leaf' ∧
        IsInternalSnowflake T' c' u₀' u₁' u₂' w₀' w₁' w₂' w₃' w₄' w₅' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let x₀ : Fin k := ⟨0, hk⟩
  let l₁ : V := leaf x₀
  have hl₁_term : T.IsTerminalVertex l₁ := hT.isTerminalVertex_leaf x₀
  have hl₂_term : (clawGraph 3).IsTerminalVertex (some 0) :=
    isTerminalVertex_clawGraph_some 3 0
  let W := {v : V // v ≠ l₁} ⊕ {v : Option (Fin 3) // v ≠ some 0}
  let G : SimpleGraph W := glueTrees T (clawGraph 3) l₁ (some 0)
  let leafFun : Fin (k + 1) → W :=
    Fin.cases (Sum.inr ⟨some 1, by decide⟩) fun j : Fin k ↦
      if hj : j = x₀ then Sum.inr ⟨some 2, by decide⟩
      else Sum.inl ⟨leaf j, fun h ↦ hj (leaf.injective h)⟩
  have h0 : leafFun 0 = Sum.inr ⟨some 1, by decide⟩ := rfl
  have hsucc_x0 : leafFun x₀.succ = Sum.inr ⟨some 2, by decide⟩ := by simp [leafFun]
  have hsucc_ne : ∀ {j : Fin k} (hj : j ≠ x₀),
      leafFun j.succ = Sum.inl ⟨leaf j, fun h ↦ hj (leaf.injective h)⟩ := fun {j} hj ↦ by
    simp only [leafFun, Fin.cases_succ]
    split_ifs with h
    · exact (hj h).elim
    · rfl
  let leaf' : Fin (k + 1) ↪ W :=
    { toFun := leafFun
      inj' x y hij := by
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
        · rfl
        · rcases eq_or_ne j x₀ with rfl | hj
          · rw [h0, hsucc_x0] at hij
            exact absurd (Option.some.inj (congrArg Subtype.val (Sum.inr.inj hij))) (by decide)
          · rw [h0, hsucc_ne hj] at hij; cases hij
        · rcases eq_or_ne i x₀ with rfl | hi
          · rw [hsucc_x0, h0] at hij
            exact absurd (Option.some.inj (congrArg Subtype.val (Sum.inr.inj hij))) (by decide)
          · rw [hsucc_ne hi, h0] at hij; cases hij
        · rcases eq_or_ne i x₀ with rfl | hi <;> rcases eq_or_ne j x₀ with rfl | hj
          · rfl
          · rw [hsucc_x0, hsucc_ne hj] at hij; cases hij
          · rw [hsucc_ne hi, hsucc_x0] at hij; cases hij
          · rw [hsucc_ne hi, hsucc_ne hj] at hij
            exact congrArg Fin.succ (leaf.injective (congrArg Subtype.val (Sum.inl.inj hij))) }
  have hrange : ∀ w : W, G.IsTerminalVertex w ↔ w ∈ Set.range leaf' := fun w ↦ by
    rw [← mem_leaves_iff_isTerminalVertex]
    cases w with
    | inl x =>
      rw [mem_leaves_glueTrees_inl_iff hl₂_term x, mem_leaves_iff_isTerminalVertex,
        hT.isTerminalVertex_iff_mem_range]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.succ, (hsucc_ne fun h ↦ x.2 (hj ▸ congrArg leaf h)).trans
        (congrArg Sum.inl (Subtype.ext hj))⟩, fun ⟨i, hi⟩ ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · change leafFun 0 = Sum.inl x at hi; rw [h0] at hi; cases hi
      · rcases eq_or_ne j x₀ with rfl | hj
        · change leafFun x₀.succ = Sum.inl x at hi; rw [hsucc_x0] at hi; cases hi
        · change leafFun j.succ = Sum.inl x at hi; rw [hsucc_ne hj] at hi
          exact ⟨j, congrArg Subtype.val (Sum.inl.inj hi)⟩
    | inr y =>
      rcases y with ⟨_ | j, hj⟩
      · have hdeg : G.degree (Sum.inr ⟨none, hj⟩) = 3 := by
          rw [glueTrees_degree_inr hl₁_term]; exact degree_clawGraph_none 3
        refine ⟨fun hmem ↦ by have := mem_leaves_iff.mp hmem; omega, ?_⟩
        rintro ⟨i, hi⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · change leafFun 0 = _ at hi; rw [h0] at hi; cases congrArg Subtype.val (Sum.inr.inj hi)
        · rcases eq_or_ne j x₀ with rfl | hj'
          · change leafFun x₀.succ = _ at hi; rw [hsucc_x0] at hi
            cases congrArg Subtype.val (Sum.inr.inj hi)
          · change leafFun j.succ = _ at hi; rw [hsucc_ne hj'] at hi; cases hi
      · rw [mem_leaves_glueTrees_inr_iff hl₁_term ⟨some j, hj⟩, mem_leaves_iff_isTerminalVertex]
        fin_cases j
        · exact (hj rfl).elim
        · exact ⟨fun _ ↦ ⟨0, h0⟩, fun _ ↦ isTerminalVertex_clawGraph_some 3 1⟩
        · exact ⟨fun _ ↦ ⟨x₀.succ, hsucc_x0⟩, fun _ ↦ isTerminalVertex_clawGraph_some 3 2⟩
  have hdeg3 : ∀ w : W, ¬G.IsTerminalVertex w → (G.neighborSet w).ncard = 3 := fun w hw ↦ by
    rw [ncard_neighborSet_eq_degree']
    cases w with
    | inl x =>
      rw [glueTrees_degree_inl hl₂_term]
      have hnt : ¬T.IsTerminalVertex x.1 := fun ht ↦ hw (by
        rwa [← mem_leaves_iff_isTerminalVertex, mem_leaves_glueTrees_inl_iff hl₂_term,
          mem_leaves_iff_isTerminalVertex])
      have h3 := hT.ncard_neighborSet_eq_three_of_not_terminal x.1 hnt
      rw [ncard_neighborSet_eq_degree'] at h3; omega
    | inr y =>
      rw [glueTrees_degree_inr hl₁_term]
      rcases y with ⟨_ | j, hj⟩
      · exact degree_clawGraph_none 3
      · exact (hw (by rw [← mem_leaves_iff_isTerminalVertex, mem_leaves_glueTrees_inr_iff hl₁_term,
          mem_leaves_iff_isTerminalVertex]; exact isTerminalVertex_clawGraph_some 3 j)).elim
  have hbin_G : G.IsBinaryPhylogeneticXTree leaf' :=
    ⟨⟨isTree_glueTrees hT.isTree (isTree_clawGraph 3) hl₁_term hl₂_term, hrange,
      fun w hw ↦ (hdeg3 w hw).ge⟩, hdeg3⟩
  rcases hs with ⟨hnd, hc_nt, hu₀_nt, hu₁_nt, hu₂_nt, hw₀_nt, hw₁_nt, hw₂_nt, hw₃_nt,
    hw₄_nt, hw₅_nt, hcu₀, hcu₁, hcu₂, hu₀w₀, hu₀w₁, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅⟩
  let lift : {v : V // ¬T.IsTerminalVertex v} → W := fun v ↦
    Sum.inl ⟨v.1, fun h ↦ v.2 (h ▸ hl₁_term)⟩
  have hlift_inj : Function.Injective lift := fun a b h ↦
    Subtype.ext (congrArg (Sum.elim Subtype.val (fun _ ↦ l₁)) h)
  have hlift_nt : ∀ v : {v : V // ¬T.IsTerminalVertex v}, ¬G.IsTerminalVertex (lift v) :=
    fun v hterm ↦ v.2 (by
      rwa [← mem_leaves_iff_isTerminalVertex, mem_leaves_glueTrees_inl_iff hl₂_term,
        mem_leaves_iff_isTerminalVertex] at hterm)
  have hnd_sub : ([⟨c, hc_nt⟩, ⟨u₀, hu₀_nt⟩, ⟨u₁, hu₁_nt⟩, ⟨u₂, hu₂_nt⟩,
      ⟨w₀, hw₀_nt⟩, ⟨w₁, hw₁_nt⟩, ⟨w₂, hw₂_nt⟩, ⟨w₃, hw₃_nt⟩,
      ⟨w₄, hw₄_nt⟩, ⟨w₅, hw₅_nt⟩] : List {v : V // ¬T.IsTerminalVertex v}).Nodup :=
    List.Nodup.of_map Subtype.val ((show ([⟨c, hc_nt⟩, ⟨u₀, hu₀_nt⟩, ⟨u₁, hu₁_nt⟩,
      ⟨u₂, hu₂_nt⟩, ⟨w₀, hw₀_nt⟩, ⟨w₁, hw₁_nt⟩, ⟨w₂, hw₂_nt⟩, ⟨w₃, hw₃_nt⟩,
      ⟨w₄, hw₄_nt⟩, ⟨w₅, hw₅_nt⟩] : List {v : V // ¬T.IsTerminalVertex v}).map Subtype.val =
      _ from rfl) ▸ hnd)
  exact ⟨W, inferInstance, G, leaf',
    lift ⟨c, hc_nt⟩, lift ⟨u₀, hu₀_nt⟩, lift ⟨u₁, hu₁_nt⟩, lift ⟨u₂, hu₂_nt⟩,
    lift ⟨w₀, hw₀_nt⟩, lift ⟨w₁, hw₁_nt⟩, lift ⟨w₂, hw₂_nt⟩, lift ⟨w₃, hw₃_nt⟩,
    lift ⟨w₄, hw₄_nt⟩, lift ⟨w₅, hw₅_nt⟩, hbin_G,
    hnd_sub.map hlift_inj, hlift_nt _, hlift_nt _, hlift_nt _, hlift_nt _, hlift_nt _,
    hlift_nt _, hlift_nt _, hlift_nt _, hlift_nt _, hlift_nt _,
    hcu₀, hcu₁, hcu₂, hu₀w₀, hu₀w₁, hu₁w₂, hu₁w₃, hu₂w₄, hu₂w₅⟩

/-- For every `n ≥ 12`, there exists a finite binary phylogenetic `Fin n`-tree containing an
internal snowflake. -/
theorem exists_binaryTree_snowflake_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (leaf : Fin n ↪ V)
      (c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ : V),
      T.IsBinaryPhylogeneticXTree leaf ∧
        IsInternalSnowflake T c u₀ u₁ u₂ w₀ w₁ w₂ w₃ w₄ w₅ := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨Fin 22, inferInstance, snowflake12, snowflake12Leaf,
      0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
      isBinaryPhylogeneticXTree_snowflake12, isInternalSnowflake_snowflake12⟩
  | succ k hk ih =>
    rcases ih with ⟨V, _, T, leaf, c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅, hT, hsnow⟩
    exact glueClawThree_step (by omega) hT hsnow

end SnowflakeConstruction

/-! ### 4. Lower Bound on `d_r(3r)` and the Threshold `n_r` (`prop:lower`) -/

section LowerBound

private theorem exists_edgeCut_definesByRState_nonempty {V X : Type*} [Finite V] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {r : ℕ} (hr : 2 ≤ r) :
    {k : ℕ | ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧ C.card = k}.Nonempty := by
  classical
  have hfinE : T.internalEdgeSet.Finite := Set.toFinite _
  let C : Finset (Finpartition (Finset.univ : Finset X)) :=
    hfinE.toFinset.image fun e ↦ edgeCutCharacter T leaf {e}
  have hC_conv : ∀ χ ∈ C, T.IsConvexCharacter leaf χ := fun χ hχ ↦ by
    rcases Finset.mem_image.mp hχ with ⟨e, _, rfl⟩
    exact isConvexCharacter_edgeCutCharacter hT.isTree leaf {e}
  have hC_r : ∀ χ ∈ C, χ.parts.card ≤ r := fun χ hχ ↦ by
    rcases Finset.mem_image.mp hχ with ⟨e, _, rfl⟩
    have hle := card_parts_edgeCutCharacter_le hT.isTree leaf {e}
    rw [Set.ncard_singleton] at hle; omega
  have hC_def : T.DefinesByCharacters leaf C := by
    refine ⟨hC_conv, fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    refine hT.definesByAllQuartets.nonempty_xTreeIso hT' fun q hq ↦ ?_
    obtain ⟨e, he, hdist⟩ := exists_distinguishesEdge_of_displaysQuartet hT.isTree hq
    refine displaysQuartet_of_isConvexCharacter_edgeCutCharacter hT.isTree hdist rfl
      (fun p₁ p₂ hqp ↦ ?_) (hC' _ (Finset.mem_image_of_mem _ (hfinE.mem_toFinset.mpr he)))
    rw [Set.disjoint_singleton_right]
    intro he_hull
    obtain ⟨a, b, c, d, hab, hcd, _, _, _, _, hq_eq⟩ := q.exists_ofFour
    have hqp' := hqp; rw [hq_eq, Quartet.toSym2_ofFour] at hqp'
    have hside : ∀ {x y : X}, x ≠ y → p₁ = s(x, y) → False := fun {x y} _ hp₁ ↦ by
      have hhull_le : T.subtreeHull (leaf '' (p₁ : Set X)) ≤
          hT.isTree.pathSubgraph (leaf x) (leaf y) := by
        refine subtreeHull_le_of_isSubtree (hT.isTree.isSubtree_pathSubgraph _ _) ?_
        rintro _ ⟨z, hz, rfl⟩; rw [hp₁] at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hT.isTree.left_mem_verts_pathSubgraph _ _
        · exact hT.isTree.right_mem_verts_pathSubgraph _ _
      have hpath_e : e ∈ (hT.isTree.uniquePath (leaf x) (leaf y)).edges := by
        simpa [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph] using
          (Subgraph.edgeSet_mono hhull_le) he_hull
      obtain ⟨w⟩ := (hdist.2 p₁ p₂ hqp).1 x (hp₁ ▸ Sym2.mem_mk_left x y)
        y (hp₁ ▸ Sym2.mem_mk_right x y)
      let wT : T.Walk (leaf x) (leaf y) := w.map (Hom.ofLE (deleteEdges_le {e}))
      have he_wT : e ∉ wT.edges := fun he_in ↦ by
        rw [Walk.edges_map] at he_in
        rcases List.mem_map.mp he_in with ⟨e', he', he'_eq⟩
        have hw_del := w.edges_subset_edgeSet he'
        rw [edgeSet_deleteEdges] at hw_del
        exact hw_del.2 ((by simpa [Hom.ofLE] using he'_eq.symm : e = e') ▸ Set.mem_singleton e)
      have huniq : hT.isTree.uniquePath (leaf x) (leaf y) = wT.toPath.val :=
        (hT.isTree.uniquePath_eq_of_isPath wT.toPath.property).symm
      rw [huniq] at hpath_e; exact he_wT (Walk.edges_bypass_subset_edges wT hpath_e)
    rcases Sym2.eq_iff.mp hqp' with ⟨hp₁, _⟩ | ⟨_, hp₁⟩
    · exact hside hab hp₁.symm
    · exact hside hcd hp₁.symm
  exact ⟨C.card, C, (definesByRStateCharacters_def T leaf r C).mpr ⟨hC_def, hC_r⟩, rfl⟩

/-- For every `r ≥ 4`, there exists a finite binary phylogenetic `Fin (3 * r)`-tree requiring at
least `4` `r`-state characters to define (`minDefiningCharacters T leaf r ≥ 4`). -/
theorem exists_binaryTree_four_le_minDefiningCharacters {r : ℕ} (hr : 4 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (leaf : Fin (3 * r) ↪ V),
      T.IsBinaryPhylogeneticXTree leaf ∧ 4 ≤ minDefiningCharacters T leaf r := by
  obtain ⟨V, _, T, leaf, c, u₀, u₁, u₂, w₀, w₁, w₂, w₃, w₄, w₅, hT, hsnow⟩ :=
    exists_binaryTree_snowflake_of_twelve_le (n := 3 * r) (by omega)
  refine ⟨V, inferInstance, T, leaf, hT, ?_⟩
  have hne := exists_edgeCut_definesByRState_nonempty hT (by omega : 2 ≤ r)
  obtain ⟨C, hCR, hcard⟩ := Nat.sInf_mem hne
  rw [definesByRStateCharacters_def] at hCR
  change 4 ≤ sInf {k : ℕ | ∃ C : Finset (Finpartition (Finset.univ : Finset (Fin (3 * r)))),
    T.DefinesByRStateCharacters leaf r C ∧ C.card = k}
  rw [← hcard]
  by_contra hlt
  have hle : C.card ≤ 3 := by omega
  exact not_definesByBinaryCharacters_of_snowflake hT hsnow hle hCR.1.definesByBinaryCharacters

/-- For every `r ≥ 4`, the extremal function satisfies `4 ≤ extremalDefiningCharacters r (3 * r)`.
-/
theorem four_le_extremalDefiningCharacters_three_mul {r : ℕ} (hr : 4 ≤ r) :
    4 ≤ extremalDefiningCharacters r (3 * r) := by
  obtain ⟨V, _, T, leaf, hT, hmin⟩ := exists_binaryTree_four_le_minDefiningCharacters hr
  exact hmin.trans (extremalDefiningCharacters_ge_of_isBinary hT (by omega)
    (Fintype.card_fin (3 * r)) (by omega))

/-- Ceiling-division evaluation `⌈(3 * r - 3) / (r - 1)⌉ = 3` for `r ≥ 4`. -/
theorem three_mul_sub_three_div_eq {r : ℕ} (hr : 4 ≤ r) :
    (3 * r - 3 + (r - 1) - 1) / (r - 1) = 3 := by
  have hq : 3 ≤ r - 1 := by omega
  have hnum : 3 * r - 3 + (r - 1) - 1 = (r - 1) * 3 + (r - 2) := by omega
  rw [hnum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

/-- Real-ceiling evaluation `Nat.ceil (((3 * r - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) = 3` for
`r ≥ 4`. -/
theorem natCeil_three_mul_sub_three_div_eq {r : ℕ} (hr : 4 ≤ r) :
    Nat.ceil (((3 * r - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) = 3 := by
  rw [natCeil_div_eq (by omega)]
  exact three_mul_sub_three_div_eq hr

/-- Any threshold `N` from which `d_r(n) = ⌈(n - 3) / (r - 1)⌉` holds for all `n ≥ N` satisfies
`3 * r + 1 ≤ N` (`r ≥ 4`). -/
theorem three_mul_add_one_le_of_eventually_attains {r N : ℕ} (hr : 4 ≤ r)
    (hN : ∀ n : ℕ, N ≤ n → extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)) :
    3 * r + 1 ≤ N := by
  by_contra hlt
  have hle : N ≤ 3 * r := by omega
  have heq := hN (3 * r) hle
  rw [three_mul_sub_three_div_eq hr] at heq
  have h4 := four_le_extremalDefiningCharacters_three_mul hr
  omega

/-- Lower bound on `sempleSteelThreshold r` (`prop:lower`): whenever the threshold defining set is
nonempty and `r ≥ 4`, `3 * r + 1 ≤ sempleSteelThreshold r`. -/
theorem prop_lower_conditional {r : ℕ} (hr : 4 ≤ r)
    (hne : {N : ℕ | 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)}.Nonempty) :
    3 * r + 1 ≤ sempleSteelThreshold r := by
  obtain ⟨-, hN⟩ := Nat.sInf_mem hne
  exact three_mul_add_one_le_of_eventually_attains hr hN

end LowerBound

end Papers.arxiv_2606_06905

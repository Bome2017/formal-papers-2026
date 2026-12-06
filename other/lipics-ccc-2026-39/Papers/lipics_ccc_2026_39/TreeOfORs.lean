module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_39.Defs
public import Papers.lipics_ccc_2026_39.TreeLabels
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Tree of ORs Construction for `FIND1`

This module formalizes Section 3.1 (Definition 11, Proposition 12(ii)–(iii), Claim 14, and
Lemma 13) of Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs CCC 2026,
DOI `10.4230/LIPIcs.CCC.2026.39`), on standard Lean axioms.

## Main definitions

- `BlockChoice`, `TreeOfORsConfig`, `blockEval`, `reachedLeaf`, `reachedLeafIdx`,
  `evalTreeOfORsOpt`, `evalTreeOfORs`, `toDTree`, `treeOfORsDist`: the Tree of ORs construction
  and uniform distribution over decision trees of depth at most `w * d` (Definition 11).
- `IsOnePrefix`: the `1`-prefix relation between internal nodes and leaves (Claim 14).
- `AgreesOnPrefix`: configurations matching fixed prefix blocks `B̂_1, …, B̂_{ℓ-1}` (Lemma 13).

## Main results

- `prop_12_block_eq`, `prop_12_opt_isNone_iff`, `prop_12_findOne_of_lt`,
  `prop_12_lastOneNode_iff`: Proposition 12(ii)–(iii).
- `claim_14`, `claim_14_idx`, `isOnePrefix_gt_leaf`, `isOnePrefix_internalIdx_ge`: Claim 14 and
  in-order separation between `1`-prefixes and earlier internal blocks.
- `single_block_or_prob_ge`, `lemma_13`, `lemma_13_zpow`: single-block OR success probability
  bound and the Hybrid Lemma (Lemma 13).
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString QueryComplexity

/-! ### Tree of ORs construction (Definition 11, Proposition 12(ii)–(iii)) -/

/-- A subset `B ⊆ Fin n` of cardinality `w` (a block in Definition 11). -/
@[nolint defsWithUnderscore]
abbrev BlockChoice (n w : ℕ) : Type := { B : Finset (Fin n) // B.card = w }

lemma card_blockChoice (n w : ℕ) : Fintype.card (BlockChoice n w) = n.choose w := by
  have e : BlockChoice n w ≃ (Finset.powersetCard w (Finset.univ : Finset (Fin n))) :=
    { toFun := fun B => ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩⟩
      invFun := fun B => ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

lemma nonempty_blockChoice {n w : ℕ} (hw : w ≤ n) : Nonempty (BlockChoice n w) :=
  Fintype.card_pos_iff.mp (by rw [card_blockChoice]; exact Nat.choose_pos hw)

/-- A full Tree of ORs block assignment `z ↦ B_z` assigning a size-`w` subset of `Fin n` to every
internal vertex `z` of the depth-`d` binary tree (Definition 11). -/
@[nolint defsWithUnderscore]
abbrev TreeOfORsConfig (n w d : ℕ) : Type := InternalLabel d → BlockChoice n w

lemma nonempty_treeOfORsConfig {n w d : ℕ} (hw : w ≤ n) : Nonempty (TreeOfORsConfig n w d) := by
  have := nonempty_blockChoice hw; exact inferInstance

/-- **Proposition 12(ii)**: the `ℓ`-th block `B_ℓ` (0-based `ℓ : Fin (2 ^ d - 1)`) is the block
assigned to `nthInternal ℓ`, which is the unique successor internal node of `nthLeaf ℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def TreeOfORsConfig.nthBlock {n w d : ℕ} (cfg : TreeOfORsConfig n w d)
    (ℓ : Fin (2 ^ d - 1)) : BlockChoice n w := cfg (nthInternal ℓ)

theorem prop_12_block_eq {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (ℓ : Fin (2 ^ d - 1))
    (z : InternalLabel d)
    (h1 : (nthLeaf ⟨ℓ.1, lt_of_lt_of_le ℓ.2 (Nat.sub_le _ _)⟩).1 < z.1)
    (h2 : z.1 < (nthLeaf ⟨ℓ.1 + 1, by
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega); omega⟩).1) :
    cfg z = cfg.nthBlock ℓ := by
  have hz : z = nthInternal ℓ := Subtype.ext ((prop_12_between_leaves ℓ).2 z.1 h1 h2)
  simp [TreeOfORsConfig.nthBlock, hz]

/-- Evaluation `B_z(x) ∈ {0, 1}` of the OR gate at internal vertex `z`. -/
@[expose, nolint defsWithUnderscore]
def blockEval {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (z : InternalLabel d)
    (x : BitString n) : Bool := decide (∃ i ∈ (cfg z).1, x i = true)

lemma blockEval_eq_true_iff {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (z : InternalLabel d)
    (x : BitString n) : blockEval cfg z x = true ↔ ∃ i ∈ (cfg z).1, x i = true := by
  simp [blockEval]

lemma blockEval_eq_false_iff {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (z : InternalLabel d)
    (x : BitString n) : blockEval cfg z x = false ↔ ∀ i ∈ (cfg z).1, x i = false := by
  simp [blockEval]

/-- Vertex reached after `k ≤ d` steps of traversing `cfg` on input `x` from the root `*^{d}`. -/
@[expose, nolint defsWithUnderscore]
def reachedNode {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n) :
    (k : ℕ) → k ≤ d → { z : TreeLabel d // z.len.1 = k }
  | 0, _ => ⟨TreeLabel.root d, TreeLabel.len_root d⟩
  | k + 1, hk =>
    let prev := reachedNode cfg x k (Nat.le_of_succ_le hk)
    let z : InternalLabel d := ⟨prev.1, by rw [prev.2]; exact hk⟩
    ⟨z.child (blockEval cfg z x), by rw [InternalLabel.len_child]; exact congrArg (· + 1) prev.2⟩

lemma reachedNode_succ {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (k : ℕ) (hk : k + 1 ≤ d) :
    let prev := reachedNode cfg x k (Nat.le_of_succ_le hk)
    let z : InternalLabel d := ⟨prev.1, by rw [prev.2]; exact hk⟩
    (reachedNode cfg x (k + 1) hk).1 = z.child (blockEval cfg z x) :=
  rfl

/-- The leaf `ℓ_T(x)` reached by traversing `cfg` on input `x` from the root to depth `d`
(Definition 11). -/
@[expose, nolint defsWithUnderscore]
def reachedLeaf {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n) :
    LeafLabel d :=
  reachedNode cfg x d le_rfl

/-- The 0-based in-order index of `reachedLeaf cfg x` in `Fin (2 ^ d)`. -/
@[nolint defsWithUnderscore]
noncomputable def reachedLeafIdx {n w d : ℕ} (cfg : TreeOfORsConfig n w d)
    (x : BitString n) : Fin (2 ^ d) := (leafEquiv d).symm (reachedLeaf cfg x)

lemma nthLeaf_reachedLeafIdx {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n) :
    nthLeaf (reachedLeafIdx cfg x) = reachedLeaf cfg x := by
  unfold reachedLeafIdx
  have h := (leafEquiv d).apply_symm_apply (reachedLeaf cfg x)
  rw [leafEquiv_apply] at h; exact h

private lemma reachedLeaf_eq_rightmost_iff {n w d : ℕ} (cfg : TreeOfORsConfig n w d)
    (x : BitString n) :
    reachedLeaf cfg x = rightmostLeaf d ↔ ¬ (reachedLeafIdx cfg x).1 < 2 ^ d - 1 := by
  have hlt_last : 2 ^ d - 1 < 2 ^ d := Nat.sub_lt (Nat.one_le_pow d 2 (by omega)) one_pos
  constructor
  · intro heq
    have hidx : reachedLeafIdx cfg x = ⟨2 ^ d - 1, hlt_last⟩ := by
      apply (leafEquiv d).injective
      rw [leafEquiv_apply, nthLeaf_reachedLeafIdx, heq, leafEquiv_apply, rightmostLeaf_eq_nthLeaf]
    have hval := congrArg Fin.val hidx; dsimp only at hval; omega
  · intro hge
    have hidx : reachedLeafIdx cfg x = ⟨2 ^ d - 1, hlt_last⟩ := by
      apply Fin.ext; dsimp only; have := (reachedLeafIdx cfg x).2; omega
    rw [← nthLeaf_reachedLeafIdx, hidx, rightmostLeaf_eq_nthLeaf]

lemma reachedNode_eq_take {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ d) :
    (reachedNode cfg x k (le_trans hkm hm)).1 =
      (reachedNode cfg x m hm).1.take k (by rw [(reachedNode cfg x m hm).2]; exact hkm) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact TreeLabel.ext (Fin.ext (by simp [reachedNode])) (funext fun _ => by simp [reachedNode])
  | succ r ih =>
    by_cases hkr : k = r + 1
    · subst hkr
      refine TreeLabel.ext (Fin.ext (by simp [(reachedNode cfg x (r +
        1) hm).2])) (funext fun i => ?_)
      by_cases hi : i.1 < r + 1
      · simp [hi]
      · simp [hi, (reachedNode cfg x (r + 1) hm).1.bits_pad i
          (by rw [(reachedNode cfg x (r + 1) hm).2]; omega)]
    · have ih' := ih (by omega) (Nat.le_of_succ_le hm)
      refine TreeLabel.ext (Fin.ext (by simp [(reachedNode cfg x k _).2])) (funext fun i => ?_)
      rw [ih']; simp only [TreeLabel.bits_take]
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]
        rw [reachedNode_succ cfg x r hm, InternalLabel.bits_child]
        simp [show i.1 ≠ (reachedNode cfg x r (Nat.le_of_succ_le hm)).1.len.1 by
          rw [(reachedNode cfg x r _).2]; omega]
      · simp [hi]

/-- Path-bit characterization of `reachedLeaf`: for every depth `k < d`, the `k`-th bit of
`reachedLeaf cfg x` equals `blockEval cfg z x`, where `z` is the length-`k` prefix of
`reachedLeaf cfg x`. -/
lemma reachedLeaf_bit_eq_blockEval {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n)
    {k : ℕ} (hk : k < d) :
    (reachedLeaf cfg x).1.bits ⟨k, hk⟩ =
      blockEval cfg
        ⟨(reachedLeaf cfg x).1.take k (by rw [(reachedLeaf cfg x).2]; exact le_of_lt hk),
          by simp [hk]⟩ x := by
  have h1 := reachedNode_eq_take cfg x (k := k + 1) (m := d) hk le_rfl
  have h2 := reachedNode_eq_take cfg x (k := k) (m := d) (le_of_lt hk) le_rfl
  have hbit1 : (reachedNode cfg x (k + 1) hk).1.bits ⟨k, hk⟩ =
      (reachedLeaf cfg x).1.bits ⟨k, hk⟩ := by unfold reachedLeaf; rw [h1]; simp
  rw [← hbit1, reachedNode_succ cfg x k hk, InternalLabel.bits_child]
  have hz_eq : (⟨(reachedNode cfg x k (le_of_lt hk)).1,
      by rw [(reachedNode cfg x k _).2]; exact hk⟩ : InternalLabel d) =
      ⟨(reachedLeaf cfg x).1.take k (by rw [(reachedLeaf cfg x).2]; exact le_of_lt hk),
        by simp [hk]⟩ := Subtype.ext h2
  simp [(reachedNode cfg x k (le_of_lt hk)).2, hz_eq]

/-- Characterization of the internal successor `nthInternal ⟨(reachedLeafIdx cfg x).1, h⟩`. -/
lemma reachedLeaf_successor_spec {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (h : (reachedLeafIdx cfg x).1 < 2 ^ d - 1) :
    let z := nthInternal ⟨(reachedLeafIdx cfg x).1, h⟩
    z.1 = (reachedLeaf cfg x).1.take z.1.len.1 (by rw [(reachedLeaf cfg x).2]; exact le_of_lt z.2) ∧
    blockEval cfg z x = true ∧
    ∀ j : Fin d, z.1.len.1 < j.1 → (reachedLeaf cfg x).1.bits j = false := by
  have hne : reachedLeaf cfg x ≠ rightmostLeaf d := fun heq =>
    ((reachedLeaf_eq_rightmost_iff cfg x).mp heq) h
  obtain ⟨k, hk, h1, h0⟩ := exists_last_one_of_ne_rightmost hne
  let z' : InternalLabel d :=
    ⟨(reachedLeaf cfg x).1.take k (by rw [(reachedLeaf cfg x).2]; exact le_of_lt hk), by simp [hk]⟩
  have hz_eq : nthInternal ⟨(reachedLeafIdx cfg x).1, h⟩ = z' := by
    apply Subtype.ext; apply (inOrderRank d).injective; apply Fin.ext
    rw [inOrderRank_nthInternal, inOrderRank_val,
      rankNat_take_eq_succ_of_last_one (reachedLeaf cfg x) hk h1 h0,
      ← nthLeaf_reachedLeafIdx cfg x, ← inOrderRank_val, inOrderRank_nthLeaf]
  have htr : ∀ u : InternalLabel d, u = z' →
      u.1 = (reachedLeaf cfg x).1.take u.1.len.1
        (by rw [(reachedLeaf cfg x).2]; exact le_of_lt u.2) ∧
      blockEval cfg u x = true ∧
      ∀ j : Fin d, u.1.len.1 < j.1 → (reachedLeaf cfg x).1.bits j = false := by
    rintro _ rfl
    exact ⟨TreeLabel.ext (Fin.ext (by simp [z'])) (funext fun _ => by simp [z']),
      by rw [← reachedLeaf_bit_eq_blockEval cfg x hk]; exact h1,
      fun j hj => h0 j (by simpa [z'] using hj)⟩
  exact htr _ hz_eq

/-- Optional output of the Tree of ORs (Definition 11): returns `none` (`err`) at `rightmostLeaf d`,
and otherwise `some i` where `i` is the smallest index in the last `1`-block `B_{z*}` with
`x i = true`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def evalTreeOfORsOpt {n w d : ℕ} (cfg : TreeOfORsConfig n w d)
    (x : BitString n) : Option (Fin n) :=
  if h : (reachedLeafIdx cfg x).1 < 2 ^ d - 1 then
    let z := nthInternal ⟨(reachedLeafIdx cfg x).1, h⟩
    let S := (cfg z).1.filter (fun i => x i = true)
    have hS : S.Nonempty := by
      obtain ⟨i, hi, hxi⟩ := (blockEval_eq_true_iff cfg z x).mp
        (reachedLeaf_successor_spec cfg x h).2.1
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
    some (S.min' hS)
  else none

/-- Totalized output of the Tree of ORs in `Fin n` (Definition 11), returning `(0 : Fin n)` at the
rightmost leaf `0^d`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def evalTreeOfORs {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    (x : BitString n) : Fin n := (evalTreeOfORsOpt cfg x).getD 0

lemma evalTreeOfORs_of_lt {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (h : (reachedLeafIdx cfg x).1 < 2 ^ d - 1)
    (hS : ((cfg (nthInternal ⟨(reachedLeafIdx cfg x).1, h⟩)).1.filter
      (fun i => x i = true)).Nonempty) :
    evalTreeOfORs cfg x =
      ((cfg (nthInternal ⟨(reachedLeafIdx cfg x).1, h⟩)).1.filter
        (fun i => x i = true)).min' hS := by
  unfold evalTreeOfORs evalTreeOfORsOpt; simp only [h, ↓reduceDIte, Option.getD_some]

lemma evalTreeOfORs_of_not_lt {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (h : ¬ (reachedLeafIdx cfg x).1 < 2 ^ d - 1) : evalTreeOfORs cfg x = 0 := by
  unfold evalTreeOfORs evalTreeOfORsOpt; simp only [h, ↓reduceDIte, Option.getD_none]

/-- **Proposition 12(iii), failure criterion**: `evalTreeOfORsOpt` errs (`none`) if and only if
`reachedLeaf cfg x = rightmostLeaf d`. -/
theorem prop_12_opt_isNone_iff {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n) :
    (evalTreeOfORsOpt cfg x).isNone ↔ reachedLeaf cfg x = rightmostLeaf d := by
  rw [reachedLeaf_eq_rightmost_iff]; unfold evalTreeOfORsOpt
  split_ifs with h <;> simp [h]

/-- **Proposition 12(iii), validity on non-rightmost leaves**: whenever `reachedLeafIdx cfg x <
2 ^ d - 1`, `evalTreeOfORs cfg x` is a `1`-index of `x` in block `B_{reachedLeafIdx}`. -/
theorem prop_12_output_mem_and_true {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    (x : BitString n) (h : (reachedLeafIdx cfg x).1 < 2 ^ d - 1) :
    evalTreeOfORs cfg x ∈ (cfg (nthInternal ⟨(reachedLeafIdx cfg x).1, h⟩)).1 ∧
    x (evalTreeOfORs cfg x) = true := by
  unfold evalTreeOfORs evalTreeOfORsOpt
  simp only [h, ↓reduceDIte, Option.getD_some]
  exact Finset.mem_filter.mp (Finset.min'_mem _ _)

theorem prop_12_findOne_of_lt {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    {x : BitString n} (hx : x ∈ (findOneRel n).dom)
    (h : (reachedLeafIdx cfg x).1 < 2 ^ d - 1) :
    findOneRel n x (evalTreeOfORs cfg x) := by
  rw [mem_dom_findOneRel_iff (NeZero.pos n)] at hx
  exact ⟨hx, (prop_12_output_mem_and_true cfg x h).2⟩

/-- **Proposition 12(iii), last `1`-block characterization**: for any `ℓ : Fin (2 ^ d - 1)`,
`reachedLeafIdx cfg x = ℓ` iff `z = nthInternal ℓ` is the deepest internal node on the
root-to-leaf path of `reachedLeaf cfg x` where `blockEval cfg z x = true`. -/
theorem prop_12_lastOneNode_iff {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (ℓ : Fin (2 ^ d - 1)) :
    reachedLeafIdx cfg x = ⟨ℓ.1, lt_of_lt_of_le ℓ.2 (Nat.sub_le _ _)⟩ ↔
      (let z := nthInternal ℓ
       z.1 = (reachedLeaf cfg x).1.take z.1.len.1
          (by rw [(reachedLeaf cfg x).2]; exact le_of_lt z.2) ∧
       blockEval cfg z x = true ∧
       ∀ j : Fin d, z.1.len.1 < j.1 → (reachedLeaf cfg x).1.bits j = false) := by
  constructor
  · intro hidx
    have hlt : (reachedLeafIdx cfg x).1 < 2 ^ d - 1 := by rw [hidx]; exact ℓ.2
    have heq : (⟨(reachedLeafIdx cfg x).1, hlt⟩ : Fin (2 ^ d - 1)) = ℓ :=
      Fin.ext (by simp [hidx])
    simpa [heq] using reachedLeaf_successor_spec cfg x hlt
  · rintro ⟨htake, heval, hzero⟩
    let z := nthInternal ℓ
    have hbit1 : (reachedLeaf cfg x).1.bits ⟨z.1.len.1, z.2⟩ = true := by
      rw [reachedLeaf_bit_eq_blockEval cfg x z.2]
      have hz' : (⟨(reachedLeaf cfg x).1.take z.1.len.1
          (by rw [(reachedLeaf cfg x).2]; exact le_of_lt z.2), by simp [z.2]⟩ : InternalLabel d) =
          z := Subtype.ext htake.symm
      rw [hz']; exact heval
    have hrank := rankNat_take_eq_succ_of_last_one (reachedLeaf cfg x) z.2 hbit1 hzero
    rw [← htake] at hrank
    have h1 : z.1.rankNat = 2 * ℓ.1 + 1 := by rw [← inOrderRank_val, inOrderRank_nthInternal]
    have h2 : (reachedLeaf cfg x).1.rankNat = 2 * (reachedLeafIdx cfg x).1 := by
      rw [← nthLeaf_reachedLeafIdx, ← inOrderRank_val, inOrderRank_nthLeaf]
    dsimp only [z] at hrank h1; rw [h1, h2] at hrank
    apply Fin.ext; dsimp only; omega

/-! ### Explicit decision tree implementation and uniform distribution (Definition 11) -/

/-- Query a sorted list `l` of indices in order, branching to `onTrue i` on the first `i ∈ l`
with `x i = true`, and to `onFalse` if all bits in `l` are `false`. -/
@[nolint defsWithUnderscore]
def queryBlockList {n : ℕ} :
    List (Fin n) → (Fin n → DTree (Fin n) Bool (Fin n)) → DTree (Fin n) Bool (Fin n) →
      DTree (Fin n) Bool (Fin n)
  | [], _, onFalse => onFalse
  | i :: rest, onTrue, onFalse =>
      DTree.node i (fun b => if b then onTrue i else queryBlockList rest onTrue onFalse)

private lemma depth_queryBlockList_le {n : ℕ} (l : List (Fin n))
    (onTrue : Fin n → DTree (Fin n) Bool (Fin n)) (onFalse : DTree (Fin n) Bool (Fin n))
    (D : ℕ) (hT : ∀ i, (onTrue i).depth ≤ D) (hF : onFalse.depth ≤ D) :
    (queryBlockList l onTrue onFalse).depth ≤ l.length + D := by
  induction l with
  | nil => simpa [queryBlockList] using hF
  | cons i rest ih =>
    simp only [queryBlockList, DTree.depth_node, List.length_cons]
    have hsup : (Finset.univ.sup fun b : Bool =>
        (if b then onTrue i else queryBlockList rest onTrue onFalse).depth) ≤
        rest.length + D :=
      Finset.sup_le fun b _ => by
        cases b
        · simpa using ih
        · simpa using le_trans (hT i) (Nat.le_add_left D rest.length)
    omega

private lemma eval_queryBlockList_of_forall_false {n : ℕ} (l : List (Fin n))
    (onTrue : Fin n → DTree (Fin n) Bool (Fin n)) (onFalse : DTree (Fin n) Bool (Fin n))
    (x : BitString n) (h : ∀ i ∈ l, x i = false) :
    (queryBlockList l onTrue onFalse).eval x = onFalse.eval x := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    simp only [queryBlockList, DTree.eval_node, h i (List.mem_cons_self ..), Bool.false_eq_true,
      ↓reduceIte]
    exact ih fun j hj => h j (List.mem_cons_of_mem i hj)

private lemma eval_queryBlockList_of_exists_true {n : ℕ} (l : List (Fin n))
    (hsort : l.Pairwise (· < ·))
    (onTrue : Fin n → DTree (Fin n) Bool (Fin n)) (onFalse : DTree (Fin n) Bool (Fin n))
    (x : BitString n) (i₀ : Fin n) (hi₀ : i₀ ∈ l) (hx₀ : x i₀ = true)
    (hmin : ∀ j ∈ l, x j = true → i₀ ≤ j) :
    (queryBlockList l onTrue onFalse).eval x = (onTrue i₀).eval x := by
  induction l with
  | nil => cases hi₀
  | cons i rest ih =>
    simp only [queryBlockList, DTree.eval_node]; rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hi₀ with rfl | hmem
    · simp [hx₀]
    · have hxf : x i = false := by
        cases hxi : x i
        · rfl
        · exact (not_lt_of_ge (hmin i (List.mem_cons_self ..) hxi) (hsort.1 i₀ hmem)).elim
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      exact ih hsort.2 hmem fun j hj hxj => hmin j (List.mem_cons_of_mem i hj) hxj

/-- Recursive decision-tree builder descending `rem` levels from `cur` while carrying the
candidate output `lastAns` from the most recent `1`-block. -/
@[nolint defsWithUnderscore]
def toDTreeAux {n w d : ℕ} (cfg : TreeOfORsConfig n w d) :
    (rem : ℕ) → (cur : TreeLabel d) → cur.len.1 + rem = d → Fin n → DTree (Fin n) Bool (Fin n)
  | 0, _, _, lastAns => DTree.leaf lastAns
  | r + 1, cur, hrem, lastAns =>
    let z : InternalLabel d := ⟨cur, by omega⟩
    queryBlockList ((cfg z).1.sort (· ≤ ·))
      (fun i => toDTreeAux cfg r (z.child true) (by simp [InternalLabel.len_child, z]; omega) i)
      (toDTreeAux cfg r (z.child false) (by simp [InternalLabel.len_child, z]; omega) lastAns)

/-- Explicit decision tree `T` of depth `≤ w * d` implementing `evalTreeOfORs cfg` (Definition 11).
-/
@[nolint defsWithUnderscore]
def toDTree {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d) :
    DTree (Fin n) Bool (Fin n) := toDTreeAux cfg d (TreeLabel.root d) (by simp) 0

private lemma depth_toDTreeAux_le {n w d : ℕ} (cfg : TreeOfORsConfig n w d) :
    ∀ (rem : ℕ) (cur : TreeLabel d) (hrem : cur.len.1 + rem = d) (lastAns : Fin n),
      (toDTreeAux cfg rem cur hrem lastAns).depth ≤ w * rem
  | 0, _, _, _ => by simp [toDTreeAux]
  | r + 1, cur, hrem, lastAns => by
    unfold toDTreeAux; dsimp only
    let z : InternalLabel d := ⟨cur, by omega⟩
    have h := depth_queryBlockList_le ((cfg z).1.sort (· ≤ ·))
      (fun i => toDTreeAux cfg r (z.child true) (by simp [InternalLabel.len_child, z]; omega) i)
      (toDTreeAux cfg r (z.child false) (by simp [InternalLabel.len_child, z]; omega) lastAns)
      (w * r) (fun i => depth_toDTreeAux_le cfg r _ _ i) (depth_toDTreeAux_le cfg r _ _ lastAns)
    rw [Finset.length_sort, (cfg z).2] at h; linarith

/-- Depth bound of the Tree of ORs decision tree: `(toDTree cfg).depth ≤ w * d`. -/
theorem depth_toDTree_le {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d) :
    (toDTree cfg).depth ≤ w * d :=
  depth_toDTreeAux_le cfg d (TreeLabel.root d) (by simp) 0

private lemma eval_toDTreeAux_congr {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (rem : ℕ) {c₁ c₂ : TreeLabel d} (hc : c₁ = c₂) (h₁ : c₁.len.1 + rem = d)
    (h₂ : c₂.len.1 + rem = d) (a : Fin n) :
    (toDTreeAux cfg rem c₁ h₁ a).eval x = (toDTreeAux cfg rem c₂ h₂ a).eval x := by
  subst hc; rfl

private lemma eval_toDTreeAux {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    (x : BitString n) :
    ∀ (rem k : ℕ) (hk : k + rem = d) (lastAns : Fin n),
      ((∀ j : Fin d, j.1 < k → (reachedLeaf cfg x).1.bits j = false) ∧ lastAns = 0 ∨
        ∃ m : ℕ, ∃ _ : m < k,
          let z : InternalLabel d := ⟨(reachedLeaf cfg x).1.take m
            (by rw [(reachedLeaf cfg x).2]; omega), by simp; omega⟩
          (reachedLeaf cfg x).1.bits ⟨m, by omega⟩ = true ∧
          (∀ j : Fin d, m < j.1 → j.1 < k → (reachedLeaf cfg x).1.bits j = false) ∧
          ∃ hS : ((cfg z).1.filter (fun i => x i = true)).Nonempty,
            lastAns = ((cfg z).1.filter (fun i => x i = true)).min' hS) →
      (toDTreeAux cfg rem (reachedNode cfg x k (by omega)).1
        (by rw [(reachedNode cfg x k _).2]; exact hk) lastAns).eval x = evalTreeOfORs cfg x
  | 0, k, hk, lastAns, hlast => by
    have : k = d := by omega
    simp only [toDTreeAux, DTree.eval_leaf]
    rcases hlast with ⟨hall0, rfl⟩ | ⟨m, hm, h1, h0, hS, rfl⟩
    · have hright : reachedLeaf cfg x = rightmostLeaf d := Subtype.ext (TreeLabel.ext
        (Fin.ext (by rw [(reachedLeaf cfg x).2, (rightmostLeaf d).2]))
        (funext fun i => hall0 i (by omega)))
      simp [evalTreeOfORs, Option.isNone_iff_eq_none.mp ((prop_12_opt_isNone_iff cfg x).mpr hright)]
    · have hmd : m < d := by omega
      let z : InternalLabel d := ⟨(reachedLeaf cfg x).1.take m
        (by rw [(reachedLeaf cfg x).2]; exact le_of_lt hmd), by simp [hmd]⟩
      have hrank := rankNat_take_eq_succ_of_last_one (reachedLeaf cfg x) hmd h1
        (fun j hj => h0 j hj (by omega))
      have hlt : (reachedLeafIdx cfg x).1 < 2 ^ d - 1 := by
        have h1' : z.1.rankNat < 2 ^ (d + 1) - 1 := z.1.rankNat_lt
        have h2' : (reachedLeaf cfg x).1.rankNat = 2 * (reachedLeafIdx cfg x).1 := by
          rw [← nthLeaf_reachedLeafIdx, ← inOrderRank_val, inOrderRank_nthLeaf]
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
        dsimp only [z] at h1'; omega
      have hz_eq : nthInternal ⟨(reachedLeafIdx cfg x).1, hlt⟩ = z := by
        apply Subtype.ext; apply (inOrderRank d).injective; apply Fin.ext
        rw [inOrderRank_nthInternal, inOrderRank_val, hrank, ← nthLeaf_reachedLeafIdx,
          ← inOrderRank_val, inOrderRank_nthLeaf]
      unfold evalTreeOfORs evalTreeOfORsOpt; simp only [hlt, ↓reduceDIte, Option.getD_some]
      exact (show ∀ (u : InternalLabel d) (_ : u = z)
          (hS' : ((cfg u).1.filter fun i => x i = true).Nonempty),
          ((cfg z).1.filter fun i => x i = true).min' hS =
          ((cfg u).1.filter fun i => x i = true).min' hS' by rintro _ rfl _; rfl) _ hz_eq _
  | r + 1, k, hk, lastAns, hlast => by
    unfold toDTreeAux; dsimp only
    have hk_lt : k < d := by omega
    let z : InternalLabel d :=
      ⟨(reachedNode cfg x k (by omega)).1, by rw [(reachedNode cfg x k _).2]; exact hk_lt⟩
    have hz_take : z = ⟨(reachedLeaf cfg x).1.take k
        (by rw [(reachedLeaf cfg x).2]; exact le_of_lt hk_lt), by simp [hk_lt]⟩ :=
      Subtype.ext (reachedNode_eq_take cfg x (le_of_lt hk_lt) le_rfl)
    have hbit : (reachedLeaf cfg x).1.bits ⟨k, hk_lt⟩ = blockEval cfg z x := by
      rw [hz_take]; exact reachedLeaf_bit_eq_blockEval cfg x hk_lt
    cases heval : blockEval cfg z x
    · rw [eval_queryBlockList_of_forall_false _ _ _ _ (fun i hi =>
        (blockEval_eq_false_iff cfg z x).mp heval i ((Finset.mem_sort (· ≤ ·)).mp hi)),
        eval_toDTreeAux_congr cfg x r (c₂ := (reachedNode cfg x (k + 1) (by omega)).1)
          (by rw [reachedNode_succ cfg x k (by omega), ← heval])
          _ (by rw [(reachedNode cfg x (k + 1) _).2]; omega)]
      refine eval_toDTreeAux cfg x r (k + 1) (by omega) lastAns ?_
      rcases hlast with ⟨hall0, h0⟩ | ⟨m, hm, hm1, hm0, hS, hmin⟩
      · exact Or.inl ⟨fun j hjk => if hlt' : j.1 < k then hall0 j hlt' else by
          rw [show j = ⟨k, hk_lt⟩ from Fin.ext (by dsimp only; omega), hbit, heval], h0⟩
      · exact Or.inr ⟨m, by omega, hm1, fun j hmj hjk => if hlt' : j.1 < k then hm0 j hmj hlt'
          else by rw [show j = ⟨k, hk_lt⟩ from Fin.ext (by dsimp only; omega), hbit, heval],
          hS, hmin⟩
    · obtain ⟨i₁, hi₁, hxi₁⟩ := (blockEval_eq_true_iff cfg z x).mp heval
      let S := (cfg z).1.filter (fun i => x i = true)
      have hS : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, hxi₁⟩⟩
      let i₀ := S.min' hS
      have hmem₀ := Finset.mem_filter.mp (Finset.min'_mem S hS)
      rw [eval_queryBlockList_of_exists_true _ (Finset.sortedLT_sort (cfg z).1).pairwise _ _ _ i₀
        ((Finset.mem_sort (· ≤ ·)).mpr hmem₀.1) hmem₀.2 (fun j hj hxj => Finset.min'_le S j
          (Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp hj, hxj⟩)),
        eval_toDTreeAux_congr cfg x r (c₂ := (reachedNode cfg x (k + 1) (by omega)).1)
          (by rw [reachedNode_succ cfg x k (by omega), ← heval])
          _ (by rw [(reachedNode cfg x (k + 1) _).2]; omega)]
      refine eval_toDTreeAux cfg x r (k + 1) (by omega) i₀ ?_
      right; refine ⟨k, Nat.lt_succ_self k, by rw [hbit, heval], fun _ _ _ => by omega, ?_⟩
      rw [← hz_take]; exact ⟨hS, rfl⟩

/-- Correctness of the Tree of ORs decision tree: `(toDTree cfg).eval x = evalTreeOfORs cfg x`. -/
theorem eval_toDTree {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d) (x : BitString n) :
    (toDTree cfg).eval x = evalTreeOfORs cfg x := by
  unfold toDTree
  exact eval_toDTreeAux cfg x d 0 (by omega) 0
    (Or.inl ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, rfl⟩)

/-- Uniform `PMF` over a finite nonempty type `α`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => ((Fintype.card α : ENNReal))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] lemma uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = ((Fintype.card α : ENNReal))⁻¹ := by
  unfold uniformPMF; exact PMF.ofFintype_apply _ a

private lemma sum_ite_uniformPMF_toReal {α : Type*} [Fintype α] (p : α → Prop) :
    by classical exact
      (∑ a : α, if p a then ((Fintype.card α : ENNReal))⁻¹ else 0).toReal =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have h1 : (∑ a : α, if p a then ((Fintype.card α : ENNReal))⁻¹ else 0) =
      ((Finset.univ.filter p).card : ENNReal) / (Fintype.card α : ENNReal) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      div_eq_mul_inv]
  rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- The Tree of ORs randomized decision tree distribution `𝒯_n` (Definition 11): pushforward of
the uniform distribution over `TreeOfORsConfig n w d` along `toDTree`. -/
@[nolint defsWithUnderscore]
noncomputable def treeOfORsDist (n w d : ℕ) (hw : w ≤ n) [NeZero n] :
    RandDTree (Fin n) Bool (Fin n) where
  dist :=
    have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
    PMF.map (toDTree (n := n) (w := w) (d := d)) (uniformPMF (TreeOfORsConfig n w d))
  bddDepth := by
    refine ⟨w * d, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
    rw [PMF.support_map] at hT; rcases hT with ⟨cfg, _, rfl⟩
    exact depth_toDTree_le cfg

/-- Maximum query depth of `treeOfORsDist n w d hw` is at most `w * d`. -/
theorem maxDepth_treeOfORsDist_le {n w d : ℕ} (hw : w ≤ n) [NeZero n] :
    (treeOfORsDist n w d hw).maxDepth ≤ w * d := by
  rw [RandDTree.maxDepth_le_iff]; intro T hT
  have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
  unfold treeOfORsDist at hT; dsimp only at hT
  rw [PMF.support_map] at hT; rcases hT with ⟨cfg, _, rfl⟩
  exact depth_toDTree_le cfg

/-- Probability bridge lemma for `treeOfORsDist`: the probability of an event `S` under
`treeOfORsDist` equals the uniform fraction of configurations `cfg` with `toDTree cfg ∈ S`. -/
theorem treeOfORsDist_prob_eq {n w d : ℕ} (hw : w ≤ n) [NeZero n]
    (S : Set (DTree (Fin n) Bool (Fin n))) :
    ((treeOfORsDist n w d hw).dist.toOuterMeasure S).toReal =
      by classical exact
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d => toDTree cfg ∈ S).card : ℝ) /
        (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
  classical
  have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
  unfold treeOfORsDist; dsimp only
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  have hterm : ∀ cfg : TreeOfORsConfig n w d,
      (toDTree ⁻¹' S).indicator (⇑(uniformPMF (TreeOfORsConfig n w d))) cfg =
      if toDTree cfg ∈ S then ((Fintype.card (TreeOfORsConfig n w d) : ENNReal))⁻¹ else 0 := by
    intro cfg; by_cases h : toDTree cfg ∈ S
    · rw [Set.indicator_of_mem (show cfg ∈ toDTree ⁻¹' S from h), uniformPMF_apply,
        ite_eq_left_iff.mpr fun hc => (hc h).elim]
    · rw [Set.indicator_of_notMem (show cfg ∉ toDTree ⁻¹' S from h),
        ite_eq_right_iff.mpr fun hc => (h hc).elim]
  simp_rw [hterm]
  exact sum_ite_uniformPMF_toReal (fun cfg : TreeOfORsConfig n w d => toDTree cfg ∈ S)

/-- Expectation bridge lemma for `treeOfORsDist`: the expectation of any real-valued observable
`g` over `T ~ treeOfORsDist` equals the uniform average of `g (toDTree cfg)` over all
configurations `cfg : TreeOfORsConfig n w d`. -/
theorem treeOfORsDist_tsum_eq {n w d : ℕ} (hw : w ≤ n) [NeZero n]
    (g : DTree (Fin n) Bool (Fin n) → ℝ) :
    (∑' T : DTree (Fin n) Bool (Fin n), ((treeOfORsDist n w d hw).dist T).toReal * g T) =
      (∑ cfg : TreeOfORsConfig n w d, g (toDTree cfg)) /
        (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
  classical
  have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
  let img : Finset (DTree (Fin n) Bool (Fin n)) :=
    (Finset.univ : Finset (TreeOfORsConfig n w d)).image toDTree
  have hprob : ∀ T : DTree (Fin n) Bool (Fin n),
      ((treeOfORsDist n w d hw).dist T).toReal =
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d => toDTree cfg = T).card : ℝ) /
          (Fintype.card (TreeOfORsConfig n w d) : ℝ) := fun T => by
    unfold treeOfORsDist; dsimp only; rw [PMF.map_apply, tsum_fintype]
    have hterm : ∀ cfg : TreeOfORsConfig n w d,
        (if T = toDTree cfg then uniformPMF (TreeOfORsConfig n w d) cfg else 0) =
        if toDTree cfg = T then ((Fintype.card (TreeOfORsConfig n w d) : ENNReal))⁻¹ else 0 :=
      fun cfg => by by_cases h : toDTree cfg = T <;> simp [h, Ne.symm]
    simp_rw [hterm]
    exact sum_ite_uniformPMF_toReal (fun cfg : TreeOfORsConfig n w d => toDTree cfg = T)
  have hsupp : ∀ T : DTree (Fin n) Bool (Fin n), T ∉ img →
      ((treeOfORsDist n w d hw).dist T).toReal * g T = 0 := fun T hT => by
    rw [hprob T, Finset.filter_eq_empty_iff.mpr fun cfg _ h =>
      hT (Finset.mem_image.mpr ⟨cfg, Finset.mem_univ _, h⟩)]
    simp
  rw [tsum_eq_sum hsupp]; simp_rw [hprob, div_mul_eq_mul_div]; rw [← Finset.sum_div]; congr 1
  have hfib : (∑ T ∈ img,
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d => toDTree cfg = T).card : ℝ) * g T) =
      ∑ T ∈ img, ∑ cfg ∈ Finset.univ.filter (fun cfg : TreeOfORsConfig n w d => toDTree cfg = T),
        g (toDTree cfg) := Finset.sum_congr rfl fun T _ => by
    rw [Finset.sum_congr rfl fun cfg hcfg => by rw [(Finset.mem_filter.mp hcfg).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to
    (fun cfg _ => Finset.mem_image.mpr ⟨cfg, Finset.mem_univ _, rfl⟩) (fun cfg => g (toDTree cfg))

/-- Classical adversary success probability against `treeOfORsDist` as a fraction of configs. -/
theorem advSuccessProb_treeOfORsDist_eq {n w d : ℕ} (hw : w ≤ n) [NeZero n]
    (A : DTree (BitString n) (Fin n) (BitString n)) :
    advSuccessProb (findOneRel n) (treeOfORsDist n w d hw) A =
      by classical exact
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            IsAdversarialInput (findOneRel n) (toDTree cfg) (A.eval (toDTree cfg).eval)).card : ℝ) /
        (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
  rw [advSuccessProb_eq]; exact treeOfORsDist_prob_eq hw _

/-- Quantum adversary expected success probability against `treeOfORsDist` as an average over
configs. -/
theorem qAdvExpectedSuccessProb_treeOfORsDist_eq {n w d b q : ℕ} {W : Type*} [Fintype W]
    (hw : w ≤ n) [NeZero n] (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) :
    qAdvExpectedSuccessProb (findOneRel n) enc (treeOfORsDist n w d hw) 𝒬 =
      (∑ cfg : TreeOfORsConfig n w d, qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg)) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
  rw [qAdvExpectedSuccessProb_eq]; exact treeOfORsDist_tsum_eq hw _

/-! ### `1`-prefixes and Claim 14 -/

/-- An internal vertex `y` is a `1`-prefix of leaf `nthLeaf ℓ` (Claim 14) if `y` lies on the path
to `nthLeaf ℓ` and `nthLeaf ℓ` takes the left (`true` / `1`) branch at `y`. -/
@[nolint defsWithUnderscore]
def IsOnePrefix {d : ℕ} (ℓ : Fin (2 ^ d)) (y : InternalLabel d) : Prop :=
  (∀ j : Fin d, j.1 < y.1.len.1 → (nthLeaf ℓ).1.bits j = y.1.bits j) ∧
  (nthLeaf ℓ).1.bits ⟨y.1.len.1, y.2⟩ = true

lemma isOnePrefix_iff {d : ℕ} {ℓ : Fin (2 ^ d)} {y : InternalLabel d} :
    IsOnePrefix ℓ y ↔
      (∀ j : Fin d, j.1 < y.1.len.1 → (nthLeaf ℓ).1.bits j = y.1.bits j) ∧
      (nthLeaf ℓ).1.bits ⟨y.1.len.1, y.2⟩ = true := Iff.rfl

/-- Every `1`-prefix `y` of `nthLeaf ℓ` strictly succeeds `nthLeaf ℓ` in the `1 < * < 0` order. -/
theorem isOnePrefix_gt_leaf {d : ℕ} {ℓ : Fin (2 ^ d)} {y : InternalLabel d}
    (hy : IsOnePrefix ℓ y) : (nthLeaf ℓ).1 < y.1 := by
  rw [TreeLabel.lt_iff_lex]
  refine ⟨⟨y.1.len.1, y.2⟩, fun j hj => ?_, ?_⟩
  · rw [TreeLabel.symAt_of_lt (nthLeaf ℓ).1 (by rw [(nthLeaf ℓ).2]; exact j.2),
      TreeLabel.symAt_of_lt y.1 hj, hy.1 j hj]
  · rw [TreeLabel.symAt_of_lt (nthLeaf ℓ).1 (by rw [(nthLeaf ℓ).2]; exact y.2),
      TreeLabel.symAt_of_ge y.1 le_rfl]; simp [hy.2]

/-- Every `1`-prefix `nthInternal j` of `nthLeaf ℓ` has index `j ≥ ℓ`. -/
theorem isOnePrefix_internalIdx_ge {d : ℕ} {ℓ : Fin (2 ^ d)} {j : Fin (2 ^ d - 1)}
    (hy : IsOnePrefix ℓ (nthInternal j)) : ℓ.1 ≤ j.1 := by
  have hlt := isOnePrefix_gt_leaf hy
  rw [← (inOrderRank d).lt_iff_lt, Fin.lt_def, inOrderRank_nthLeaf, inOrderRank_nthInternal] at hlt
  omega

/-- A leaf `nthLeaf ℓ` has at most `d` distinct `1`-prefixes (at most one per depth `0, …, d-1`).
-/
lemma card_isOnePrefix_le {d : ℕ} (ℓ : Fin (2 ^ d)) :
    by classical exact
      (Finset.univ.filter fun y : InternalLabel d => IsOnePrefix ℓ y).card ≤ d := by
  classical
  have hinj : Set.InjOn (fun y : InternalLabel d => (⟨y.1.len.1, y.2⟩ : Fin d))
      (Finset.univ.filter fun y : InternalLabel d => IsOnePrefix ℓ y : Set (InternalLabel d)) := by
    intro y₁ hy₁ y₂ hy₂ hlen
    have hp₁ := (Finset.mem_filter.mp hy₁).2; have hp₂ := (Finset.mem_filter.mp hy₂).2
    have hval : y₁.1.len.1 = y₂.1.len.1 := congrArg (fun t : Fin d => t.1) hlen
    refine Subtype.ext (TreeLabel.ext (Fin.ext hval) (funext fun j => ?_))
    by_cases hj : j.1 < y₁.1.len.1
    · rw [← hp₁.1 j hj, ← hp₂.1 j (hval ▸ hj)]
    · rw [y₁.1.bits_pad j (le_of_not_gt hj), y₂.1.bits_pad j (hval ▸ le_of_not_gt hj)]
  simpa using Finset.card_le_card_of_injOn
    (fun y : InternalLabel d => (⟨y.1.len.1, y.2⟩ : Fin d)) (fun _ _ => Finset.mem_univ _) hinj

/-- **Claim 14**: if `blockEval cfg y x = true` for every `1`-prefix `y` of `nthLeaf ℓ`, then
`reachedLeaf cfg x ≤ nthLeaf ℓ` (equivalently `reachedLeafIdx cfg x ≤ ℓ`). -/
theorem claim_14 {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n) (ℓ : Fin (2 ^ d))
    (h : ∀ y : InternalLabel d, IsOnePrefix ℓ y → blockEval cfg y x = true) :
    reachedLeaf cfg x ≤ nthLeaf ℓ := by
  by_contra hnot
  have hgt : (nthLeaf ℓ).1 < (reachedLeaf cfg x).1 := lt_of_not_ge hnot
  rw [TreeLabel.lt_iff_lex] at hgt; obtain ⟨i, hpref, hlt_i⟩ := hgt
  rw [TreeLabel.symAt_of_lt (nthLeaf ℓ).1 (by rw [(nthLeaf ℓ).2]; exact i.2),
    TreeLabel.symAt_of_lt (reachedLeaf cfg x).1 (by rw [(reachedLeaf cfg x).2]; exact i.2)] at hlt_i
  have hbits : (nthLeaf ℓ).1.bits i = true ∧ (reachedLeaf cfg x).1.bits i = false := by
    cases hb1 : (nthLeaf ℓ).1.bits i <;> cases hb2 : (reachedLeaf cfg x).1.bits i
    · rw [hb1, hb2] at hlt_i; exact (lt_irrefl _ hlt_i).elim
    · rw [hb1, hb2, TreeSym.ofBool_false, TreeSym.ofBool_true] at hlt_i
      exact (not_lt_of_gt TreeSym.one_lt_zero hlt_i).elim
    · exact ⟨rfl, rfl⟩
    · rw [hb1, hb2] at hlt_i; exact (lt_irrefl _ hlt_i).elim
  let y : InternalLabel d :=
    ⟨(nthLeaf ℓ).1.take i.1 (by rw [(nthLeaf ℓ).2]; exact le_of_lt i.2), by simp [i.2]⟩
  have hy_one : IsOnePrefix ℓ y := ⟨fun j hj => by
    have hj' : j.1 < i.1 := by simpa [y] using hj
    dsimp only [y]; rw [TreeLabel.bits_take, ite_eq_left_iff.mpr fun hc => (hc hj').elim], by
    have hlen : (⟨y.1.len.1, y.2⟩ : Fin d) = i := Fin.ext (TreeLabel.len_take _ _ _)
    rw [hlen]; exact hbits.1⟩
  have hy_eq : y = ⟨(reachedLeaf cfg x).1.take i.1
      (by rw [(reachedLeaf cfg x).2]; exact le_of_lt i.2), by simp [i.2]⟩ := by
    refine Subtype.ext (TreeLabel.ext (Fin.ext (by simp [y])) (funext fun j => ?_))
    simp only [y, TreeLabel.bits_take]
    by_cases hj : j.1 < i.1
    · simp only [hj, ↓reduceIte]
      have hsym := hpref j hj
      rw [TreeLabel.symAt_of_lt (nthLeaf ℓ).1 (by rw [(nthLeaf ℓ).2]; exact j.2),
        TreeLabel.symAt_of_lt (reachedLeaf cfg x).1 (by rw [(reachedLeaf cfg x).2]; exact j.2)]
        at hsym
      exact TreeSym.ofBool_injective hsym
    · simp [hj]
  have hbit_r := reachedLeaf_bit_eq_blockEval cfg x i.2
  rw [← hy_eq, h y hy_one, hbits.2] at hbit_r; cases hbit_r

/-- Index-form corollary of Claim 14: `reachedLeafIdx cfg x ≤ ℓ`. -/
theorem claim_14_idx {n w d : ℕ} (cfg : TreeOfORsConfig n w d) (x : BitString n) (ℓ : Fin (2 ^ d))
    (h : ∀ y : InternalLabel d, IsOnePrefix ℓ y → blockEval cfg y x = true) :
    reachedLeafIdx cfg x ≤ ℓ := by
  have hle := claim_14 cfg x ℓ h
  rw [← (leafEquiv d).le_iff_le, leafEquiv_apply, leafEquiv_apply, nthLeaf_reachedLeafIdx]
  exact hle

/-! ### Single-block OR probability bound and Lemma 13 (Hybrid Lemma) -/

private lemma card_filter_add_not {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun a => ¬ p a).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => em (p a)⟩
  · exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2

private lemma two_pow_mul_choose_le {n z : ℕ} (hz : 2 * z ≤ n) (w : ℕ) :
    2 ^ w * z.choose w ≤ n.choose w := by
  have h : 2 ^ w * z.descFactorial w ≤ n.descFactorial w := by
    induction w with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
      calc 2 ^ k * 2 * ((z - k) * z.descFactorial k)
          = (2 * (z - k)) * (2 ^ k * z.descFactorial k) := by ring
        _ ≤ (n - k) * n.descFactorial k := Nat.mul_le_mul (by omega) ih
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.factorial_pos w)

/-- Single-block OR success probability bound: for any `x : BitString n` with `n ≤ 2 * weight x`
and `w ≤ n`, at least a `1 - (1 / 2)^w` fraction of size-`w` subsets `B ⊆ Fin n` contain a
`1`-index of `x`. -/
theorem single_block_or_prob_ge {n w : ℕ} (hw : w ≤ n) {x : BitString n}
    (hx : n ≤ 2 * BitString.weight x) :
    1 - (1 / 2 : ℝ) ^ w ≤
      ((Finset.univ.filter fun B : BlockChoice n w => ∃ i ∈ B.1, x i = true).card : ℝ) /
        (Fintype.card (BlockChoice n w) : ℝ) := by
  let good := Finset.univ.filter fun B : BlockChoice n w => ∃ i ∈ B.1, x i = true
  let bad := Finset.univ.filter fun B : BlockChoice n w => ¬ ∃ i ∈ B.1, x i = true
  let Z := Finset.univ.filter fun i : Fin n => x i = false
  have hpart : good.card + bad.card = Fintype.card (BlockChoice n w) :=
    card_filter_add_not (fun B : BlockChoice n w => ∃ i ∈ B.1, x i = true)
  have hbad_card : bad.card = Z.card.choose w := by
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun B _ => B.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro B hB
      refine Finset.mem_powersetCard.mpr ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        B.2⟩
      cases hxi : x i
      · rfl
      · exact ((Finset.mem_filter.mp hB).2 ⟨i, hi, hxi⟩).elim
    · intro S hS; obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      refine ⟨⟨S, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rintro ⟨i, hi, hxi⟩; rw [(Finset.mem_filter.mp (hsub hi)).2] at hxi; cases hxi
  have hZ_card : Z.card + BitString.weight x = n := by
    have h := card_filter_add_not (fun i : Fin n => x i = true)
    rw [← show Z = Finset.univ.filter (fun i : Fin n => ¬ x i = true) by ext i; simp [Z]] at h
    simpa [BitString.weight, add_comm] using h
  have hnat : 2 ^ w * bad.card ≤ Fintype.card (BlockChoice n w) := by
    rw [hbad_card, card_blockChoice]; exact two_pow_mul_choose_le (by omega) w
  have hM_pos : (0 : ℝ) < (Fintype.card (BlockChoice n w) : ℝ) := by
    rw [card_blockChoice]; exact Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hbad_real : (bad.card : ℝ) / (Fintype.card (BlockChoice n w) : ℝ) ≤ (1 / 2 : ℝ) ^ w := by
    rw [one_div, inv_pow, div_le_iff₀ hM_pos]
    have hcast : ((2 : ℝ) ^ w) * (bad.card : ℝ) ≤ (Fintype.card (BlockChoice n w) : ℝ) := by
      exact_mod_cast hnat
    calc (bad.card : ℝ) = ((2 : ℝ) ^ w)⁻¹ * ((2 : ℝ) ^ w * (bad.card : ℝ)) := by field_simp
      _ ≤ ((2 : ℝ) ^ w)⁻¹ * (Fintype.card (BlockChoice n w) : ℝ) :=
        mul_le_mul_of_nonneg_left hcast (by positivity)
  have hgood_real : (good.card : ℝ) = (Fintype.card (BlockChoice n w) : ℝ) - (bad.card : ℝ) := by
    have : (good.card : ℝ) + (bad.card : ℝ) = (Fintype.card (BlockChoice n w) : ℝ) := by
      exact_mod_cast hpart
    linarith
  rw [hgood_real, sub_div, div_self (ne_of_gt hM_pos)]; linarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a t)) (hle a (Finset.mem_insert_self a t)))

/-- Predicate asserting that `cfg` agrees with a fixed tuple `Bhat` on the first `k` internal
blocks `B_0, …, B_{k-1}` (0-based; corresponds to `B̂_1, …, B̂_{ℓ-1}` in Lemma 13). -/
@[expose, nolint defsWithUnderscore]
def AgreesOnPrefix {n w d : ℕ} (k : Fin (2 ^ d)) (Bhat : Fin k.1 → BlockChoice n w)
    (cfg : TreeOfORsConfig n w d) : Prop :=
  ∀ j : Fin k.1, cfg (nthInternal ⟨j.1, by have := k.2; omega⟩) = Bhat j

lemma agreesOnPrefix_iff {n w d : ℕ} {k : Fin (2 ^ d)} {Bhat : Fin k.1 → BlockChoice n w}
    {cfg : TreeOfORsConfig n w d} :
    AgreesOnPrefix k Bhat cfg ↔
      ∀ j : Fin k.1, cfg (nthInternal ⟨j.1, by have := k.2; omega⟩) = Bhat j :=
  Iff.rfl

/-- **Lemma 13 (Hybrid Lemma)**: for any `x : BitString n` with `n ≤ 2 * weight x`, any
`k : Fin (2 ^ d)` (representing `ℓ = k + 1` in 1-based notation), and any fixed prefix blocks
`Bhat : Fin k.1 → BlockChoice n w`, at least a `(1 - (1 / 2)^w)^d` fraction of configurations
agreeing with `Bhat` on the first `k` internal nodes satisfy `reachedLeafIdx cfg x ≤ k`. -/
theorem lemma_13 {n w d : ℕ} (hw : w ≤ n) {x : BitString n} (hx : n ≤ 2 * BitString.weight x)
    (k : Fin (2 ^ d)) (Bhat : Fin k.1 → BlockChoice n w) :
    (1 - (1 / 2 : ℝ) ^ w) ^ d ≤
      by classical exact
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix k Bhat cfg ∧ reachedLeafIdx cfg x ≤ k).card : ℝ) /
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix k Bhat cfg).card : ℝ) := by
  classical
  let goodBlocks : Finset (BlockChoice n w) :=
    Finset.univ.filter fun B : BlockChoice n w => ∃ i ∈ B.1, x i = true
  let S : InternalLabel d → Finset (BlockChoice n w) := fun z =>
    if hz : ((internalEquiv d).symm z).1 < k.1 then
      {Bhat ⟨((internalEquiv d).symm z).1, hz⟩}
    else Finset.univ
  let T : InternalLabel d → Finset (BlockChoice n w) := fun z =>
    if IsOnePrefix k z then goodBlocks else S z
  have hge_of_one : ∀ z : InternalLabel d, IsOnePrefix k z → k.1 ≤ ((internalEquiv d).symm z).1 :=
    fun z hz => by rw [← nthInternal_symm_eq z] at hz; exact isOnePrefix_internalIdx_ge hz
  have hS_eq : (Finset.univ.filter fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix k Bhat cfg) =
      Fintype.piFinset S := by
    ext cfg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h z; dsimp only [S]; split_ifs with hz
      · rw [Finset.mem_singleton]
        simpa [nthInternal_symm_eq z] using h ⟨((internalEquiv d).symm z).1, hz⟩
      · exact Finset.mem_univ _
    · intro h j
      have hspec := h (nthInternal ⟨j.1, by have := k.2; omega⟩)
      have hsymm : (internalEquiv d).symm (nthInternal ⟨j.1, by have := k.2; omega⟩) =
          ⟨j.1, by have := k.2; omega⟩ := by
        have h1 := (internalEquiv d).symm_apply_apply ⟨j.1, by have := k.2; omega⟩
        rw [internalEquiv_apply] at h1; exact h1
      dsimp only [S] at hspec; rw [hsymm] at hspec; simpa [j.2] using hspec
  have hT_sub_S : ∀ z : InternalLabel d, T z ⊆ S z := fun z => by
    dsimp only [T]; split_ifs with hz
    · dsimp only [S]; simp only [not_lt.mpr (hge_of_one z hz), ↓reduceDIte]
      exact Finset.subset_univ _
    · exact Finset.Subset.rfl
  have hpiT_sub : Fintype.piFinset T ⊆
      (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k Bhat cfg ∧ reachedLeafIdx cfg x ≤ k) := fun cfg hcfg => by
    rw [Fintype.mem_piFinset] at hcfg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hmemS : cfg ∈ Fintype.piFinset S :=
        Fintype.mem_piFinset.mpr fun z => hT_sub_S z (hcfg z)
      rw [← hS_eq] at hmemS; exact (Finset.mem_filter.mp hmemS).2
    · refine claim_14_idx cfg x k fun y hy => ?_
      have hmem := hcfg y; dsimp only [T] at hmem
      simp only [hy, ↓reduceIte, goodBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact (blockEval_eq_true_iff cfg y x).mpr hmem
  have hS_pos : ∀ z : InternalLabel d, 0 < (S z).card := fun z => by
    dsimp only [S]; split_ifs
    · simp
    · rw [Finset.card_univ, card_blockChoice]; exact Nat.choose_pos hw
  have hratio_le : ((Fintype.piFinset T).card : ℝ) / ((Fintype.piFinset S).card : ℝ) ≤
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k Bhat cfg ∧ reachedLeafIdx cfg x ≤ k).card : ℝ) /
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k Bhat cfg).card : ℝ) := by
    rw [hS_eq]
    have hpos : (0 : ℝ) < ((Fintype.piFinset S).card : ℝ) := by
      rw [Fintype.card_piFinset]; exact Nat.cast_pos.mpr (Finset.prod_pos fun z _ => hS_pos z)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hpiT_sub))
      (le_of_lt hpos)
  have hprod_eq : ((Fintype.piFinset T).card : ℝ) / ((Fintype.piFinset S).card : ℝ) =
      ∏ z : InternalLabel d, ((T z).card : ℝ) / ((S z).card : ℝ) := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod,
      Finset.prod_div_distrib]
  have hp_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ w := by
    have : (1 / 2 : ℝ) ^ w ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  have hp_le_one : 1 - (1 / 2 : ℝ) ^ w ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w := by positivity
    linarith
  have hprod_ge := real_prod_le_prod Finset.univ
    (fun z : InternalLabel d => if IsOnePrefix k z then 1 - (1 / 2 : ℝ) ^ w else 1)
    (fun z : InternalLabel d => ((T z).card : ℝ) / ((S z).card : ℝ))
    (fun z _ => by split_ifs <;> linarith) fun z _ => by
      by_cases hz : IsOnePrefix k z
      · simp only [hz, ↓reduceIte, T, S, not_lt.mpr (hge_of_one z hz), ↓reduceDIte,
          Finset.card_univ]
        exact single_block_or_prob_ge hw hx
      · have hne : ((S z).card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hS_pos z))
        simp only [hz, ↓reduceIte, T, div_self hne, le_refl]
  have hprod_pow :
      (∏ z : InternalLabel d, if IsOnePrefix k z then 1 - (1 / 2 : ℝ) ^ w else 1) =
      (1 - (1 / 2 : ℝ) ^ w) ^
        (Finset.univ.filter fun z : InternalLabel d => IsOnePrefix k z).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  exact le_trans (le_trans (pow_le_pow_of_le_one hp_nonneg hp_le_one (card_isOnePrefix_le k))
    (hprod_pow ▸ hprod_ge)) (hprod_eq ▸ hratio_le)

/-- Equivalent `zpow` form of Lemma 13 with `(1 - 2^(-w))^d`. -/
theorem lemma_13_zpow {n w d : ℕ} (hw : w ≤ n) {x : BitString n} (hx : n ≤ 2 * BitString.weight x)
    (k : Fin (2 ^ d)) (Bhat : Fin k.1 → BlockChoice n w) :
    (1 - (2 : ℝ) ^ (-(w : ℤ))) ^ d ≤
      by classical exact
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix k Bhat cfg ∧ reachedLeafIdx cfg x ≤ k).card : ℝ) /
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix k Bhat cfg).card : ℝ) := by
  have heq : (2 : ℝ) ^ (-(w : ℤ)) = (1 / 2 : ℝ) ^ w := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [heq]; exact lemma_13 hw hx k Bhat

end Papers.lipics_ccc_2026_39

end

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2604_23104.PartiallyObservedMatrix
public import Papers.arxiv_2604_23104.SingularValueGap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_23104.ExtractableMatrix

/-!
# Acyclic Sparsity Rank Bounds and Nullspace Criteria for Minor System Matrices

This module develops structural rank, nullspace, and minimum-singular-value criteria for the
homogeneous `2 × 2` minor system matrix `extractableSysMatrix A Ω` of a partially observed real
matrix `(A, Ω)` inside `namespace Papers.arxiv_2604_23104`, under standard Lean axioms:

1. **Column-slice minor rank bound and acyclic `minSingularValue = 0` invariance**:
   `(extractableSysMatrix A Ω).rank + (obsCols Ω).card ≤ Ω.card` for **every** matrix `A`; hence
   `Ω.card < (obsRows Ω).card + (obsCols Ω).card` (and `(obsBipartiteGraph Ω).IsAcyclic` or
   `.IsTree`) forces `(extractableSysMatrix A Ω).minSingularValue = 0`.
2. **Isolated multi-row single-column (`K_{2,1}`) `minSingularValue = 0` criterion**:
   An isolated `K_{2,1}` pair in `obsBipartiteGraph Ω` forces a nontrivial minor nullvector and
   `(extractableSysMatrix A Ω).minSingularValue = 0` for **every** matrix `A`.
3. **Connected `4`-cycle mismatch full-column-rank criterion (`minSingularValue > 0`)**:
   On a connected observation graph with nonzero observed entries and a mismatched `2 × 2` minor,
   `extractableSolSubspace A Ω = ⊥` and `0 < (extractableSysMatrix A Ω).minSingularValue`.
4. **Concrete `2 × 2` benchmark** verifying all three regimes non-vacuously.

## Main declarations

* `sum_card_obsColSlice`, `card_lt_of_isAcyclic`, `rank_extractableSysMatrix_add_card_obsCols_le`,
  `card_obsRows_add_card_obsCols_le_card_add_finrank`.
* `rank_extractableSysMatrix_lt_of_card_lt`, `one_le_finrank_extractableSolSubspace_of_card_lt`,
  `minSingularValue_extractableSysMatrix_eq_zero_of_card_lt`,
  `minSingularValue_extractableSysMatrix_eq_zero_of_isAcyclic`,
  `minSingularValue_extractableSysMatrix_eq_zero_of_isTree`.
* `exists_mem_extractableSolSubspace_ne_zero_of_isolated_col_pair`,
  `rank_extractableSysMatrix_lt_of_isolated_col_pair`,
  `minSingularValue_extractableSysMatrix_eq_zero_of_isolated_col_pair`.
* `extractableSolSubspace_eq_bot_of_connected_of_four_cycle_mismatch`,
  `rank_extractableSysMatrix_eq_of_connected_of_four_cycle_mismatch`,
  `minSingularValue_extractableSysMatrix_pos_of_connected_of_four_cycle_mismatch`,
  `twoByTwo_minSingularValue_benchmark`.

## Source correspondence

Formalizes the structural minor-matrix rank, nullspace, and singular-value criteria underlying
Section 5 (`\label{sc:perturb}`, Theorem 5.1 `\label{thm:tensor_perturb}`) of `arXiv:2604.23104v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix
open scoped InnerProductSpace

/-! ### 1. Column-Slice Partition and Acyclic Observation Graph Sparsity -/

section ObsSparsity

variable {R_idx C_idx : Type*}

/-- Distinct column indices have disjoint observation column slices. -/
theorem pairwiseDisjoint_obsColSlice [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) :
    (obsCols Ω : Set C_idx).PairwiseDisjoint (obsColSlice Ω) := by
  intro j₁ _ j₂ _ hj
  exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hj ((mem_obsColSlice.mp hp₁).2.symm.trans (mem_obsColSlice.mp hp₂).2)

/-- The cardinalities of the observed column slices `obsColSlice Ω j` sum to `Ω.card`. -/
@[simp] theorem sum_card_obsColSlice [DecidableEq C_idx] (Ω : Finset (R_idx × C_idx)) :
    ∑ j ∈ obsCols Ω, (obsColSlice Ω j).card = Ω.card := by
  classical
  rw [← Finset.card_biUnion (pairwiseDisjoint_obsColSlice Ω), biUnion_obsColSlice]

/-- Every observed column `j ∈ obsCols Ω` has a nonempty column slice `obsColSlice Ω j`. -/
theorem card_obsColSlice_pos [DecidableEq C_idx] {Ω : Finset (R_idx × C_idx)} {j : C_idx}
    (hj : j ∈ obsCols Ω) : 0 < (obsColSlice Ω j).card := by
  obtain ⟨i, hij⟩ := mem_obsCols.mp hj
  exact Finset.card_pos.mpr ⟨(i, j), mem_obsColSlice.mpr ⟨hij, rfl⟩⟩

/-- If `Ω` is nonempty and `obsBipartiteGraph Ω` is acyclic, then
`Ω.card < (obsRows Ω).card + (obsCols Ω).card`. -/
theorem card_lt_of_isAcyclic [DecidableEq R_idx] [DecidableEq C_idx]
    {Ω : Finset (R_idx × C_idx)} (hΩ : Ω.Nonempty) (hacyc : (obsBipartiteGraph Ω).IsAcyclic) :
    Ω.card < (obsRows Ω).card + (obsCols Ω).card := by
  let Ω_sub : Finset (obsRows Ω × obsCols Ω) := Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ Ω
  let f : obsBipartiteGraph Ω_sub →g obsBipartiteGraph Ω :=
    { toFun := Sum.map Subtype.val Subtype.val
      map_rel' := by
        rintro (i | j) (i' | j') hadj
        · exact False.elim (not_obsBipartiteGraph_adj_inl_inl Ω_sub i i' hadj)
        · exact (obsBipartiteGraph_adj_inl_inr Ω i.1 j'.1).mpr
            (Finset.mem_filter.mp ((obsBipartiteGraph_adj_inl_inr Ω_sub i j').mp hadj)).2
        · exact (obsBipartiteGraph_adj_inr_inl Ω j.1 i'.1).mpr
            (Finset.mem_filter.mp ((obsBipartiteGraph_adj_inr_inl Ω_sub j i').mp hadj)).2
        · exact False.elim (not_obsBipartiteGraph_adj_inr_inr Ω_sub j j' hadj) }
  have hacyc_sub : (obsBipartiteGraph Ω_sub).IsAcyclic :=
    hacyc.comap f (Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩)
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hΩ
  have : Nonempty (obsRows Ω ⊕ obsCols Ω) := ⟨Sum.inl ⟨i₀, mem_obsRows.mpr ⟨j₀, hij₀⟩⟩⟩
  have htree_bound := hacyc_sub.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    at htree_bound
  let edgeMap : Ω → (obsBipartiteGraph Ω_sub).edgeSet := fun ⟨⟨i, j⟩, hij⟩ ↦
    ⟨s(Sum.inl ⟨i, mem_obsRows.mpr ⟨j, hij⟩⟩, Sum.inr ⟨j, mem_obsCols.mpr ⟨i, hij⟩⟩), by
      rw [SimpleGraph.mem_edgeSet, obsBipartiteGraph_adj_inl_inr]; simp [Ω_sub, hij]⟩
  have hinj_edge : Function.Injective edgeMap := by
    rintro ⟨⟨i₁, j₁⟩, _⟩ ⟨⟨i₂, j₂⟩, _⟩ heq
    rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨hl, hr⟩ | ⟨hl, _⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val (Sum.inl.inj hl))
        (congrArg Subtype.val (Sum.inr.inj hr)))
    · exact False.elim (Sum.inl_ne_inr hl)
  have hcard_edge : Ω.card ≤ (obsBipartiteGraph Ω_sub).edgeSet.ncard := by
    have hle := Nat.card_le_card_of_injective edgeMap hinj_edge
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hle
  omega

end ObsSparsity

/-! ### 2. Column-Slice Minor Rank Bound and Sparsity `minSingularValue = 0` Invariance -/

section MinorRankBound

variable {R_idx C_idx : Type*}

private def extractableRowVec [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (r : ExtractableRowIdx Ω) :
    EuclideanSpace ℝ (obsRows Ω) :=
  WithLp.toLp 2 fun s ↦ extractableSysMatrix A Ω r s

private def extractableRowSpace [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    Submodule ℝ (EuclideanSpace ℝ (obsRows Ω)) :=
  Submodule.span ℝ (Set.range (extractableRowVec A Ω))

private lemma inner_extractableRowVec_eq_mulVec [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) (r : ExtractableRowIdx Ω)
    (v : EuclideanSpace ℝ (obsRows Ω)) :
    ⟪extractableRowVec A Ω r, v⟫_ℝ = (extractableSysMatrix A Ω *ᵥ v.ofLp) r := by
  rw [extractableRowVec, PiLp.inner_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_comm]

private lemma rank_extractableSysMatrix_eq_finrank_rowSpace
    [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    (extractableSysMatrix A Ω).rank = Module.finrank ℝ (extractableRowSpace A Ω) := by
  let L : EuclideanSpace ℝ (obsRows Ω) ≃ₗ[ℝ] (obsRows Ω → ℝ) :=
    WithLp.linearEquiv 2 ℝ (obsRows Ω → ℝ)
  have horth_map :
      (extractableRowSpace A Ω)ᗮ.map (L : EuclideanSpace ℝ (obsRows Ω) →ₗ[ℝ] _) =
        extractableSolSubspace A Ω := by
    ext x
    rw [← ker_mulVecLin_extractableSysMatrix]
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨?_, fun hx ↦ ⟨L.symm x, (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_,
      L.apply_symm_apply x⟩⟩
    · rintro ⟨v, hv, rfl⟩
      ext r
      have hinner := (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨r, rfl⟩)
      simpa [L, inner_extractableRowVec_eq_mulVec] using hinner
    · refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun c _ _ h₁ ↦ by rw [inner_smul_left, h₁, mul_zero]) hw
      rintro _ ⟨r, rfl⟩
      rw [inner_extractableRowVec_eq_mulVec]; exact congrFun hx r
  have hfin_orth :
      Module.finrank ℝ (extractableRowSpace A Ω)ᗮ =
        Module.finrank ℝ (extractableSolSubspace A Ω) :=
    ((L.submoduleMap (extractableRowSpace A Ω)ᗮ).trans
      (LinearEquiv.ofEq _ _ horth_map)).finrank_eq
  have horth_sum := Submodule.finrank_add_finrank_orthogonal (extractableRowSpace A Ω)
  rw [finrank_euclideanSpace, Fintype.card_coe, hfin_orth] at horth_sum
  have hrn := rank_extractableSysMatrix_add_finrank_extractableSolSubspace A Ω
  omega

private lemma finrank_finset_sup_le {α V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (T : Finset α) (U : α → Submodule ℝ V) :
    Module.finrank ℝ (T.sup U : Submodule ℝ V) ≤ ∑ a ∈ T, Module.finrank ℝ (U a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U a) (s.sup U)
    omega

private def suppSubmodule {ι : Type*} (S : Finset ι) :
    Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := { x | ∀ s ∉ S, x s = 0 }
  add_mem' hx hy s hs := by simp [hx s hs, hy s hs]
  zero_mem' _ _ := rfl
  smul_mem' c x hx s hs := by simp [hx s hs]

private lemma finrank_suppSubmodule {ι : Type*} (S : Finset ι) :
    Module.finrank ℝ (suppSubmodule S) = S.card := by
  classical
  let e : suppSubmodule S ≃ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x s ↦ x.1 s.1
      invFun := fun y ↦ ⟨WithLp.toLp 2 fun s ↦ if hs : s ∈ S then y ⟨s, hs⟩ else 0,
        fun s hs ↦ by simp [hs]⟩
      left_inv := fun x ↦ by ext s; by_cases hs : s ∈ S <;> simp [hs, x.2 s]
      right_inv := fun y ↦ by ext ⟨s, hs⟩; simp [hs]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Column-slice minor rank bound**: for **every** real matrix `A : Matrix R_idx C_idx ℝ`
(including perturbed non-rank-one matrices) and every observation set `Ω`,
`(extractableSysMatrix A Ω).rank + (obsCols Ω).card ≤ Ω.card`. -/
theorem rank_extractableSysMatrix_add_card_obsCols_le
    [DecidableEq R_idx] [LinearOrder R_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    (extractableSysMatrix A Ω).rank + (obsCols Ω).card ≤ Ω.card := by
  classical
  let S_col (j : C_idx) : Finset (obsRows Ω) := Finset.univ.filter fun s ↦ (s.1, j) ∈ Ω
  have hcard_S (j : C_idx) : (S_col j).card = (obsColSlice Ω j).card := by
    refine Finset.card_bij (fun s _ ↦ (s.1, j))
      (fun s hs ↦ mem_obsColSlice.mpr ⟨(Finset.mem_filter.mp hs).2, rfl⟩)
      (fun s₁ _ s₂ _ h ↦ Subtype.ext (Prod.mk.inj h).1) fun ⟨i, j'⟩ hp ↦ ?_
    obtain ⟨hpΩ, rfl⟩ := mem_obsColSlice.mp hp
    exact ⟨⟨i, mem_obsRows.mpr ⟨j', hpΩ⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpΩ⟩, rfl⟩
  have hex_col : ∀ j ∈ obsCols Ω, ∃ U : Submodule ℝ (EuclideanSpace ℝ (obsRows Ω)),
      Module.finrank ℝ U ≤ (obsColSlice Ω j).card - 1 ∧
        ∀ r : ExtractableRowIdx Ω, r.1.1 = j → extractableRowVec A Ω r ∈ U := by
    intro j hj
    have hex_w : ∃ w : EuclideanSpace ℝ (obsRows Ω),
        w ∈ suppSubmodule (S_col j) ∧ w ≠ 0 ∧
          ∀ r : ExtractableRowIdx Ω, r.1.1 = j → ⟪extractableRowVec A Ω r, w⟫_ℝ = 0 := by
      by_cases hnz : ∃ s₀ ∈ S_col j, A s₀.1 j ≠ 0
      · obtain ⟨s₀, hs₀, hAs₀⟩ := hnz
        let w : EuclideanSpace ℝ (obsRows Ω) :=
          WithLp.toLp 2 fun s ↦ if s ∈ S_col j then A s.1 j else 0
        refine ⟨w, fun s hs ↦ by simp [w, hs], fun h0 ↦ ?_, fun r hr ↦ ?_⟩
        · have hs₀_val : w s₀ = 0 := by simp [h0]
          simp [w, hs₀, hAs₀] at hs₀_val
        · rw [inner_extractableRowVec_eq_mulVec, extractableSysMatrix_mulVec_apply]
          have h1 : (⟨r.1.2.1, mem_obsRows.mpr ⟨r.1.1, r.2.1⟩⟩ : obsRows Ω) ∈ S_col j := by
            simp [S_col, ← hr, r.2.1]
          have h2 : (⟨r.1.2.2, mem_obsRows.mpr ⟨r.1.1, r.2.2.1⟩⟩ : obsRows Ω) ∈ S_col j := by
            simp [S_col, ← hr, r.2.2.1]
          simp only [w, h1, h2, ↓reduceIte, hr]; ring
      · push Not at hnz
        obtain ⟨i₀, hi₀⟩ := mem_obsCols.mp hj
        let s₀ : obsRows Ω := ⟨i₀, mem_obsRows.mpr ⟨j, hi₀⟩⟩
        have hs₀ : s₀ ∈ S_col j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
        let w : EuclideanSpace ℝ (obsRows Ω) := WithLp.toLp 2 fun s ↦ if s = s₀ then 1 else 0
        refine ⟨w, fun s hs ↦ ?_, fun h0 ↦ by simpa [w] using congrArg (fun v ↦ v s₀) h0,
          fun r hr ↦ ?_⟩
        · have hne : s ≠ s₀ := fun h ↦ hs (h ▸ hs₀)
          simp [w, hne]
        · rw [inner_extractableRowVec_eq_mulVec, extractableSysMatrix_mulVec_apply]
          have h1 : A r.1.2.1 r.1.1 = 0 :=
            hr ▸ hnz ⟨r.1.2.1, mem_obsRows.mpr ⟨r.1.1, r.2.1⟩⟩ (by simp [S_col, ← hr, r.2.1])
          have h2 : A r.1.2.2 r.1.1 = 0 :=
            hr ▸ hnz ⟨r.1.2.2, mem_obsRows.mpr ⟨r.1.1, r.2.2.1⟩⟩
              (by simp [S_col, ← hr, r.2.2.1])
          simp [h1, h2]
    obtain ⟨w, hw_supp, hw_ne, hw_orth⟩ := hex_w
    let U : Submodule ℝ (EuclideanSpace ℝ (obsRows Ω)) :=
      suppSubmodule (S_col j) ⊓ (Submodule.span ℝ {w})ᗮ
    have hlt : U < suppSubmodule (S_col j) := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
      have hwU : w ∈ U := heq.symm ▸ hw_supp
      exact hw_ne (inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal _ _).mp hwU.2 w (Submodule.mem_span_singleton_self w)))
    have hfin_lt : Module.finrank ℝ U < (obsColSlice Ω j).card := by
      simpa [finrank_suppSubmodule, hcard_S] using Submodule.finrank_lt_finrank_of_lt hlt
    refine ⟨U, by omega, fun r hr ↦ ⟨fun s hs ↦ ?_, (Submodule.mem_orthogonal _ _).mpr ?_⟩⟩
    · have hs1 : s.1 ≠ r.1.2.1 :=
        fun h ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hr ▸ r.2.1⟩)
      have hs2 : s.1 ≠ r.1.2.2 :=
        fun h ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hr ▸ r.2.2.1⟩)
      simp [extractableRowVec, extractableSysMatrix_apply, hs1, hs2]
    · intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun c _ _ h₁ ↦ by rw [inner_smul_left, h₁, mul_zero]) hu
      rintro _ rfl; rw [real_inner_comm]; exact hw_orth r hr
  let U_fn (j : C_idx) : Submodule ℝ (EuclideanSpace ℝ (obsRows Ω)) :=
    if hj : j ∈ obsCols Ω then Classical.choose (hex_col j hj) else ⊥
  have hrow_le : extractableRowSpace A Ω ≤ ((obsCols Ω).sup U_fn : Submodule ℝ _) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    have hj : r.1.1 ∈ obsCols Ω := mem_obsCols.mpr ⟨r.1.2.1, r.2.1⟩
    have hU : U_fn r.1.1 = Classical.choose (hex_col r.1.1 hj) := dite_eq_left hj
    exact (Finset.le_sup (f := U_fn) hj) (hU ▸ (Classical.choose_spec (hex_col r.1.1 hj)).2 r rfl)
  have hrank_le : (extractableSysMatrix A Ω).rank ≤
      ∑ j ∈ obsCols Ω, ((obsColSlice Ω j).card - 1) := by
    rw [rank_extractableSysMatrix_eq_finrank_rowSpace]
    refine (Submodule.finrank_mono hrow_le).trans ((finrank_finset_sup_le _ _).trans ?_)
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hU : U_fn j = Classical.choose (hex_col j hj) := dite_eq_left hj
    rw [hU]; exact (Classical.choose_spec (hex_col j hj)).1
  have hsum_eq :
      (∑ j ∈ obsCols Ω, ((obsColSlice Ω j).card - 1)) + (obsCols Ω).card = Ω.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (sum_card_obsColSlice Ω)
    have hpos := card_obsColSlice_pos hj
    omega
  omega

/-- Dimension lower bound on `extractableSolSubspace A Ω` valid for **every** matrix `A`:
`(obsRows Ω).card + (obsCols Ω).card ≤ Ω.card + finrank (extractableSolSubspace A Ω)`. -/
theorem card_obsRows_add_card_obsCols_le_card_add_finrank
    [DecidableEq R_idx] [LinearOrder R_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) (Ω : Finset (R_idx × C_idx)) :
    (obsRows Ω).card + (obsCols Ω).card ≤
      Ω.card + Module.finrank ℝ (extractableSolSubspace A Ω) := by
  have h1 := rank_extractableSysMatrix_add_finrank_extractableSolSubspace A Ω
  have h2 := rank_extractableSysMatrix_add_card_obsCols_le A Ω
  omega

/-- Whenever `Ω.card < (obsRows Ω).card + (obsCols Ω).card`, `extractableSysMatrix A Ω` is strictly
column rank-deficient for **every** matrix `A : Matrix R_idx C_idx ℝ`. -/
theorem rank_extractableSysMatrix_lt_of_card_lt
    [DecidableEq R_idx] [LinearOrder R_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)}
    (hcard : Ω.card < (obsRows Ω).card + (obsCols Ω).card) :
    (extractableSysMatrix A Ω).rank < (obsRows Ω).card := by
  have h := rank_extractableSysMatrix_add_card_obsCols_le A Ω; omega

/-- Whenever `Ω.card < (obsRows Ω).card + (obsCols Ω).card`, the `2 × 2` minor solution subspace
`extractableSolSubspace A Ω` has dimension at least `1` for **every** matrix `A`. -/
theorem one_le_finrank_extractableSolSubspace_of_card_lt
    [DecidableEq R_idx] [LinearOrder R_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)}
    (hcard : Ω.card < (obsRows Ω).card + (obsCols Ω).card) :
    1 ≤ Module.finrank ℝ (extractableSolSubspace A Ω) := by
  have h := card_obsRows_add_card_obsCols_le_card_add_finrank A Ω; omega

/-- Whenever `Ω.card < (obsRows Ω).card + (obsCols Ω).card` (in particular when
`Ω.card + 1 = (obsRows Ω).card + (obsCols Ω).card`), `(extractableSysMatrix A Ω).minSingularValue`
is identically `0` for **every** matrix `A : Matrix R_idx C_idx ℝ`. -/
theorem minSingularValue_extractableSysMatrix_eq_zero_of_card_lt
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)}
    (hcard : Ω.card < (obsRows Ω).card + (obsCols Ω).card) :
    (extractableSysMatrix A Ω).minSingularValue = 0 := by
  have hΩ : Ω.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hcard
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hΩ
  have : Nonempty (obsRows Ω) := ⟨⟨i₀, mem_obsRows.mpr ⟨j₀, hij₀⟩⟩⟩
  rw [minSingularValue_eq_zero_iff_rank_lt, Fintype.card_coe]
  exact rank_extractableSysMatrix_lt_of_card_lt A hcard

/-- Whenever `obsBipartiteGraph Ω` is acyclic, `(extractableSysMatrix A Ω).minSingularValue = 0`
for **every** matrix `A : Matrix R_idx C_idx ℝ` (including perturbed non-rank-one matrices). -/
theorem minSingularValue_extractableSysMatrix_eq_zero_of_isAcyclic
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)}
    (hacyc : (obsBipartiteGraph Ω).IsAcyclic) :
    (extractableSysMatrix A Ω).minSingularValue = 0 := by
  by_cases hΩ : Ω.Nonempty
  · exact minSingularValue_extractableSysMatrix_eq_zero_of_card_lt A (card_lt_of_isAcyclic hΩ hacyc)
  · rw [Finset.not_nonempty_iff_eq_empty] at hΩ; subst hΩ
    have : IsEmpty (obsRows (∅ : Finset (R_idx × C_idx))) := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    exact (extractableSysMatrix A ∅).minSingularValue_of_isEmpty

/-- Whenever `obsBipartiteGraph Ω` is a tree, `(extractableSysMatrix A Ω).minSingularValue = 0`
for **every** matrix `A : Matrix R_idx C_idx ℝ`. -/
theorem minSingularValue_extractableSysMatrix_eq_zero_of_isTree
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)}
    (htree : (obsBipartiteGraph Ω).IsTree) :
    (extractableSysMatrix A Ω).minSingularValue = 0 :=
  minSingularValue_extractableSysMatrix_eq_zero_of_isAcyclic A htree.isAcyclic

end MinorRankBound

/-! ### 3. Isolated Multi-Row Single-Column (`K_{2,1}`) `minSingularValue = 0` Criterion -/

section IsolatedColPair

variable {R_idx C_idx : Type*}

/-- If `i₁ ≠ i₂` are observed in column `j₀`, column `j₀` contains no other observed rows, and
rows `i₁, i₂` appear in no other observed columns (an isolated `K_{2,1}` component in
`obsBipartiteGraph`), then `extractableSolSubspace A Ω` admits a nontrivial solution for **every**
matrix `A : Matrix R_idx C_idx ℝ`. -/
theorem exists_mem_extractableSolSubspace_ne_zero_of_isolated_col_pair
    [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)} {i₁ i₂ : R_idx} {j₀ : C_idx}
    (hi₁ : (i₁, j₀) ∈ Ω) (hi₂ : (i₂, j₀) ∈ Ω) (hne : i₁ ≠ i₂)
    (hcol : ∀ i : R_idx, (i, j₀) ∈ Ω → i = i₁ ∨ i = i₂)
    (hrow : ∀ j : C_idx, ((i₁, j) ∈ Ω → j = j₀) ∧ ((i₂, j) ∈ Ω → j = j₀)) :
    ∃ x ∈ extractableSolSubspace A Ω, x ≠ 0 := by
  let r₁ : obsRows Ω := ⟨i₁, mem_obsRows.mpr ⟨j₀, hi₁⟩⟩
  let r₂ : obsRows Ω := ⟨i₂, mem_obsRows.mpr ⟨j₀, hi₂⟩⟩
  have hr_ne : r₂ ≠ r₁ := fun h ↦ hne (congrArg Subtype.val h).symm
  by_cases hA₁ : A i₁ j₀ = 0
  · let x : obsRows Ω → ℝ := fun s ↦ if s = r₂ then 1 else 0
    refine ⟨x, mem_extractableSolSubspace_iff_forall.mpr fun u v j hu hv ↦ ?_, fun h0 ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj
        have hu_c : u = r₁ ∨ u = r₂ :=
          (hcol u.1 hu).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
        have hv_c : v = r₁ ∨ v = r₂ :=
          (hcol v.1 hv).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
        rcases hu_c with rfl | rfl <;> rcases hv_c with rfl | rfl <;>
          simp [x, r₁, r₂, hr_ne.symm, hA₁]
      · have hu_ne : u ≠ r₂ := by rintro rfl; exact hj ((hrow j).2 hu)
        have hv_ne : v ≠ r₂ := by rintro rfl; exact hj ((hrow j).2 hv)
        simp [x, hu_ne, hv_ne]
    · simpa [x] using congrFun h0 r₂
  · let x : obsRows Ω → ℝ := fun s ↦ if s = r₁ then A i₁ j₀ else if s = r₂ then A i₂ j₀ else 0
    refine ⟨x, mem_extractableSolSubspace_iff_forall.mpr fun u v j hu hv ↦ ?_, fun h0 ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj
        have hu_c : u = r₁ ∨ u = r₂ :=
          (hcol u.1 hu).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
        have hv_c : v = r₁ ∨ v = r₂ :=
          (hcol v.1 hv).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
        rcases hu_c with rfl | rfl <;> rcases hv_c with rfl | rfl <;>
          simp [x, r₁, r₂, hr_ne] <;> ring
      · have hu₁ : u ≠ r₁ := by rintro rfl; exact hj ((hrow j).1 hu)
        have hu₂ : u ≠ r₂ := by rintro rfl; exact hj ((hrow j).2 hu)
        have hv₁ : v ≠ r₁ := by rintro rfl; exact hj ((hrow j).1 hv)
        have hv₂ : v ≠ r₂ := by rintro rfl; exact hj ((hrow j).2 hv)
        simp [x, hu₁, hu₂, hv₁, hv₂]
    · exact hA₁ (by simpa [x] using congrFun h0 r₁)

/-- Under the isolated `K_{2,1}` column-pair hypothesis, `extractableSysMatrix A Ω` is strictly
column rank-deficient for **every** matrix `A : Matrix R_idx C_idx ℝ`. -/
theorem rank_extractableSysMatrix_lt_of_isolated_col_pair
    [DecidableEq R_idx] [LinearOrder R_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)} {i₁ i₂ : R_idx} {j₀ : C_idx}
    (hi₁ : (i₁, j₀) ∈ Ω) (hi₂ : (i₂, j₀) ∈ Ω) (hne : i₁ ≠ i₂)
    (hcol : ∀ i : R_idx, (i, j₀) ∈ Ω → i = i₁ ∨ i = i₂)
    (hrow : ∀ j : C_idx, ((i₁, j) ∈ Ω → j = j₀) ∧ ((i₂, j) ∈ Ω → j = j₀)) :
    (extractableSysMatrix A Ω).rank < (obsRows Ω).card := by
  obtain ⟨x, hx, hxne⟩ :=
    exists_mem_extractableSolSubspace_ne_zero_of_isolated_col_pair A hi₁ hi₂ hne hcol hrow
  have hpos : 0 < Module.finrank ℝ (extractableSolSubspace A Ω) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, fun h0 ↦ hxne (congrArg Subtype.val h0)⟩
  have hrn := rank_extractableSysMatrix_add_finrank_extractableSolSubspace A Ω
  omega

/-- Under the isolated `K_{2,1}` column-pair hypothesis,
`(extractableSysMatrix A Ω).minSingularValue = 0` for **every** matrix `A : Matrix R_idx C_idx ℝ`,
even when `Ω.card ≥ (obsRows Ω).card + (obsCols Ω).card`. -/
theorem minSingularValue_extractableSysMatrix_eq_zero_of_isolated_col_pair
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)} {i₁ i₂ : R_idx} {j₀ : C_idx}
    (hi₁ : (i₁, j₀) ∈ Ω) (hi₂ : (i₂, j₀) ∈ Ω) (hne : i₁ ≠ i₂)
    (hcol : ∀ i : R_idx, (i, j₀) ∈ Ω → i = i₁ ∨ i = i₂)
    (hrow : ∀ j : C_idx, ((i₁, j) ∈ Ω → j = j₀) ∧ ((i₂, j) ∈ Ω → j = j₀)) :
    (extractableSysMatrix A Ω).minSingularValue = 0 := by
  have : Nonempty (obsRows Ω) := ⟨⟨i₁, mem_obsRows.mpr ⟨j₀, hi₁⟩⟩⟩
  rw [minSingularValue_eq_zero_iff_rank_lt, Fintype.card_coe]
  exact rank_extractableSysMatrix_lt_of_isolated_col_pair A hi₁ hi₂ hne hcol hrow

end IsolatedColPair

/-! ### 4. Connected `4`-Cycle Mismatch Full-Column-Rank Criterion (`minSingularValue > 0`) -/

section FourCycleMismatch
variable {R_idx C_idx : Type*}

/-- If `obsBipartiteGraph Ω` is connected, all observed entries of `A` on `Ω` are nonzero, and `Ω`
contains a `2 × 2` observed cycle `(i₁, j₁), (i₂, j₁), (i₁, j₂), (i₂, j₂)` with mismatched minor
`A i₁ j₁ * A i₂ j₂ ≠ A i₂ j₁ * A i₁ j₂`, then `extractableSolSubspace A Ω = ⊥`. -/
theorem extractableSolSubspace_eq_bot_of_connected_of_four_cycle_mismatch
    [DecidableEq R_idx] [LinearOrder R_idx] {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hconn : (obsBipartiteGraph Ω).Connected) (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0)
    {i₁ i₂ : R_idx} {j₁ j₂ : C_idx} (hi₁j₁ : (i₁, j₁) ∈ Ω) (hi₂j₁ : (i₂, j₁) ∈ Ω)
    (hi₁j₂ : (i₁, j₂) ∈ Ω) (hi₂j₂ : (i₂, j₂) ∈ Ω)
    (hmismatch : A i₁ j₁ * A i₂ j₂ ≠ A i₂ j₁ * A i₁ j₂) :
    extractableSolSubspace A Ω = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; by_contra hne
  have hnz := isEntirelyNonzero_iff.mp
    (isEntirelyNonzero_of_mem_extractableSolSubspace_of_connected hA hconn hx hne)
  let r₁ : obsRows Ω := ⟨i₁, mem_obsRows.mpr ⟨j₁, hi₁j₁⟩⟩
  let r₂ : obsRows Ω := ⟨i₂, mem_obsRows.mpr ⟨j₁, hi₂j₁⟩⟩
  have h₁ := (mem_extractableSolSubspace_iff_forall.mp hx) r₁ r₂ j₁ hi₁j₁ hi₂j₁
  have h₂ := (mem_extractableSolSubspace_iff_forall.mp hx) r₁ r₂ j₂ hi₁j₂ hi₂j₂
  refine hmismatch (mul_right_cancel₀ (mul_ne_zero (hnz r₁) (hnz r₂)) ?_)
  calc (A i₁ j₁ * A i₂ j₂) * (x r₁ * x r₂) = (A i₁ j₁ * x r₂) * (A i₂ j₂ * x r₁) := by ring
    _ = (A i₂ j₁ * x r₁) * (A i₁ j₂ * x r₂) := by rw [h₁, h₂]
    _ = (A i₂ j₁ * A i₁ j₂) * (x r₁ * x r₂) := by ring

/-- Under the connected `4`-cycle minor mismatch hypothesis, `extractableSysMatrix A Ω` has full
column rank `(obsRows Ω).card`. -/
theorem rank_extractableSysMatrix_eq_of_connected_of_four_cycle_mismatch
    [DecidableEq R_idx] [LinearOrder R_idx] {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hconn : (obsBipartiteGraph Ω).Connected) (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0)
    {i₁ i₂ : R_idx} {j₁ j₂ : C_idx} (hi₁j₁ : (i₁, j₁) ∈ Ω) (hi₂j₁ : (i₂, j₁) ∈ Ω)
    (hi₁j₂ : (i₁, j₂) ∈ Ω) (hi₂j₂ : (i₂, j₂) ∈ Ω)
    (hmismatch : A i₁ j₁ * A i₂ j₂ ≠ A i₂ j₁ * A i₁ j₂) :
    (extractableSysMatrix A Ω).rank = (obsRows Ω).card := by
  have hbot := extractableSolSubspace_eq_bot_of_connected_of_four_cycle_mismatch
    hconn hA hi₁j₁ hi₂j₁ hi₁j₂ hi₂j₂ hmismatch
  have hrn := rank_extractableSysMatrix_add_finrank_extractableSolSubspace A Ω
  rwa [hbot, finrank_bot, add_zero] at hrn

/-- Under the connected `4`-cycle minor mismatch hypothesis,
`0 < (extractableSysMatrix A Ω).minSingularValue`. -/
theorem minSingularValue_extractableSysMatrix_pos_of_connected_of_four_cycle_mismatch
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    (hconn : (obsBipartiteGraph Ω).Connected) (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0)
    {i₁ i₂ : R_idx} {j₁ j₂ : C_idx} (hi₁j₁ : (i₁, j₁) ∈ Ω) (hi₂j₁ : (i₂, j₁) ∈ Ω)
    (hi₁j₂ : (i₁, j₂) ∈ Ω) (hi₂j₂ : (i₂, j₂) ∈ Ω)
    (hmismatch : A i₁ j₁ * A i₂ j₂ ≠ A i₂ j₁ * A i₁ j₂) :
    0 < (extractableSysMatrix A Ω).minSingularValue := by
  have : Nonempty (obsRows Ω) := ⟨⟨i₁, mem_obsRows.mpr ⟨j₁, hi₁j₁⟩⟩⟩
  have hrank := rank_extractableSysMatrix_eq_of_connected_of_four_cycle_mismatch
    hconn hA hi₁j₁ hi₂j₁ hi₁j₂ hi₂j₂ hmismatch
  have hne : (extractableSysMatrix A Ω).minSingularValue ≠ 0 := fun h0 ↦ by
    rw [minSingularValue_eq_zero_iff_rank_lt, Fintype.card_coe, hrank] at h0; exact lt_irrefl _ h0
  exact lt_of_le_of_ne (extractableSysMatrix A Ω).minSingularValue_nonneg hne.symm

end FourCycleMismatch

/-! ### 5. Concrete `2 × 2` Full-Observation and Acyclic Benchmarks -/

section Benchmarks

/-- Full `2 × 2` observation set `Finset.univ : Finset (Fin 2 × Fin 2)`. -/
def fullTwoByTwoObs : Finset (Fin 2 × Fin 2) := Finset.univ

/-- Exact rank-one `2 × 2` matrix `![![1, 2], ![3, 6]]`. -/
def rankOneTwoByTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 6

/-- Perturbed `2 × 2` matrix `![![1, 2], ![3, 7]]` with nonzero minor `1 * 7 - 3 * 2 = 1`. -/
def mismatchedTwoByTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 7

/-- Tree `2 × 2` observation set `{(0, 0), (0, 1), (1, 0)}` of cardinality `3 < 2 + 2`. -/
def treeTwoByTwoObs : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}

/-- Non-vacuity benchmark on `Fin 2 × Fin 2` demonstrating the exact rank-one `minSingularValue = 0`
(with positive `singularValueGap`), the connected `4`-cycle mismatched `minSingularValue > 0`
regime, and the tree `minSingularValue = 0` invariance on the same mismatched matrix. -/
theorem twoByTwo_minSingularValue_benchmark :
    (obsBipartiteGraph fullTwoByTwoObs).Connected ∧
      IsRankOneExtractable rankOneTwoByTwoMatrix fullTwoByTwoObs ∧
      (extractableSysMatrix rankOneTwoByTwoMatrix fullTwoByTwoObs).minSingularValue = 0 ∧
      0 < singularValueGap (extractableSysMatrix rankOneTwoByTwoMatrix fullTwoByTwoObs) ∧
      0 < (extractableSysMatrix mismatchedTwoByTwoMatrix fullTwoByTwoObs).minSingularValue ∧
      (extractableSysMatrix mismatchedTwoByTwoMatrix treeTwoByTwoObs).minSingularValue = 0 := by
  have hconn : (obsBipartiteGraph fullTwoByTwoObs).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun w ↦ ?_⟩
    have h00 : (obsBipartiteGraph fullTwoByTwoObs).Adj (Sum.inl 0) (Sum.inr 0) :=
      (obsBipartiteGraph_adj_inl_inr _ 0 0).mpr (by decide)
    rcases w with i | j
    · fin_cases i
      · exact .rfl
      · exact h00.reachable.trans ((obsBipartiteGraph_adj_inr_inl _ 0 1).mpr (by decide)).reachable
    · fin_cases j <;> exact ((obsBipartiteGraph_adj_inl_inr _ 0 _).mpr (by decide)).reachable
  have hext : IsRankOneExtractable rankOneTwoByTwoMatrix fullTwoByTwoObs := by
    refine isRankOneExtractable_of_connected_of_completable
      (fun p hp ↦ by fin_cases hp <;> norm_num [rankOneTwoByTwoMatrix]) hconn
      (isMatrixRankOneCompletable_iff.mpr
        ⟨![1, 3], ![1, 2], isMatrixRankOneCompletion_iff.mpr
          fun p hp ↦ by fin_cases hp <;> norm_num [rankOneTwoByTwoMatrix]⟩)
  have hcard_rows : (obsRows fullTwoByTwoObs).card = 2 := by
    rw [obsRows_def, fullTwoByTwoObs]; decide
  have hcard_coe : Fintype.card (obsRows fullTwoByTwoObs) = 2 :=
    (Fintype.card_coe _).trans hcard_rows
  have hrank1 : (extractableSysMatrix rankOneTwoByTwoMatrix fullTwoByTwoObs).rank + 1 = 2 :=
    ((isRankOneExtractable_iff_rank_add_one _ _).mp hext).trans hcard_rows
  have : Nonempty (obsRows fullTwoByTwoObs) := ⟨⟨0, mem_obsRows.mpr ⟨0, by decide⟩⟩⟩
  have hmin0 : (extractableSysMatrix rankOneTwoByTwoMatrix fullTwoByTwoObs).minSingularValue = 0 :=
    (minSingularValue_eq_zero_iff_rank_lt _).mpr (by omega)
  have hgap : 0 < singularValueGap (extractableSysMatrix rankOneTwoByTwoMatrix fullTwoByTwoObs) :=
    (singularValueGap_pos_iff_rank_add_one_eq (by omega) hmin0).mpr (hcard_coe.symm ▸ hrank1)
  have hpos :
      0 < (extractableSysMatrix mismatchedTwoByTwoMatrix fullTwoByTwoObs).minSingularValue :=
    minSingularValue_extractableSysMatrix_pos_of_connected_of_four_cycle_mismatch
      hconn (fun p hp ↦ by fin_cases hp <;> norm_num [mismatchedTwoByTwoMatrix])
      (i₁ := 0) (i₂ := 1) (j₁ := 0) (j₂ := 1)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [mismatchedTwoByTwoMatrix])
  have htree0 :
      (extractableSysMatrix mismatchedTwoByTwoMatrix treeTwoByTwoObs).minSingularValue = 0 := by
    refine minSingularValue_extractableSysMatrix_eq_zero_of_card_lt mismatchedTwoByTwoMatrix ?_
    have h1 : treeTwoByTwoObs.card = 3 := by decide
    have h2 : (obsRows treeTwoByTwoObs).card = 2 := by rw [obsRows_def, treeTwoByTwoObs]; decide
    have h3 : (obsCols treeTwoByTwoObs).card = 2 := by rw [obsCols_def, treeTwoByTwoObs]; decide
    omega
  exact ⟨hconn, hext, hmin0, hgap, hpos, htree0⟩

end Benchmarks

end Papers.arxiv_2604_23104

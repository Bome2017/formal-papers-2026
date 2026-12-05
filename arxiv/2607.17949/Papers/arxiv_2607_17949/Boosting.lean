module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance
public import Papers.arxiv_2607_17949.Defs
public import Papers.arxiv_2607_17949.Tradeoff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $\alpha$-Boosting Algorithm and Theorem 1

Formalization of Section 4 (`sec:computing-alpha-stable-matchings`, Theorem 1 / `th:boostingAlg`)
of *Beyond Stability: Improved Efficiency Guarantees for $\alpha$-Stable Matchings*
(`arXiv:2607.17949`, `main.tex:429-497`).

The Gale--Shapley step with incomplete preference lists is directly instantiated via
`Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.deferredAcceptance` from `CslibFrontier`.

## Main definitions

* `PreferenceGraph.IsTieBreakingOf`: an `IncompleteInstance m n` breaking ties of a cardinal
  preference graph `G` while preserving all strict preferences and compatibilities.
* `PreferenceGraph.toIncompleteInstance`: canonical tie-breaking conversion of a cardinal
  preference graph into an `IncompleteInstance m n`.
* `PreferenceGraph.boostedGraph`: the boosted preference graph $\mathrm{PG}^{\alpha}$ that scales
  the valuations of an optimal matching $M^*$ by $1 / \alpha$ (`main.tex:433-440`).
* `boostingGuarantee`: the piecewise approximation ratio $f(\alpha, \mu)$ (`main.tex:454-457`).
* `alphaBoostingWith`, `alphaBoosting`: the $\alpha$-Boosting algorithm (`main.tex:433-442`).

## Main results

* `PreferenceGraph.exists_isStable`, `PreferenceGraph.exists_isAlphaStable`: existence of stable
  and $\alpha$-stable matchings for every finite preference graph (`main.tex:331`).
* `PreferenceGraph.isAlphaStable_of_boosted_isStable`: any stable matching of $\mathrm{PG}^{\alpha}$
  is $\alpha$-stable for $\mathrm{PG}$ (`main.tex:465-469`).
* `PreferenceGraph.boosted_isStable_approx`: for $\alpha \in (\frac{\mu}{\mu+1}, 1]$, any stable
  matching of $\mathrm{PG}^{\alpha}$ achieves at least $(\frac{1}{\alpha}\cdot\frac{\mu}{\mu+1})$
  of the optimal social welfare (`main.tex:471-495`).
* `alphaBoostingWith_guarantee`, `alphaBoosting_guarantee`: Theorem 1 (`th:boostingAlg`),
  establishing $\alpha$-stability and the $f(\alpha, \mu)$ approximation guarantee (for arbitrary
  tie-breaking in the Gale--Shapley phase).
* `boostingGuarantee_best_possible`: tightness of $f(\alpha, \mu)$ (`main.tex:459, 496`).
-/

public section

namespace Papers.arxiv_2607_17949

open Cslib.Algorithms.Lean.StableMatching Finset

namespace PreferenceGraph

/-! ### Tie-breaking conversion to `IncompleteInstance` and Gale--Shapley existence -/

/-- An ordinal incomplete-list market `I : IncompleteInstance m n` is a tie-breaking of the
cardinal preference graph `G` when each agent's acceptable list consists of its compatible
partners in `G` and respects all strict valuation inequalities (`main.tex:441`). -/
def IsTieBreakingOf {m n : ℕ} (G : PreferenceGraph (Fin m) (Fin n))
    (I : IncompleteInstance m n) : Prop :=
  (∀ i j, j ∈ I.propPref i ↔ G.IsCompatible i j) ∧
  (∀ j i, i ∈ I.recvPref j ↔ G.IsCompatible i j) ∧
  (∀ i j₁ j₂, j₁ ∈ I.propPref i → j₂ ∈ I.propPref i →
    G.v i j₂ < G.v i j₁ → I.propRank i (some j₁) < I.propRank i (some j₂)) ∧
  (∀ j i₁ i₂, i₁ ∈ I.recvPref j → i₂ ∈ I.recvPref j →
    G.w j i₂ < G.w j i₁ → I.recvRank j (some i₁) < I.recvRank j (some i₂))

/-- Characterization of `IsTieBreakingOf`. -/
theorem isTieBreakingOf_iff {m n : ℕ} {G : PreferenceGraph (Fin m) (Fin n)}
    {I : IncompleteInstance m n} :
    G.IsTieBreakingOf I ↔
      (∀ i j, j ∈ I.propPref i ↔ G.IsCompatible i j) ∧
      (∀ j i, i ∈ I.recvPref j ↔ G.IsCompatible i j) ∧
      (∀ i j₁ j₂, j₁ ∈ I.propPref i → j₂ ∈ I.propPref i →
        G.v i j₂ < G.v i j₁ → I.propRank i (some j₁) < I.propRank i (some j₂)) ∧
      (∀ j i₁ i₂, i₁ ∈ I.recvPref j → i₂ ∈ I.recvPref j →
        G.w j i₂ < G.w j i₁ → I.recvRank j (some i₁) < I.recvRank j (some i₂)) := by
  rfl

/-- Any stable matching of a tie-breaking `IncompleteInstance` is weakly stable ($1$-stable) for
the cardinal preference graph `G`. -/
theorem isStable_of_incompleteInstance_isStable {m n : ℕ} {G : PreferenceGraph (Fin m) (Fin n)}
    {I : IncompleteInstance m n} (hI : G.IsTieBreakingOf I)
    {M : PartialMatching m n} (hM : I.IsStable M) : G.IsStable M := by
  rw [G.isTieBreakingOf_iff] at hI
  obtain ⟨hmemP, hmemR, hordP, hordR⟩ := hI
  rw [G.isStable_iff]
  refine ⟨(G.isMatching_iff).mpr fun i j hij => (hmemP i j).mp (hM.1 i j hij).1, ?_⟩
  intro i j hcomp ⟨hv, hw⟩
  refine hM.2 i j ⟨?_, ?_⟩
  · have hjmem : j ∈ I.propPref i := (hmemP i j).mpr hcomp
    cases hmi : M i with
    | none => exact (I.propRank_some_lt_none_iff i j).mpr hjmem
    | some j' =>
      rw [G.leftVal_of_eq_some hmi] at hv
      exact hordP i j j' hjmem (hM.1 i j' hmi).1 hv
  · have himem : i ∈ I.recvPref j := (hmemR j i).mpr hcomp
    cases hmj : M.symm j with
    | none => exact (I.recvRank_some_lt_none_iff j i).mpr himem
    | some i' =>
      rw [G.rightVal_of_eq_some hmj] at hw
      exact hordR j i i' himem (hM.1 i' j (M.eq_some_iff.mp hmj)).2 hw

/-- Helper: sorting a list in nonincreasing order of a real score `f` places strictly
higher-scoring elements at strictly smaller indices. -/
private theorem idxOf_lt_of_score_lt {α : Type*} [DecidableEq α] (f : α → ℝ) (l : List α)
    (hl : l.Pairwise (fun a b => f b ≤ f a)) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hlt : f b < f a) : l.idxOf a < l.idxOf b := by
  by_contra hle
  push Not at hle
  have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hlt
  have hidx_ne : l.idxOf b ≠ l.idxOf a := fun h => hne ((List.idxOf_inj ha).mp h.symm)
  have hlt_idx : l.idxOf b < l.idxOf a := lt_of_le_of_ne hle hidx_ne
  have ha_lt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  have hb_lt : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
  have hrel : f l[l.idxOf a] ≤ f l[l.idxOf b] :=
    (List.pairwise_iff_getElem.mp hl) (l.idxOf b) (l.idxOf a) hb_lt ha_lt hlt_idx
  rw [List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt] at hrel
  linarith

/-- Canonical tie-breaking conversion of a cardinal preference graph `G` into an
`IncompleteInstance m n`, sorting each agent's compatible partners in nonincreasing order of
valuation (`main.tex:441`). -/
noncomputable def toIncompleteInstance {m n : ℕ} (G : PreferenceGraph (Fin m) (Fin n)) :
    IncompleteInstance m n := by
  classical
  exact {
    propPref := fun i =>
      ((List.finRange n).filter (fun j => decide (G.IsCompatible i j))).mergeSort
        (fun j₁ j₂ => decide (G.v i j₂ ≤ G.v i j₁))
    recvPref := fun j =>
      ((List.finRange m).filter (fun i => decide (G.IsCompatible i j))).mergeSort
        (fun i₁ i₂ => decide (G.w j i₂ ≤ G.w j i₁))
  }

/-- `toIncompleteInstance G` is a valid tie-breaking of `G`. -/
theorem isTieBreakingOf_toIncompleteInstance {m n : ℕ} (G : PreferenceGraph (Fin m) (Fin n)) :
    G.IsTieBreakingOf G.toIncompleteInstance := by
  classical
  rw [G.isTieBreakingOf_iff]
  have hmemP : ∀ i j, j ∈ G.toIncompleteInstance.propPref i ↔ G.IsCompatible i j := by
    intro i j
    unfold toIncompleteInstance
    simp only [List.mem_mergeSort, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hmemR : ∀ j i, i ∈ G.toIncompleteInstance.recvPref j ↔ G.IsCompatible i j := by
    intro j i
    unfold toIncompleteInstance
    simp only [List.mem_mergeSort, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  refine ⟨hmemP, hmemR, ?_, ?_⟩
  · intro i j₁ j₂ hj₁ hj₂ hlt
    have hpw : (G.toIncompleteInstance.propPref i).Pairwise (fun a b => G.v i b ≤ G.v i a) := by
      have hpw' := List.pairwise_mergeSort
        (le := fun j₁ j₂ : Fin n => decide (G.v i j₂ ≤ G.v i j₁))
        (l := (List.finRange n).filter (fun j => decide (G.IsCompatible i j)))
        (fun a b c hab hbc =>
          decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
        (fun a b => by
          rw [Bool.or_eq_true]
          rcases le_total (G.v i b) (G.v i a) with h | h
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr (decide_eq_true h))
      exact hpw'.imp fun h => of_decide_eq_true h
    exact idxOf_lt_of_score_lt (G.v i) (G.toIncompleteInstance.propPref i) hpw hj₁ hj₂ hlt
  · intro j i₁ i₂ hi₁ hi₂ hlt
    have hpw : (G.toIncompleteInstance.recvPref j).Pairwise (fun a b => G.w j b ≤ G.w j a) := by
      have hpw' := List.pairwise_mergeSort
        (le := fun i₁ i₂ : Fin m => decide (G.w j i₂ ≤ G.w j i₁))
        (l := (List.finRange m).filter (fun i => decide (G.IsCompatible i j)))
        (fun a b c hab hbc =>
          decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
        (fun a b => by
          rw [Bool.or_eq_true]
          rcases le_total (G.w j b) (G.w j a) with h | h
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr (decide_eq_true h))
      exact hpw'.imp fun h => of_decide_eq_true h
    exact idxOf_lt_of_score_lt (G.w j) (G.toIncompleteInstance.recvPref j) hpw hi₁ hi₂ hlt

/-- The total preference-list length of `G.toIncompleteInstance` is at most `m * n`. -/
theorem totalLength_toIncompleteInstance_le {m n : ℕ} (G : PreferenceGraph (Fin m) (Fin n)) :
    G.toIncompleteInstance.totalLength ≤ m * n := by
  classical
  calc
    G.toIncompleteInstance.totalLength = ∑ i : Fin m, (G.toIncompleteInstance.propPref i).length :=
      rfl
    _ ≤ ∑ _ : Fin m, n := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold toIncompleteInstance
      simp only [List.length_mergeSort]
      exact (List.length_filter_le _ _).trans (by simp)
    _ = m * n := by simp

/-- Deferred acceptance on `G.toIncompleteInstance` yields a weakly stable ($1$-stable) matching
for `G`. -/
theorem isStable_deferredAcceptance_toIncompleteInstance {m n : ℕ}
    (G : PreferenceGraph (Fin m) (Fin n)) :
    G.IsStable G.toIncompleteInstance.deferredAcceptance :=
  G.isStable_of_incompleteInstance_isStable G.isTieBreakingOf_toIncompleteInstance
    G.toIncompleteInstance.isStable_deferredAcceptance

/-- Every finite cardinal preference graph admits a weakly stable ($1$-stable) matching
(`main.tex:123, 331`). -/
theorem exists_isStable {L R : Type*} [Finite L] [Finite R] (G : PreferenceGraph L R) :
    ∃ M : L ≃. R, G.IsStable M := by
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Fintype R := Fintype.ofFinite R
  let eL : L ≃ Fin (Fintype.card L) := (Fintype.equivFin L)
  let eR : R ≃ Fin (Fintype.card R) := (Fintype.equivFin R)
  let G' : PreferenceGraph (Fin (Fintype.card L)) (Fin (Fintype.card R)) := {
    v := fun i j => G.v (eL.symm i) (eR.symm j)
    w := fun j i => G.w (eR.symm j) (eL.symm i)
    v_nonneg := fun i j => G.v_nonneg _ _
    w_nonneg := fun j i => G.w_nonneg _ _
  }
  let M' : PartialMatching (Fintype.card L) (Fintype.card R) :=
    G'.toIncompleteInstance.deferredAcceptance
  have hM' : G'.IsStable M' := G'.isStable_deferredAcceptance_toIncompleteInstance
  rw [G'.isStable_iff] at hM'
  let M : L ≃. R := (eL.toPEquiv.trans M').trans eR.symm.toPEquiv
  have hM_apply : ∀ i : L, M i = (M' (eL i)).map eR.symm := by
    intro i
    change (M' (eL i)).bind (fun r => some (eR.symm r)) = (M' (eL i)).map eR.symm
    cases M' (eL i) <;> rfl
  have hM_symm : ∀ j : R, M.symm j = (M'.symm (eR j)).map eL.symm := by
    intro j
    change (M'.symm (eR j)).bind (fun l => some (eL.symm l)) = (M'.symm (eR j)).map eL.symm
    cases M'.symm (eR j) <;> rfl
  have hleft : ∀ i : L, G.leftVal M i = G'.leftVal M' (eL i) := by
    intro i
    cases h : M' (eL i) with
    | none =>
      rw [G.leftVal_of_eq_none (by rw [hM_apply, h]; rfl), G'.leftVal_of_eq_none h]
    | some r =>
      rw [G.leftVal_of_eq_some (by rw [hM_apply, h]; rfl), G'.leftVal_of_eq_some h]
      simp [G']
  have hright : ∀ j : R, G.rightVal M j = G'.rightVal M' (eR j) := by
    intro j
    cases h : M'.symm (eR j) with
    | none =>
      rw [G.rightVal_of_eq_none (by rw [hM_symm, h]; rfl), G'.rightVal_of_eq_none h]
    | some l =>
      rw [G.rightVal_of_eq_some (by rw [hM_symm, h]; rfl), G'.rightVal_of_eq_some h]
      simp [G']
  refine ⟨M, (G.isStable_iff).mpr ⟨?_, ?_⟩⟩
  · rw [G.isMatching_iff]
    intro i j hij
    rw [hM_apply] at hij
    cases h : M' (eL i) with
    | none => rw [h] at hij; cases hij
    | some r =>
      rw [h, Option.map_some, Option.some.injEq] at hij
      subst hij
      have hc := (G'.isMatching_iff.mp hM'.1) (eL i) r h
      rw [G'.isCompatible_iff] at hc
      rw [G.isCompatible_iff]
      simpa [G'] using hc
  · intro i j hcomp ⟨hv, hw⟩
    have hcomp' : G'.IsCompatible (eL i) (eR j) := by
      rw [G'.isCompatible_iff]
      rw [G.isCompatible_iff] at hcomp
      simpa [G'] using hcomp
    refine hM'.2 (eL i) (eR j) hcomp' ⟨?_, ?_⟩
    · rw [← hleft i]
      simpa [G'] using hv
    · rw [← hright j]
      simpa [G'] using hw

/-- Every finite cardinal preference graph admits an $\alpha$-stable matching for every
$\alpha \le 1$ (`main.tex:331`). -/
theorem exists_isAlphaStable {L R : Type*} [Finite L] [Finite R] (G : PreferenceGraph L R)
    {α : ℝ} (hα : α ≤ 1) : ∃ M : L ≃. R, G.IsAlphaStable α M := by
  obtain ⟨M, hM⟩ := G.exists_isStable
  exact ⟨M, ((G.isStable_iff_isAlphaStable_one M).mp hM).mono hα⟩

/-! ### Boosted Preference Graph $\mathrm{PG}^{\alpha}$ -/

variable {L R : Type*}

/-- The boosted preference graph $\mathrm{PG}^{\alpha}$ (`main.tex:433-440`): scales both valuations
of every edge in `Mopt` by $1 / \alpha$, leaving all other edges unchanged. -/
noncomputable def boostedGraph [DecidableEq R] (G : PreferenceGraph L R) (α : ℝ) (hα : 0 < α)
    (Mopt : L ≃. R) : PreferenceGraph L R where
  v i j := if Mopt i = some j then (1 / α) * G.v i j else G.v i j
  w j i := if Mopt i = some j then (1 / α) * G.w j i else G.w j i
  v_nonneg i j := by
    split_ifs
    · exact mul_nonneg (by positivity) (G.v_nonneg i j)
    · exact G.v_nonneg i j
  w_nonneg j i := by
    split_ifs
    · exact mul_nonneg (by positivity) (G.w_nonneg j i)
    · exact G.w_nonneg j i

theorem boostedGraph_isCompatible_iff [DecidableEq R] (G : PreferenceGraph L R) {α : ℝ}
    (hα : 0 < α) (Mopt : L ≃. R) (i : L) (j : R) :
    (G.boostedGraph α hα Mopt).IsCompatible i j ↔ G.IsCompatible i j := by
  rw [PreferenceGraph.isCompatible_iff, PreferenceGraph.isCompatible_iff]
  simp only [boostedGraph]
  split_ifs
  · simp [hα.ne']
  · rfl

/-- Matchings for $\mathrm{PG}^{\alpha}$ are identical to matchings for $\mathrm{PG}$
(`main.tex:449`). -/
theorem boostedGraph_isMatching_iff [DecidableEq R] (G : PreferenceGraph L R) {α : ℝ}
    (hα : 0 < α) (Mopt : L ≃. R) (M : L ≃. R) :
    (G.boostedGraph α hα Mopt).IsMatching M ↔ G.IsMatching M := by
  rw [PreferenceGraph.isMatching_iff, PreferenceGraph.isMatching_iff]
  simp_rw [G.boostedGraph_isCompatible_iff hα Mopt]

/-- First part of Theorem 1 (`main.tex:465-469`): for any $\alpha \in (0, 1]$, any weakly stable
matching `M` of $\mathrm{PG}^{\alpha}$ is $\alpha$-stable for $\mathrm{PG}$. -/
theorem isAlphaStable_of_boosted_isStable [DecidableEq R] {G : PreferenceGraph L R} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {Mopt M : L ≃. R}
    (hM : (G.boostedGraph α hα0 Mopt).IsStable M) : G.IsAlphaStable α M := by
  let G' := G.boostedGraph α hα0 Mopt
  rw [G'.isStable_iff] at hM
  rw [G.isAlphaStable_iff]
  refine ⟨(G.boostedGraph_isMatching_iff hα0 Mopt M).mp hM.1, fun i j hblk => ?_⟩
  rw [G.isAlphaBlocking_iff] at hblk
  obtain ⟨hcomp, hv, hw⟩ := hblk
  have hcomp' : G'.IsCompatible i j := (G.boostedGraph_isCompatible_iff hα0 Mopt i j).mpr hcomp
  have h1α : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
  have hv_le : G.v i j ≤ G'.v i j := by
    simp only [G', boostedGraph]
    split_ifs
    · calc G.v i j = 1 * G.v i j := (one_mul _).symm
        _ ≤ (1 / α) * G.v i j := mul_le_mul_of_nonneg_right h1α (G.v_nonneg i j)
    · exact le_rfl
  have hw_le : G.w j i ≤ G'.w j i := by
    simp only [G', boostedGraph]
    split_ifs
    · calc G.w j i = 1 * G.w j i := (one_mul _).symm
        _ ≤ (1 / α) * G.w j i := mul_le_mul_of_nonneg_right h1α (G.w_nonneg j i)
    · exact le_rfl
  have hleft_le : G'.leftVal M i ≤ (1 / α) * G.leftVal M i := by
    cases hmi : M i with
    | none => rw [G'.leftVal_of_eq_none hmi, G.leftVal_of_eq_none hmi, mul_zero]
    | some j' =>
      rw [G'.leftVal_of_eq_some hmi, G.leftVal_of_eq_some hmi]
      simp only [G', boostedGraph]
      split_ifs
      · exact le_rfl
      · calc G.v i j' = 1 * G.v i j' := (one_mul _).symm
          _ ≤ (1 / α) * G.v i j' := mul_le_mul_of_nonneg_right h1α (G.v_nonneg i j')
  have hright_le : G'.rightVal M j ≤ (1 / α) * G.rightVal M j := by
    cases hmj : M.symm j with
    | none => rw [G'.rightVal_of_eq_none hmj, G.rightVal_of_eq_none hmj, mul_zero]
    | some i' =>
      rw [G'.rightVal_of_eq_some hmj, G.rightVal_of_eq_some hmj]
      simp only [G', boostedGraph]
      split_ifs
      · exact le_rfl
      · calc G.w j i' = 1 * G.w j i' := (one_mul _).symm
          _ ≤ (1 / α) * G.w j i' := mul_le_mul_of_nonneg_right h1α (G.w_nonneg j i')
  refine hM.2 i j hcomp' ⟨?_, ?_⟩
  · have hlt : (1 / α) * G.leftVal M i < G.v i j := by
      have hm := mul_lt_mul_of_pos_left hv (by positivity : (0 : ℝ) < 1 / α)
      rwa [← mul_assoc, one_div_mul_cancel hα0.ne', one_mul] at hm
    linarith
  · have hlt : (1 / α) * G.rightVal M j < G.w j i := by
      have hm := mul_lt_mul_of_pos_left hw (by positivity : (0 : ℝ) < 1 / α)
      rwa [← mul_assoc, one_div_mul_cancel hα0.ne', one_mul] at hm
    linarith

/-- Second part of Theorem 1 (`main.tex:471-495`): for $\mu > 0$, $\mu$-bounded `G`,
$\alpha > \frac{\mu}{\mu+1}$, an optimal matching `Mopt`, and any weakly stable matching `M` of
$\mathrm{PG}^{\alpha}$, `M` achieves at least $(\frac{1}{\alpha}\cdot\frac{\mu}{\mu+1})$ of the
optimal social welfare. -/
theorem boosted_isStable_approx [Fintype L] [Finite R] [DecidableEq R]
    {G : PreferenceGraph L R} {μ α : ℝ} (hμ : 0 < μ) (hb : G.IsMuBounded μ)
    (hα_gt : μ / (μ + 1) < α) {Mopt M : L ≃. R}
    (hopt : G.IsOptimalMatching Mopt)
    (hM : (G.boostedGraph α (lt_trans (div_pos hμ (by linarith)) hα_gt) Mopt).IsStable M) :
    G.IsAtLeastGammaEfficient ((1 / α) * (μ / (μ + 1))) M := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have hμ1 : 0 < μ + 1 := by linarith
  have hα0 : 0 < α := lt_trans (div_pos hμ hμ1) hα_gt
  let G' := G.boostedGraph α hα0 Mopt
  have hM' := (G'.isStable_iff).mp hM
  have hM_match : G.IsMatching M := (G.boostedGraph_isMatching_iff hα0 Mopt M).mp hM'.1
  have hopt_match : G.IsMatching Mopt := (G.isOptimalMatching_iff.mp hopt).1
  -- Direct, choice-free charging map g : edgeFinset Mopt → edgeFinset M (main.tex:471-480).
  let g : L × R → L × R := fun x =>
    if M x.1 = some x.2 then x
    else if G'.v x.1 x.2 ≤ G'.leftVal M x.1 then
      match M x.1 with
      | some j₁ => (x.1, j₁)
      | none => x
    else
      match M.symm x.2 with
      | some i₁ => (i₁, x.2)
      | none => x
  -- Characterize g(x) for every x ∈ edgeFinset Mopt.
  have hg_spec : ∀ x ∈ edgeFinset Mopt,
      (M x.1 = some x.2 ∧ g x = x) ∨
      (M x.1 ≠ some x.2 ∧ ∃ j₁, M x.1 = some j₁ ∧ Mopt x.1 ≠ some j₁ ∧
        (1 / α) * G.v x.1 x.2 ≤ G.v x.1 j₁ ∧ g x = (x.1, j₁)) ∨
      (M x.1 ≠ some x.2 ∧ ∃ i₁, M.symm x.2 = some i₁ ∧ Mopt i₁ ≠ some x.2 ∧
        (1 / α) * G.w x.2 x.1 ≤ G.w x.2 i₁ ∧ g x = (i₁, x.2)) := by
    intro x hx
    have hx_opt : Mopt x.1 = some x.2 := mem_edgeFinset.mp hx
    by_cases hsame : M x.1 = some x.2
    · exact Or.inl ⟨hsame, by simp only [g, hsame, ↓reduceIte]⟩
    · have hcomp : G.IsCompatible x.1 x.2 := (G.isMatching_iff.mp hopt_match) x.1 x.2 hx_opt
      have hcomp' : G'.IsCompatible x.1 x.2 :=
        (G.boostedGraph_isCompatible_iff hα0 Mopt x.1 x.2).mpr hcomp
      have hv_boost : G'.v x.1 x.2 = (1 / α) * G.v x.1 x.2 := by
        simp [G', boostedGraph, hx_opt]
      have hw_boost : G'.w x.2 x.1 = (1 / α) * G.w x.2 x.1 := by
        simp [G', boostedGraph, hx_opt]
      by_cases hv_orig : G'.v x.1 x.2 ≤ G'.leftVal M x.1
      · right; left
        have hpos : 0 < G'.leftVal M x.1 := by
          have : 0 < G.v x.1 x.2 := (G.isCompatible_iff_pos.mp hcomp).1
          linarith [show 0 < (1 / α) * G.v x.1 x.2 by positivity]
        obtain ⟨j₁, hme⟩ : ∃ j₁, M x.1 = some j₁ := by
          cases h : M x.1 with
          | none =>
            rw [G'.leftVal_of_eq_none h] at hpos
            exact absurd hpos (lt_irrefl 0)
          | some j₁ => exact ⟨j₁, rfl⟩
        have hne_j : j₁ ≠ x.2 := fun h => hsame (h ▸ hme)
        have hnot_opt : Mopt x.1 ≠ some j₁ := fun h => hne_j (Option.some.inj (h.symm.trans hx_opt))
        have hv : (1 / α) * G.v x.1 x.2 ≤ G.v x.1 j₁ := by
          have h1 := hv_orig
          rw [G'.leftVal_of_eq_some hme] at h1
          have hv' : G'.v x.1 j₁ = G.v x.1 j₁ := by simp [G', boostedGraph, hnot_opt]
          rwa [hv', hv_boost] at h1
        have hgx : g x = (x.1, j₁) := by
          simp only [g, ↓reduceIte, hv_orig, hme, Option.some.injEq, hne_j]
        exact ⟨hsame, j₁, hme, hnot_opt, hv, hgx⟩
      · right; right
        have hv_lt : G'.leftVal M x.1 < G'.v x.1 x.2 := lt_of_not_ge hv_orig
        have hw_orig : G'.w x.2 x.1 ≤ G'.rightVal M x.2 := by
          by_contra hlt
          push Not at hlt
          exact hM'.2 x.1 x.2 hcomp' ⟨hv_lt, hlt⟩
        have hpos : 0 < G'.rightVal M x.2 := by
          have : 0 < G.w x.2 x.1 := (G.isCompatible_iff_pos.mp hcomp).2
          linarith [show 0 < (1 / α) * G.w x.2 x.1 by positivity]
        obtain ⟨i₁, hme⟩ : ∃ i₁, M.symm x.2 = some i₁ := by
          cases h : M.symm x.2 with
          | none =>
            rw [G'.rightVal_of_eq_none h] at hpos
            exact absurd hpos (lt_irrefl 0)
          | some i₁ => exact ⟨i₁, rfl⟩
        have hmi₁ : M i₁ = some x.2 := M.eq_some_iff.mp hme
        have hne_i : i₁ ≠ x.1 := fun h => hsame (h ▸ hmi₁)
        have hnot_opt : Mopt i₁ ≠ some x.2 := fun h => hne_i (Mopt.inj h hx_opt)
        have hw : (1 / α) * G.w x.2 x.1 ≤ G.w x.2 i₁ := by
          have h1 := hw_orig
          rw [G'.rightVal_of_eq_some hme] at h1
          have hw' : G'.w x.2 i₁ = G.w x.2 i₁ := by simp [G', boostedGraph, hnot_opt]
          rwa [hw', hw_boost] at h1
        have hgx : g x = (i₁, x.2) := by
          simp only [g, hsame, ↓reduceIte, hv_orig, hme]
        exact ⟨hsame, i₁, hme, hnot_opt, hw, hgx⟩
  have hmaps : Set.MapsTo g (edgeFinset Mopt : Set (L × R)) (edgeFinset M : Set (L × R)) := by
    intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    rcases hg_spec x hx with ⟨hsame, hgx⟩ | ⟨_, j₁, hj₁, _, _, hgx⟩ | ⟨_, i₁, hi₁, _, _, hgx⟩
    · rw [hgx]; exact mem_edgeFinset.mpr hsame
    · rw [hgx]; exact mem_edgeFinset.mpr hj₁
    · rw [hgx]; exact mem_edgeFinset.mpr (M.eq_some_iff.mp hi₁)
  have hfactor : 1 < α * ((μ + 1) / μ) := by
    have hmul := mul_lt_mul_of_pos_right hα_gt (div_pos hμ1 hμ)
    have h1 : μ / (μ + 1) * ((μ + 1) / μ) = 1 := by field_simp [hμ.ne', hμ1.ne']
    linarith
  -- Bound each fiber sum over e ∈ edgeFinset M by α * ((μ + 1) / μ) * (v e + w e).
  have hfiber : ∀ e ∈ edgeFinset M,
      ∑ e' ∈ (edgeFinset Mopt).filter (fun x => g x = e), (G.v e'.1 e'.2 + G.w e'.2 e'.1) ≤
        α * ((μ + 1) / μ) * (G.v e.1 e.2 + G.w e.2 e.1) := by
    intro e he
    by_cases he_opt : Mopt e.1 = some e.2
    · -- Case 1: e ∈ M ∩ Mopt, so the fiber is contained in {e}.
      have hsub : (edgeFinset Mopt).filter (fun x => g x = e) ⊆ {e} := by
        intro x hx
        obtain ⟨hx_opt, hgx⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_singleton]
        rcases hg_spec x hx_opt with ⟨_, hgx'⟩ | ⟨_, j₁, _, hnot, _, hgx'⟩ |
            ⟨_, i₁, _, hnot, _, hgx'⟩
        · exact hgx'.symm.trans hgx
        · have heq : (x.1, j₁) = e := hgx'.symm.trans hgx
          have hx1 : x.1 = e.1 := by simpa using congrArg Prod.fst heq
          have hj1 : j₁ = e.2 := by simpa using congrArg Prod.snd heq
          rw [hx1, hj1] at hnot
          exact absurd he_opt hnot
        · have heq : (i₁, x.2) = e := hgx'.symm.trans hgx
          have hi1 : i₁ = e.1 := by simpa using congrArg Prod.fst heq
          have hx2 : x.2 = e.2 := by simpa using congrArg Prod.snd heq
          rw [hi1, hx2] at hnot
          exact absurd he_opt hnot
      calc
        ∑ e' ∈ (edgeFinset Mopt).filter (fun x => g x = e), (G.v e'.1 e'.2 + G.w e'.2 e'.1)
            ≤ ∑ e' ∈ ({e} : Finset (L × R)), (G.v e'.1 e'.2 + G.w e'.2 e'.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
            add_nonneg (G.v_nonneg x.1 x.2) (G.w_nonneg x.2 x.1)
        _ = G.v e.1 e.2 + G.w e.2 e.1 := Finset.sum_singleton _ _
        _ = 1 * (G.v e.1 e.2 + G.w e.2 e.1) := (one_mul _).symm
        _ ≤ α * ((μ + 1) / μ) * (G.v e.1 e.2 + G.w e.2 e.1) :=
          mul_le_mul_of_nonneg_right hfactor.le
            (add_nonneg (G.v_nonneg e.1 e.2) (G.w_nonneg e.2 e.1))
    · -- Case 2: e ∈ M \ Mopt, split fiber into left-adjacent and right-adjacent edges.
      let F := (edgeFinset Mopt).filter (fun x => g x = e)
      let FL := F.filter (fun x => x.1 = e.1)
      let FR := F.filter (fun x => x.2 = e.2)
      have hF_sub : F ⊆ FL ∪ FR := by
        intro x hx
        obtain ⟨hx_opt, hgx⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_union]
        rcases hg_spec x hx_opt with ⟨_, hgx'⟩ | ⟨_, j₁, _, _, _, hgx'⟩ | ⟨_, i₁, _, _, _, hgx'⟩
        · have hxe : x = e := hgx'.symm.trans hgx
          subst hxe
          exact absurd (mem_edgeFinset.mp hx_opt) he_opt
        · have heq : (x.1, j₁) = e := hgx'.symm.trans hgx
          exact Or.inl (Finset.mem_filter.mpr ⟨hx, by simpa using congrArg Prod.fst heq⟩)
        · have heq : (i₁, x.2) = e := hgx'.symm.trans hgx
          exact Or.inr (Finset.mem_filter.mpr ⟨hx, by simpa using congrArg Prod.snd heq⟩)
      have hFL_le : ∑ x ∈ FL, (G.v x.1 x.2 + G.w x.2 x.1) ≤
          α * ((μ + 1) / μ) * G.v e.1 e.2 := by
        by_cases hne : FL.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          have hx₀F : x₀ ∈ F := (Finset.mem_filter.mp hx₀).1
          have hx₀1 : x₀.1 = e.1 := (Finset.mem_filter.mp hx₀).2
          have hx₀_opt_mem : x₀ ∈ edgeFinset Mopt := (Finset.mem_filter.mp hx₀F).1
          have hx₀_opt : Mopt x₀.1 = some x₀.2 := mem_edgeFinset.mp hx₀_opt_mem
          have hgx₀ : g x₀ = e := (Finset.mem_filter.mp hx₀F).2
          have hsub : FL ⊆ {x₀} := by
            intro x hx
            rw [Finset.mem_singleton]
            have hx_opt := mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hx1 : x.1 = e.1 := (Finset.mem_filter.mp hx).2
            have h1eq : x.1 = x₀.1 := hx1.trans hx₀1.symm
            have h2eq : some x.2 = some x₀.2 := by rw [← hx_opt, h1eq, hx₀_opt]
            exact Prod.ext h1eq (Option.some.inj h2eq)
          have hv_ineq : (1 / α) * G.v x₀.1 x₀.2 ≤ G.v e.1 e.2 := by
            rcases hg_spec x₀ hx₀_opt_mem with ⟨_, hgx'⟩ | ⟨_, j₁, _, _, hineq, hgx'⟩ |
                ⟨_, i₁, _, _, _, hgx'⟩
            · have hxe : x₀ = e := hgx'.symm.trans hgx₀
              subst hxe
              exact absurd hx₀_opt he_opt
            · have heq : (x₀.1, j₁) = e := hgx'.symm.trans hgx₀
              have hj1 : j₁ = e.2 := by simpa using congrArg Prod.snd heq
              simpa [hx₀1, hj1] using hineq
            · have heq : (i₁, x₀.2) = e := hgx'.symm.trans hgx₀
              have hx₀2 : x₀.2 = e.2 := by simpa using congrArg Prod.snd heq
              rw [hx₀1, hx₀2] at hx₀_opt
              exact absurd hx₀_opt he_opt
          have hcomp₀ := (G.isMatching_iff.mp hopt_match) x₀.1 x₀.2 hx₀_opt
          have hsum₀ := hb.sum_le_mul_v hμ hcomp₀
          have hv_scaled : G.v x₀.1 x₀.2 ≤ α * G.v e.1 e.2 := by
            have hm := mul_le_mul_of_nonneg_left hv_ineq hα0.le
            rwa [← mul_assoc, mul_one_div_cancel hα0.ne', one_mul] at hm
          calc
            ∑ x ∈ FL, (G.v x.1 x.2 + G.w x.2 x.1)
                ≤ ∑ x ∈ ({x₀} : Finset (L × R)), (G.v x.1 x.2 + G.w x.2 x.1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
                add_nonneg (G.v_nonneg x.1 x.2) (G.w_nonneg x.2 x.1)
            _ = G.v x₀.1 x₀.2 + G.w x₀.2 x₀.1 := Finset.sum_singleton _ _
            _ ≤ (μ + 1) / μ * G.v x₀.1 x₀.2 := hsum₀
            _ ≤ (μ + 1) / μ * (α * G.v e.1 e.2) :=
              mul_le_mul_of_nonneg_left hv_scaled (div_nonneg hμ1.le hμ.le)
            _ = α * ((μ + 1) / μ) * G.v e.1 e.2 := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact mul_nonneg (by positivity) (G.v_nonneg e.1 e.2)
      have hFR_le : ∑ x ∈ FR, (G.v x.1 x.2 + G.w x.2 x.1) ≤
          α * ((μ + 1) / μ) * G.w e.2 e.1 := by
        by_cases hne : FR.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          have hx₀F : x₀ ∈ F := (Finset.mem_filter.mp hx₀).1
          have hx₀2 : x₀.2 = e.2 := (Finset.mem_filter.mp hx₀).2
          have hx₀_opt_mem : x₀ ∈ edgeFinset Mopt := (Finset.mem_filter.mp hx₀F).1
          have hx₀_opt : Mopt x₀.1 = some x₀.2 := mem_edgeFinset.mp hx₀_opt_mem
          have hgx₀ : g x₀ = e := (Finset.mem_filter.mp hx₀F).2
          have hsub : FR ⊆ {x₀} := by
            intro x hx
            rw [Finset.mem_singleton]
            have hx_opt := mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hx2 : x.2 = e.2 := (Finset.mem_filter.mp hx).2
            have h2eq : x.2 = x₀.2 := hx2.trans hx₀2.symm
            have h1eq : x.1 = x₀.1 := Mopt.inj hx_opt (h2eq.symm ▸ hx₀_opt)
            exact Prod.ext h1eq h2eq
          have hw_ineq : (1 / α) * G.w x₀.2 x₀.1 ≤ G.w e.2 e.1 := by
            rcases hg_spec x₀ hx₀_opt_mem with ⟨_, hgx'⟩ | ⟨_, j₁, _, _, _, hgx'⟩ |
                ⟨_, i₁, _, _, hineq, hgx'⟩
            · have hxe : x₀ = e := hgx'.symm.trans hgx₀
              subst hxe
              exact absurd hx₀_opt he_opt
            · have heq : (x₀.1, j₁) = e := hgx'.symm.trans hgx₀
              have hx₀1 : x₀.1 = e.1 := by simpa using congrArg Prod.fst heq
              rw [hx₀1, hx₀2] at hx₀_opt
              exact absurd hx₀_opt he_opt
            · have heq : (i₁, x₀.2) = e := hgx'.symm.trans hgx₀
              have hi1 : i₁ = e.1 := by simpa using congrArg Prod.fst heq
              simpa [hx₀2, hi1] using hineq
          have hcomp₀ := (G.isMatching_iff.mp hopt_match) x₀.1 x₀.2 hx₀_opt
          have hsum₀ := hb.sum_le_mul_w hμ hcomp₀
          have hw_scaled : G.w x₀.2 x₀.1 ≤ α * G.w e.2 e.1 := by
            have hm := mul_le_mul_of_nonneg_left hw_ineq hα0.le
            rwa [← mul_assoc, mul_one_div_cancel hα0.ne', one_mul] at hm
          calc
            ∑ x ∈ FR, (G.v x.1 x.2 + G.w x.2 x.1)
                ≤ ∑ x ∈ ({x₀} : Finset (L × R)), (G.v x.1 x.2 + G.w x.2 x.1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
                add_nonneg (G.v_nonneg x.1 x.2) (G.w_nonneg x.2 x.1)
            _ = G.v x₀.1 x₀.2 + G.w x₀.2 x₀.1 := Finset.sum_singleton _ _
            _ ≤ (μ + 1) / μ * G.w x₀.2 x₀.1 := hsum₀
            _ ≤ (μ + 1) / μ * (α * G.w e.2 e.1) :=
              mul_le_mul_of_nonneg_left hw_scaled (div_nonneg hμ1.le hμ.le)
            _ = α * ((μ + 1) / μ) * G.w e.2 e.1 := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact mul_nonneg (by positivity) (G.w_nonneg e.2 e.1)
      have hsub_sum : ∑ x ∈ F, (G.v x.1 x.2 + G.w x.2 x.1) ≤
          (∑ x ∈ FL, (G.v x.1 x.2 + G.w x.2 x.1)) + (∑ x ∈ FR, (G.v x.1 x.2 + G.w x.2 x.1)) := by
        have h1 : ∑ x ∈ F, (G.v x.1 x.2 + G.w x.2 x.1) ≤
            ∑ x ∈ FL ∪ FR, (G.v x.1 x.2 + G.w x.2 x.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun x _ _ =>
            add_nonneg (G.v_nonneg x.1 x.2) (G.w_nonneg x.2 x.1)
        have hunion := Finset.sum_union_inter (s₁ := FL) (s₂ := FR)
          (f := fun x : L × R => G.v x.1 x.2 + G.w x.2 x.1)
        have hinter : 0 ≤ ∑ x ∈ FL ∩ FR, (G.v x.1 x.2 + G.w x.2 x.1) :=
          Finset.sum_nonneg fun x _ => add_nonneg (G.v_nonneg x.1 x.2) (G.w_nonneg x.2 x.1)
        linarith
      linarith
  -- Sum the fiber bounds over all e ∈ edgeFinset M.
  have hmain : G.socialWelfare Mopt ≤ α * ((μ + 1) / μ) * G.socialWelfare M := by
    rw [G.socialWelfare_eq_sum_edgeFinset Mopt, G.socialWelfare_eq_sum_edgeFinset M,
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    exact Finset.sum_le_sum hfiber
  rw [G.isAtLeastGammaEfficient_iff]
  refine ⟨hM_match, fun Mopt' hopt' => ?_⟩
  rw [hopt'.socialWelfare_eq hopt]
  have hpos : 0 < (1 / α) * (μ / (μ + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmain hpos.le
  have hcancel : (1 / α) * (μ / (μ + 1)) * (α * ((μ + 1) / μ) * G.socialWelfare M) =
      G.socialWelfare M := by
    field_simp [hα0.ne', hμ.ne', hμ1.ne']
  linarith

end PreferenceGraph

/-! ### The $\alpha$-Boosting Algorithm and Theorem 1 -/

/-- The approximation guarantee $f(\alpha, \mu)$ of $\alpha$-Boosting (`main.tex:454-457`). -/
noncomputable def boostingGuarantee (α μ : ℝ) : ℝ :=
  if α ≤ μ / (μ + 1) then 1 else (1 / α) * (μ / (μ + 1))

/-- The $\alpha$-Boosting algorithm (`main.tex:433-442`) parameterized by an optimal matching `Mopt`
and an arbitrary tie-breaking `I` of the boosted graph $\mathrm{PG}^{\alpha}$:
if `Mopt` is already $\alpha$-stable it returns `Mopt`; otherwise it runs incomplete-list
Gale--Shapley (`IncompleteInstance.deferredAcceptance`) on `I`. -/
noncomputable def alphaBoostingWith {m n : ℕ} (G : PreferenceGraph (Fin m) (Fin n)) (α : ℝ)
    (Mopt : PartialMatching m n) (I : IncompleteInstance m n) : PartialMatching m n := by
  classical
  exact if G.IsAlphaStable α Mopt then Mopt else I.deferredAcceptance

/-- The $\alpha$-Boosting algorithm (`main.tex:433-442`) using canonical tie-breaking
`toIncompleteInstance` and an optimal matching of `G`. -/
noncomputable def alphaBoosting {m n : ℕ} (G : PreferenceGraph (Fin m) (Fin n)) (α : ℝ)
    (hα : 0 < α) : PartialMatching m n := by
  classical
  let Mopt : PartialMatching m n := G.exists_isOptimalMatching.choose
  exact alphaBoostingWith G α Mopt (G.boostedGraph α hα Mopt).toIncompleteInstance

/-- **Theorem 1 (`th:boostingAlg`, arbitrary tie-breaking, `main.tex:451-497`)**: for every
$\alpha \in (0, 1]$, any optimal matching `Mopt` of `G`, and any tie-breaking `I` of
$\mathrm{PG}^{\alpha}$, `alphaBoostingWith G α Mopt I` returns an $\alpha$-stable matching, and
for every $\mu > 0$ with `G.IsMuBounded μ`, it achieves at least `boostingGuarantee α μ` of the
optimal social welfare. -/
theorem alphaBoostingWith_guarantee {m n : ℕ} {G : PreferenceGraph (Fin m) (Fin n)} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {Mopt : PartialMatching m n} (hopt : G.IsOptimalMatching Mopt)
    {I : IncompleteInstance m n} (hI : (G.boostedGraph α hα0 Mopt).IsTieBreakingOf I) :
    G.IsAlphaStable α (alphaBoostingWith G α Mopt I) ∧
      ∀ μ > 0, G.IsMuBounded μ →
        G.IsAtLeastGammaEfficient (boostingGuarantee α μ) (alphaBoostingWith G α Mopt I) := by
  classical
  unfold alphaBoostingWith
  split_ifs with hstab
  · refine ⟨hstab, fun μ hμ _ => ?_⟩
    unfold boostingGuarantee
    split_ifs with hle
    · exact hopt.isGammaEfficient_one.isAtLeastGammaEfficient
    · push Not at hle
      have hlt_one : (1 / α) * (μ / (μ + 1)) < 1 := by
        rw [one_div, inv_mul_lt_iff₀ hα0, mul_one]
        exact hle
      rw [G.isAtLeastGammaEfficient_iff]
      refine ⟨(G.isOptimalMatching_iff.mp hopt).1, fun Mopt' hopt' => ?_⟩
      rw [hopt'.socialWelfare_eq hopt]
      calc
        (1 / α) * (μ / (μ + 1)) * G.socialWelfare Mopt
            ≤ 1 * G.socialWelfare Mopt :=
          mul_le_mul_of_nonneg_right hlt_one.le (G.socialWelfare_nonneg Mopt)
        _ = G.socialWelfare Mopt := one_mul _
  · have hM_boost : (G.boostedGraph α hα0 Mopt).IsStable I.deferredAcceptance :=
      PreferenceGraph.isStable_of_incompleteInstance_isStable hI I.isStable_deferredAcceptance
    refine ⟨PreferenceGraph.isAlphaStable_of_boosted_isStable hα0 hα1 hM_boost,
      fun μ hμ hb => ?_⟩
    unfold boostingGuarantee
    split_ifs with hle
    · exfalso
      exact hstab (PreferenceGraph.isAlphaStable_of_isOptimalMatching hμ hb hle hopt)
    · push Not at hle
      exact PreferenceGraph.boosted_isStable_approx hμ hb hle hopt hM_boost

/-- **Theorem 1 (`th:boostingAlg`, `main.tex:451-460`)**: for every $\alpha \in (0, 1]$ and any
instance `G` of $\alpha$-SMCTI, `alphaBoosting G α hα` returns an $\alpha$-stable matching and
achieves an approximation guarantee of `boostingGuarantee α μ` whenever `G` is $\mu$-bounded. -/
theorem alphaBoosting_guarantee {m n : ℕ} (G : PreferenceGraph (Fin m) (Fin n)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    G.IsAlphaStable α (alphaBoosting G α hα0) ∧
      ∀ μ > 0, G.IsMuBounded μ →
        G.IsAtLeastGammaEfficient (boostingGuarantee α μ) (alphaBoosting G α hα0) := by
  classical
  unfold alphaBoosting
  exact alphaBoostingWith_guarantee hα0 hα1 G.exists_isOptimalMatching.choose_spec
    (G.boostedGraph α hα0 G.exists_isOptimalMatching.choose).isTieBreakingOf_toIncompleteInstance

/-- **Step bound for the Gale--Shapley phase (`main.tex:446`)**: deferred acceptance on the
boosted preference graph makes at most `m * n` rejections. -/
theorem alphaBoosting_deferredAcceptance_rejections_le {m n : ℕ}
    (G : PreferenceGraph (Fin m) (Fin n)) {α : ℝ} (hα0 : 0 < α) (Mopt : PartialMatching m n) :
    ∑ p : Fin m, (G.boostedGraph α hα0 Mopt).toIncompleteInstance.finalState p ≤ m * n :=
  ((G.boostedGraph α hα0 Mopt).toIncompleteInstance.sum_finalState_le).trans
    (G.boostedGraph α hα0 Mopt).totalLength_toIncompleteInstance_le

/-- **Theorem 1 optimality (`main.tex:459, 496`)**: the guarantee `boostingGuarantee α μ` is best
possible across $\mu$-bounded preference graphs: for $\mu \in (0, 1]$, $\alpha \le 1$, and
any $\delta > 0$, there exists a nonempty $\mu$-bounded preference graph admitting no
`(boostingGuarantee α μ + δ)`-efficient $\alpha$-stable matching. -/
theorem boostingGuarantee_best_possible {μ α δ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ G : PreferenceGraph (Fin 2) (Fin 2),
      G.NonemptyEdges ∧ G.IsMuBounded μ ∧
      ¬ ∃ M, G.IsAlphaStable α M ∧
        G.IsAtLeastGammaEfficient (boostingGuarantee α μ + δ) M := by
  unfold boostingGuarantee
  split_ifs with hle
  · -- When α ≤ μ / (μ + 1), boostingGuarantee = 1, and no matching can beat optimal welfare.
    let G := tradeoffExample μ (1 / (2 * μ)) hμ0 (by positivity)
    refine ⟨G, tradeoffExample_nonemptyEdges hμ0 (by positivity),
      tradeoffExample_isMuBounded hμ0 hμ1 (by positivity), ?_⟩
    rintro ⟨M, _, heff⟩
    have hopt : G.IsOptimalMatching tradeoffOptMatching :=
      tradeoffExample_isOptimalMatching hμ0 (by positivity) (by
        have hpos : 0 < 1 / μ := by positivity
        have : 1 / (2 * μ) = (1 / μ) / 2 := by field_simp [hμ0.ne']
        linarith)
    have hpos : 0 < G.socialWelfare tradeoffOptMatching :=
      hopt.socialWelfare_pos (tradeoffExample_nonemptyEdges hμ0 (by positivity))
    have hge : (1 + δ) * G.socialWelfare tradeoffOptMatching ≤ G.socialWelfare M :=
      (G.isAtLeastGammaEfficient_iff.mp heff).2 tradeoffOptMatching hopt
    have hle_opt : G.socialWelfare M ≤ G.socialWelfare tradeoffOptMatching :=
      (G.isOptimalMatching_iff.mp hopt).2 M (G.isAtLeastGammaEfficient_iff.mp heff).1
    nlinarith
  · push Not at hle
    obtain ⟨G, hE, hb, hstrict, _⟩ :=
      not_exists_efficient_alphaStable_above_bound hμ0 hμ1 hle hα1 hδ
    refine ⟨G, hE, hb, ?_⟩
    rintro ⟨M, hM, heff⟩
    obtain ⟨Mopt, hopt⟩ := G.exists_isOptimalMatching
    have hlt := hstrict M Mopt hM hopt
    have hge := (G.isAtLeastGammaEfficient_iff.mp heff).2 Mopt hopt
    linarith

end Papers.arxiv_2607_17949

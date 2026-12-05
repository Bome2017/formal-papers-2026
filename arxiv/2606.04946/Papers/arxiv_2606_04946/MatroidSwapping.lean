module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Papers.arxiv_2606_04946.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matroid Swapping Subroutines (`Robust-Swap` and `Swap`) and Charging Lemmas

Formalization of `Robust-Swap` (Algorithm 1, `alg:robust`, `main.tex:535-553`), `Swap`
(Algorithm 2, `alg:non-robust`, `main.tex:557-571`), and the structural matroid-charging
guarantees from Section 4 and Appendix A of *A General Framework for Dynamic Consistent
Submodular Maximization* (`arXiv:2606.04946`):

* `SwapState` & `SwapInvariant`: inductive state carrying the current independent solution `I`,
  insertion weights `w`, added elements `U`, evicted elements `K`, and rejected elements.
* **Claim 4.3** (`cl:swapping`, `main.tex:596-599`): `w(K) ≤ w(I)` for every realization.
* **Claim 4.5** (`cl:f_vs_w`, `main.tex:624-629`): (i) `f(S) ≥ w(S)` for every `S ⊆ I`
  (in particular `f(ALG_t) ≥ w(ALG_t)`), and (ii) `4 · w(I) ≥ f(O)` for every independent set `O`
  of processed elements, proved unconditionally under standard Lean axioms via heavy-closure
  monotonicity and discrete layer-cake summation (eliminating any external citation to
  Badanidiyuru 2011 / Chakrabarti–Kale 2015).
* **Claim 4.7** (`cl:stability`, `main.tex:645-648`): `2|C|`-consistency of both `Robust-Swap`
  and `Swap`.
* Single-level deletion-robustness expectation inequality for `Robust-Swap`, feeding `Claim 4.2`
  (`cl:U_after_deletions`) in `MatroidMain.lean`.
-/

public section

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open scoped symmDiff ENNReal

section LayerCake

/-- Telescoping discrete layer-cake identity along a strictly increasing list `vs` above `c`:
if `x = c` or `x ∈ vs`, then `x - c` equals the sum of step increments `vs[j] - prev(j)` over
all indices `j` with `vs[j] ≤ x`. -/
private theorem layerCake_point (x : ℝ) :
    ∀ (vs : List ℝ) (c : ℝ),
      vs.Pairwise (· < ·) → (∀ v ∈ vs, c < v) → (x = c ∨ x ∈ vs) →
      x - c = ∑ j : Fin vs.length,
        if vs[j] ≤ x then
          vs[j] - (if _h : j.1 = 0 then c else vs[j.1 - 1]'(by omega))
        else 0
  | [], c, _, _, hx => by
    rcases hx with rfl | hmem
    · simp
    · simp at hmem
  | a :: t, c, hpair, hgt, hx => by
    rw [List.pairwise_cons] at hpair
    have hac : c < a := hgt a (List.mem_cons_self ..)
    have hgt_t : ∀ v ∈ t, a < v := hpair.1
    have hsucc := Fin.sum_univ_succ (n := t.length)
      (f := fun j : Fin (t.length + 1) =>
        if (a :: t)[j] ≤ x then
          (a :: t)[j] - (if h : j.1 = 0 then c else (a :: t)[j.1 - 1]'(by simp))
        else 0)
    change x - c = ∑ j : Fin (t.length + 1), _
    rw [hsucc]
    simp only [Fin.val_zero, Fin.getElem_fin, List.getElem_cons_zero, ↓reduceDIte, Fin.val_succ,
      List.getElem_cons_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have htail :
        (∑ j : Fin t.length,
          if t[j.1] ≤ x then
            t[j.1] - (a :: t)[j.1]'(Nat.lt_succ_of_lt j.2)
          else 0) =
        ∑ j : Fin t.length,
          if t[j] ≤ x then
            t[j] - (if h : j.1 = 0 then a else t[j.1 - 1]'(by omega))
          else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rcases j with ⟨k, hk⟩
      cases k with
      | zero => simp
      | succ k' => simp
    rw [htail]
    rcases hx with hxc | hmem
    · subst hxc
      have hnot_a : ¬ a ≤ x := not_le.mpr hac
      have hsum0 : (∑ j : Fin t.length,
          if t[j] ≤ x then
            t[j] - (if h : j.1 = 0 then a else t[j.1 - 1]'(by omega))
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hnot_j : ¬ t[j] ≤ x :=
          not_le.mpr (lt_trans hac (hgt_t t[j] (List.getElem_mem j.2)))
        exact ite_eq_right hnot_j
      rw [hsum0, ite_eq_right hnot_a]
      ring
    · rw [List.mem_cons] at hmem
      rcases hmem with hxa | hmem_t
      · subst hxa
        have hsum0 : (∑ j : Fin t.length,
            if t[j] ≤ x then
              t[j] - (if h : j.1 = 0 then x else t[j.1 - 1]'(by omega))
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hnot_j : ¬ t[j] ≤ x :=
            not_le.mpr (hgt_t t[j] (List.getElem_mem j.2))
          exact ite_eq_right hnot_j
        rw [hsum0, ite_eq_left le_rfl]
        ring
      · have hax : a ≤ x := le_of_lt (hgt_t x hmem_t)
        simp only [hax, ↓reduceIte]
        have ih := layerCake_point x t a hpair.2 hgt_t (Or.inr hmem_t)
        linarith

/-- Discrete layer-cake domination theorem: if `φ, w` are nonnegative on finite sets `O, I` and
for every threshold `τ > 0` we have `|{o ∈ O | τ ≤ φ o}| ≤ |{e ∈ I | τ ≤ w e}|`, then
`∑ o ∈ O, φ o ≤ ∑ e ∈ I, w e`. -/
theorem sum_le_sum_of_card_filter_le {α : Type*}
    (O I : Finset α) (φ w : α → ℝ)
    (hφ : ∀ o ∈ O, 0 ≤ φ o) (hw : ∀ e ∈ I, 0 ≤ w e)
    (hdom : ∀ τ : ℝ, 0 < τ →
      (O.filter (fun o => τ ≤ φ o)).card ≤ (I.filter (fun e => τ ≤ w e)).card) :
    ∑ o ∈ O, φ o ≤ ∑ e ∈ I, w e := by
  classical
  let vals : Finset ℝ := (O.image φ ∪ I.image w).filter (fun v => 0 < v)
  let vs : List ℝ := vals.sort (· ≤ ·)
  have hnodup : vs.Nodup := vals.sort_nodup (· ≤ ·)
  have hsorted : vs.Pairwise (· ≤ ·) := vals.pairwise_sort (· ≤ ·)
  have hstrict : vs.Pairwise (· < ·) := by
    have hne : vs.Pairwise (· ≠ ·) := hnodup
    exact (hsorted.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hpos : ∀ v ∈ vs, (0 : ℝ) < v := by
    intro v hv
    rw [Finset.mem_sort] at hv
    exact (Finset.mem_filter.mp hv).2
  have hmem_O : ∀ o ∈ O, φ o = 0 ∨ φ o ∈ vs := by
    intro o ho
    rcases eq_or_lt_of_le (hφ o ho) with heq | hlt
    · exact Or.inl heq.symm
    · right
      rw [Finset.mem_sort]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem φ ho), hlt⟩
  have hmem_I : ∀ e ∈ I, w e = 0 ∨ w e ∈ vs := by
    intro e he
    rcases eq_or_lt_of_le (hw e he) with heq | hlt
    · exact Or.inl heq.symm
    · right
      rw [Finset.mem_sort]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem w he), hlt⟩
  let step : Fin vs.length → ℝ := fun j =>
    vs[j] - (if h : j.1 = 0 then (0 : ℝ) else vs[j.1 - 1]'(by omega))
  have hstep_nonneg : ∀ j : Fin vs.length, 0 ≤ step j := by
    intro j
    dsimp only [step]
    split_ifs with h0
    · linarith [hpos vs[j] (List.getElem_mem j.2)]
    · have hlt : vs[j.1 - 1]'(by omega) < vs[j] :=
        List.pairwise_iff_getElem.mp hstrict (j.1 - 1) j.1 (by omega) j.2 (by omega)
      linarith
  have hsum_O : ∑ o ∈ O, φ o =
      ∑ j : Fin vs.length, ((O.filter (fun o => vs[j] ≤ φ o)).card : ℝ) * step j := by
    calc
      ∑ o ∈ O, φ o = ∑ o ∈ O, ∑ j : Fin vs.length, if vs[j] ≤ φ o then step j else 0 := by
        apply Finset.sum_congr rfl
        intro o ho
        have h := layerCake_point (φ o) vs 0 hstrict hpos (hmem_O o ho)
        simpa [step] using h
      _ = ∑ j : Fin vs.length, ∑ o ∈ O, if vs[j] ≤ φ o then step j else 0 := Finset.sum_comm
      _ = ∑ j : Fin vs.length, ((O.filter (fun o => vs[j] ≤ φ o)).card : ℝ) * step j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsum_I : ∑ e ∈ I, w e =
      ∑ j : Fin vs.length, ((I.filter (fun e => vs[j] ≤ w e)).card : ℝ) * step j := by
    calc
      ∑ e ∈ I, w e = ∑ e ∈ I, ∑ j : Fin vs.length, if vs[j] ≤ w e then step j else 0 := by
        apply Finset.sum_congr rfl
        intro e he
        have h := layerCake_point (w e) vs 0 hstrict hpos (hmem_I e he)
        simpa [step] using h
      _ = ∑ j : Fin vs.length, ∑ e ∈ I, if vs[j] ≤ w e then step j else 0 := Finset.sum_comm
      _ = ∑ j : Fin vs.length, ((I.filter (fun e => vs[j] ≤ w e)).card : ℝ) * step j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_O, hsum_I]
  apply Finset.sum_le_sum
  intro j _
  have hcard : ((O.filter (fun o => vs[j] ≤ φ o)).card : ℝ) ≤
      ((I.filter (fun e => vs[j] ≤ w e)).card : ℝ) := by
    exact_mod_cast hdom vs[j] (hpos vs[j] (List.getElem_mem j.2))
  exact mul_le_mul_of_nonneg_right hcard (hstep_nonneg j)

end LayerCake

section SwapDefinitions

variable {α : Type*} [DecidableEq α]

/-- State maintained across the chained calls to `Robust-Swap` and `Swap`:
current independent solution `sol`, insertion weights `weight`, set `added` of all elements ever
inserted into the solution (`U`), set `evicted` of elements swapped out (`K`), and set `rejected`
of processed elements not added to `U`. -/
@[ext] structure SwapState (α : Type*) where
  /-- Current independent solution `I`. -/
  sol : Finset α
  /-- Weight assignment `w(u) = f(u | I_u)` recorded when `u` is inserted. -/
  weight : α → ℝ
  /-- All elements ever inserted into the solution (`U`). -/
  added : Finset α
  /-- All elements swapped out of the solution (`K`). -/
  evicted : Finset α
  /-- All elements processed and discarded without entering the solution. -/
  rejected : Finset α

/-- Initial empty swap state before level `0`. -/
@[expose, simps] def SwapState.empty : SwapState α where
  sol := ∅
  weight := fun _ => 0
  added := ∅
  evicted := ∅
  rejected := ∅

/-- Candidate eviction set `Γ_u = {k ∈ I | I - k + u ∈ M}` when `u + I ∉ M`
(Algorithm 1, line 5; Algorithm 2, line 4). -/
noncomputable def swapCandidates (M : Matroid α) (I : Finset α) (u : α) : Finset α :=
  @ite _ (M.Indep (insert u (I : Set α))) (Classical.propDecidable _) ∅
    (@Finset.filter _ (fun k => M.Indep (insert u ((I.erase k : Finset α) : Set α)))
      (fun _ => Classical.propDecidable _) I)

/-- Swap decision for candidate `u` against `(I, w)`:
* `none`: reject `u` (either `f(u | I) ≤ 0`, `u` is a loop, or `f(u | I) < 2 w(k_u)`).
* `some none`: insert `u` without eviction (`u + I ∈ M` and `f(u | I) > 0`).
* `some (some k)`: swap `u` for a minimum-weight `k ∈ Γ_u` (`u + I ∉ M`, `f(u | I) > 0`, and
  `f(u | I) ≥ 2 w(k)`). -/
noncomputable def swapDecision (M : Matroid α) (f : Finset α → ℝ) (I : Finset α) (w : α → ℝ)
    (u : α) : Option (Option α) :=
  @ite _ (0 < marginalGain f I u) (Classical.propDecidable _)
    (@ite _ (M.Indep (insert u (I : Set α))) (Classical.propDecidable _)
      (some none)
      (let Γ := swapCandidates M I u
       if hΓ : Γ.Nonempty then
         let k := (Finset.exists_min_image Γ w hΓ).choose
         @ite _ (2 * w k ≤ marginalGain f I u) (Classical.propDecidable _) (some (some k)) none
       else
         none))
    none

/-- Execute one accepted insertion or swap of `u` into `st` (updating `sol`, `weight`, `added`,
and `evicted`). -/
noncomputable def applySwapStep (M : Matroid α) (f : Finset α → ℝ) (st : SwapState α) (u : α) :
    SwapState α :=
  match swapDecision M f st.sol st.weight u with
  | none => { st with rejected := insert u st.rejected }
  | some none =>
    { sol := insert u st.sol
      weight := Function.update st.weight u (marginalGain f st.sol u)
      added := insert u st.added
      evicted := st.evicted
      rejected := st.rejected }
  | some (some k) =>
    { sol := insert u (st.sol.erase k)
      weight := Function.update st.weight u (marginalGain f st.sol u)
      added := insert u st.added
      evicted := insert k st.evicted
      rejected := st.rejected }

/-- Record a finset `R` of filtered-out elements as rejected. -/
@[expose] def applyRejectSet (st : SwapState α) (R : Finset α) : SwapState α :=
  { st with rejected := st.rejected ∪ R }

theorem mem_swapCandidates_iff {M : Matroid α} {I : Finset α} {u k : α}
    (hnot : ¬ M.Indep (insert u (I : Set α))) :
    k ∈ swapCandidates M I u ↔
      k ∈ I ∧ M.Indep (insert u ((I.erase k : Finset α) : Set α)) := by
  classical
  unfold swapCandidates
  simp [hnot]

/-- Fundamental-circuit characterization of `swapCandidates`: when `I` is independent, `u ∉ I`,
`{u}` is independent, and `insert u I` is dependent, `swapCandidates M I u` equals
`M.fundCircuit u I ∩ I` and is nonempty. -/
theorem swapCandidates_eq_fundCircuit_inter {M : Matroid α} {I : Finset α} {u : α}
    (hI : M.Indep (I : Set α)) (huI : u ∉ I) (hu_ind : M.Indep ({u} : Set α))
    (hdep : ¬ M.Indep (insert u (I : Set α))) :
    (swapCandidates M I u : Set α) = M.fundCircuit u (I : Set α) ∩ (I : Set α) ∧
      (swapCandidates M I u).Nonempty := by
  have huE : u ∈ M.E := hu_ind.subset_ground (Set.mem_singleton u)
  have hucl : u ∈ M.closure (I : Set α) := by
    rw [hI.mem_closure_iff']
    exact ⟨huE, fun hind => absurd hind hdep⟩
  have hC : M.IsCircuit (M.fundCircuit u (I : Set α)) :=
    hI.fundCircuit_isCircuit hucl huI
  have hmem_iff : ∀ k, k ∈ (swapCandidates M I u : Set α) ↔
      k ∈ M.fundCircuit u (I : Set α) ∩ (I : Set α) := by
    intro k
    rw [Finset.mem_coe, mem_swapCandidates_iff hdep, Set.mem_inter_iff, Finset.mem_coe,
      hI.mem_fundCircuit_iff hucl huI]
    constructor
    · rintro ⟨hkI, hind⟩
      have heq : insert u (I : Set α) \ {k} = insert u ((I.erase k : Finset α) : Set α) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff,
          Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hxI, hxk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxk, hxI⟩
        · rintro (rfl | ⟨hxk, hxI⟩)
          · exact ⟨Or.inl rfl, fun h => huI (h ▸ hkI)⟩
          · exact ⟨Or.inr hxI, hxk⟩
      rw [heq]
      exact ⟨hind, hkI⟩
    · rintro ⟨hind, hkI⟩
      have heq : insert u ((I.erase k : Finset α) : Set α) = insert u (I : Set α) \ {k} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff,
          Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxk, hxI⟩)
          · exact ⟨Or.inl rfl, fun h => huI (h ▸ hkI)⟩
          · exact ⟨Or.inr hxI, hxk⟩
        · rintro ⟨rfl | hxI, hxk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxk, hxI⟩
      rw [heq]
      exact ⟨hkI, hind⟩
  have heq_set : (swapCandidates M I u : Set α) = M.fundCircuit u (I : Set α) ∩ (I : Set α) :=
    Set.ext hmem_iff
  refine ⟨heq_set, ?_⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : M.fundCircuit u (I : Set α) ⊆ {u} := by
    intro x hx
    have hx_ins : x ∈ insert u (I : Set α) := M.fundCircuit_subset_insert u (I : Set α) hx
    rcases hx_ins with hxu | hxI
    · exact Set.mem_singleton_iff.mpr hxu
    · exfalso
      have : x ∈ (swapCandidates M I u : Set α) := by
        rw [heq_set]; exact ⟨hx, hxI⟩
      rw [hemp] at this
      simp at this
  have hC_eq : M.fundCircuit u (I : Set α) = {u} :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (M.mem_fundCircuit u (I : Set α)))
  rw [hC_eq] at hC
  exact hC.dep.not_indep hu_ind

/-- Core inductive invariant satisfied by every state produced by `Robust-Swap` and `Swap`.
Bundles feasibility, `U = I ⊔ K`, weight nonnegativity, `Claim 4.3` (`w(K) ≤ w(I)`),
`Claim 4.5 (i)` (`∀ S ⊆ I, w(S) ≤ f(S)`), `f(U) ≤ w(U)`, and the heavy-closure domination
property driving `Claim 4.5 (ii)` (`4 w(I) ≥ f(O)`). -/
structure SwapInvariant (M : Matroid α) (f : Finset α → ℝ) (st : SwapState α) : Prop where
  /-- The current solution `I` is independent in `M`. -/
  sol_indep : M.Indep (st.sol : Set α)
  /-- Active solution `I` and evicted elements `K` are disjoint. -/
  disjoint_sol_evicted : Disjoint st.sol st.evicted
  /-- `U = I ∪ K`: every ever-added element is either currently in `I` or was evicted into `K`. -/
  sol_union_evicted : st.sol ∪ st.evicted = st.added
  /-- Weights of all added elements are nonnegative. -/
  weight_nonneg : ∀ u ∈ st.added, 0 ≤ st.weight u
  /-- **Claim 4.3** (`cl:swapping`): `w(K) ≤ w(I)`. -/
  evicted_weight_le : ∑ u ∈ st.evicted, st.weight u ≤ ∑ u ∈ st.sol, st.weight u
  /-- **Claim 4.5 (i)** (`cl:f_vs_w`): `w(S) ≤ f(S)` for every subset `S ⊆ I`. -/
  sub_sol_weight_le_f : ∀ S ⊆ st.sol, ∑ u ∈ S, st.weight u ≤ f S
  /-- Upper bound `f(U) ≤ w(U)` on all ever-added elements. -/
  f_added_le_weight : f st.added ≤ ∑ u ∈ st.added, st.weight u
  /-- Heavy-closure invariant for rejected elements: every independent rejected element `x` whose
  marginal gain over `U` is at least `2τ > 0` lies in the closure of `{e ∈ I | w(e) ≥ τ}`. -/
  rejected_heavy_closure : ∀ x ∈ st.rejected, M.Indep ({x} : Set α) → ∀ τ : ℝ, 0 < τ →
    2 * τ ≤ marginalGain f st.added x →
    x ∈ M.closure {e ∈ (st.sol : Set α) | τ ≤ st.weight e}

/-- The empty state satisfies `SwapInvariant`. -/
theorem swapInvariant_empty {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f) :
    SwapInvariant M f SwapState.empty where
  sol_indep := by simp [SwapState.empty]
  disjoint_sol_evicted := by simp [SwapState.empty]
  sol_union_evicted := by simp [SwapState.empty]
  weight_nonneg := by simp [SwapState.empty]
  evicted_weight_le := by simp [SwapState.empty]
  sub_sol_weight_le_f := by
    intro S hS
    have hSe : S = ∅ := Finset.subset_empty.mp hS
    subst hSe
    simp [hf.map_empty]
  f_added_le_weight := by simp [SwapState.empty, hf.map_empty]
  rejected_heavy_closure := by simp [SwapState.empty]

/-- Helper: `st.sol ⊆ st.added` from `SwapInvariant`. -/
theorem SwapInvariant.sol_subset_added {M : Matroid α} {f : Finset α → ℝ} {st : SwapState α}
    (hinv : SwapInvariant M f st) : st.sol ⊆ st.added := by
  rw [← hinv.sol_union_evicted]
  exact Finset.subset_union_left

/-- Helper: `st.evicted ⊆ st.added` from `SwapInvariant`. -/
theorem SwapInvariant.evicted_subset_added {M : Matroid α} {f : Finset α → ℝ} {st : SwapState α}
    (hinv : SwapInvariant M f st) : st.evicted ⊆ st.added := by
  rw [← hinv.sol_union_evicted]
  exact Finset.subset_union_right

/-- Characterization of `swapDecision = some none`. -/
theorem swapDecision_eq_some_none_iff {M : Matroid α} {f : Finset α → ℝ}
    {I : Finset α} {w : α → ℝ} {u : α} :
    swapDecision M f I w u = some none ↔
      0 < marginalGain f I u ∧ M.Indep (insert u (I : Set α)) := by
  classical
  unfold swapDecision
  by_cases hpos : 0 < marginalGain f I u
  · by_cases hind : M.Indep (insert u (I : Set α))
    · simp [hpos, hind]
    · simp only [hpos, ↓reduceIte, hind, and_false, iff_false]
      split_ifs <;> simp
  · simp [hpos]

/-- Properties when `swapDecision = some (some k)`. -/
theorem swapDecision_eq_some_some_spec {M : Matroid α} {f : Finset α → ℝ}
    {I : Finset α} {w : α → ℝ} {u k : α}
    (h : swapDecision M f I w u = some (some k)) :
    0 < marginalGain f I u ∧ ¬ M.Indep (insert u (I : Set α)) ∧
      k ∈ swapCandidates M I u ∧
      (∀ k' ∈ swapCandidates M I u, w k ≤ w k') ∧
      2 * w k ≤ marginalGain f I u := by
  classical
  unfold swapDecision at h
  by_cases hpos : 0 < marginalGain f I u
  · simp only [hpos, ↓reduceIte] at h
    by_cases hind : M.Indep (insert u (I : Set α))
    · simp [hind] at h
    · simp only [hind, ↓reduceIte] at h
      by_cases hΓ : (swapCandidates M I u).Nonempty
      · simp only [hΓ, ↓reduceDIte] at h
        by_cases h2 : 2 * w (Finset.exists_min_image (swapCandidates M I u) w hΓ).choose ≤
            marginalGain f I u
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hmin := (Finset.exists_min_image (swapCandidates M I u) w hΓ).choose_spec
          exact ⟨hpos, hind, hmin.1, hmin.2, h2⟩
        · simp [h2] at h
      · simp [hΓ] at h
  · simp [hpos] at h

/-- Properties when `swapDecision = none`. -/
theorem swapDecision_eq_none_spec {M : Matroid α} {f : Finset α → ℝ}
    {I : Finset α} {w : α → ℝ} {u : α}
    (hI : M.Indep (I : Set α)) (huI : u ∉ I) (hu_ind : M.Indep ({u} : Set α))
    (hpos : 0 < marginalGain f I u) (hnone : swapDecision M f I w u = none) :
    ¬ M.Indep (insert u (I : Set α)) ∧
      ∀ k ∈ swapCandidates M I u, marginalGain f I u < 2 * w k := by
  classical
  unfold swapDecision at hnone
  simp only [hpos, ↓reduceIte] at hnone
  by_cases hind : M.Indep (insert u (I : Set α))
  · simp [hind] at hnone
  · simp only [hind, ↓reduceIte] at hnone
    have hΓ := (swapCandidates_eq_fundCircuit_inter hI huI hu_ind hind).2
    simp only [hΓ, ↓reduceDIte] at hnone
    set k := (Finset.exists_min_image (swapCandidates M I u) w hΓ).choose
    have hmin := (Finset.exists_min_image (swapCandidates M I u) w hΓ).choose_spec
    by_cases h2 : 2 * w k ≤ marginalGain f I u
    · simp [h2] at hnone
    · refine ⟨hind, fun k' hk' => ?_⟩
      have hle : w k ≤ w k' := hmin.2 k' hk'
      linarith

/-- Heavy-closure monotonicity under a single swap step: if `k ∈ Γ_u` minimizes `w` over `Γ_u`
and `w'(u) ≥ 2 w(k) ≥ w(k)`, then `M.closure {e ∈ I | τ ≤ w e} ⊆ M.closure {e ∈ I' | τ ≤ w' e}`. -/
private theorem heavy_closure_mono_swap {M : Matroid α} {I : Finset α} {w w' : α → ℝ} {u k : α}
    (hI : M.Indep (I : Set α)) (huI : u ∉ I) (hdep : ¬ M.Indep (insert u (I : Set α)))
    (hk : k ∈ swapCandidates M I u) (hmin : ∀ k' ∈ swapCandidates M I u, w k ≤ w k')
    (hwk_nonneg : 0 ≤ w k) (hwu : 2 * w k ≤ w' u)
    (hw_eq : ∀ e ∈ I, w' e = w e) (τ : ℝ) :
    M.closure {e ∈ (I : Set α) | τ ≤ w e} ⊆
      M.closure {e ∈ ((insert u (I.erase k) : Finset α) : Set α) | τ ≤ w' e} := by
  apply M.closure_subset_closure_of_subset_closure
  intro e ⟨heI, hτe⟩
  have heE : e ∈ M.E := hI.subset_ground heI
  by_cases hek : e = k
  · subst hek
    have hk_ind : M.Indep (insert u ((I.erase e : Finset α) : Set α)) :=
      ((mem_swapCandidates_iff hdep).mp hk).2
    have hu_ind : M.Indep ({u} : Set α) :=
      hk_ind.subset (Set.singleton_subset_iff.mpr (Set.mem_insert u _))
    have huE : u ∈ M.E := hu_ind.subset_ground (Set.mem_singleton u)
    have hucl : u ∈ M.closure (I : Set α) := by
      rw [hI.mem_closure_iff']
      exact ⟨huE, fun h => absurd h hdep⟩
    have hC : M.IsCircuit (M.fundCircuit u (I : Set α)) := hI.fundCircuit_isCircuit hucl huI
    have hΓ := (swapCandidates_eq_fundCircuit_inter hI huI hu_ind hdep).1
    have heC : e ∈ M.fundCircuit u (I : Set α) := by
      have : e ∈ (swapCandidates M I u : Set α) := hk
      rw [hΓ] at this
      exact this.1
    have hmem_cl : e ∈ M.closure (M.fundCircuit u (I : Set α) \ {e}) :=
      hC.mem_closure_sdiff_singleton_of_mem heC
    refine M.closure_subset_closure ?_ hmem_cl
    intro y ⟨hyC, hye⟩
    have hy_ins : y ∈ insert u (I : Set α) := M.fundCircuit_subset_insert u (I : Set α) hyC
    rcases hy_ins with rfl | hyI
    · exact ⟨by simp, by linarith⟩
    · have hyΓ : y ∈ swapCandidates M I u := by
        rw [← Finset.mem_coe, hΓ]; exact ⟨hyC, hyI⟩
      have hwy : w e ≤ w y := hmin y hyΓ
      have hye' : y ≠ e := hye
      refine ⟨by simp [hye', hyI], ?_⟩
      rw [hw_eq y hyI]
      linarith
  · apply M.mem_closure_of_mem'
    refine ⟨by simp [hek, heI], ?_⟩
    rw [hw_eq e heI]
    exact hτe

/-- `applyRejectSet` preserves `SwapInvariant` whenever every newly rejected element has
`swapDecision = none` and is not already in `st.added`. -/
theorem swapInvariant_applyRejectSet {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {st : SwapState α} (hinv : SwapInvariant M f st) {R : Finset α}
    (hdisj : Disjoint R st.added)
    (hnone : ∀ x ∈ R, swapDecision M f st.sol st.weight x = none) :
    SwapInvariant M f (applyRejectSet st R) where
  sol_indep := hinv.sol_indep
  disjoint_sol_evicted := hinv.disjoint_sol_evicted
  sol_union_evicted := hinv.sol_union_evicted
  weight_nonneg := hinv.weight_nonneg
  evicted_weight_le := hinv.evicted_weight_le
  sub_sol_weight_le_f := hinv.sub_sol_weight_le_f
  f_added_le_weight := hinv.f_added_le_weight
  rejected_heavy_closure := by
    intro x hx hx_ind τ hτ h2τ
    dsimp only [applyRejectSet] at hx h2τ ⊢
    rw [Finset.mem_union] at hx
    rcases hx with hx_old | hxR
    · exact hinv.rejected_heavy_closure x hx_old hx_ind τ hτ h2τ
    · have hxU : x ∉ st.added := Finset.disjoint_left.mp hdisj hxR
      have hxI : x ∉ st.sol := fun h => hxU (hinv.sol_subset_added h)
      have hmg_le : marginalGain f st.added x ≤ marginalGain f st.sol x :=
        hf.marginalGain_anti hinv.sol_subset_added x
      have hpos : 0 < marginalGain f st.sol x := by linarith
      obtain ⟨hdep, hlt⟩ :=
        swapDecision_eq_none_spec hinv.sol_indep hxI hx_ind hpos (hnone x hxR)
      have hxE : x ∈ M.E := hx_ind.subset_ground (Set.mem_singleton x)
      have hxcl : x ∈ M.closure (st.sol : Set α) := by
        rw [hinv.sol_indep.mem_closure_iff']
        exact ⟨hxE, fun h => absurd h hdep⟩
      have hC := hinv.sol_indep.fundCircuit_isCircuit hxcl hxI
      have hΓ := (swapCandidates_eq_fundCircuit_inter hinv.sol_indep hxI hx_ind hdep).1
      have hmem_cl : x ∈ M.closure (M.fundCircuit x (st.sol : Set α) \ {x}) :=
        hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x (st.sol : Set α))
      refine M.closure_subset_closure ?_ hmem_cl
      intro e he
      rw [M.fundCircuit_sdiff_eq_inter hxI] at he
      have heΓ : e ∈ swapCandidates M st.sol x := by
        rw [← Finset.mem_coe, hΓ]; exact he
      have h2 := hlt e heΓ
      exact ⟨he.2, by linarith⟩

/-- `applySwapStep` preserves `SwapInvariant` whenever `u ∉ st.added`. -/
theorem swapInvariant_applySwapStep {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {st : SwapState α} (hinv : SwapInvariant M f st) {u : α} (hu : u ∉ st.added) :
    SwapInvariant M f (applySwapStep M f st u) := by
  have huI : u ∉ st.sol := fun h => hu (hinv.sol_subset_added h)
  have huK : u ∉ st.evicted := fun h => hu (hinv.evicted_subset_added h)
  cases hdec : swapDecision M f st.sol st.weight u with
  | none =>
    have heq : applySwapStep M f st u = applyRejectSet st {u} := by
      simp [applySwapStep, applyRejectSet, hdec]
    rw [heq]
    exact swapInvariant_applyRejectSet hf hinv (Finset.disjoint_singleton_left.mpr hu)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hdec)
  | some evict =>
    cases evict with
    | none =>
      obtain ⟨hpos, hind⟩ := swapDecision_eq_some_none_iff.mp hdec
      have hstep : applySwapStep M f st u =
          { sol := insert u st.sol
            weight := Function.update st.weight u (marginalGain f st.sol u)
            added := insert u st.added
            evicted := st.evicted
            rejected := st.rejected } := by
        simp [applySwapStep, hdec]
      rw [hstep]
      have hw_old : ∀ x ∈ st.added,
          Function.update st.weight u (marginalGain f st.sol u) x = st.weight x := by
        intro x hx
        exact Function.update_of_ne (fun h : x = u => hu (h ▸ hx)) _ _
      refine
        { sol_indep := by simpa using hind
          disjoint_sol_evicted := Finset.disjoint_insert_left.mpr ⟨huK, hinv.disjoint_sol_evicted⟩
          sol_union_evicted := by
            dsimp only
            rw [Finset.insert_union, hinv.sol_union_evicted]
          weight_nonneg := by
            intro x hx
            dsimp only at hx ⊢
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hxU
            · rw [Function.update_self]; exact le_of_lt hpos
            · rw [hw_old x hxU]; exact hinv.weight_nonneg x hxU
          evicted_weight_le := by
            dsimp only
            rw [Finset.sum_insert huI, Function.update_self]
            have hs1 : ∑ x ∈ st.evicted, Function.update st.weight u (marginalGain f st.sol u) x =
                ∑ x ∈ st.evicted, st.weight x :=
              Finset.sum_congr rfl fun x hx => hw_old x (hinv.evicted_subset_added hx)
            have hs2 : ∑ x ∈ st.sol, Function.update st.weight u (marginalGain f st.sol u) x =
                ∑ x ∈ st.sol, st.weight x :=
              Finset.sum_congr rfl fun x hx => hw_old x (hinv.sol_subset_added hx)
            rw [hs1, hs2]
            linarith [hinv.evicted_weight_le]
          sub_sol_weight_le_f := by
            intro S hS
            dsimp only at hS ⊢
            by_cases huS : u ∈ S
            · let S' := S.erase u
              have hS'sub : S' ⊆ st.sol := by
                intro x hx
                have h1 := hS (Finset.mem_of_mem_erase hx)
                rw [Finset.mem_insert] at h1
                exact h1.resolve_left (Finset.ne_of_mem_erase hx)
              have hsum : ∑ x ∈ S, Function.update st.weight u (marginalGain f st.sol u) x =
                  marginalGain f st.sol u + ∑ x ∈ S', st.weight x := by
                rw [← Finset.insert_erase huS, Finset.sum_insert (Finset.notMem_erase u S),
                  Function.update_self]
                congr 1
                exact Finset.sum_congr rfl fun x hx =>
                  hw_old x (hinv.sol_subset_added (hS'sub hx))
              rw [hsum]
              have hle_S' := hinv.sub_sol_weight_le_f S' hS'sub
              have hanti := hf.marginalGain_anti hS'sub u
              have hmg : marginalGain f S' u = f S - f S' := by
                simp [marginalGain, S', Finset.insert_erase huS]
              linarith
            · have hSsub : S ⊆ st.sol := by
                intro x hx
                have h1 := hS hx
                rw [Finset.mem_insert] at h1
                exact h1.resolve_left (fun h => huS (h ▸ hx))
              have hsum : ∑ x ∈ S, Function.update st.weight u (marginalGain f st.sol u) x =
                  ∑ x ∈ S, st.weight x :=
                Finset.sum_congr rfl fun x hx => hw_old x (hinv.sol_subset_added (hSsub hx))
              rw [hsum]
              exact hinv.sub_sol_weight_le_f S hSsub
          f_added_le_weight := by
            dsimp only
            rw [Finset.sum_insert hu, Function.update_self]
            have hsum : ∑ x ∈ st.added, Function.update st.weight u (marginalGain f st.sol u) x =
                ∑ x ∈ st.added, st.weight x :=
              Finset.sum_congr rfl fun x hx => hw_old x hx
            rw [hsum]
            have hanti := hf.marginalGain_anti hinv.sol_subset_added u
            simp only [marginalGain] at hanti ⊢
            linarith [hinv.f_added_le_weight]
          rejected_heavy_closure := by
            intro x hx hx_ind τ hτ h2τ
            dsimp only at hx h2τ ⊢
            have hanti := hf.marginalGain_anti (Finset.subset_insert u st.added) x
            have hcl := hinv.rejected_heavy_closure x hx hx_ind τ hτ (le_trans h2τ hanti)
            refine M.closure_subset_closure ?_ hcl
            intro e ⟨heI, hτe⟩
            refine ⟨by simp [heI], ?_⟩
            rw [hw_old e (hinv.sol_subset_added heI)]
            exact hτe }
    | some k =>
      obtain ⟨hpos, hdep, hkΓ, hmin, h2wk⟩ := swapDecision_eq_some_some_spec hdec
      obtain ⟨hkI, hind⟩ := (mem_swapCandidates_iff hdep).mp hkΓ
      have hku : k ≠ u := fun h => huI (h ▸ hkI)
      have hstep : applySwapStep M f st u =
          { sol := insert u (st.sol.erase k)
            weight := Function.update st.weight u (marginalGain f st.sol u)
            added := insert u st.added
            evicted := insert k st.evicted
            rejected := st.rejected } := by
        simp [applySwapStep, hdec]
      rw [hstep]
      have hw_old : ∀ x ∈ st.added,
          Function.update st.weight u (marginalGain f st.sol u) x = st.weight x := by
        intro x hx
        exact Function.update_of_ne (fun h : x = u => hu (h ▸ hx)) _ _
      have hk_not_K : k ∉ st.evicted := Finset.disjoint_left.mp hinv.disjoint_sol_evicted hkI
      have hwk_nonneg : 0 ≤ st.weight k := hinv.weight_nonneg k (hinv.sol_subset_added hkI)
      refine
        { sol_indep := by simpa using hind
          disjoint_sol_evicted := by
            dsimp only
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_erase] at hx1 hx2
            rcases hx1 with rfl | ⟨hxk, hxI⟩
            · rcases hx2 with h1 | hxK
              · exact hku h1.symm
              · exact huK hxK
            · rcases hx2 with rfl | hxK
              · exact hxk rfl
              · exact Finset.disjoint_left.mp hinv.disjoint_sol_evicted hxI hxK
          sol_union_evicted := by
            dsimp only
            ext x
            rw [← hinv.sol_union_evicted]
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hxk : x = k
            · subst hxk; tauto
            · tauto
          weight_nonneg := by
            intro x hx
            dsimp only at hx ⊢
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hxU
            · rw [Function.update_self]; exact le_of_lt hpos
            · rw [hw_old x hxU]; exact hinv.weight_nonneg x hxU
          evicted_weight_le := by
            dsimp only
            have hu_not_er : u ∉ st.sol.erase k := fun h => huI (Finset.mem_of_mem_erase h)
            rw [Finset.sum_insert hk_not_K, Finset.sum_insert hu_not_er, Function.update_self,
              hw_old k (hinv.sol_subset_added hkI)]
            have hsK : ∑ x ∈ st.evicted, Function.update st.weight u (marginalGain f st.sol u) x =
                ∑ x ∈ st.evicted, st.weight x :=
              Finset.sum_congr rfl fun x hx => hw_old x (hinv.evicted_subset_added hx)
            have hsI : ∑ x ∈ st.sol.erase k,
                  Function.update st.weight u (marginalGain f st.sol u) x =
                ∑ x ∈ st.sol.erase k, st.weight x :=
              Finset.sum_congr rfl fun x hx =>
                hw_old x (hinv.sol_subset_added (Finset.mem_of_mem_erase hx))
            have hsplitI : st.weight k + ∑ x ∈ st.sol.erase k, st.weight x =
                ∑ x ∈ st.sol, st.weight x :=
              Finset.add_sum_erase _ _ hkI
            rw [hsK, hsI]
            linarith [hinv.evicted_weight_le]
          sub_sol_weight_le_f := by
            intro S hS
            dsimp only at hS ⊢
            by_cases huS : u ∈ S
            · let S' := S.erase u
              have hS'sub : S' ⊆ st.sol := by
                intro x hx
                have h1 := hS (Finset.mem_of_mem_erase hx)
                rw [Finset.mem_insert] at h1
                exact Finset.mem_of_mem_erase (h1.resolve_left (Finset.ne_of_mem_erase hx))
              have hsum : ∑ x ∈ S, Function.update st.weight u (marginalGain f st.sol u) x =
                  marginalGain f st.sol u + ∑ x ∈ S', st.weight x := by
                rw [← Finset.insert_erase huS, Finset.sum_insert (Finset.notMem_erase u S),
                  Function.update_self]
                congr 1
                exact Finset.sum_congr rfl fun x hx =>
                  hw_old x (hinv.sol_subset_added (hS'sub hx))
              rw [hsum]
              have hle_S' := hinv.sub_sol_weight_le_f S' hS'sub
              have hanti := hf.marginalGain_anti hS'sub u
              have hmg : marginalGain f S' u = f S - f S' := by
                simp [marginalGain, S', Finset.insert_erase huS]
              linarith
            · have hSsub : S ⊆ st.sol := by
                intro x hx
                have h1 := hS hx
                rw [Finset.mem_insert] at h1
                exact Finset.mem_of_mem_erase (h1.resolve_left (fun h => huS (h ▸ hx)))
              have hsum : ∑ x ∈ S, Function.update st.weight u (marginalGain f st.sol u) x =
                  ∑ x ∈ S, st.weight x :=
                Finset.sum_congr rfl fun x hx => hw_old x (hinv.sol_subset_added (hSsub hx))
              rw [hsum]
              exact hinv.sub_sol_weight_le_f S hSsub
          f_added_le_weight := by
            dsimp only
            rw [Finset.sum_insert hu, Function.update_self]
            have hsum : ∑ x ∈ st.added, Function.update st.weight u (marginalGain f st.sol u) x =
                ∑ x ∈ st.added, st.weight x :=
              Finset.sum_congr rfl fun x hx => hw_old x hx
            rw [hsum]
            have hanti := hf.marginalGain_anti hinv.sol_subset_added u
            simp only [marginalGain] at hanti ⊢
            linarith [hinv.f_added_le_weight]
          rejected_heavy_closure := by
            intro x hx hx_ind τ hτ h2τ
            dsimp only at hx h2τ ⊢
            have hanti := hf.marginalGain_anti (Finset.subset_insert u st.added) x
            have hcl := hinv.rejected_heavy_closure x hx hx_ind τ hτ (le_trans h2τ hanti)
            have hmono := heavy_closure_mono_swap hinv.sol_indep huI hdep hkΓ hmin hwk_nonneg
              (by rw [Function.update_self]; exact h2wk)
              (fun e he => hw_old e (hinv.sol_subset_added he)) τ
            exact hmono hcl }

/-! ## Claim 4.3 (`cl:swapping`) and Claim 4.5 (`cl:f_vs_w`) -/

/-- **Claim 4.3** (`cl:swapping`, `main.tex:596-599`): For any state satisfying `SwapInvariant`,
the weight of evicted elements `K` is bounded by the weight of the current solution `I`. -/
theorem claim_swapping {M : Matroid α} {f : Finset α → ℝ} {st : SwapState α}
    (hinv : SwapInvariant M f st) :
    ∑ u ∈ st.evicted, st.weight u ≤ ∑ u ∈ st.sol, st.weight u :=
  hinv.evicted_weight_le

/-- **Claim 4.5 (i)** (`cl:f_vs_w`, `main.tex:624-629`): For any subset `S ⊆ st.sol` (in
particular `ALG_t = ALG_t^T ∩ X_t`), `f(S) ≥ w(S)`. -/
theorem claim_f_ge_weight {M : Matroid α} {f : Finset α → ℝ} {st : SwapState α}
    (hinv : SwapInvariant M f st) {S : Finset α} (hS : S ⊆ st.sol) :
    ∑ u ∈ S, st.weight u ≤ f S :=
  hinv.sub_sol_weight_le_f S hS

/-- Matroid-charging bound (`Badanidiyuru 2011` / `Chakrabarti–Kale 2015`, used in Appendix A
proof of `Claim 4.5 (ii)`, `main.tex:855`), proved directly under standard Lean axioms:
for any independent set `O ⊆ st.added ∪ st.rejected`, `∑ o ∈ O, f(o | U) ≤ 2 · w(I)`. -/
theorem sum_marginalGain_le_two_mul_weight {M : Matroid α} {f : Finset α → ℝ}
    (hf : IsNormMonoSubmod f) {st : SwapState α} (hinv : SwapInvariant M f st)
    {O : Finset α} (hO_ind : M.Indep (O : Set α)) (hO_proc : O ⊆ st.added ∪ st.rejected) :
    ∑ o ∈ O, marginalGain f st.added o ≤ 2 * ∑ e ∈ st.sol, st.weight e := by
  have hhalf : ∑ o ∈ O, (1 / 2 : ℝ) * marginalGain f st.added o ≤
      ∑ e ∈ st.sol, st.weight e := by
    apply sum_le_sum_of_card_filter_le O st.sol (fun o => (1 / 2 : ℝ) * marginalGain f st.added o)
      st.weight
    · intro o _
      exact mul_nonneg (by norm_num) (hf.marginalGain_nonneg st.added o)
    · intro e he
      exact hinv.weight_nonneg e (hinv.sol_subset_added he)
    · intro τ hτ
      let O_τ := O.filter (fun o => τ ≤ (1 / 2 : ℝ) * marginalGain f st.added o)
      let I_τ := st.sol.filter (fun e => τ ≤ st.weight e)
      have hOτ_ind : M.Indep (O_τ : Set α) :=
        hO_ind.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hOτ_cl : (O_τ : Set α) ⊆ M.closure (I_τ : Set α) := by
        intro o ho
        rw [Finset.mem_coe, Finset.mem_filter] at ho
        have h2τ : 2 * τ ≤ marginalGain f st.added o := by linarith [ho.2]
        have ho_not_U : o ∉ st.added := by
          intro hmem
          have h0 : marginalGain f st.added o = 0 := marginalGain_of_mem hmem
          linarith
        have ho_rej : o ∈ st.rejected := by
          have hmem := hO_proc ho.1
          rw [Finset.mem_union] at hmem
          exact hmem.resolve_left ho_not_U
        have ho_ind : M.Indep ({o} : Set α) :=
          hO_ind.subset (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr ho.1))
        have hcl := hinv.rejected_heavy_closure o ho_rej ho_ind τ hτ h2τ
        have heq_set : {e ∈ (st.sol : Set α) | τ ≤ st.weight e} = (I_τ : Set α) := by
          ext e; simp [I_τ]
        rwa [heq_set] at hcl
      have henc : (O_τ : Set α).encard ≤ (I_τ : Set α).encard := by
        calc
          (O_τ : Set α).encard = M.eRk (O_τ : Set α) := hOτ_ind.eRk_eq_encard.symm
          _ ≤ M.eRk (M.closure (I_τ : Set α)) := M.eRk_mono hOτ_cl
          _ = M.eRk (I_τ : Set α) := M.eRk_closure_eq _
          _ ≤ (I_τ : Set α).encard := M.eRk_le_encard _
      have henc_nat : ((O_τ.card : ℕ) : ℕ∞) ≤ ((I_τ.card : ℕ) : ℕ∞) := by
        simpa [Set.encard_coe_eq_coe_finsetCard] using henc
      exact Nat.cast_le.mp henc_nat
  rw [← Finset.mul_sum] at hhalf
  linarith

/-- **Claim 4.5 (ii)** (`cl:f_vs_w`, `main.tex:624-629`): For any independent set `O` contained in
the set of processed elements `st.added ∪ st.rejected`, `f(O) ≤ 4 · w(st.sol)`. -/
theorem claim_four_mul_weight_ge_f {M : Matroid α} {f : Finset α → ℝ}
    (hf : IsNormMonoSubmod f) {st : SwapState α} (hinv : SwapInvariant M f st)
    {O : Finset α} (hO_ind : M.Indep (O : Set α)) (hO_proc : O ⊆ st.added ∪ st.rejected) :
    f O ≤ 4 * ∑ e ∈ st.sol, st.weight e := by
  have hsub := hf.submodular.sub_le_sum_marginalGain_full_of_monotone hf.monotone st.added O
  have hfU := hinv.f_added_le_weight
  have hU_split : ∑ u ∈ st.added, st.weight u =
      ∑ u ∈ st.sol, st.weight u + ∑ u ∈ st.evicted, st.weight u := by
    rw [← hinv.sol_union_evicted, Finset.sum_union hinv.disjoint_sol_evicted]
  have hK := hinv.evicted_weight_le
  have hchg := sum_marginalGain_le_two_mul_weight hf hinv hO_ind hO_proc
  linarith

/-! ## Algorithm 1 (`Robust-Swap`) and Algorithm 2 (`Swap`) -/

/-- Stability of a single `applySwapStep`: changes `sol` by at most `2` elements. -/
theorem card_symmDiff_applySwapStep_le (M : Matroid α) (f : Finset α → ℝ)
    (st : SwapState α) (u : α) :
    ((applySwapStep M f st u).sol ∆ st.sol).card ≤ 2 := by
  unfold applySwapStep
  cases swapDecision M f st.sol st.weight u with
  | none => simp [symmDiff_self]
  | some evict =>
    cases evict with
    | none =>
      have hsub : insert u st.sol ∆ st.sol ⊆ {u} := by
        intro x hx; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | some k =>
      have hsub : insert u (st.sol.erase k) ∆ st.sol ⊆ {u, k} := by
        intro x hx
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton] at hx ⊢
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxk : x = k
          · exact Or.inr hxk
          · tauto
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))

/-- Recursive loop implementing **Algorithm 1 (`Robust-Swap`)** (`alg:robust`, `main.tex:535-553`):
filters `C` to accepted candidates `C_filt`, records `C \ C_filt` as rejected, and while
`|C_filt| ≥ thresh` (with `C_filt` nonempty) samples `u ∈ C_filt` with probability proportional to
`1 / f(u | I)`, updates `I` and `w(u)`, and recurses on `C_filt.erase u`. -/
noncomputable def robustSwapLoop (M : Matroid α) (f : Finset α → ℝ) (thresh : ℝ) :
    ℕ → SwapState α → Finset α → PMF (SwapState α × Finset α)
  | 0, st, C => PMF.pure (st, C)
  | fuel + 1, st, C =>
    let C_filt := C.filter (fun u => (swapDecision M f st.sol st.weight u).isSome)
    let st₁ := applyRejectSet st (C \ C_filt)
    @dite _ (C_filt.Nonempty ∧ thresh ≤ (C_filt.card : ℝ)) (Classical.propDecidable _)
      (fun h =>
        have hwpos : ∀ u ∈ C_filt, 0 < marginalGain f st.sol u := by
          intro u hu
          have hsome := (Finset.mem_filter.mp hu).2
          cases hdec : swapDecision M f st.sol st.weight u with
          | none => rw [hdec] at hsome; simp at hsome
          | some ev =>
            cases ev with
            | none => exact (swapDecision_eq_some_none_iff.mp hdec).1
            | some k => exact (swapDecision_eq_some_some_spec hdec).1
        (invWeightPMF C_filt (marginalGain f st.sol) h.1 hwpos).bind fun u =>
          robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u) (C_filt.erase u))
      (fun _ => PMF.pure (st₁, C_filt))

/-- **Algorithm 1 (`Robust-Swap`)** (`alg:robust`, `main.tex:535-553`) with stopping threshold
`thresh = d / ε`, launched with fuel `C.card + 1` so termination always occurs via the stopping
condition `|C_filt| < thresh`. -/
noncomputable def robustSwapPMF (M : Matroid α) (f : Finset α → ℝ) (thresh : ℝ)
    (st : SwapState α) (C : Finset α) : PMF (SwapState α × Finset α) :=
  robustSwapLoop M f thresh (C.card + 1) st C

theorem support_robustSwapLoop_finite (M : Matroid α) (f : Finset α → ℝ) (thresh : ℝ) :
    ∀ (fuel : ℕ) (st : SwapState α) (C : Finset α),
      (robustSwapLoop M f thresh fuel st C).support.Finite
  | 0, st, C => support_pure_finite _
  | fuel + 1, st, C => by
    classical
    unfold robustSwapLoop
    dsimp only
    split_ifs with h
    · exact support_bind_finite (support_invWeightPMF_finite h.1 _)
        (fun u _ => support_robustSwapLoop_finite M f thresh fuel _ _)
    · exact support_pure_finite _

theorem support_robustSwapPMF_finite (M : Matroid α) (f : Finset α → ℝ) (thresh : ℝ)
    (st : SwapState α) (C : Finset α) :
    (robustSwapPMF M f thresh st C).support.Finite :=
  support_robustSwapLoop_finite M f thresh (C.card + 1) st C

/-- Full structural postconditions on every outcome `(st', C_out)` in the support of
`robustSwapLoop` whenever `C.card < fuel`, `SwapInvariant M f st`, and `Disjoint C st.added`. -/
theorem robustSwapLoop_spec {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {thresh : ℝ} (hthresh : 0 < thresh) :
    ∀ (fuel : ℕ) (st : SwapState α) (C : Finset α),
      C.card < fuel → SwapInvariant M f st → Disjoint C st.added →
      ∀ p ∈ (robustSwapLoop M f thresh fuel st C).support,
        SwapInvariant M f p.1 ∧
        p.2 ⊆ C ∧
        (p.2.card : ℝ) < thresh ∧
        st.added ⊆ p.1.added ∧
        p.1.added \ st.added ⊆ C \ p.2 ∧
        st.rejected ⊆ p.1.rejected ∧
        C \ p.2 ⊆ p.1.added ∪ p.1.rejected ∧
        (∀ x ∈ st.added, p.1.weight x = st.weight x) ∧
        (p.1.sol ∆ st.sol).card ≤ 2 * (C \ p.2).card
  | 0, _, _, hfuel, _, _, _, _ => by omega
  | fuel + 1, st, C, hfuel, hinv, hdisj, p, hp => by
    classical
    unfold robustSwapLoop at hp
    dsimp only at hp
    set C_filt := C.filter (fun u => (swapDecision M f st.sol st.weight u).isSome)
    set st₁ := applyRejectSet st (C \ C_filt)
    have hCfilt_sub : C_filt ⊆ C := Finset.filter_subset _ _
    have hR_disj : Disjoint (C \ C_filt) st.added :=
      Disjoint.mono_left Finset.sdiff_subset hdisj
    have hR_none : ∀ x ∈ C \ C_filt, swapDecision M f st.sol st.weight x = none := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_contra hne
      have hsome : (swapDecision M f st.sol st.weight x).isSome = true :=
        Option.isSome_iff_ne_none.mpr hne
      exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, hsome⟩)
    have hinv₁ : SwapInvariant M f st₁ := swapInvariant_applyRejectSet hf hinv hR_disj hR_none
    split_ifs at hp with h
    · rw [PMF.mem_support_bind_iff] at hp
      obtain ⟨u, hu_supp, hp_rec⟩ := hp
      rw [support_invWeightPMF] at hu_supp
      have hu_filt : u ∈ C_filt := Finset.mem_coe.mp hu_supp
      have hu_C : u ∈ C := hCfilt_sub hu_filt
      have hu_not_added : u ∉ st₁.added := Finset.disjoint_left.mp hdisj hu_C
      have hu_some : (swapDecision M f st.sol st.weight u).isSome = true :=
        (Finset.mem_filter.mp hu_filt).2
      have hinv₂ : SwapInvariant M f (applySwapStep M f st₁ u) :=
        swapInvariant_applySwapStep hf hinv₁ hu_not_added
      have hcard_lt : (C_filt.erase u).card < fuel := by
        have h1 : (C_filt.erase u).card + 1 = C_filt.card := Finset.card_erase_add_one hu_filt
        have h2 : C_filt.card ≤ C.card := Finset.card_le_card hCfilt_sub
        omega
      have hst₂_added : (applySwapStep M f st₁ u).added = insert u st.added := by
        unfold applySwapStep
        have hsol_eq : st₁.sol = st.sol := rfl
        have hw_eq : st₁.weight = st.weight := rfl
        rw [hsol_eq, hw_eq]
        cases hdec : swapDecision M f st.sol st.weight u with
        | none => simp [hdec] at hu_some
        | some ev => cases ev <;> rfl
      have hst₂_rej : (applySwapStep M f st₁ u).rejected = st.rejected ∪ (C \ C_filt) := by
        unfold applySwapStep
        have hsol_eq : st₁.sol = st.sol := rfl
        have hw_eq : st₁.weight = st.weight := rfl
        rw [hsol_eq, hw_eq]
        cases hdec : swapDecision M f st.sol st.weight u with
        | none => simp [hdec] at hu_some
        | some ev => cases ev <;> rfl
      have hst₂_wt : ∀ x ∈ st.added, (applySwapStep M f st₁ u).weight x = st.weight x := by
        intro x hx
        unfold applySwapStep
        have hsol_eq : st₁.sol = st.sol := rfl
        have hw_eq : st₁.weight = st.weight := rfl
        rw [hsol_eq, hw_eq]
        cases hdec : swapDecision M f st.sol st.weight u with
        | none => simp [hdec] at hu_some
        | some ev =>
          cases ev <;> exact Function.update_of_ne (fun h : x = u => hu_not_added (h ▸ hx)) _ _
      have hdisj₂ : Disjoint (C_filt.erase u) (applySwapStep M f st₁ u).added := by
        rw [hst₂_added, Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase u C_filt,
          Disjoint.mono_left (Finset.Subset.trans (Finset.erase_subset _ _) hCfilt_sub) hdisj⟩
      obtain ⟨hinv', hp2_sub, hp2_lt, hadd_sub, hadd_sdiff, hrej_sub, hproc, hwt', hstab'⟩ :=
        robustSwapLoop_spec hf hthresh fuel (applySwapStep M f st₁ u) (C_filt.erase u)
          hcard_lt hinv₂ hdisj₂ p hp_rec
      have hp2_C : p.2 ⊆ C :=
        Finset.Subset.trans hp2_sub (Finset.Subset.trans (Finset.erase_subset _ _) hCfilt_sub)
      have hu_not_p2 : u ∉ p.2 := fun h => Finset.notMem_erase u C_filt (hp2_sub h)
      refine ⟨hinv', hp2_C, hp2_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.Subset.trans (by rw [hst₂_added]; exact Finset.subset_insert _ _) hadd_sub
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        by_cases hxu : x = u
        · subst hxu; exact ⟨hu_C, hu_not_p2⟩
        · have hx2 : x ∈ p.1.added \ (applySwapStep M f st₁ u).added := by
            rw [Finset.mem_sdiff, hst₂_added, Finset.mem_insert]
            exact ⟨hx.1, fun h => h.elim hxu hx.2⟩
          have hx3 := hadd_sdiff hx2
          rw [Finset.mem_sdiff] at hx3
          exact ⟨hCfilt_sub (Finset.mem_of_mem_erase hx3.1), hx3.2⟩
      · exact Finset.Subset.trans (by rw [hst₂_rej]; exact Finset.subset_union_left) hrej_sub
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        by_cases hxu : x = u
        · subst hxu
          exact Finset.mem_union_left _
            (hadd_sub (by rw [hst₂_added]; exact Finset.mem_insert_self _ _))
        · by_cases hxf : x ∈ C_filt
          · exact hproc (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxu, hxf⟩, hx.2⟩)
          · have hx_r : x ∈ (applySwapStep M f st₁ u).rejected := by
              rw [hst₂_rej]
              exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hxf⟩)
            exact Finset.mem_union_right _ (hrej_sub hx_r)
      · intro x hx
        rw [hwt' x (by rw [hst₂_added]; exact Finset.mem_insert_of_mem hx), hst₂_wt x hx]
      · have hstep_card := card_symmDiff_applySwapStep_le M f st₁ u
        have htri := card_symmDiff_triangle p.1.sol (applySwapStep M f st₁ u).sol st.sol
        have hsub_sdiff : insert u (C_filt.erase u \ p.2) ⊆ C \ p.2 := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx'
          · exact Finset.mem_sdiff.mpr ⟨hu_C, hu_not_p2⟩
          · rw [Finset.mem_sdiff] at hx' ⊢
            exact ⟨hCfilt_sub (Finset.mem_of_mem_erase hx'.1), hx'.2⟩
        have hu_not_er_sd : u ∉ C_filt.erase u \ p.2 :=
          fun h => Finset.notMem_erase u C_filt (Finset.mem_sdiff.mp h).1
        have hcard_le : (C_filt.erase u \ p.2).card + 1 ≤ (C \ p.2).card := by
          have := Finset.card_le_card hsub_sdiff
          rw [Finset.card_insert_of_notMem hu_not_er_sd] at this
          exact this
        have hst1_sol : st₁.sol = st.sol := rfl
        rw [hst1_sol] at hstep_card
        omega
    · rw [PMF.mem_support_pure_iff] at hp
      subst hp
      have hlt_thresh : (C_filt.card : ℝ) < thresh := by
        by_contra hge
        have hge' : thresh ≤ (C_filt.card : ℝ) := le_of_not_gt hge
        have hne : C_filt.Nonempty := Finset.card_pos.mp (by
          have : (0 : ℝ) < (C_filt.card : ℝ) := lt_of_lt_of_le hthresh hge'
          exact_mod_cast this)
        exact h ⟨hne, hge'⟩
      refine ⟨hinv₁, hCfilt_sub, hlt_thresh, Finset.Subset.refl _,
        by intro x hx; simp [st₁, applyRejectSet] at hx,
        Finset.subset_union_left, ?_, fun _ _ => rfl, by simp [st₁, applyRejectSet]⟩
      intro x hx
      exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)

/-- Full structural specification of `robustSwapPMF` (`Algorithm 1`, `alg:robust`). -/
theorem robustSwapPMF_spec {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {thresh : ℝ} (hthresh : 0 < thresh) {st : SwapState α} {C : Finset α}
    (hinv : SwapInvariant M f st) (hdisj : Disjoint C st.added)
    {p : SwapState α × Finset α} (hp : p ∈ (robustSwapPMF M f thresh st C).support) :
    SwapInvariant M f p.1 ∧
    p.2 ⊆ C ∧
    (p.2.card : ℝ) < thresh ∧
    st.added ⊆ p.1.added ∧
    p.1.added \ st.added ⊆ C \ p.2 ∧
    st.rejected ⊆ p.1.rejected ∧
    C \ p.2 ⊆ p.1.added ∪ p.1.rejected ∧
    (∀ x ∈ st.added, p.1.weight x = st.weight x) ∧
    (p.1.sol ∆ st.sol).card ≤ 2 * (C \ p.2).card :=
  robustSwapLoop_spec hf hthresh (C.card + 1) st C (Nat.lt_succ_self _) hinv hdisj p hp

/-- **Claim 4.7 (Stability of `Robust-Swap`)** (`cl:stability`, `main.tex:645-648`): every output
solution of `Robust-Swap` on initial state `st` and candidate set `C` is `2|C|`-consistent with
respect to `st.sol`. -/
theorem claim_stability_robustSwap {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {thresh : ℝ} (hthresh : 0 < thresh) {st : SwapState α} {C : Finset α}
    (hinv : SwapInvariant M f st) (hdisj : Disjoint C st.added)
    {p : SwapState α × Finset α} (hp : p ∈ (robustSwapPMF M f thresh st C).support) :
    (p.1.sol ∆ st.sol).card ≤ 2 * C.card := by
  have hspec := robustSwapPMF_spec hf hthresh hinv hdisj hp
  exact le_trans hspec.2.2.2.2.2.2.2.2
    (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.sdiff_subset))

/-- Inductive deletion-robustness expectation inequality for `robustSwapLoop`:
for any deterministic deletion set `D` with `|D| ≤ ε * thresh`, the expected surviving weight of
elements newly added during `robustSwapLoop` is at least `(1 - ε)` times their expected total
weight. -/
theorem robustSwapLoop_deletion_robust {M : Matroid α} {f : Finset α → ℝ}
    (hf : IsNormMonoSubmod f) {thresh ε : ℝ} (hthresh : 0 < thresh) (hε : 0 ≤ ε)
    (D : Finset α) (hD : (D.card : ℝ) ≤ ε * thresh) :
    ∀ (fuel : ℕ) (st : SwapState α) (C : Finset α),
      C.card < fuel → SwapInvariant M f st → Disjoint C st.added →
      (1 - ε) * expectedVal (robustSwapLoop M f thresh fuel st C)
          (fun p => ∑ u ∈ p.1.added \ st.added, p.1.weight u) ≤
        expectedVal (robustSwapLoop M f thresh fuel st C)
          (fun p => ∑ u ∈ (p.1.added \ st.added) \ D, p.1.weight u)
  | 0, _, _, hfuel, _, _ => by omega
  | fuel + 1, st, C, hfuel, hinv, hdisj => by
    classical
    unfold robustSwapLoop
    dsimp only
    set C_filt := C.filter (fun u => (swapDecision M f st.sol st.weight u).isSome)
    set st₁ := applyRejectSet st (C \ C_filt)
    have hCfilt_sub : C_filt ⊆ C := Finset.filter_subset _ _
    have hR_disj : Disjoint (C \ C_filt) st.added := Disjoint.mono_left Finset.sdiff_subset hdisj
    have hR_none : ∀ x ∈ C \ C_filt, swapDecision M f st.sol st.weight x = none := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_contra hne
      exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, Option.isSome_iff_ne_none.mpr hne⟩)
    have hinv₁ : SwapInvariant M f st₁ := swapInvariant_applyRejectSet hf hinv hR_disj hR_none
    split_ifs with h
    · have hwpos : ∀ u ∈ C_filt, 0 < marginalGain f st.sol u := by
        intro u hu
        have hsome := (Finset.mem_filter.mp hu).2
        cases hdec : swapDecision M f st.sol st.weight u with
        | none => rw [hdec] at hsome; simp at hsome
        | some ev =>
          cases ev with
          | none => exact (swapDecision_eq_some_none_iff.mp hdec).1
          | some k => exact (swapDecision_eq_some_some_spec hdec).1
      set μ := invWeightPMF C_filt (marginalGain f st.sol) h.1 hwpos
      have hμ_fin : μ.support.Finite := support_invWeightPMF_finite h.1 hwpos
      have hk_fin : ∀ u ∈ μ.support,
          (robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u)
            (C_filt.erase u)).support.Finite :=
        fun u _ => support_robustSwapLoop_finite M f thresh fuel _ _
      rw [expectedVal_bind hμ_fin hk_fin, expectedVal_bind hμ_fin hk_fin]
      -- For each `u ∈ C_filt`, split `p.1.added \ st.added = insert u (p.1.added \ st₂.added)`.
      have hsplit_tot : ∀ u ∈ μ.support,
          expectedVal (robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u) (C_filt.erase u))
            (fun p => ∑ x ∈ p.1.added \ st.added, p.1.weight x) =
          marginalGain f st.sol u +
            expectedVal (robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u) (C_filt.erase u))
              (fun p => ∑ x ∈ p.1.added \ (applySwapStep M f st₁ u).added, p.1.weight x) := by
        intro u hu_supp
        rw [support_invWeightPMF] at hu_supp
        have hu_filt : u ∈ C_filt := Finset.mem_coe.mp hu_supp
        have hu_C : u ∈ C := hCfilt_sub hu_filt
        have hu_not_added : u ∉ st.added := Finset.disjoint_left.mp hdisj hu_C
        have hu_some : (swapDecision M f st.sol st.weight u).isSome = true :=
          (Finset.mem_filter.mp hu_filt).2
        have hst₂_added : (applySwapStep M f st₁ u).added = insert u st.added := by
          unfold applySwapStep
          have hsol_eq : st₁.sol = st.sol := rfl
          have hw_eq : st₁.weight = st.weight := rfl
          rw [hsol_eq, hw_eq]
          cases hdec : swapDecision M f st.sol st.weight u with
          | none => rw [hdec] at hu_some; simp at hu_some
          | some ev => cases ev <;> rfl
        have hst₂_wt_u : (applySwapStep M f st₁ u).weight u = marginalGain f st.sol u := by
          unfold applySwapStep
          have hsol_eq : st₁.sol = st.sol := rfl
          have hw_eq : st₁.weight = st.weight := rfl
          rw [hsol_eq, hw_eq]
          cases hdec : swapDecision M f st.sol st.weight u with
          | none => rw [hdec] at hu_some; simp at hu_some
          | some ev => cases ev <;> simp [Function.update_self]
        have hinv₂ := swapInvariant_applySwapStep hf hinv₁ hu_not_added
        have hcard_lt : (C_filt.erase u).card < fuel := by
          have := Finset.card_erase_add_one hu_filt
          have := Finset.card_le_card hCfilt_sub
          omega
        have hdisj₂ : Disjoint (C_filt.erase u) (applySwapStep M f st₁ u).added := by
          rw [hst₂_added, Finset.disjoint_insert_right]
          exact ⟨Finset.notMem_erase u C_filt,
            Disjoint.mono_left (Finset.Subset.trans (Finset.erase_subset _ _) hCfilt_sub) hdisj⟩
        have hfin_rec := support_robustSwapLoop_finite M f thresh fuel (applySwapStep M f st₁ u)
          (C_filt.erase u)
        rw [← expectedVal_const hfin_rec (marginalGain f st.sol u), ← expectedVal_add hfin_rec]
        apply expectedVal_congr hfin_rec
        intro p hp
        have hspec := robustSwapLoop_spec hf hthresh fuel _ _ hcard_lt hinv₂ hdisj₂ p hp
        have hwt_u : p.1.weight u = marginalGain f st.sol u := by
          rw [hspec.2.2.2.2.2.2.2.1 u (by rw [hst₂_added]; exact Finset.mem_insert_self _ _),
            hst₂_wt_u]
        have heq_set : p.1.added \ st.added =
            insert u (p.1.added \ (applySwapStep M f st₁ u).added) := by
          ext x
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_sdiff, hst₂_added, Finset.mem_insert]
          have hu_in_p : u ∈ p.1.added :=
            hspec.2.2.2.1 (by rw [hst₂_added]; exact Finset.mem_insert_self _ _)
          by_cases hxu : x = u
          · subst hxu; simp [hu_in_p, hu_not_added]
          · simp [hxu]
        have hu_not_sdiff : u ∉ p.1.added \ (applySwapStep M f st₁ u).added := by
          rw [Finset.mem_sdiff, hst₂_added]
          simp
        rw [heq_set, Finset.sum_insert hu_not_sdiff, hwt_u]
      have hsplit_surv : ∀ u ∈ μ.support,
          expectedVal (robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u) (C_filt.erase u))
            (fun p => ∑ x ∈ (p.1.added \ st.added) \ D, p.1.weight x) =
          (if u ∉ D then marginalGain f st.sol u else 0) +
            expectedVal (robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u) (C_filt.erase u))
              (fun p => ∑ x ∈ (p.1.added \ (applySwapStep M f st₁ u).added) \ D, p.1.weight x) := by
        intro u hu_supp
        rw [support_invWeightPMF] at hu_supp
        have hu_filt : u ∈ C_filt := Finset.mem_coe.mp hu_supp
        have hu_C : u ∈ C := hCfilt_sub hu_filt
        have hu_not_added : u ∉ st.added := Finset.disjoint_left.mp hdisj hu_C
        have hu_some : (swapDecision M f st.sol st.weight u).isSome = true :=
          (Finset.mem_filter.mp hu_filt).2
        have hst₂_added : (applySwapStep M f st₁ u).added = insert u st.added := by
          unfold applySwapStep
          have hsol_eq : st₁.sol = st.sol := rfl
          have hw_eq : st₁.weight = st.weight := rfl
          rw [hsol_eq, hw_eq]
          cases hdec : swapDecision M f st.sol st.weight u with
          | none => rw [hdec] at hu_some; simp at hu_some
          | some ev => cases ev <;> rfl
        have hst₂_wt_u : (applySwapStep M f st₁ u).weight u = marginalGain f st.sol u := by
          unfold applySwapStep
          have hsol_eq : st₁.sol = st.sol := rfl
          have hw_eq : st₁.weight = st.weight := rfl
          rw [hsol_eq, hw_eq]
          cases hdec : swapDecision M f st.sol st.weight u with
          | none => rw [hdec] at hu_some; simp at hu_some
          | some ev => cases ev <;> simp [Function.update_self]
        have hinv₂ := swapInvariant_applySwapStep hf hinv₁ hu_not_added
        have hcard_lt : (C_filt.erase u).card < fuel := by
          have := Finset.card_erase_add_one hu_filt
          have := Finset.card_le_card hCfilt_sub
          omega
        have hdisj₂ : Disjoint (C_filt.erase u) (applySwapStep M f st₁ u).added := by
          rw [hst₂_added, Finset.disjoint_insert_right]
          exact ⟨Finset.notMem_erase u C_filt,
            Disjoint.mono_left (Finset.Subset.trans (Finset.erase_subset _ _) hCfilt_sub) hdisj⟩
        have hfin_rec := support_robustSwapLoop_finite M f thresh fuel (applySwapStep M f st₁ u)
          (C_filt.erase u)
        rw [← expectedVal_const hfin_rec (if u ∉ D then marginalGain f st.sol u else 0),
          ← expectedVal_add hfin_rec]
        apply expectedVal_congr hfin_rec
        intro p hp
        have hspec := robustSwapLoop_spec hf hthresh fuel _ _ hcard_lt hinv₂ hdisj₂ p hp
        have hwt_u : p.1.weight u = marginalGain f st.sol u := by
          rw [hspec.2.2.2.2.2.2.2.1 u (by rw [hst₂_added]; exact Finset.mem_insert_self _ _),
            hst₂_wt_u]
        have hu_in_p : u ∈ p.1.added :=
          hspec.2.2.2.1 (by rw [hst₂_added]; exact Finset.mem_insert_self _ _)
        by_cases huD : u ∈ D
        · simp only [huD, not_true_eq_false, ↓reduceIte, zero_add]
          have heq_set : (p.1.added \ st.added) \ D =
              (p.1.added \ (applySwapStep M f st₁ u).added) \ D := by
            ext x
            simp only [Finset.mem_sdiff, hst₂_added, Finset.mem_insert]
            by_cases hxu : x = u
            · subst hxu; simp [huD]
            · simp [hxu]
          rw [heq_set]
        · simp only [huD, not_false_eq_true, ↓reduceIte]
          have heq_set : (p.1.added \ st.added) \ D =
              insert u ((p.1.added \ (applySwapStep M f st₁ u).added) \ D) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, hst₂_added]
            by_cases hxu : x = u
            · subst hxu; simp [hu_in_p, hu_not_added, huD]
            · simp [hxu]
          have hu_not_sdiff : u ∉ (p.1.added \ (applySwapStep M f st₁ u).added) \ D := by
            simp [hst₂_added]
          rw [heq_set, Finset.sum_insert hu_not_sdiff, hwt_u]
      rw [expectedVal_congr hμ_fin hsplit_tot, expectedVal_congr hμ_fin hsplit_surv,
        expectedVal_add hμ_fin, expectedVal_add hμ_fin, mul_add]
      have hD_Cfilt : (D.card : ℝ) ≤ ε * (C_filt.card : ℝ) :=
        le_trans hD (mul_le_mul_of_nonneg_left h.2 hε)
      have hfirst : (1 - ε) * expectedVal μ (marginalGain f st.sol) ≤
          expectedVal μ (fun u => if u ∉ D then marginalGain f st.sol u else 0) :=
        expectedVal_invWeightPMF_notMem_ge h.1 hwpos D hD_Cfilt
      have hsecond :
          (1 - ε) * expectedVal μ (fun u =>
            expectedVal (robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u) (C_filt.erase u))
              (fun p => ∑ x ∈ p.1.added \ (applySwapStep M f st₁ u).added, p.1.weight x)) ≤
          expectedVal μ (fun u =>
            expectedVal (robustSwapLoop M f thresh fuel (applySwapStep M f st₁ u) (C_filt.erase u))
              (fun p =>
                ∑ x ∈ (p.1.added \ (applySwapStep M f st₁ u).added) \ D, p.1.weight x)) := by
        rw [← expectedVal_const_mul hμ_fin]
        apply expectedVal_mono hμ_fin
        intro u hu_supp
        rw [support_invWeightPMF] at hu_supp
        have hu_filt : u ∈ C_filt := Finset.mem_coe.mp hu_supp
        have hu_C : u ∈ C := hCfilt_sub hu_filt
        have hu_not_added : u ∉ st.added := Finset.disjoint_left.mp hdisj hu_C
        have hu_some : (swapDecision M f st.sol st.weight u).isSome = true :=
          (Finset.mem_filter.mp hu_filt).2
        have hst₂_added : (applySwapStep M f st₁ u).added = insert u st.added := by
          unfold applySwapStep
          have hsol_eq : st₁.sol = st.sol := rfl
          have hw_eq : st₁.weight = st.weight := rfl
          rw [hsol_eq, hw_eq]
          cases hdec : swapDecision M f st.sol st.weight u with
          | none => rw [hdec] at hu_some; simp at hu_some
          | some ev => cases ev <;> rfl
        have hinv₂ := swapInvariant_applySwapStep hf hinv₁ hu_not_added
        have hcard_lt : (C_filt.erase u).card < fuel := by
          have := Finset.card_erase_add_one hu_filt
          have := Finset.card_le_card hCfilt_sub
          omega
        have hdisj₂ : Disjoint (C_filt.erase u) (applySwapStep M f st₁ u).added := by
          rw [hst₂_added, Finset.disjoint_insert_right]
          exact ⟨Finset.notMem_erase u C_filt,
            Disjoint.mono_left (Finset.Subset.trans (Finset.erase_subset _ _) hCfilt_sub) hdisj⟩
        exact robustSwapLoop_deletion_robust hf hthresh hε D hD fuel
          (applySwapStep M f st₁ u) (C_filt.erase u) hcard_lt hinv₂ hdisj₂
      linarith
    · simp [st₁, applyRejectSet]

/-- Single-level deletion-robustness expectation inequality for `robustSwapPMF`. -/
theorem robustSwapPMF_deletion_robust {M : Matroid α} {f : Finset α → ℝ}
    (hf : IsNormMonoSubmod f) {thresh ε : ℝ} (hthresh : 0 < thresh) (hε : 0 ≤ ε)
    (D : Finset α) (hD : (D.card : ℝ) ≤ ε * thresh)
    (st : SwapState α) (C : Finset α)
    (hinv : SwapInvariant M f st) (hdisj : Disjoint C st.added) :
    (1 - ε) * expectedVal (robustSwapPMF M f thresh st C)
        (fun p => ∑ u ∈ p.1.added \ st.added, p.1.weight u) ≤
      expectedVal (robustSwapPMF M f thresh st C)
        (fun p => ∑ u ∈ (p.1.added \ st.added) \ D, p.1.weight u) :=
  robustSwapLoop_deletion_robust hf hthresh hε D hD (C.card + 1) st C (Nat.lt_succ_self _)
    hinv hdisj

/-- Deterministic fold implementing **Algorithm 2 (`Swap`)** (`alg:non-robust`, `main.tex:557-571`)
over a list `L` of candidates. -/
noncomputable def nonRobustSwapList (M : Matroid α) (f : Finset α → ℝ) :
    SwapState α → List α → SwapState α
  | st, [] => st
  | st, u :: us => nonRobustSwapList M f (applySwapStep M f st u) us

/-- **Algorithm 2 (`Swap`)** (`alg:non-robust`, `main.tex:557-571`) processing every element of a
candidate finset `C` in an arbitrary nodup ordering. -/
noncomputable def nonRobustSwap (M : Matroid α) (f : Finset α → ℝ)
    (st : SwapState α) (C : Finset α) : SwapState α :=
  nonRobustSwapList M f st C.toList

/-- Full specification of `nonRobustSwapList` for a nodup list disjoint from `st.added`. -/
theorem nonRobustSwapList_spec {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f) :
    ∀ (L : List α) (st : SwapState α),
      L.Nodup → SwapInvariant M f st → Disjoint L.toFinset st.added →
      let st' := nonRobustSwapList M f st L
      SwapInvariant M f st' ∧
      st.added ⊆ st'.added ∧
      st'.added \ st.added ⊆ L.toFinset ∧
      st.rejected ⊆ st'.rejected ∧
      L.toFinset ⊆ st'.added ∪ st'.rejected ∧
      (∀ x ∈ st.added, st'.weight x = st.weight x) ∧
      (st'.sol ∆ st.sol).card ≤ 2 * L.length
  | [], st, _, hinv, _ =>
    ⟨hinv, Finset.Subset.refl _, by simp [nonRobustSwapList], Finset.Subset.refl _,
      by simp [nonRobustSwapList], fun _ _ => rfl, by simp [nonRobustSwapList, symmDiff_self]⟩
  | u :: us, st, hnodup, hinv, hdisj => by
    rw [List.nodup_cons] at hnodup
    have hu_not_added : u ∉ st.added :=
      Finset.disjoint_left.mp hdisj (by simp)
    have hinv₁ := swapInvariant_applySwapStep hf hinv hu_not_added
    have hst₁_added_sub : st.added ⊆ (applySwapStep M f st u).added := by
      unfold applySwapStep
      cases swapDecision M f st.sol st.weight u with
      | none => exact Finset.Subset.refl _
      | some ev => cases ev <;> exact Finset.subset_insert _ _
    have hst₁_added_in : (applySwapStep M f st u).added ⊆ insert u st.added := by
      unfold applySwapStep
      cases swapDecision M f st.sol st.weight u with
      | none => exact Finset.subset_insert _ _
      | some ev => cases ev <;> exact Finset.Subset.refl _
    have hst₁_rej_sub : st.rejected ⊆ (applySwapStep M f st u).rejected := by
      unfold applySwapStep
      cases swapDecision M f st.sol st.weight u with
      | none => exact Finset.subset_insert _ _
      | some ev => cases ev <;> exact Finset.Subset.refl _
    have hu_proc₁ : u ∈ (applySwapStep M f st u).added ∪ (applySwapStep M f st u).rejected := by
      unfold applySwapStep
      cases swapDecision M f st.sol st.weight u with
      | none => exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      | some ev => cases ev <;> exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hst₁_wt : ∀ x ∈ st.added, (applySwapStep M f st u).weight x = st.weight x := by
      intro x hx
      unfold applySwapStep
      cases swapDecision M f st.sol st.weight u with
      | none => rfl
      | some ev =>
        cases ev <;> exact Function.update_of_ne (fun h : x = u => hu_not_added (h ▸ hx)) _ _
    have hdisj₁ : Disjoint us.toFinset (applySwapStep M f st u).added := by
      apply Disjoint.mono_right hst₁_added_in
      rw [Finset.disjoint_insert_right]
      exact ⟨by simpa using hnodup.1,
        Disjoint.mono_left (by intro x hx; simp [List.mem_toFinset.mp hx]) hdisj⟩
    obtain ⟨hinv', hadd', hadd_sd', hrej', hproc', hwt', hstab'⟩ :=
      nonRobustSwapList_spec hf us (applySwapStep M f st u) hnodup.2 hinv₁ hdisj₁
    refine ⟨hinv', Finset.Subset.trans hst₁_added_sub hadd', ?_,
      Finset.Subset.trans hst₁_rej_sub hrej', ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hxu : x = u
      · subst hxu; simp
      · have hx1 : x ∉ (applySwapStep M f st u).added := fun h =>
          (Finset.mem_insert.mp (hst₁_added_in h)).elim hxu hx.2
        have hx2 := hadd_sd' (Finset.mem_sdiff.mpr ⟨hx.1, hx1⟩)
        rw [List.toFinset_cons]
        exact Finset.mem_insert_of_mem hx2
    · intro x hx
      rw [List.toFinset_cons, Finset.mem_insert] at hx
      rcases hx with rfl | hxus
      · rw [Finset.mem_union] at hu_proc₁ ⊢
        exact hu_proc₁.elim (fun h => Or.inl (hadd' h)) (fun h => Or.inr (hrej' h))
      · exact hproc' hxus
    · intro x hx
      simp only [nonRobustSwapList]
      rw [hwt' x (hst₁_added_sub hx), hst₁_wt x hx]
    · have htri := card_symmDiff_triangle (nonRobustSwapList M f (applySwapStep M f st u) us).sol
        (applySwapStep M f st u).sol st.sol
      have hstep := card_symmDiff_applySwapStep_le M f st u
      simp only [nonRobustSwapList, List.length_cons]
      omega

/-- Full specification of `nonRobustSwap` (`Algorithm 2`, `alg:non-robust`). -/
theorem nonRobustSwap_spec {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {st : SwapState α} {C : Finset α}
    (hinv : SwapInvariant M f st) (hdisj : Disjoint C st.added) :
    let st' := nonRobustSwap M f st C
    SwapInvariant M f st' ∧
    st.added ⊆ st'.added ∧
    st'.added \ st.added ⊆ C ∧
    st.rejected ⊆ st'.rejected ∧
    C ⊆ st'.added ∪ st'.rejected ∧
    (∀ x ∈ st.added, st'.weight x = st.weight x) ∧
    (st'.sol ∆ st.sol).card ≤ 2 * C.card := by
  have hnodup : C.toList.Nodup := C.nodup_toList
  have hto : C.toList.toFinset = C := by ext x; simp
  have hlen : C.toList.length = C.card := Finset.length_toList C
  have hspec := nonRobustSwapList_spec hf C.toList st hnodup hinv (by rwa [hto])
  simpa [nonRobustSwap, hto, hlen] using hspec

/-- **Claim 4.7 (Stability of `Swap`)** (`cl:stability`, `main.tex:645-648`): the output solution
of `Swap` on initial state `st` and candidate set `C` is `2|C|`-consistent with respect to
`st.sol`. -/
theorem claim_stability_nonRobustSwap {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {st : SwapState α} {C : Finset α}
    (hinv : SwapInvariant M f st) (hdisj : Disjoint C st.added) :
    ((nonRobustSwap M f st C).sol ∆ st.sol).card ≤ 2 * C.card :=
  (nonRobustSwap_spec hf hinv hdisj).2.2.2.2.2.2

end SwapDefinitions

end Papers.arxiv_2606_04946

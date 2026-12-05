module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2601_04626.RDVAlgorithm
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cost Contracts, Theorem `thm:main` ($O(n \log n)$), Overmars Corollary, and Section 5

This module turns the operation counts of `RDVAlgorithm` into `Cslib.DataStructure` `CostHoare`
contracts, `CostHoare.link` refinements, and `Asymptotics.IsBigO` runtime theorems for
Biedl and Gokhale (`arXiv:2601.04626`, `main.tex:729-737, 880-886`):

- **`costHoare_rdvDomSetClient` & `costHoare_link_rdvDomSetClient`**: parametric `CostHoare`
  correctness and operation-cost bounds for Algorithm 1 (`rdvDomSetClient`), directly and linked
  through any lower module implementation `M : Module (rdvAlgoSpec n) E`.
- **`thm_main` & `thm_main_from_any_rdvRep`** (`domsetruntime`, `main.tex:729-732`): $O(n \log n)$
  minimum dominating set for any $n$-vertex RDV graph with an $O(n)$-sized RDV representation
  under $O(\log n)$ priority search tree (McCreight) and dynamic orthogonal ray-shooting
  (Giyora–Kaplan) charges.
- **`cor_overmars_n_log_sq_n`** (`main.tex:736`): $O(n \log^2 n)$ corollary using Overmars's
  simpler $O(\log^2 n)$ ray-shooting data structure.
- **`thm_maxIndepSet_n_log_n`** (Section 5, `main.tex:880-886`): $O(n \log n)$ maximum
  independent set in RDV graphs using Operation B alone (`rdvIndepSetClient`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

open Cslib.DataStructure

private local instance instHasStepFnRdvAlgoSpecCost (n : ℕ) :
    (rdvAlgoSpec n).HasStepFn (rdvAlgoStepFn n) :=
  instHasStepFnProduct _ _

/-! ### 1. `CostHoare`, `CostHoare.link`, Theorem `thm:main`, and Overmars Corollary -/

section MainCost

/-- Concrete operation-level budget of Algorithm 1 when PST ops cost at most `cP`, `S_H` ops at
most `cH`, `S_V` ops at most `cV`, and domination-array ops `1`. -/
@[expose]
def rdvBudget (cP cH cV n : ℕ) : ℕ :=
  n * (3 * cP + 3 * cH + 3 * cV + max cH cV + 2)

/-- **Lemma `opAlemma` (`main.tex:522-551`)**: Operation A performs at most `3 * n` total priority
search tree operations across all `n` iterations (`≤ 3` amortized PST operations per iteration,
hence amortized $O(\log n)$ time per iteration with McCreight's PST). -/
theorem lem_opA {V W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    (R : RDVRep G W) (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice)
    {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (botSorted : List (Fin n)) (hperm : botSorted.Perm (List.finRange n))
    (hpw : botSorted.Pairwise (fun a b =>
      (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax)) :
    let hSeg := fun i => horizSeg R O (order i)
    let vSeg := fun i => vertSeg R O (order i)
    let os := (rdvAlgoSpec n).clientHistory (rdvInit n) (rdvDomSetClient hSeg vSeg botSorted)
    os.countP (fun o =>
      match rdvOpKind o with
      | .pstInsert | .pstDelete | .pstRangeMax => true
      | _ => false) ≤ 3 * n := by
  classical
  let rate : RdvOpKind → ℕ
    | .pstInsert | .pstDelete | .pstRangeMax => 1
    | _ => 0
  have h := (rdvDomSetClient_correct_and_rate R O hnice hord botSorted hperm hpw rate).2.2
  have hcount : ∀ l : List (rdvAlgoSpec n).Op,
      l.countP (fun o =>
        match rdvOpKind o with
        | .pstInsert | .pstDelete | .pstRangeMax => true
        | _ => false) = (l.map fun o => rate (rdvOpKind o)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons o os ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
      cases rdvOpKind o <;> simp [rate] <;> omega
  dsimp only [StateTransitionSpec.clientHistory] at h ⊢
  rcases hrun : (rdvAlgoSpec n).runClient (rdvInit n)
      (rdvDomSetClient (fun i => horizSeg R O (order i)) (fun i => vertSeg R O (order i))
        botSorted) with ⟨_, _, os⟩
  rw [hrun] at h
  dsimp only at h ⊢
  refine (le_of_eq (hcount os)).trans (h.trans (le_of_eq ?_))
  rw [rdvRateBound_eq]
  simp only [rate, max_self]
  ring

/-- **Lemma `opBlemma` (`main.tex:583-656`)**: Operation B performs at most `7 * n` total dynamic
orthogonal ray-shooting operations across `S_H` and `S_V` over all `n` iterations (`≤ 7` amortized
ray-shooting operations per iteration, hence amortized $O(\log n)$ time per iteration with
Giyora–Kaplan ray shooting). -/
theorem lem_opB {V W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    (R : RDVRep G W) (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice)
    {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (botSorted : List (Fin n)) (hperm : botSorted.Perm (List.finRange n))
    (hpw : botSorted.Pairwise (fun a b =>
      (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax)) :
    let hSeg := fun i => horizSeg R O (order i)
    let vSeg := fun i => vertSeg R O (order i)
    let os := (rdvAlgoSpec n).clientHistory (rdvInit n) (rdvDomSetClient hSeg vSeg botSorted)
    os.countP (fun o =>
      match rdvOpKind o with
      | .hRayInsert | .hRayDelete | .hRayShoot | .vRayInsert | .vRayDelete | .vRayShoot => true
      | _ => false) ≤ 7 * n := by
  classical
  let rate : RdvOpKind → ℕ
    | .hRayInsert | .hRayDelete | .hRayShoot | .vRayInsert | .vRayDelete | .vRayShoot => 1
    | _ => 0
  have h := (rdvDomSetClient_correct_and_rate R O hnice hord botSorted hperm hpw rate).2.2
  have hcount : ∀ l : List (rdvAlgoSpec n).Op,
      l.countP (fun o =>
        match rdvOpKind o with
        | .hRayInsert | .hRayDelete | .hRayShoot | .vRayInsert | .vRayDelete | .vRayShoot => true
        | _ => false) = (l.map fun o => rate (rdvOpKind o)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons o os ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
      cases rdvOpKind o <;> simp [rate] <;> omega
  dsimp only [StateTransitionSpec.clientHistory] at h ⊢
  rcases hrun : (rdvAlgoSpec n).runClient (rdvInit n)
      (rdvDomSetClient (fun i => horizSeg R O (order i)) (fun i => vertSeg R O (order i))
        botSorted) with ⟨_, _, os⟩
  rw [hrun] at h
  dsimp only at h ⊢
  refine (le_of_eq (hcount os)).trans (h.trans (le_of_eq ?_))
  rw [rdvRateBound_eq]
  simp only [rate, max_self]
  ring

/-- **Parametric `CostHoare` contract for Algorithm 1**: against any priority search tree with
charge `≤ cP`, horizontal ray shooting with charge `≤ cH`, vertical ray shooting with charge
`≤ cV`, and unit-cost domination array, `rdvDomSetClient` computes a minimum dominating set of `G`
within total charge `rdvBudget cP cH cV n`. -/
theorem costHoare_rdvDomSetClient {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (R : RDVRep G W) (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice)
    {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (botSorted : List (Fin n)) (hperm : botSorted.Perm (List.finRange n))
    (hpw : botSorted.Pairwise (fun a b =>
      (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax))
    (pstCharge : PST.State n → PST.Op n → ℕ)
    (hRayCharge : HorizRay.State n → HorizRay.Op n → ℕ)
    (vRayCharge : VertRay.State n → VertRay.Op n → ℕ)
    {cP cH cV : ℕ}
    (hP : ∀ s o, pstCharge s o ≤ cP)
    (hH : ∀ s o, hRayCharge s o ≤ cH)
    (hV : ∀ s o, vRayCharge s o ≤ cV) :
    let hSeg := fun i => horizSeg R O (order i)
    let vSeg := fun i => vertSeg R O (order i)
    (rdvAlgoSpec n).CostHoare (rdvCharge pstCharge hRayCharge vRayCharge)
      (· = rdvInit n) (rdvDomSetClient hSeg vSeg botSorted)
      (fun D _ => IsMinDominatingSet G (D.image order))
      (fun _ => rdvBudget cP cH cV n) := by
  let hSeg := fun i => horizSeg R O (order i)
  let vSeg := fun i => vertSeg R O (order i)
  let rate : RdvOpKind → ℕ
    | .pstInsert | .pstDelete | .pstRangeMax => cP
    | .hRayInsert | .hRayDelete | .hRayShoot => cH
    | .vRayInsert | .vRayDelete | .vRayShoot => cV
    | .domArray => 1
  have hmain := rdvDomSetClient_correct_and_rate R O hnice hord botSorted hperm hpw rate
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  rcases hrun : (rdvAlgoSpec n).runClient (rdvInit n) (rdvDomSetClient hSeg vSeg botSorted) with
    ⟨D, s', os⟩
  dsimp only at hmain
  rw [hrun] at hmain
  dsimp only at hmain
  dsimp only [hSeg, vSeg] at hrun
  obtain ⟨hvh, hmin, hrate⟩ := hmain
  refine ⟨fun _ hs0 => ?_, ?_⟩
  · subst hs0
    simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.clientResult, hrun]
    exact ⟨hvh, hmin⟩
  · rintro _ rfl
    simp only [StateTransitionSpec.clientHistory, hrun]
    have hle : (rdvAlgoSpec n).totalCost (rdvCharge pstCharge hRayCharge vRayCharge)
        (rdvInit n) os ≤ (os.map fun o => rate (rdvOpKind o)).sum := by
      refine (rdvAlgoSpec n).totalCost_le_sum_map _ _ fun s o _ => ?_
      rcases o with oP | (oH | (oV | oD))
      · cases oP <;> exact hP s.1 _
      · cases oH <;> exact hH s.2.1 _
      · cases oV <;> exact hV s.2.2.1 _
      · exact le_rfl
    refine (hle.trans hrate).trans (le_of_eq ?_)
    rw [rdvRateBound_eq]
    unfold rdvBudget
    simp only [rate]
    ring

/-- **Implementation-linked `CostHoare` contract (`CostHoare.link`)**: for any module `M`
implementing `rdvAlgoSpec n` over a lower interface `E` with per-method charge bound `B`,
running the linked client computes a minimum dominating set within `rdvBudget cP cH cV n`. -/
theorem costHoare_link_rdvDomSetClient {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (R : RDVRep G W) (O : OrderedChildren R.isTree R.root)
    (hnice : R.IsNice) {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    (botSorted : List (Fin n)) (hperm : botSorted.Perm (List.finRange n))
    (hpw : botSorted.Pairwise (fun a b =>
      (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax))
    {E : StateTransitionSpec} (M : Module (rdvAlgoSpec n) E)
    {lower : E.State → E.Op → ℕ}
    (pstCharge : PST.State n → PST.Op n → ℕ)
    (hRayCharge : HorizRay.State n → HorizRay.Op n → ℕ)
    (vRayCharge : VertRay.State n → VertRay.Op n → ℕ)
    (B : M.ChargeBound lower (rdvCharge pstCharge hRayCharge vRayCharge))
    {cP cH cV : ℕ}
    (hP : ∀ s o, pstCharge s o ≤ cP)
    (hH : ∀ s o, hRayCharge s o ≤ cH)
    (hV : ∀ s o, vRayCharge s o ≤ cV) :
    let hSeg := fun i => horizSeg R O (order i)
    let vSeg := fun i => vertSeg R O (order i)
    E.CostHoare lower (M.rep (rdvInit n))
      (link M.methods (rdvDomSetClient hSeg vSeg botSorted))
      (fun D e => IsMinDominatingSet G (D.image order) ∧ ∃ s, M.rep s e)
      (fun _ => rdvBudget cP cH cV n) :=
  ((costHoare_rdvDomSetClient R O hnice hord botSorted hperm hpw pstCharge hRayCharge vRayCharge
    hP hH hV).link B _ fun _ _ _ _ => le_rfl).consequence
      (fun _ he => ⟨_, rfl, he⟩)
      (fun _ _ ⟨s, hmin, hr⟩ => ⟨hmin, s, hr⟩)
      (fun _ _ => le_rfl)

/-- **Theorem `thm:main` / `domsetruntime` (`main.tex:729-732`)**:
With $O(\log n)$-per-operation priority search tree (McCreight) and dynamic orthogonal ray
shooting (Giyora–Kaplan), Algorithm 1 finds a **minimum dominating set** of any $n$-vertex RDV
graph within a monotone operation-cost budget $f(n) = O(n \log n)$. -/
theorem thm_main (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n * Nat.log 2 n : ℝ)) ∧
      ∀ {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W] {G : SimpleGraph V}
        (R : RDVRep G W) (O : OrderedChildren R.isTree R.root), R.IsNice →
        ∀ {n : ℕ} {order : Fin n ≃ V}, R.IsBottomUpOrder order →
        ∀ (botSorted : List (Fin n)), botSorted.Perm (List.finRange n) →
        botSorted.Pairwise (fun a b =>
          (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax) →
        ∀ (pstCharge : PST.State n → PST.Op n → ℕ)
          (hRayCharge : HorizRay.State n → HorizRay.Op n → ℕ)
          (vRayCharge : VertRay.State n → VertRay.Op n → ℕ),
          (∀ s o, pstCharge s o ≤ C * (Nat.log 2 n + 1)) →
          (∀ s o, hRayCharge s o ≤ C * (Nat.log 2 n + 1)) →
          (∀ s o, vRayCharge s o ≤ C * (Nat.log 2 n + 1)) →
          (rdvAlgoSpec n).CostHoare (rdvCharge pstCharge hRayCharge vRayCharge)
            (· = rdvInit n)
            (rdvDomSetClient (fun i => horizSeg R O (order i))
              (fun i => vertSeg R O (order i)) botSorted)
            (fun D _ => IsMinDominatingSet G (D.image order))
            (fun _ => f n) := by
  let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
  refine ⟨fun n => rdvBudget (c n) (c n) (c n) n, ?_, ?_, ?_⟩
  · intro n m hnm
    have hc : c n ≤ c m :=
      Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.log_mono_right hnm) 1)
    unfold rdvBudget
    simp only [max_self]
    exact Nat.mul_le_mul hnm (by omega)
  · refine Asymptotics.IsBigO.of_bound ((20 * C + 2 : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hnat : rdvBudget (c n) (c n) (c n) n ≤ (20 * C + 2) * (n * Nat.log 2 n) := by
      unfold rdvBudget
      simp only [max_self, c]
      have hfac : 3 * (C * (Nat.log 2 n + 1)) + 3 * (C * (Nat.log 2 n + 1)) +
          3 * (C * (Nat.log 2 n + 1)) + C * (Nat.log 2 n + 1) + 2 ≤
          (20 * C + 2) * Nat.log 2 n := by
        nlinarith
      calc n * (3 * (C * (Nat.log 2 n + 1)) + 3 * (C * (Nat.log 2 n + 1)) +
              3 * (C * (Nat.log 2 n + 1)) + C * (Nat.log 2 n + 1) + 2)
          ≤ n * ((20 * C + 2) * Nat.log 2 n) := Nat.mul_le_mul_left n hfac
        _ = (20 * C + 2) * (n * Nat.log 2 n) := by ring
    have hcast : ((rdvBudget (c n) (c n) (c n) n : ℕ) : ℝ) ≤
        ((20 * C + 2 : ℕ) : ℝ) * ((n * Nat.log 2 n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [← Nat.cast_mul, Real.norm_natCast, Real.norm_natCast]
    exact hcast
  · intro _ _ _ _ _ _ R O hnice n order hord botSorted hperm hpw pstC hRayC vRayC hP hH hV
    exact costHoare_rdvDomSetClient R O hnice hord botSorted hperm hpw pstC hRayC vRayC hP hH hV

/-- **End-to-end `thm:main` from an arbitrary (not necessarily nice) $O(n)$-sized RDV
representation (`main.tex:729-732`)**: given ANY finite RDV representation `R` with
`|W| ≤ K * n`, preprocessing (`lem_nice`, `exists_orderedChildren`, `exists_bottomUpOrder`,
`bucketSortDescTime`) produces a nice representation of size `≤ (K + 2) * n` together with its
bottom-up order and bottom-sorted list in $O(n)$ steps, and Algorithm 1 computes a minimum
dominating set of `G` in $O(n \log n)$ operation cost. -/
theorem thm_main_from_any_rdvRep {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} (R : RDVRep G W) (K C : ℕ) (hsize : Fintype.card W ≤ K * Fintype.card V) :
    let n := Fintype.card V
    ∃ (m' : ℕ) (R' : RDVRep G (Fin (m' + 1))) (O : OrderedChildren R'.isTree R'.root)
      (order : Fin n ≃ V) (botSorted : List (Fin n)),
      R'.IsNice ∧ m' + 1 ≤ (K + 2) * n ∧
      R'.IsBottomUpOrder order ∧
      botSorted.Perm (List.finRange n) ∧
      botSorted.Pairwise (fun a b =>
        (vertSeg R' O (order b)).yMax ≤ (vertSeg R' O (order a)).yMax) ∧
      (∀ (pstCharge : PST.State n → PST.Op n → ℕ)
         (hRayCharge : HorizRay.State n → HorizRay.Op n → ℕ)
         (vRayCharge : VertRay.State n → VertRay.Op n → ℕ),
        (∀ s o, pstCharge s o ≤ C * (Nat.log 2 n + 1)) →
        (∀ s o, hRayCharge s o ≤ C * (Nat.log 2 n + 1)) →
        (∀ s o, vRayCharge s o ≤ C * (Nat.log 2 n + 1)) →
        (rdvAlgoSpec n).CostHoare (rdvCharge pstCharge hRayCharge vRayCharge)
          (· = rdvInit n)
          (rdvDomSetClient (fun i => horizSeg R' O (order i))
            (fun i => vertSeg R' O (order i)) botSorted)
          (fun D _ => IsMinDominatingSet G (D.image order))
          (fun _ => rdvBudget (C * (Nat.log 2 n + 1)) (C * (Nat.log 2 n + 1))
            (C * (Nat.log 2 n + 1)) n)) := by
  classical
  obtain ⟨m', R', hnice', hcard'⟩ := lem_nice R
  obtain ⟨O⟩ := exists_orderedChildren R'.isTree R'.root
  obtain ⟨order, hord⟩ := exists_bottomUpOrder R'
  let key : Fin (Fintype.card V) → ℕ := fun i => (vertSeg R' O (order i)).yMax
  have hbound : ∀ i, key i ≤ m' + 1 := fun i => by
    dsimp only [key]
    rw [vertSeg_yMax, R'.depth_eq, treeDepth_eq_length]
    have hnodup := (R'.isTree.isPath_pathTo R'.root (R'.bot (order i))).support_nodup
    have hlen := SimpleGraph.Walk.length_support (R'.isTree.pathTo R'.root (R'.bot (order i)))
    have hle := hnodup.length_le_card
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨hperm, hpw, _⟩ := bucketSortDescTime_spec (m' + 1) key hbound
  refine ⟨m', R', O, order, (bucketSortDescTime (m' + 1) key).ret, hnice', ?_, hord, hperm, hpw, ?_⟩
  · nlinarith
  · intro pstC hRayC vRayC hP hH hV
    exact costHoare_rdvDomSetClient R' O hnice' hord _ hperm hpw pstC hRayC vRayC hP hH hV

/-- **Overmars $O(n \log^2 n)$ Corollary (`main.tex:736`)**: using Overmars's simpler $O(\log^2 n)$
ray-shooting structure (`[Overmars85]`) together with McCreight's $O(\log n)$ priority search tree,
Algorithm 1 finds a minimum dominating set within monotone budget $f(n) = O(n \log^2 n)$. -/
theorem cor_overmars_n_log_sq_n (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n * (Nat.log 2 n) ^ 2 : ℝ)) ∧
      ∀ {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W] {G : SimpleGraph V}
        (R : RDVRep G W) (O : OrderedChildren R.isTree R.root), R.IsNice →
        ∀ {n : ℕ} {order : Fin n ≃ V}, R.IsBottomUpOrder order →
        ∀ (botSorted : List (Fin n)), botSorted.Perm (List.finRange n) →
        botSorted.Pairwise (fun a b =>
          (vertSeg R O (order b)).yMax ≤ (vertSeg R O (order a)).yMax) →
        ∀ (pstCharge : PST.State n → PST.Op n → ℕ)
          (hRayCharge : HorizRay.State n → HorizRay.Op n → ℕ)
          (vRayCharge : VertRay.State n → VertRay.Op n → ℕ),
          (∀ s o, pstCharge s o ≤ C * (Nat.log 2 n + 1)) →
          (∀ s o, hRayCharge s o ≤ C * (Nat.log 2 n + 1) ^ 2) →
          (∀ s o, vRayCharge s o ≤ C * (Nat.log 2 n + 1) ^ 2) →
          (rdvAlgoSpec n).CostHoare (rdvCharge pstCharge hRayCharge vRayCharge)
            (· = rdvInit n)
            (rdvDomSetClient (fun i => horizSeg R O (order i))
              (fun i => vertSeg R O (order i)) botSorted)
            (fun D _ => IsMinDominatingSet G (D.image order))
            (fun _ => f n) := by
  let cP (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
  let cR (n : ℕ) : ℕ := C * (Nat.log 2 n + 1) ^ 2
  refine ⟨fun n => rdvBudget (cP n) (cR n) (cR n) n, ?_, ?_, ?_⟩
  · intro n m hnm
    have hL : Nat.log 2 n + 1 ≤ Nat.log 2 m + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hnm) 1
    have h1 : cP n ≤ cP m := Nat.mul_le_mul_left C hL
    have h2 : cR n ≤ cR m := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hL 2)
    unfold rdvBudget
    simp only [max_self]
    exact Nat.mul_le_mul hnm (by omega)
  · refine Asymptotics.IsBigO.of_bound ((40 * C + 2 : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hnat : rdvBudget (cP n) (cR n) (cR n) n ≤ (40 * C + 2) * (n * (Nat.log 2 n) ^ 2) := by
      unfold rdvBudget
      simp only [max_self, cP, cR]
      have hfac : 3 * (C * (Nat.log 2 n + 1)) + 3 * (C * (Nat.log 2 n + 1) ^ 2) +
          3 * (C * (Nat.log 2 n + 1) ^ 2) + C * (Nat.log 2 n + 1) ^ 2 + 2 ≤
          (40 * C + 2) * (Nat.log 2 n) ^ 2 := by
        have hsq : (Nat.log 2 n + 1) ^ 2 ≤ 4 * (Nat.log 2 n) ^ 2 := by nlinarith
        have hlin : Nat.log 2 n + 1 ≤ 2 * (Nat.log 2 n) ^ 2 := by nlinarith
        have h1 : C * (Nat.log 2 n + 1) ^ 2 ≤ C * (4 * (Nat.log 2 n) ^ 2) :=
          Nat.mul_le_mul_left C hsq
        have h2 : C * (Nat.log 2 n + 1) ≤ C * (2 * (Nat.log 2 n) ^ 2) :=
          Nat.mul_le_mul_left C hlin
        have h3 : 2 ≤ 2 * (Nat.log 2 n) ^ 2 := by nlinarith
        linarith
      calc n * (3 * (C * (Nat.log 2 n + 1)) + 3 * (C * (Nat.log 2 n + 1) ^ 2) +
              3 * (C * (Nat.log 2 n + 1) ^ 2) + C * (Nat.log 2 n + 1) ^ 2 + 2)
          ≤ n * ((40 * C + 2) * (Nat.log 2 n) ^ 2) := Nat.mul_le_mul_left n hfac
        _ = (40 * C + 2) * (n * (Nat.log 2 n) ^ 2) := by ring
    have hcast : ((rdvBudget (cP n) (cR n) (cR n) n : ℕ) : ℝ) ≤
        ((40 * C + 2 : ℕ) : ℝ) * ((n * (Nat.log 2 n) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [← Nat.cast_pow, ← Nat.cast_mul, Real.norm_natCast, Real.norm_natCast]
    exact hcast
  · intro _ _ _ _ _ _ R O hnice n order hord botSorted hperm hpw pstC hRayC vRayC hP hH hV
    exact costHoare_rdvDomSetClient R O hnice hord botSorted hperm hpw pstC hRayC vRayC hP hH hV

end MainCost

/-! ### 2. Section 5: $O(n \log n)$ Maximum Independent Set (`main.tex:880-886`) -/

section MaxIndepSet

/-- Section 5 (`main.tex:880-886`): first `k` iterations of the greedy maximum independent set
algorithm using Operation B alone (no priority search tree needed). -/
def rdvIndepIterPrefix {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg) :
    (k : ℕ) → k ≤ n → (rdvAlgoSpec n).Client (Finset (Fin n))
  | 0, _ => pure ∅
  | k + 1, hk => do
    let I ← rdvIndepIterPrefix hSeg vSeg k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    let isD ← domCheck i
    if isD then
      pure I
    else do
      opBClient hSeg vSeg i
      pure (insert i I)

/-- **Section 5 Maximum Independent Set Client (`main.tex:880-886`)**: initializes `S_H` and `S_V`
and greedily selects undominated vertices in bottom-up order, removing their closed neighborhoods
via Operation B. -/
def rdvIndepSetClient {n : ℕ} (hSeg : Fin n → HorizSeg) (vSeg : Fin n → VertSeg) :
    (rdvAlgoSpec n).Client (Finset (Fin n)) := do
  initRayStructures hSeg vSeg
  rdvIndepIterPrefix hSeg vSeg n le_rfl

private theorem rdvIndepIterPrefix_spec {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (R : RDVRep G W) (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice)
    {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order) (rate : RdvOpKind → ℕ)
    (s₀ : (rdvAlgoSpec n).State) (hs0D : s₀.2.2.2 = DomArray.empty n)
    (hs0Sync : RaySync (fun i => horizSeg R O (order i)) (fun i => vertSeg R O (order i)) s₀) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let hSeg := fun i => horizSeg R O (order i)
      let vSeg := fun i => vertSeg R O (order i)
      let (I, s', os) := (rdvAlgoSpec n).runClient s₀ (rdvIndepIterPrefix hSeg vSeg k hk)
      let g := greedyIndepPrefix G order k hk
      (rdvAlgoSpec n).ValidHistory s₀ os ∧
      I = g.indepSet ∧
      (∀ r : Fin n, s'.2.2.2 r = true ↔ r ∈ g.covered) ∧
      RaySync hSeg vSeg s' ∧
      rdvWeight rate os + potDomRate rate * undomCount s'.2.2.2 ≤
        k * (rate .domArray + rate .hRayShoot + rate .vRayShoot) +
          potDomRate rate * undomCount s₀.2.2.2 := by
  let hSeg := fun i => horizSeg R O (order i)
  let vSeg := fun i => vertSeg R O (order i)
  intro k hk
  induction k with
  | zero =>
    dsimp only [rdvIndepIterPrefix, StateTransitionSpec.runClient_pure',
      StateTransitionSpec.ValidHistory]
    refine ⟨trivial, by rw [greedyIndepPrefix_zero], ?_, hs0Sync, ?_⟩
    · intro r; rw [hs0D, greedyIndepPrefix_zero]; simp [DomArray.empty_apply]
    · rw [rdvWeight_nil]; omega
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hih := ih hkn
    let i : Fin n := ⟨k, hk⟩
    have hbind :
        (rdvAlgoSpec n).runClient s₀ (rdvIndepIterPrefix hSeg vSeg (k + 1) hk) =
        let (I, s, os_pre) := (rdvAlgoSpec n).runClient s₀ (rdvIndepIterPrefix hSeg vSeg k hkn)
        let (I', s', os_step) := (rdvAlgoSpec n).runClient s
          (if s.2.2.2 i then pure I else do opBClient hSeg vSeg i; pure (insert i I))
        (I', s', os_pre ++ (.inr (.inr (.inr (.isDom i))) :: os_step)) := by
      have h1 := StateTransitionSpec.runClient_bind (D := rdvAlgoSpec n)
        (rdvIndepIterPrefix hSeg vSeg k hkn)
        (fun I => do
          let isD ← domCheck i
          if isD then pure I else do opBClient hSeg vSeg i; pure (insert i I)) s₀
      refine h1.trans ?_
      rcases (rdvAlgoSpec n).runClient s₀ (rdvIndepIterPrefix hSeg vSeg k hkn) with ⟨I, s, os_pre⟩
      dsimp only
      have h2 :
          (rdvAlgoSpec n).runClient s
            (do let isD ← domCheck i
                if isD then pure I else do opBClient hSeg vSeg i; pure (insert i I)) =
          match (rdvAlgoSpec n).runClient s
              (if s.2.2.2 i then pure I else do opBClient hSeg vSeg i; pure (insert i I)) with
          | (v, s', os') =>
            (v, s', Sum.inr (Sum.inr (Sum.inr (DomArray.Op.isDom i))) :: os') :=
        StateTransitionSpec.runClient_lift_bind (D := rdvAlgoSpec n) s
          (.inr (.inr (.inr (.isDom i)))) _
      rw [h2]
    dsimp only
    rw [hbind]
    rcases hrun_pre : (rdvAlgoSpec n).runClient s₀ (rdvIndepIterPrefix hSeg vSeg k hkn) with
      ⟨I, s, os_pre⟩
    dsimp only at hih
    rw [hrun_pre] at hih
    dsimp only at hih ⊢
    obtain ⟨hvh_pre, hI_eq, hdom_eq, hsync_s, hw_pre⟩ := hih
    have hrun_s : ((rdvAlgoSpec n).run s₀ os_pre).1 = s := by
      have := StateTransitionSpec.run_runClient (D := rdvAlgoSpec n)
        (rdvIndepIterPrefix hSeg vSeg k hkn) s₀
      rw [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState, hrun_pre] at this
      exact this
    cases hdi : s.2.2.2 i with
    | true =>
      have hi_mem : i ∈ (greedyIndepPrefix G order k hkn).covered := (hdom_eq i).mp hdi
      have hg_same : greedyIndepPrefix G order (k + 1) hk = greedyIndepPrefix G order k hkn := by
        rw [greedyIndepPrefix_succ, greedyIndepStep_of_mem G order _ hi_mem]
      simp only [↓reduceIte]
      rw [StateTransitionSpec.runClient_pure']
      dsimp only
      rw [hg_same]
      refine ⟨(StateTransitionSpec.validHistory_append s₀ os_pre _).mpr
          ⟨hvh_pre, hrun_s ▸ ⟨trivial, trivial⟩⟩, hI_eq, hdom_eq, hsync_s, ?_⟩
      rw [rdvWeight_append, rdvWeight_cons, rdvWeight_nil, rdvOpKind_domArray, Nat.add_zero]
      have hmul : (k + 1) * (rate .domArray + rate .hRayShoot + rate .vRayShoot) =
          k * (rate .domArray + rate .hRayShoot + rate .vRayShoot) +
            (rate .domArray + rate .hRayShoot + rate .vRayShoot) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    | false =>
      have hi_nmem : i ∉ (greedyIndepPrefix G order k hkn).covered := by
        intro hm; have htr := (hdom_eq i).mpr hm; rw [hdi] at htr; cases htr
      have hg_new : greedyIndepPrefix G order (k + 1) hk =
          ⟨insert i (greedyIndepPrefix G order k hkn).indepSet,
           (greedyIndepPrefix G order k hkn).covered ∪ closedNeighborIdxFinset G order i⟩ := by
        rw [greedyIndepPrefix_succ, greedyIndepStep_of_notMem G order _ hi_nmem]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbindB : (rdvAlgoSpec n).runClient s
          (do opBClient hSeg vSeg i; pure (insert i I)) =
          let (_, s', osB) := (rdvAlgoSpec n).runClient s (opBClient hSeg vSeg i)
          (insert i I, s', osB) := by
        refine (StateTransitionSpec.runClient_bind (D := rdvAlgoSpec n)
          (opBClient hSeg vSeg i) (fun _ => pure (insert i I)) s).trans ?_
        rcases (rdvAlgoSpec n).runClient s (opBClient hSeg vSeg i) with ⟨_, s', osB⟩
        dsimp only
        simp only [StateTransitionSpec.runClient_pure', List.append_nil]
      rw [hbindB]
      have hopB := opBClient_spec R O hnice hord rate i s hsync_s
      rcases hrunB : (rdvAlgoSpec n).runClient s (opBClient hSeg vSeg i) with ⟨_, s', osB⟩
      dsimp only at hopB
      rw [hrunB] at hopB
      dsimp only at hopB ⊢
      obtain ⟨hvhB, _, hsync', hdom', hwB⟩ := hopB
      rw [hg_new]
      refine ⟨(StateTransitionSpec.validHistory_append s₀ os_pre _).mpr
          ⟨hvh_pre, hrun_s ▸ ⟨trivial, hvhB⟩⟩, by rw [hI_eq], ?_, hsync', ?_⟩
      · intro r
        rw [hdom' r, hdom_eq r, Finset.mem_union, mem_closedNeighborIdxFinset_iff]
      · rw [rdvWeight_append, rdvWeight_cons, rdvOpKind_domArray]
        have hmul : (k + 1) * (rate .domArray + rate .hRayShoot + rate .vRayShoot) =
            k * (rate .domArray + rate .hRayShoot + rate .vRayShoot) +
              (rate .domArray + rate .hRayShoot + rate .vRayShoot) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **Section 5 Maximum Independent Set in $O(n \log n)$ Time (`main.tex:880-886`)**:
using Operation B alone (`S_H` and `S_V`, zero priority search tree operations),
`rdvIndepSetClient` computes a maximum independent set of `G` within monotone cost
$f(n) = O(n \log n)$ under $O(\log n)$ ray-shooting charges. -/
theorem thm_maxIndepSet_n_log_n (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n * Nat.log 2 n : ℝ)) ∧
      ∀ {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W] {G : SimpleGraph V}
        (R : RDVRep G W) (O : OrderedChildren R.isTree R.root), R.IsNice →
        ∀ {n : ℕ} {order : Fin n ≃ V}, R.IsBottomUpOrder order →
        ∀ (pstCharge : PST.State n → PST.Op n → ℕ)
          (hRayCharge : HorizRay.State n → HorizRay.Op n → ℕ)
          (vRayCharge : VertRay.State n → VertRay.Op n → ℕ),
          (∀ s o, hRayCharge s o ≤ C * (Nat.log 2 n + 1)) →
          (∀ s o, vRayCharge s o ≤ C * (Nat.log 2 n + 1)) →
          (rdvAlgoSpec n).CostHoare (rdvCharge pstCharge hRayCharge vRayCharge)
            (· = rdvInit n)
            (rdvIndepSetClient (fun i => horizSeg R O (order i))
              (fun i => vertSeg R O (order i)))
            (fun I _ =>
              G.IsIndepSet ((I.image order : Finset V) : Set V) ∧
              ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ (I.image order).card)
            (fun _ => f n) := by
  let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
  refine ⟨fun n => n * (7 * c n + 2), ?_, ?_, ?_⟩
  · intro n m hnm
    have hc : c n ≤ c m :=
      Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.log_mono_right hnm) 1)
    exact Nat.mul_le_mul hnm (by omega)
  · refine Asymptotics.IsBigO.of_bound ((14 * C + 2 : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hnat : n * (7 * c n + 2) ≤ (14 * C + 2) * (n * Nat.log 2 n) := by
      have hfac : 7 * (C * (Nat.log 2 n + 1)) + 2 ≤ (14 * C + 2) * Nat.log 2 n := by
        nlinarith
      calc n * (7 * c n + 2) ≤ n * ((14 * C + 2) * Nat.log 2 n) := Nat.mul_le_mul_left n hfac
        _ = (14 * C + 2) * (n * Nat.log 2 n) := by ring
    have hcast : ((n * (7 * c n + 2) : ℕ) : ℝ) ≤
        ((14 * C + 2 : ℕ) : ℝ) * ((n * Nat.log 2 n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [← Nat.cast_mul, Real.norm_natCast, Real.norm_natCast]
    exact hcast
  · intro V W _ _ _ G R O hnice n order hord pstC hRayC vRayC hH hV
    let hSeg := fun i => horizSeg R O (order i)
    let vSeg := fun i => vertSeg R O (order i)
    let rate : RdvOpKind → ℕ
      | .pstInsert | .pstDelete | .pstRangeMax => 0
      | .hRayInsert | .hRayDelete | .hRayShoot => c n
      | .vRayInsert | .vRayDelete | .vRayShoot => c n
      | .domArray => 1
    have hdisjH : ∀ i j, i ≠ j → HorizDisjoint (hSeg i) (hSeg j) := fun i j hij =>
      horizSeg_disjoint_of_isNice R O hnice (fun h => hij (order.injective h))
    have hdisjV : ∀ i j, i ≠ j → VertDisjoint (vSeg i) (vSeg j) := fun i j hij =>
      vertSeg_disjoint_of_isNice R O hnice (fun h => hij (order.injective h))
    have hinit := initRayStructures_spec hSeg vSeg hdisjH hdisjV rate
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
    have hrun_full :
        (rdvAlgoSpec n).runClient (rdvInit n) (rdvIndepSetClient hSeg vSeg) =
        let (_, s₀, os₁) := (rdvAlgoSpec n).runClient (rdvInit n) (initRayStructures hSeg vSeg)
        let (I, s', os₂) := (rdvAlgoSpec n).runClient s₀ (rdvIndepIterPrefix hSeg vSeg n le_rfl)
        (I, s', os₁ ++ os₂) := by
      dsimp only [rdvIndepSetClient]
      exact StateTransitionSpec.runClient_bind _ _ _
    rcases hrun1 : (rdvAlgoSpec n).runClient (rdvInit n) (initRayStructures hSeg vSeg) with
      ⟨_, s₀, os₁⟩
    dsimp only at hinit
    rw [hrun1] at hinit
    dsimp only at hinit
    obtain ⟨hvh1, _, hs0D, hs0Sync, hw1⟩ := hinit
    have hpref := rdvIndepIterPrefix_spec R O hnice hord rate s₀ hs0D hs0Sync n le_rfl
    rcases hrun2 : (rdvAlgoSpec n).runClient s₀ (rdvIndepIterPrefix hSeg vSeg n le_rfl) with
      ⟨I, s', os₂⟩
    dsimp only at hpref
    rw [hrun2] at hpref
    dsimp only at hpref
    obtain ⟨hvh2, hI_eq, _, _, hw2⟩ := hpref
    rw [hrun1] at hrun_full
    dsimp only at hrun_full
    rw [hrun2] at hrun_full
    dsimp only [hSeg, vSeg] at hrun_full
    have hrun_s0 : ((rdvAlgoSpec n).run (rdvInit n) os₁).1 = s₀ := by
      have := StateTransitionSpec.run_runClient (D := rdvAlgoSpec n)
        (initRayStructures hSeg vSeg) (rdvInit n)
      rw [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState, hrun1] at this
      exact this
    have hvh_all : (rdvAlgoSpec n).ValidHistory (rdvInit n) (os₁ ++ os₂) :=
      (StateTransitionSpec.validHistory_append (rdvInit n) os₁ os₂).mpr ⟨hvh1, hrun_s0 ▸ hvh2⟩
    have hno_pst : ∀ o ∈ os₁ ++ os₂, match rdvOpKind o with
        | .pstInsert | .pstDelete | .pstRangeMax => False
        | _ => True := by
      let rP : RdvOpKind → ℕ
        | .pstInsert | .pstDelete | .pstRangeMax => 1
        | _ => 0
      have h1P := initRayStructures_spec hSeg vSeg hdisjH hdisjV rP
      dsimp only at h1P
      rw [hrun1] at h1P
      dsimp only at h1P
      have h2P := rdvIndepIterPrefix_spec R O hnice hord rP s₀ hs0D hs0Sync n le_rfl
      dsimp only at h2P
      rw [hrun2] at h2P
      dsimp only at h2P
      have hsum0 : rdvWeight rP (os₁ ++ os₂) = 0 := by
        rw [rdvWeight_append, h1P.2.2.2.2]
        have h2' := h2P.2.2.2.2
        rw [potDomRate_eq] at h2'
        simp only [rP, max_self] at h2' ⊢
        omega
      intro o ho
      have hle0 : rP (rdvOpKind o) ≤ 0 := by
        rw [← hsum0]
        exact List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem ho)
      cases hok : rdvOpKind o <;> simp_all [rP]
    refine ⟨fun _ hs0 => ?_, ?_⟩
    · subst hs0
      simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.clientResult, hrun_full]
      refine ⟨hvh_all, ?_⟩
      rw [hI_eq, ← greedyIndepSet_eq G order]
      exact greedyIndepSet_isMaximum R hord
    · rintro _ rfl
      simp only [StateTransitionSpec.clientHistory, hrun_full]
      have hle : (rdvAlgoSpec n).totalCost (rdvCharge pstC hRayC vRayC) (rdvInit n) (os₁ ++ os₂) ≤
          rdvWeight rate (os₁ ++ os₂) := by
        refine (rdvAlgoSpec n).totalCost_le_sum_map _ _ fun s o ho => ?_
        have hnp := hno_pst o ho
        rcases o with oP | (oH | (oV | oD))
        · cases oP with
          | insert _ _ _ => rw [rdvOpKind_pstInsert] at hnp; exact hnp.elim
          | delete _ => rw [rdvOpKind_pstDelete] at hnp; exact hnp.elim
          | rangeMax _ _ => rw [rdvOpKind_pstRangeMax] at hnp; exact hnp.elim
        · cases oH <;> exact hH s.2.1 _
        · cases oV <;> exact hV s.2.2.1 _
        · exact le_rfl
      refine hle.trans ?_
      rw [rdvWeight_append, hw1]
      have hund : undomCount s₀.2.2.2 = n := by rw [hs0D]; exact undomCount_empty n
      rw [hund] at hw2
      have hpot_eq : potDomRate rate = 3 * c n + 1 := by
        rw [potDomRate_eq]; simp only [rate, max_self]; ring
      rw [hpot_eq] at hw2
      simp only [rate] at hw2 ⊢
      nlinarith

end MaxIndepSet

end Papers.arxiv_2601_04626

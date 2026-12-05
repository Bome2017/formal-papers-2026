module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cong, Kangyi Tian, "A Note on
   Interdiction of Linear Minimization Problems", arXiv:2604.23334,
   https://arxiv.org/abs/2604.23334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Knapsack.FPTAS
public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import Papers.arxiv_2604_23334.Lagrangian

import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
import CslibFrontier.Algorithms.Lean.Query.Select.Cost
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithmic Template, Knapsack Reduction, and Parametric Search

Formalizes Section 4 (`main.tex:729-755`) of Yu Cong and Kangyi Tian, *A Note on Interdiction of
Linear Minimization Problems* (`arXiv:2604.23334`):

* **Figure 4.1** (`fig:alg`, `main.tex:731-745`): exactness and `(1 + ε)`-approximation
  guarantees of the algorithmic template `Linear-Minimization-Interdiction(E, F, w, c, b)`
  that computes a maximizer `λ*`, enumerates all strict `2`-approximate minimizers `S ∈ F`
  with `w_{λ*}(S) < 2 * L(λ*)`, and solves the per-set knapsack deletion problem `g_b(S)`.
* Exact reduction of `g_b(S)` to both 0-1 max-knapsack (bridged to
  `Cslib.Algorithms.Lean.Knapsack.fptas`) and 0-1 min-knapsack (`main.tex:738, 754`).
* **Lemma 4.1** (`lem:para`, `main.tex:748-752`, citing Salowe / Megiddo parametric search):
  both the sequential `O(S(n)^2)` algorithm and the parallel
  `O(S(n) * T(n) * log P(n) + T(n) * P(n))` algorithm are implemented in `Cslib.FreeM` using
  deterministic linear-time median selection (`Cslib.Query.select`, `Cslib.Query.partition3`),
  proved to output an exact maximizer `λ*` of `Φ`, and verified to satisfy the explicit
  sequential and parallel cost bounds unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2604_23334.ParamQuery`: query signature combining real comparisons (`le`) and
  fixed-`λ` directional oracle queries (`decide`).
* `Papers.arxiv_2604_23334.SeqDecisionTree`, `Papers.arxiv_2604_23334.seqParametricSearch`:
  sequential comparison-based solver model and parametric search algorithm.
* `Papers.arxiv_2604_23334.ParDecisionTree`, `Papers.arxiv_2604_23334.resolveBatch`,
  `Papers.arxiv_2604_23334.parParametricSearch`: parallel batched solver model, median-halving
  batch resolver via `Cslib.Query.select`, and parallel parametric search algorithm.

## Main results

* `Papers.arxiv_2604_23334.interdictionTemplate_eq_opt`,
  `Papers.arxiv_2604_23334.approxInterdictionTemplate_spec` (Figure 4.1 exactness and
  `(1 + ε)`-approximation).
* `Papers.arxiv_2604_23334.knapsackDeletionVal_eq_sub_maxKnapsack`,
  `Papers.arxiv_2604_23334.knapsackDeletionVal_eq_minKnapsack`,
  `Papers.arxiv_2604_23334.fptas_knapsackDeletion_spec` (knapsack equivalence and Cslib FPTAS).
* `Papers.arxiv_2604_23334.seqParametricSearch_correct`,
  `Papers.arxiv_2604_23334.seqParametricSearch_cost_le`,
  `Papers.arxiv_2604_23334.seqParametricSearch_cost_le_quadratic` (Lemma 4.1, sequential).
* `Papers.arxiv_2604_23334.parParametricSearch_correct`,
  `Papers.arxiv_2604_23334.parParametricSearch_cost_le` (Lemma 4.1, parallel).
* `Papers.arxiv_2604_23334.exists_seqDecisionTree_computes`,
  `Papers.arxiv_2604_23334.exists_parDecisionTree_computes` (universal inhabitation for
  every interdiction instance).
-/

public section

namespace Papers.arxiv_2604_23334

open Finset Cslib

universe u

variable {E : Type u}

/-! ### Algorithmic template correctness (Figure 4.1, `fig:alg`) -/

/-- When `Λ > 0`, the strict `2`-approximate candidate family is nonempty because every optimal
solution `S*` belongs to it. -/
theorem strictTwoApproxFamily_nonempty [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f : Finset E → ℝ) {c : Finset E → ℝ} (hc : ∀ A, 0 ≤ c A) {b lam : ℝ} (hc0 : c ∅ ≤ b)
    (hmax : IsLagrangianMaximizer F f c b lam) (hΛ : 0 < lagrangianDual F f c b) :
    (strictTwoApproxFamily F f c lam).Nonempty := by
  obtain ⟨S, R, hopt⟩ := exists_isOptimalSolution hF f hc0
  have ⟨_, hub, hstrict⟩ := setFn_two_approx_witness hF f hc hmax hΛ hopt
  exact ⟨S, mem_strictTwoApproxFamily.mpr ⟨hopt.feasible.mem_feasible, lt_of_le_of_lt hub hstrict⟩⟩

/-- Exactness of the Figure 4.1 algorithmic template for general non-negative set-function
objectives: minimizing `g_b(S)` over `{S ∈ F | f_{λ*}(S) < 2 * L(λ*)}` equals `OPT`. -/
theorem setFn_interdictionTemplate_eq_opt [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f : Finset E → ℝ) {c : Finset E → ℝ} (hc : ∀ A, 0 ≤ c A) {b lam : ℝ}
    (hc0 : c ∅ ≤ b) (hmax : IsLagrangianMaximizer F f c b lam)
    (hΛ : 0 < lagrangianDual F f c b) :
    sInf (knapsackDeletionVal f c b '' (strictTwoApproxFamily F f c lam : Set _)) =
      interdictionOpt F f c b := by
  obtain ⟨Sstar, Rstar, hopt⟩ := exists_isOptimalSolution hF f hc0
  have ⟨_, hub, hstrict⟩ := setFn_two_approx_witness hF f hc hmax hΛ hopt
  have hSstar_mem : Sstar ∈ strictTwoApproxFamily F f c lam :=
    mem_strictTwoApproxFamily.mpr ⟨hopt.feasible.mem_feasible, lt_of_le_of_lt hub hstrict⟩
  have hne : (knapsackDeletionVal f c b '' (strictTwoApproxFamily F f c lam : Set _)).Nonempty :=
    ⟨knapsackDeletionVal f c b Sstar, Sstar, hSstar_mem, rfl⟩
  apply le_antisymm
  · calc sInf (knapsackDeletionVal f c b '' (strictTwoApproxFamily F f c lam : Set _))
        ≤ knapsackDeletionVal f c b Sstar :=
          csInf_le ((strictTwoApproxFamily F f c lam).finite_toSet.image _).bddBelow
            ⟨Sstar, hSstar_mem, rfl⟩
      _ ≤ f (Sstar \ Rstar) := knapsackDeletionVal_le f hopt.feasible.subset hopt.feasible.cost_le
      _ = interdictionOpt F f c b := hopt.eq_opt
  · rw [le_csInf_iff ((strictTwoApproxFamily F f c lam).finite_toSet.image _).bddBelow hne]
    rintro _ ⟨S, hS_mem, rfl⟩
    have hSF : S ∈ F := (mem_strictTwoApproxFamily.mp hS_mem).1
    rw [le_knapsackDeletionVal_iff f hc0]
    intro R hRS hRcost
    exact interdictionOpt_le ⟨hSF, hRS, hRcost⟩

/-- **Figure 4.1 exactness** (`fig:alg`, `main.tex:731-743`, linear case):
enumerating all `S ∈ F` with `w_{λ*}(S) < 2 * L(λ*)` and taking the minimum of `g_b(S)`
computes `OPT` exactly. -/
theorem interdictionTemplate_eq_opt [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (w : E → ℝ) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {b lam : ℝ} (hb : 0 ≤ b)
    (hmax : IsLagrangianMaximizer F (setSum w) (setSum c) b lam)
    (hΛ : 0 < lagrangianDual F (setSum w) (setSum c) b) :
    sInf (knapsackDeletionVal (setSum w) (setSum c) b ''
      (strictTwoApproxFamily F (setSum w) (setSum c) lam : Set _)) =
      interdictionOpt F (setSum w) (setSum c) b :=
  setFn_interdictionTemplate_eq_opt hF (setSum w) (setSum_nonneg hc) (by simpa using hb) hmax hΛ

/-- **Figure 4.1 optimal-pair recovery**: minimizing `g_b(S)` over the strict `2`-approximate
candidates recovers an exact optimal interdiction pair `(S, R)`. -/
theorem exists_optimal_in_strictTwoApproxFamily [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (w : E → ℝ) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {b lam : ℝ} (hb : 0 ≤ b)
    (hmax : IsLagrangianMaximizer F (setSum w) (setSum c) b lam)
    (hΛ : 0 < lagrangianDual F (setSum w) (setSum c) b) :
    ∃ S ∈ strictTwoApproxFamily F (setSum w) (setSum c) lam,
      ∃ R ⊆ S, setSum c R ≤ b ∧ IsOptimalSolution F (setSum w) (setSum c) b S R := by
  have hc0 : setSum c ∅ ≤ b := by simpa using hb
  obtain ⟨S, R, hopt⟩ := exists_isOptimalSolution hF (setSum w) hc0
  exact ⟨S, optimal_solution_strict_two_approx hF w hc hmax hΛ hopt,
    R, hopt.feasible.subset, hopt.feasible.cost_le, hopt⟩

/-- **Figure 4.1 `(1 + ε)`-approximation guarantee** (`main.tex:754-755`):
if `gApprox S` is a `(1 + ε)`-approximation to `g_b(S)` for every enumerated candidate `S`
with `w_{λ*}(S) < 2 * L(λ*)`, then `min_S gApprox S` lies in `[OPT, (1 + ε) * OPT]`. -/
theorem approxInterdictionTemplate_spec [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (w : E → ℝ) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {b lam ε : ℝ} (hb : 0 ≤ b)
    (hmax : IsLagrangianMaximizer F (setSum w) (setSum c) b lam)
    (hΛ : 0 < lagrangianDual F (setSum w) (setSum c) b)
    {gApprox : Finset E → ℝ}
    (hlo : ∀ S ∈ strictTwoApproxFamily F (setSum w) (setSum c) lam,
      knapsackDeletionVal (setSum w) (setSum c) b S ≤ gApprox S)
    (hhi : ∀ S ∈ strictTwoApproxFamily F (setSum w) (setSum c) lam,
      gApprox S ≤ (1 + ε) * knapsackDeletionVal (setSum w) (setSum c) b S) :
    interdictionOpt F (setSum w) (setSum c) b ≤
        sInf (gApprox '' (strictTwoApproxFamily F (setSum w) (setSum c) lam : Set _)) ∧
      sInf (gApprox '' (strictTwoApproxFamily F (setSum w) (setSum c) lam : Set _)) ≤
        (1 + ε) * interdictionOpt F (setSum w) (setSum c) b := by
  have hc0 : setSum c ∅ ≤ b := by simpa using hb
  obtain ⟨Sstar, Rstar, hopt⟩ := exists_isOptimalSolution hF (setSum w) hc0
  have hSstar : Sstar ∈ strictTwoApproxFamily F (setSum w) (setSum c) lam :=
    optimal_solution_strict_two_approx hF w hc hmax hΛ hopt
  set C := strictTwoApproxFamily F (setSum w) (setSum c) lam
  have hne : (gApprox '' (C : Set _)).Nonempty := ⟨gApprox Sstar, Sstar, hSstar, rfl⟩
  have hbdd : BddBelow (gApprox '' (C : Set _)) := (C.finite_toSet.image gApprox).bddBelow
  constructor
  · rw [le_csInf_iff hbdd hne]
    rintro _ ⟨S, hS, rfl⟩
    have hSF : S ∈ F := (mem_strictTwoApproxFamily.mp hS).1
    have hopt_le_gb : interdictionOpt F (setSum w) (setSum c) b ≤
        knapsackDeletionVal (setSum w) (setSum c) b S := by
      rw [le_knapsackDeletionVal_iff (setSum w) hc0]
      intro R hRS hRcost
      exact interdictionOpt_le ⟨hSF, hRS, hRcost⟩
    exact hopt_le_gb.trans (hlo S hS)
  · have hgb_eq : knapsackDeletionVal (setSum w) (setSum c) b Sstar =
        interdictionOpt F (setSum w) (setSum c) b := by
      apply le_antisymm
      · exact (knapsackDeletionVal_le (setSum w) hopt.feasible.subset
          hopt.feasible.cost_le).trans_eq hopt.eq_opt
      · rw [le_knapsackDeletionVal_iff (setSum w) hc0]
        intro R hRS hRcost
        exact interdictionOpt_le ⟨hopt.feasible.mem_feasible, hRS, hRcost⟩
    calc sInf (gApprox '' (C : Set _))
        ≤ gApprox Sstar := csInf_le hbdd ⟨Sstar, hSstar, rfl⟩
      _ ≤ (1 + ε) * knapsackDeletionVal (setSum w) (setSum c) b Sstar := hhi Sstar hSstar
      _ = (1 + ε) * interdictionOpt F (setSum w) (setSum c) b := by rw [hgb_eq]

/-! ### Equivalence of `g_b(S)` with 0-1 knapsack and Cslib FPTAS bridge -/

/-- Exact equivalence of `g_b(S)` with 0-1 maximization knapsack (`main.tex:603-604, 738`):
`g_b(S) = w(S) - max { w(R) | R ⊆ S, c(R) ≤ b }`. -/
theorem knapsackDeletionVal_eq_sub_maxKnapsack [DecidableEq E] (w c : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (S : Finset E) :
    knapsackDeletionVal (setSum w) (setSum c) b S =
      setSum w S - sSup (setSum w '' ((S.powerset.filter fun R ↦ setSum c R ≤ b) : Set _)) := by
  classical
  set A := S.powerset.filter fun R ↦ setSum c R ≤ b
  have hneA : A.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simpa using hb⟩⟩
  have hbddA : BddAbove (setSum w '' (A : Set _)) := (A.finite_toSet.image _).bddAbove
  have hc0 : setSum c ∅ ≤ b := by simpa using hb
  apply le_antisymm
  · obtain ⟨R, hRA, hRmax⟩ := Finset.exists_max_image A (setSum w) hneA
    have hsup_eq : sSup (setSum w '' (A : Set _)) = setSum w R := by
      apply le_antisymm
      · exact csSup_le (hneA.to_set.image _) (by rintro _ ⟨R', hR', rfl⟩; exact hRmax R' hR')
      · exact le_csSup hbddA ⟨R, hRA, rfl⟩
    obtain ⟨hRS, hRcost⟩ := Finset.mem_filter.mp hRA
    have hRS' : R ⊆ S := Finset.mem_powerset.mp hRS
    rw [hsup_eq]
    have hsub : setSum w (S \ R) = setSum w S - setSum w R := by
      linarith [setSum_sdiff_add_setSum w hRS']
    rw [← hsub]
    exact knapsackDeletionVal_le (setSum w) hRS' hRcost
  · rw [le_knapsackDeletionVal_iff (setSum w) hc0]
    intro R hRS hRcost
    have hRA : R ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRS, hRcost⟩
    have hle : setSum w R ≤ sSup (setSum w '' (A : Set _)) := le_csSup hbddA ⟨R, hRA, rfl⟩
    linarith [setSum_sdiff_add_setSum w hRS]

/-- Exact equivalence of `g_b(S)` with 0-1 covering (min-)knapsack:
`g_b(S) = min { w(K) | K ⊆ S, c(S) - b ≤ c(K) }`. -/
theorem knapsackDeletionVal_eq_minKnapsack [DecidableEq E] (w c : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (S : Finset E) :
    knapsackDeletionVal (setSum w) (setSum c) b S =
      sInf (setSum w '' ((S.powerset.filter fun K ↦ setSum c S - b ≤ setSum c K) : Set _)) := by
  classical
  set B := S.powerset.filter fun K ↦ setSum c S - b ≤ setSum c K
  have hneB : B.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl S), by linarith⟩⟩
  have hbddB : BddBelow (setSum w '' (B : Set _)) := (B.finite_toSet.image _).bddBelow
  have hc0 : setSum c ∅ ≤ b := by simpa using hb
  apply le_antisymm
  · rw [le_csInf_iff hbddB (hneB.to_set.image _)]
    rintro _ ⟨K, hKB, rfl⟩
    obtain ⟨hKS, hKcost⟩ := Finset.mem_filter.mp hKB
    have hKS' : K ⊆ S := Finset.mem_powerset.mp hKS
    have hRsub : S \ K ⊆ S := Finset.sdiff_subset
    have hRcost : setSum c (S \ K) ≤ b := by
      linarith [setSum_sdiff_add_setSum c hKS']
    have hsdiff : S \ (S \ K) = K := Finset.sdiff_sdiff_eq_self hKS'
    simpa only [hsdiff] using knapsackDeletionVal_le (setSum w) hRsub hRcost
  · rw [le_knapsackDeletionVal_iff (setSum w) hc0]
    intro R hRS hRcost
    have hKB : S \ R ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      linarith [setSum_sdiff_add_setSum c hRS]
    exact csInf_le hbddB ⟨S \ R, hKB, rfl⟩

/-- Bridge to `Cslib.Algorithms.Lean.Knapsack.fptas`: on any finite set `S` with `ℕ`-valued
weights `w`, costs `c`, and budget `b`, running Cslib's knapsack FPTAS on the item list
`S.toList.map (fun e ↦ (c e, w e))` produces a budget-feasible deleted sublist whose total
weight is at least `(1 - ε)` times the optimal deletable weight `w(S) - g_b(S)`. -/
theorem fptas_knapsackDeletion_spec [DecidableEq E] (w c : E → ℕ) (b : ℕ) (S : Finset E)
    {ε : ℝ} (hε : 0 < ε) :
    let items := S.toList.map fun e ↦ (c e, w e)
    let sol := Cslib.Algorithms.Lean.Knapsack.fptas ⌈ε⁻¹⌉₊ (items, b)
    (sol.map Prod.fst).sum ≤ b ∧
      (1 - ε) * (setSum (fun e ↦ (w e : ℝ)) S -
        knapsackDeletionVal (setSum fun e ↦ (w e : ℝ)) (setSum fun e ↦ (c e : ℝ)) (b : ℝ) S) ≤
        ((sol.map Prod.snd).sum : ℝ) := by
  intro items sol
  constructor
  · exact Cslib.Algorithms.Lean.Knapsack.sum_map_fst_fptas_le ⌈ε⁻¹⌉₊ (items, b)
  · have hc0 : setSum (fun e ↦ (c e : ℝ)) ∅ ≤ (b : ℝ) := by simp
    obtain ⟨R, hRS, hRcost, hRval⟩ :=
      exists_knapsackDeletionVal_attainer (setSum fun e ↦ (w e : ℝ)) hc0 S
    have hsub_val : setSum (fun e ↦ (w e : ℝ)) S -
        knapsackDeletionVal (setSum fun e ↦ (w e : ℝ)) (setSum fun e ↦ (c e : ℝ)) (b : ℝ) S =
        setSum (fun e ↦ (w e : ℝ)) R := by
      rw [← hRval]
      linarith [setSum_sdiff_add_setSum (fun e ↦ (w e : ℝ)) hRS]
    rw [hsub_val]
    -- Represent `R ⊆ S` as a sublist of `S.toList`.
    let rList : List E := S.toList.filter fun e ↦ decide (e ∈ R)
    have hrList_sub : List.Sublist rList S.toList := List.filter_sublist
    have hrList_nodup : rList.Nodup := (Finset.nodup_toList S).sublist hrList_sub
    have hrList_toFinset : rList.toFinset = R := by
      ext e
      simp only [rList, List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq,
        and_iff_right_iff_imp]
      exact fun heR ↦ hRS heR
    let s : List (ℕ × ℕ) := rList.map fun e ↦ (c e, w e)
    have hs_sub : List.Sublist s items := hrList_sub.map _
    have hs_fst : (s.map Prod.fst).sum = ∑ e ∈ R, c e := by
      rw [← hrList_toFinset, List.sum_toFinset _ hrList_nodup]
      simp [s, Function.comp_def]
    have hs_snd : (s.map Prod.snd).sum = ∑ e ∈ R, w e := by
      rw [← hrList_toFinset, List.sum_toFinset _ hrList_nodup]
      simp [s, Function.comp_def]
    have hs_cost : (s.map Prod.fst).sum ≤ b := by
      rw [hs_fst]
      have hcast : ((∑ e ∈ R, c e : ℕ) : ℝ) ≤ (b : ℝ) := by
        rwa [← setSum_natCast]
      exact_mod_cast hcast
    have hfptas :=
      Cslib.Algorithms.Lean.Knapsack.one_sub_mul_value_le_fptas hε (x := (items, b)) hs_sub hs_cost
    have hcast_w : setSum (fun e ↦ (w e : ℝ)) R = ((s.map Prod.snd).sum : ℝ) := by
      rw [hs_snd, setSum_natCast]
    rw [hcast_w]
    exact hfptas

/-! ### Lemma 4.1 (`lem:para`): Parametric search in `Cslib.FreeM` -/

/-- Query signature for parametric search:
* `le a b`: real order comparison `a ≤ b` (cost `1`),
* `decide r`: fixed-`λ` oracle comparing `r` to the maximizers of `Φ` (cost `S`). -/
inductive ParamQuery : Type → Type
  /-- Elementwise comparison `a ≤ b` on candidate thresholds. -/
  | le (a b : ℝ) : ParamQuery Bool
  /-- Fixed-`λ` decision oracle query at threshold `r`. -/
  | decide (r : ℝ) : ParamQuery Ordering

/-- Lift a `Cslib.Query.LEQuery ℝ` comparison program (such as `Cslib.Query.select` or
`Cslib.Query.partition3`) into `ParamQuery`. -/
def liftLE {α : Type} (p : FreeM (Cslib.Query.LEQuery ℝ) α) : FreeM ParamQuery α :=
  p.liftM fun | .le a b => FreeM.lift (.le a b)

/-- Restrict a `ParamQuery` oracle to its `LEQuery ℝ` component. -/
def ParamQuery.toLEOracle (oracle : {ι : Type} → ParamQuery ι → ι) :
    {ι : Type} → Cslib.Query.LEQuery ℝ ι → ι
  | _, .le a b => oracle (.le a b)

/-- Restrict a `ParamQuery` weight function to its `LEQuery ℝ` component. -/
def ParamQuery.toLEWeight (weight : {ι : Type} → ParamQuery ι → ℕ) :
    {ι : Type} → Cslib.Query.LEQuery ℝ ι → ℕ
  | _, .le a b => weight (.le a b)

theorem eval_liftLE {α : Type} (oracle : {ι : Type} → ParamQuery ι → ι)
    (p : FreeM (Cslib.Query.LEQuery ℝ) α) :
    (liftLE p).eval oracle = p.eval (ParamQuery.toLEOracle oracle) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change (FreeM.lift (.le a b) >>= fun x ↦ liftLE (cont x)).eval oracle = _
      rw [FreeM.eval_liftBind, ih]
      rfl

theorem cost_liftLE {α : Type} (oracle : {ι : Type} → ParamQuery ι → ι)
    (weight : {ι : Type} → ParamQuery ι → ℕ) (p : FreeM (Cslib.Query.LEQuery ℝ) α) :
    (liftLE p).cost oracle weight =
      p.cost (ParamQuery.toLEOracle oracle) (ParamQuery.toLEWeight weight) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change (FreeM.lift (.le a b) >>= fun x ↦ liftLE (cont x)).cost oracle weight = _
      rw [FreeM.cost_liftBind, ih]
      rfl

/-- Cost model charging `1` per threshold comparison (`le`) and `S` per fixed-`λ` solver call
(`decide`). -/
def paramWeight (S : ℕ) : {ι : Type} → ParamQuery ι → ℕ
  | _, .le _ _ => 1
  | _, .decide _ => S

theorem cost_liftLE_paramWeight {α : Type} (oracle : {ι : Type} → ParamQuery ι → ι) (S : ℕ)
    (p : FreeM (Cslib.Query.LEQuery ℝ) α) :
    (liftLE p).cost oracle (paramWeight S) = p.countQueries (ParamQuery.toLEOracle oracle) := by
  rw [cost_liftLE, FreeM.countQueries_eq_cost_one]
  congr 1
  funext ι op
  cases op
  rfl

/-- Concrete `ParamQuery` oracle for an interdiction instance `(F, f, c, b)`, answering
comparisons via `≤` on `ℝ` and decision queries via `maximizerCompare F f c b`. -/
noncomputable def paramOracle [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (b : ℝ) : {ι : Type} → ParamQuery ι → ι
  | _, .le a b' => by classical exact decide (a ≤ b')
  | _, .decide r => maximizerCompare F f c b r

/-- Membership in the open interval `(lo, ∞)` (when `hi = none`) or `(lo, h)` (when
`hi = some h`). -/
def InOpenInterval (lo : ℝ) (hi : Option ℝ) (x : ℝ) : Prop :=
  lo < x ∧ match hi with | none => True | some h => x < h

/-- Canonical interior point of a nonempty open interval `(lo, hi)`. -/
noncomputable def intervalMidpoint (lo : ℝ) : Option ℝ → ℝ
  | none => lo + 1
  | some h => (lo + h) / 2

/-- Core affine-leaf lemma for parametric search: if every maximizer of `Φ` lies strictly inside
the open interval `(lo, hi) ⊆ (0, ∞)`, a maximizer exists, and `L(λ)` is affine on `(lo, hi)`,
then `intervalMidpoint lo hi` is an exact maximizer of `Φ` on `[0, ∞)`. -/
theorem affine_on_openInterval_midpoint_isMaximizer [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) {f c : Finset E → ℝ} {b lo a d : ℝ} {hi : Option ℝ}
    (hlo : 0 ≤ lo)
    (hex : ∃ lam, IsLagrangianMaximizer F f c b lam)
    (hinv : ∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo hi lam)
    (haff : ∀ x, InOpenInterval lo hi x → innerMin F f c x = a * x + d) :
    IsLagrangianMaximizer F f c b (intervalMidpoint lo hi) := by
  obtain ⟨lam, hmax⟩ := hex
  have hlam_in : InOpenInterval lo hi lam := hinv lam hmax
  have hmid_in : InOpenInterval lo hi (intervalMidpoint lo hi) := by
    cases hi with
    | none => exact ⟨by simp only [intervalMidpoint]; linarith, trivial⟩
    | some h =>
      have hlo_lt_h : lo < h := lt_trans hlam_in.1 hlam_in.2
      exact ⟨by simp only [intervalMidpoint]; linarith, by simp only [intervalMidpoint]; linarith⟩
  have hPhi_on : ∀ x, InOpenInterval lo hi x →
      lagrangianRelaxation F f c b x = (a - b) * x + d := by
    intro x hx
    rw [lagrangianRelaxation_eq_innerMin_sub hF, haff x hx]
    ring
  -- Find `ε > 0` such that `lam ± ε ∈ (lo, hi)`.
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ InOpenInterval lo hi (lam - ε) ∧
      InOpenInterval lo hi (lam + ε) := by
    cases hi with
    | none =>
      refine ⟨(lam - lo) / 2, by linarith [hlam_in.1], ?_, ?_⟩
      · exact ⟨by linarith [hlam_in.1], trivial⟩
      · exact ⟨by linarith [hlam_in.1], trivial⟩
    | some h =>
      set ε := min ((lam - lo) / 2) ((h - lam) / 2)
      have hε_pos : 0 < ε := lt_min (by linarith [hlam_in.1]) (by linarith [hlam_in.2])
      have hε_lo : ε ≤ (lam - lo) / 2 := min_le_left _ _
      have hε_hi : ε ≤ (h - lam) / 2 := min_le_right _ _
      refine ⟨ε, hε_pos, ?_, ?_⟩
      · exact ⟨by linarith [hlam_in.1], by linarith [hlam_in.2]⟩
      · exact ⟨by linarith [hlam_in.1], by linarith [hlam_in.2]⟩
  obtain ⟨ε, hε_pos, hminus_in, hplus_in⟩ := hex_eps
  have hle_plus : lagrangianRelaxation F f c b (lam + ε) ≤ lagrangianRelaxation F f c b lam :=
    hmax.le_of_nonneg (lam + ε) (by linarith [hlo, hplus_in.1])
  have hle_minus : lagrangianRelaxation F f c b (lam - ε) ≤ lagrangianRelaxation F f c b lam :=
    hmax.le_of_nonneg (lam - ε) (by linarith [hlo, hminus_in.1])
  rw [hPhi_on _ hplus_in, hPhi_on _ hlam_in] at hle_plus
  rw [hPhi_on _ hminus_in, hPhi_on _ hlam_in] at hle_minus
  have hslop : a - b = 0 := by nlinarith
  have hmid_val : lagrangianRelaxation F f c b (intervalMidpoint lo hi) =
      lagrangianRelaxation F f c b lam := by
    rw [hPhi_on _ hmid_in, hPhi_on _ hlam_in, hslop]
    ring
  refine ⟨by linarith [hlo, hmid_in.1], fun μ hμ ↦ ?_⟩
  rw [hmid_val]
  exact hmax.le_of_nonneg μ hμ

/-! #### Sequential parametric search (`O(S^2)`) -/

/-- A sequential comparison-based decision tree for computing a piecewise-affine function
`L(λ)` for fixed `λ ≥ 0`: each internal node branches on comparing `λ` against a critical
threshold `r`, and each leaf outputs an affine expression `slope * λ + intercept`. -/
inductive SeqDecisionTree : Type
  /-- Output the affine formula `slope * λ + intercept`. -/
  | leaf (slope intercept : ℝ) : SeqDecisionTree
  /-- Compare `λ` against `threshold` (`<`, `=`, `>`). -/
  | branch (threshold : ℝ) (ltBranch eqBranch gtBranch : SeqDecisionTree) : SeqDecisionTree

/-- Depth (worst-case number of comparison steps) of a `SeqDecisionTree`. -/
def SeqDecisionTree.depth : SeqDecisionTree → ℕ
  | .leaf _ _ => 0
  | .branch _ l e g => 1 + max l.depth (max e.depth g.depth)

/-- Evaluate a `SeqDecisionTree` at a fixed real parameter `x`. -/
noncomputable def SeqDecisionTree.evalAt : SeqDecisionTree → ℝ → ℝ
  | .leaf a d, x => a * x + d
  | .branch r l e g, x =>
    by classical exact if x < r then l.evalAt x else if x = r then e.evalAt x else g.evalAt x

/-- `t` computes `L(λ)` for every `λ ≥ 0`. -/
def SeqDecisionTree.Computes (t : SeqDecisionTree) (L : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → t.evalAt x = L x

/-- Inner loop of sequential parametric search maintaining open interval `(lo, hi)`. -/
noncomputable def seqSearchAux : SeqDecisionTree → ℝ → Option ℝ → FreeM ParamQuery ℝ
  | .leaf _ _, lo, hi => pure (intervalMidpoint lo hi)
  | .branch r l _ g, lo, hi => do
    if ← FreeM.lift (.le r lo) then
      seqSearchAux g lo hi
    else
      match hi with
      | some h =>
        if ← FreeM.lift (.le h r) then
          seqSearchAux l lo (some h)
        else
          match ← FreeM.lift (.decide r) with
          | .eq => pure r
          | .gt => seqSearchAux g r (some h)
          | .lt => seqSearchAux l lo (some r)
      | none =>
        match ← FreeM.lift (.decide r) with
        | .eq => pure r
        | .gt => seqSearchAux g r none
        | .lt => seqSearchAux l lo (some r)

/-- Sequential parametric search (**Lemma 4.1**, first part): tests `0`, then simulates the
sequential decision tree `t` symbolically on the unknown maximizer `λ*`. -/
noncomputable def seqParametricSearch (t : SeqDecisionTree) : FreeM ParamQuery ℝ := do
  match ← FreeM.lift (.decide 0) with
  | .eq => pure 0
  | .gt => seqSearchAux t 0 none
  | .lt => pure 0

private theorem seqSearchAux_cost_le (oracle : {ι : Type} → ParamQuery ι → ι) (S : ℕ)
    (t : SeqDecisionTree) (lo : ℝ) (hi : Option ℝ) :
    (seqSearchAux t lo hi).cost oracle (paramWeight S) ≤ t.depth * (S + 2) := by
  induction t generalizing lo hi with
  | leaf a d =>
    simp [seqSearchAux, SeqDecisionTree.depth]
  | branch r l e g ihl _ ihg =>
    simp only [seqSearchAux, SeqDecisionTree.depth]
    rw [FreeM.cost_liftBind]
    simp only [paramWeight]
    have hl : l.depth ≤ max l.depth (max e.depth g.depth) := le_max_left _ _
    have hg : g.depth ≤ max l.depth (max e.depth g.depth) :=
      (le_max_right _ _).trans (le_max_right _ _)
    split_ifs
    · have hrec := ihg lo hi
      have hmul : g.depth * (S + 2) ≤ max l.depth (max e.depth g.depth) * (S + 2) :=
        Nat.mul_le_mul_right _ hg
      linarith
    · cases hi with
      | none =>
        rw [FreeM.cost_liftBind]
        simp only [paramWeight]
        cases oracle (.decide r) with
        | eq =>
          simp only [FreeM.cost_pure]
          nlinarith
        | gt =>
          have hrec := ihg r none
          have hmul : g.depth * (S + 2) ≤ max l.depth (max e.depth g.depth) * (S + 2) :=
            Nat.mul_le_mul_right _ hg
          linarith
        | lt =>
          have hrec := ihl lo (some r)
          have hmul : l.depth * (S + 2) ≤ max l.depth (max e.depth g.depth) * (S + 2) :=
            Nat.mul_le_mul_right _ hl
          linarith
      | some h =>
        rw [FreeM.cost_liftBind]
        simp only [paramWeight]
        split_ifs
        · have hrec := ihl lo (some h)
          have hmul : l.depth * (S + 2) ≤ max l.depth (max e.depth g.depth) * (S + 2) :=
            Nat.mul_le_mul_right _ hl
          linarith
        · rw [FreeM.cost_liftBind]
          simp only [paramWeight]
          cases oracle (.decide r) with
          | eq =>
            simp only [FreeM.cost_pure]
            nlinarith
          | gt =>
            have hrec := ihg r (some h)
            have hmul : g.depth * (S + 2) ≤ max l.depth (max e.depth g.depth) * (S + 2) :=
              Nat.mul_le_mul_right _ hg
            linarith
          | lt =>
            have hrec := ihl lo (some r)
            have hmul : l.depth * (S + 2) ≤ max l.depth (max e.depth g.depth) * (S + 2) :=
              Nat.mul_le_mul_right _ hl
            linarith

/-- **Lemma 4.1, Part 1 (cost bound)** (`lem:para`, `main.tex:748-749`):
for every oracle, `seqParametricSearch t` has weighted cost at most `S + t.depth * (S + 2)`. -/
theorem seqParametricSearch_cost_le (oracle : {ι : Type} → ParamQuery ι → ι) (S : ℕ)
    (t : SeqDecisionTree) :
    (seqParametricSearch t).cost oracle (paramWeight S) ≤ S + t.depth * (S + 2) := by
  simp only [seqParametricSearch]
  rw [FreeM.cost_liftBind]
  simp only [paramWeight]
  cases oracle (.decide 0) with
  | eq => simp
  | lt => simp
  | gt => exact Nat.add_le_add_left (seqSearchAux_cost_le oracle S t 0 none) S

/-- Quadratic `O(S^2)` bound when `t.depth ≤ S` and `1 ≤ S` (`main.tex:749`). -/
theorem seqParametricSearch_cost_le_quadratic (oracle : {ι : Type} → ParamQuery ι → ι) {S : ℕ}
    (hS : 1 ≤ S) {t : SeqDecisionTree} (hd : t.depth ≤ S) :
    (seqParametricSearch t).cost oracle (paramWeight S) ≤ 4 * S ^ 2 := by
  have h1 := seqParametricSearch_cost_le oracle S t
  have h2 : t.depth * (S + 2) ≤ S * (S + 2) := Nat.mul_le_mul_right _ hd
  nlinarith

private theorem seqSearchAux_correct [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} {b : ℝ}
    (hex : ∃ lam, IsLagrangianMaximizer F f c b lam)
    (t : SeqDecisionTree) {lo : ℝ} {hi : Option ℝ}
    (hlo : 0 ≤ lo)
    (hinv : ∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo hi lam)
    (hcomp : ∀ x, InOpenInterval lo hi x → t.evalAt x = innerMin F f c x) :
    IsLagrangianMaximizer F f c b ((seqSearchAux t lo hi).eval (paramOracle F f c b)) := by
  classical
  induction t generalizing lo hi with
  | leaf a d =>
    simp only [seqSearchAux, FreeM.eval_pure]
    exact affine_on_openInterval_midpoint_isMaximizer hF hlo hex hinv fun x hx ↦ (hcomp x hx).symm
  | branch r l e g ihl _ ihg =>
    simp only [seqSearchAux]
    rw [FreeM.eval_liftBind]
    change IsLagrangianMaximizer F f c b
      ((if decide (r ≤ lo) then seqSearchAux g lo hi else _).eval (paramOracle F f c b))
    split_ifs with hrlo
    · have hrlo' : r ≤ lo := of_decide_eq_true hrlo
      refine ihg hlo hinv fun x hx ↦ ?_
      have hgt : r < x := lt_of_le_of_lt hrlo' hx.1
      have hev := hcomp x hx
      simp only [SeqDecisionTree.evalAt, not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte] at hev
      exact hev
    · have hlo_lt_r : lo < r := not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hrlo))
      cases hi with
      | none =>
        rw [FreeM.eval_liftBind]
        cases hdec : paramOracle F f c b (.decide r) with
        | eq =>
          simp only [FreeM.eval_pure]
          exact maximizerCompare_eq hF f c b r hdec
        | gt =>
          refine ihg (le_trans hlo hlo_lt_r.le) (fun lam hmax ↦
            ⟨maximizerCompare_gt hF f c b r hdec hmax, trivial⟩) (fun x hx ↦ ?_)
          have hgt : r < x := hx.1
          have hev := hcomp x ⟨lt_trans hlo_lt_r hgt, trivial⟩
          simp only [SeqDecisionTree.evalAt, not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte] at hev
          exact hev
        | lt =>
          refine ihl hlo (fun lam hmax ↦
            ⟨(hinv lam hmax).1, maximizerCompare_lt hF f c b r hdec hmax⟩) (fun x hx ↦ ?_)
          have hev := hcomp x ⟨hx.1, trivial⟩
          simp only [SeqDecisionTree.evalAt, hx.2, ↓reduceIte] at hev
          exact hev
      | some h =>
        rw [FreeM.eval_liftBind]
        change IsLagrangianMaximizer F f c b
          ((if decide (h ≤ r) then seqSearchAux l lo (some h) else _).eval (paramOracle F f c b))
        split_ifs with hhr
        · have hhr' : h ≤ r := of_decide_eq_true hhr
          refine ihl hlo hinv fun x hx ↦ ?_
          have hlt : x < r := lt_of_lt_of_le hx.2 hhr'
          have hev := hcomp x hx
          simp only [SeqDecisionTree.evalAt, hlt, ↓reduceIte] at hev
          exact hev
        · have hr_lt_h : r < h := not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hhr))
          rw [FreeM.eval_liftBind]
          cases hdec : paramOracle F f c b (.decide r) with
          | eq =>
            simp only [FreeM.eval_pure]
            exact maximizerCompare_eq hF f c b r hdec
          | gt =>
            refine ihg (le_trans hlo hlo_lt_r.le) (fun lam hmax ↦
              ⟨maximizerCompare_gt hF f c b r hdec hmax, (hinv lam hmax).2⟩) (fun x hx ↦ ?_)
            have hgt : r < x := hx.1
            have hev := hcomp x ⟨lt_trans hlo_lt_r hgt, hx.2⟩
            simp only [SeqDecisionTree.evalAt, not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte] at hev
            exact hev
          | lt =>
            refine ihl hlo (fun lam hmax ↦
              ⟨(hinv lam hmax).1, maximizerCompare_lt hF f c b r hdec hmax⟩) (fun x hx ↦ ?_)
            have hev := hcomp x ⟨hx.1, lt_trans hx.2 hr_lt_h⟩
            simp only [SeqDecisionTree.evalAt, hx.2, ↓reduceIte] at hev
            exact hev

/-- **Lemma 4.1, Part 1 (correctness)** (`lem:para`, `main.tex:748-749`):
if `t` computes `L(λ)` for all `λ ≥ 0` and a finite maximizer exists (e.g. whenever `f, c ≥ 0`,
`c(∅) = 0`, `b ≥ 0`), then `seqParametricSearch t` returns an exact maximizer `λ*` of `Φ`. -/
theorem seqParametricSearch_correct [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} {b : ℝ}
    (hex : ∃ lam, IsLagrangianMaximizer F f c b lam)
    {t : SeqDecisionTree} (ht : t.Computes (innerMin F f c)) :
    IsLagrangianMaximizer F f c b ((seqParametricSearch t).eval (paramOracle F f c b)) := by
  simp only [seqParametricSearch]
  rw [FreeM.eval_liftBind]
  cases hdec : paramOracle F f c b (.decide 0) with
  | eq =>
    simp only [FreeM.eval_pure]
    exact maximizerCompare_eq hF f c b 0 hdec
  | gt =>
    exact seqSearchAux_correct hF hex t le_rfl
      (fun lam hmax ↦ ⟨maximizerCompare_gt hF f c b 0 hdec hmax, trivial⟩)
      (fun x hx ↦ ht x hx.1.le)
  | lt =>
    obtain ⟨lam, hmax⟩ := hex
    have hlt := maximizerCompare_lt hF f c b 0 hdec hmax
    linarith [hmax.nonneg]

/-! #### Parallel parametric search (`O(S * T * log P + T * P)`) -/

/-- A parallel comparison-based decision tree: each internal round issues a batch of independent
thresholds `thresholds : List ℝ` to compare against `λ`, and selects the next tree from the
resulting list of comparison outcomes (`compare λ r`). -/
inductive ParDecisionTree : Type
  /-- Output the affine formula `slope * λ + intercept`. -/
  | leaf (slope intercept : ℝ) : ParDecisionTree
  /-- Issue a parallel batch of threshold comparisons and branch on their outcomes. -/
  | round (thresholds : List ℝ) (next : List Ordering → ParDecisionTree) : ParDecisionTree

/-- Inductive predicate asserting that a `ParDecisionTree` has at most `T` parallel rounds and
at most `P` comparisons per round. -/
inductive ParDecisionTree.HasBounds (P : ℕ) : ℕ → ParDecisionTree → Prop
  /-- A leaf uses `0` rounds (hence `≤ T` rounds for any `T`). -/
  | leaf (a d : ℝ) (T : ℕ) : HasBounds P T (.leaf a d)
  /-- A parallel round with at most `P` comparisons and every continuation bounded by `T`. -/
  | round (ts : List ℝ) (next : List Ordering → ParDecisionTree) (T : ℕ)
      (hlen : ts.length ≤ P) (hnext : ∀ outs, HasBounds P T (next outs)) :
      HasBounds P (T + 1) (.round ts next)

/-- Evaluate a `ParDecisionTree` at a fixed real parameter `x`. -/
noncomputable def ParDecisionTree.evalAt : ParDecisionTree → ℝ → ℝ
  | .leaf a d, x => a * x + d
  | .round ts next, x =>
    by classical exact (next (ts.map fun r ↦ compare x r)).evalAt x

/-- `t` computes `L(λ)` for every `λ ≥ 0`. -/
def ParDecisionTree.Computes (t : ParDecisionTree) (L : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → t.evalAt x = L x

/-- Median-halving batch resolver built directly on `Cslib.Query.select` and
`Cslib.Query.partition3`: narrows `(lo, hi)` so that either an exact maximizer `r` is found
(`.inl r`) or no threshold in `xs` remains inside `(lo', hi')` (`.inr (lo', hi')`). -/
def resolveBatch (xs : List ℝ) (lo : ℝ) (hi : Option ℝ) :
    FreeM ParamQuery (ℝ ⊕ (ℝ × Option ℝ)) :=
  if _hxs : xs.length = 0 then
    pure (.inr (lo, hi))
  else
    liftLE (Cslib.Query.select (xs.length / 2) xs) >>= fun opt ↦
      match opt with
      | none => pure (.inr (lo, hi))
      | some p =>
        liftLE (Cslib.Query.partition3 p xs) >>= fun
          | (L, _, G) =>
            FreeM.lift (.decide p) >>= fun ord ↦
              match ord with
              | .eq => pure (.inl p)
              | .gt =>
                if _hG : G.length ≤ xs.length / 2 then
                  FreeM.lift (.le lo p) >>= fun b ↦
                    if b = true then resolveBatch G p hi else resolveBatch G lo hi
                else
                  pure (.inr (lo, hi))
              | .lt =>
                if _hL : L.length ≤ xs.length / 2 then
                  match hi with
                  | none => resolveBatch L lo (some p)
                  | some h =>
                    FreeM.lift (.le p h) >>= fun b ↦
                      if b = true then resolveBatch L lo (some p) else resolveBatch L lo (some h)
                else
                  pure (.inr (lo, hi))
termination_by xs.length
decreasing_by all_goals omega

/-- Resolve all outcomes of a batch `ts` once every threshold lies outside `(lo, hi)`:
`r ≤ lo` yields `.gt` (meaning `λ* > r`), otherwise `.lt` (meaning `λ* < r`). -/
def resolveOutcomes : List ℝ → ℝ → FreeM ParamQuery (List Ordering)
  | [], _ => pure []
  | r :: rs, lo => do
    let o := if ← FreeM.lift (.le r lo) then Ordering.gt else Ordering.lt
    let os ← resolveOutcomes rs lo
    pure (o :: os)

/-- Inner loop of parallel parametric search simulating a `ParDecisionTree`. -/
noncomputable def parSearchAux : ParDecisionTree → ℝ → Option ℝ → FreeM ParamQuery ℝ
  | .leaf _ _, lo, hi => pure (intervalMidpoint lo hi)
  | .round ts next, lo, hi => do
    match ← resolveBatch ts lo hi with
    | .inl r => pure r
    | .inr (lo', hi') =>
      let outs ← resolveOutcomes ts lo'
      parSearchAux (next outs) lo' hi'

/-- Parallel parametric search (**Lemma 4.1**, second part, Megiddo / Salowe):
tests `0`, then simulates a parallel comparison-based decision tree `t` round by round using
median halving (`Cslib.Query.select`). -/
noncomputable def parParametricSearch (t : ParDecisionTree) : FreeM ParamQuery ℝ := do
  match ← FreeM.lift (.decide 0) with
  | .eq => pure 0
  | .gt => parSearchAux t 0 none
  | .lt => pure 0

/-- Exact cost bound for `resolveBatch` under ANY oracle: at most `Nat.log 2 m + 1` oracle
calls (cost `S` each) and `80 * m` threshold comparisons (cost `1` each). -/
theorem resolveBatch_cost_le (oracle : {ι : Type} → ParamQuery ι → ι) (S : ℕ)
    (xs : List ℝ) (lo : ℝ) (hi : Option ℝ) :
    (resolveBatch xs lo hi).cost oracle (paramWeight S) ≤
      if xs.length = 0 then 0 else S * (Nat.log 2 xs.length + 1) + 80 * xs.length := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs lo hi with
  | ind n ih =>
    subst hn
    rw [resolveBatch]
    split_ifs with h0
    · simp
    · have hpos : 0 < xs.length := Nat.pos_of_ne_zero h0
      rw [FreeM.cost_bind, cost_liftLE_paramWeight]
      have hsel : (Cslib.Query.select (xs.length / 2) xs).countQueries
          (ParamQuery.toLEOracle oracle) ≤ 37 * xs.length :=
        Cslib.Query.select_countQueries_le _ _ _
      cases hopt : (liftLE (Cslib.Query.select (xs.length / 2) xs)).eval oracle with
      | none =>
        simp only [FreeM.cost_pure, add_zero]
        omega
      | some p =>
        simp only [FreeM.cost_bind, cost_liftLE_paramWeight]
        have hpart : (Cslib.Query.partition3 p xs).countQueries
            (ParamQuery.toLEOracle oracle) ≤ 2 * xs.length :=
          Cslib.Query.partition3_countQueries_le _ _ _
        rcases hres : (liftLE (Cslib.Query.partition3 p xs)).eval oracle with ⟨L, E', G⟩
        simp only [FreeM.cost_lift, FreeM.eval_lift, paramWeight]
        have hstep_bound : ∀ {m : ℕ} (hm : m ≤ xs.length / 2),
            (if m = 0 then 0 else S * (Nat.log 2 m + 1) + 80 * m) + (S + 40 * xs.length) ≤
              S * (Nat.log 2 xs.length + 1) + 80 * xs.length := by
          intro m hm
          split_ifs with hm0
          · have h1 : 1 ≤ Nat.log 2 xs.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
            have hS : S ≤ S * (Nat.log 2 xs.length + 1) := by nlinarith
            omega
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have h2le : 2 ≤ xs.length := by omega
            have hlog_mono : Nat.log 2 m ≤ Nat.log 2 (xs.length / 2) := Nat.log_mono_right hm
            have hlog_eq : Nat.log 2 xs.length = Nat.log 2 (xs.length / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by omega) h2le
            have hlog_le : Nat.log 2 m + 1 ≤ Nat.log 2 xs.length := by omega
            have hS_le : S * (Nat.log 2 m + 1) + S ≤ S * (Nat.log 2 xs.length + 1) := by
              calc S * (Nat.log 2 m + 1) + S
                  = S * ((Nat.log 2 m + 1) + 1) := by ring
                _ ≤ S * (Nat.log 2 xs.length + 1) :=
                    Nat.mul_le_mul_left S (Nat.add_le_add_right hlog_le 1)
            omega
        cases oracle (.decide p) with
        | eq =>
          dsimp only
          simp only [FreeM.cost_pure, add_zero]
          have h1 : S ≤ S * (Nat.log 2 xs.length + 1) := by
            have := Nat.succ_le_succ (Nat.zero_le (Nat.log 2 xs.length))
            nlinarith
          omega
        | gt =>
          dsimp only
          split_ifs with hG
          · rw [FreeM.cost_liftBind]
            simp only [paramWeight]
            have hstep := hstep_bound hG
            split_ifs
            · have hrec := ih G.length (by omega) G p hi rfl
              omega
            · have hrec := ih G.length (by omega) G lo hi rfl
              omega
          · simp only [FreeM.cost_pure, add_zero]
            have h1 : S ≤ S * (Nat.log 2 xs.length + 1) := by
              have := Nat.succ_le_succ (Nat.zero_le (Nat.log 2 xs.length))
              nlinarith
            omega
        | lt =>
          dsimp only
          split_ifs with hL
          · have hstep := hstep_bound hL
            cases hi with
            | none =>
              dsimp only
              have hrec := ih L.length (by omega) L lo (some p) rfl
              omega
            | some h =>
              dsimp only
              rw [FreeM.cost_liftBind]
              simp only [paramWeight]
              split_ifs
              · have hrec := ih L.length (by omega) L lo (some p) rfl
                omega
              · have hrec := ih L.length (by omega) L lo (some h) rfl
                omega
          · simp only [FreeM.cost_pure, add_zero]
            have h1 : S ≤ S * (Nat.log 2 xs.length + 1) := by
              have := Nat.succ_le_succ (Nat.zero_le (Nat.log 2 xs.length))
              nlinarith
            omega

private theorem resolveOutcomes_cost_eq (oracle : {ι : Type} → ParamQuery ι → ι) (S : ℕ)
    (ts : List ℝ) (lo : ℝ) :
    (resolveOutcomes ts lo).cost oracle (paramWeight S) = ts.length := by
  induction ts with
  | nil => simp [resolveOutcomes]
  | cons r rs ih =>
    simp only [resolveOutcomes, List.length_cons, FreeM.cost_bind, FreeM.cost_lift,
      FreeM.cost_pure, paramWeight, ih]
    omega

private theorem parSearchAux_cost_le (oracle : {ι : Type} → ParamQuery ι → ι) (S P T : ℕ)
    {t : ParDecisionTree} (hb : t.HasBounds P T) (lo : ℝ) (hi : Option ℝ) :
    (parSearchAux t lo hi).cost oracle (paramWeight S) ≤
      T * (S * (Nat.log 2 P + 1) + 81 * P) := by
  induction hb generalizing lo hi with
  | leaf a d T =>
    simp [parSearchAux]
  | round ts next T hlen _ ih =>
    simp only [parSearchAux]
    rw [FreeM.cost_bind]
    have hbatch : (resolveBatch ts lo hi).cost oracle (paramWeight S) ≤
        S * (Nat.log 2 P + 1) + 80 * P := by
      have h1 := resolveBatch_cost_le oracle S ts lo hi
      split_ifs at h1 with h0
      · exact h1.trans (Nat.zero_le _)
      · have hlog : Nat.log 2 ts.length ≤ Nat.log 2 P := Nat.log_mono_right hlen
        have hmul : S * (Nat.log 2 ts.length + 1) ≤ S * (Nat.log 2 P + 1) :=
          Nat.mul_le_mul_left S (Nat.add_le_add_right hlog 1)
        omega
    cases hres : (resolveBatch ts lo hi).eval oracle with
    | inl r =>
      simp only [FreeM.cost_pure, add_zero]
      have h1 : S * (Nat.log 2 P + 1) + 80 * P ≤
          (T + 1) * (S * (Nat.log 2 P + 1) + 81 * P) := by
        nlinarith
      exact hbatch.trans h1
    | inr p =>
      rcases p with ⟨lo', hi'⟩
      rw [FreeM.cost_bind, resolveOutcomes_cost_eq]
      have hrec := ih ((resolveOutcomes ts lo').eval oracle) lo' hi'
      calc (resolveBatch ts lo hi).cost oracle (paramWeight S) +
            (ts.length + (parSearchAux (next _) lo' hi').cost oracle (paramWeight S))
          ≤ (S * (Nat.log 2 P + 1) + 80 * P) +
            (P + T * (S * (Nat.log 2 P + 1) + 81 * P)) := by omega
        _ = (T + 1) * (S * (Nat.log 2 P + 1) + 81 * P) := by ring

/-- **Lemma 4.1, Part 2 (cost bound)** (`lem:para`, `main.tex:751`):
for any parallel comparison-based algorithm computing `L(λ)` in `T` rounds with at most `P`
processors (comparisons per round), `parParametricSearch t` has weighted cost at most
`S + T * (S * (Nat.log 2 P + 1) + 81 * P) = O(S * T * log P + T * P)`. -/
theorem parParametricSearch_cost_le (oracle : {ι : Type} → ParamQuery ι → ι) {S P T : ℕ}
    {t : ParDecisionTree} (hb : t.HasBounds P T) :
    (parParametricSearch t).cost oracle (paramWeight S) ≤
      S + T * (S * (Nat.log 2 P + 1) + 81 * P) := by
  simp only [parParametricSearch]
  rw [FreeM.cost_liftBind]
  simp only [paramWeight]
  cases oracle (.decide 0) with
  | eq => simp
  | lt => simp
  | gt => exact Nat.add_le_add_left (parSearchAux_cost_le oracle S P T hb 0 none) S

/-- Post-condition of `resolveBatch`: either an exact maximizer is returned, or the refined
interval `(lo', hi')` still contains all maximizers, is contained in `(lo, hi)`, and excludes
every threshold in `xs`. -/
private theorem resolveBatch_correct [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (b : ℝ) (xs : List ℝ) (lo : ℝ) (hi : Option ℝ)
    (hlo : 0 ≤ lo)
    (hinv : ∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo hi lam) :
    match (resolveBatch xs lo hi).eval (paramOracle F f c b) with
    | .inl r => IsLagrangianMaximizer F f c b r
    | .inr (lo', hi') =>
      lo ≤ lo' ∧
      (∀ h, hi = some h → ∃ h', hi' = some h' ∧ h' ≤ h) ∧
      (∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo' hi' lam) ∧
      ∀ r ∈ xs, r ≤ lo' ∨ ∃ h', hi' = some h' ∧ h' ≤ r := by
  classical
  let ora : {ι : Type} → ParamQuery ι → ι := paramOracle F f c b
  have horacle_le : ∀ a b' : ℝ, ParamQuery.toLEOracle ora (.le a b') = decide (a ≤ b') := by
    intro a b'
    rfl
  induction hn : xs.length using Nat.strong_induction_on generalizing xs lo hi with
  | ind n ih =>
    rw [resolveBatch]
    split_ifs with h0
    · simp only [FreeM.eval_pure]
      refine ⟨le_rfl, fun h hh ↦ ⟨h, hh, le_rfl⟩, hinv, fun r hr ↦ ?_⟩
      exact absurd hr (by simp [List.eq_nil_of_length_eq_zero h0])
    · subst hn
      have hpos : 0 < xs.length := Nat.pos_of_ne_zero h0
      have hk : xs.length / 2 < xs.length := Nat.div_lt_self hpos (by omega)
      obtain ⟨p, hp_eval, hp_os⟩ :=
        Cslib.Query.select_isOrderStatistic (· ≤ ·) (ParamQuery.toLEOracle ora) horacle_le hk
      have hsel_eq : (liftLE (Cslib.Query.select (xs.length / 2) xs)).eval ora = some p := by
        rw [eval_liftLE]
        exact hp_eval
      rw [FreeM.eval_bind, hsel_eq]
      simp only [FreeM.eval_bind, eval_liftLE]
      have hpart := Cslib.Query.eval_partition3_of_total (· ≤ ·) (ParamQuery.toLEOracle ora)
        horacle_le p xs
      rw [hpart]
      set L := xs.filter fun x ↦ decide (¬ p ≤ x)
      set G := xs.filter fun x ↦ decide (¬ x ≤ p)
      have hL_len : L.length ≤ xs.length / 2 := by
        have h1 := hp_os.countP_lt_le
        simpa [L, List.countP_eq_length_filter] using h1
      have hG_len : G.length ≤ xs.length / 2 := by
        have h1 := hp_os.lt_countP_le
        have hsum := xs.length_eq_countP_add_countP (fun x : ℝ ↦ decide (x ≤ p))
        have hG_eq : G.length = xs.countP (fun a : ℝ ↦ decide (¬decide (a ≤ p) = true)) := by
          simp only [G, List.countP_eq_length_filter, decide_eq_true_eq]
        omega
      rw [FreeM.eval_lift]
      cases hdec : paramOracle F f c b (.decide p) with
      | eq =>
        exact maximizerCompare_eq hF f c b p hdec
      | gt =>
        dsimp only
        rw [dite_eq_left hG_len, FreeM.eval_liftBind]
        have hlo_gt : ∀ lam, IsLagrangianMaximizer F f c b lam → p < lam :=
          fun lam hmax ↦ maximizerCompare_gt hF f c b p hdec hmax
        have hgo : ∀ lo1 : ℝ, lo ≤ lo1 → p ≤ lo1 →
            (∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo1 hi lam) →
            match (resolveBatch G lo1 hi).eval ora with
            | .inl r => IsLagrangianMaximizer F f c b r
            | .inr (lo', hi') =>
              lo ≤ lo' ∧
              (∀ h, hi = some h → ∃ h', hi' = some h' ∧ h' ≤ h) ∧
              (∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo' hi' lam) ∧
              ∀ r ∈ xs, r ≤ lo' ∨ ∃ h', hi' = some h' ∧ h' ≤ r := by
          intro lo1 hlo_lo1 hp_lo1 hinv1
          have hrec := ih G.length (by omega) G lo1 hi (le_trans hlo hlo_lo1) hinv1 rfl
          cases hval : (resolveBatch G lo1 hi).eval ora with
          | inl r => rw [hval] at hrec; exact hrec
          | inr q =>
            rw [hval] at hrec
            rcases q with ⟨lo', hi'⟩
            obtain ⟨hlo_le, hhi_le, hinv_out, hexcl⟩ := hrec
            refine ⟨le_trans hlo_lo1 hlo_le, hhi_le, hinv_out, fun r hr ↦ ?_⟩
            by_cases hrp : r ≤ p
            · exact Or.inl (le_trans (le_trans hrp hp_lo1) hlo_le)
            · exact hexcl r (List.mem_filter.mpr ⟨hr, decide_eq_true hrp⟩)
        change match (if decide (lo ≤ p) = true then resolveBatch G p hi
            else resolveBatch G lo hi).eval ora with
          | .inl r => IsLagrangianMaximizer F f c b r
          | .inr (lo', hi') => _
        split_ifs with hlp
        · have hlp' : lo ≤ p := of_decide_eq_true hlp
          exact hgo p hlp' le_rfl fun lam hmax ↦ ⟨hlo_gt lam hmax, (hinv lam hmax).2⟩
        · have hpl : p ≤ lo := le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr hlp))
          exact hgo lo le_rfl hpl hinv
      | lt =>
        dsimp only
        rw [dite_eq_left hL_len]
        have hhi_lt : ∀ lam, IsLagrangianMaximizer F f c b lam → lam < p :=
          fun lam hmax ↦ maximizerCompare_lt hF f c b p hdec hmax
        have hgo : ∀ h1 : ℝ, h1 ≤ p → (∀ h, hi = some h → h1 ≤ h) →
            (∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo (some h1) lam) →
            match (resolveBatch L lo (some h1)).eval ora with
            | .inl r => IsLagrangianMaximizer F f c b r
            | .inr (lo', hi') =>
              lo ≤ lo' ∧
              (∀ h, hi = some h → ∃ h', hi' = some h' ∧ h' ≤ h) ∧
              (∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo' hi' lam) ∧
              ∀ r ∈ xs, r ≤ lo' ∨ ∃ h', hi' = some h' ∧ h' ≤ r := by
          intro h1 hh1_p hh1_hi hinv1
          have hrec := ih L.length (by omega) L lo (some h1) hlo hinv1 rfl
          cases hval : (resolveBatch L lo (some h1)).eval ora with
          | inl r => rw [hval] at hrec; exact hrec
          | inr q =>
            rw [hval] at hrec
            rcases q with ⟨lo', hi'⟩
            obtain ⟨hlo_le, hhi_le, hinv_out, hexcl⟩ := hrec
            obtain ⟨h', hh', hh'_le⟩ := hhi_le h1 rfl
            refine ⟨hlo_le, fun h hh ↦ ⟨h', hh', hh'_le.trans (hh1_hi h hh)⟩, hinv_out,
              fun r hr ↦ ?_⟩
            by_cases hpr : p ≤ r
            · exact Or.inr ⟨h', hh', (hh'_le.trans hh1_p).trans hpr⟩
            · exact hexcl r (List.mem_filter.mpr ⟨hr, decide_eq_true hpr⟩)
        cases hi with
        | none =>
          exact hgo p le_rfl (fun _ hh ↦ nomatch hh) fun lam hmax ↦
            ⟨(hinv lam hmax).1, hhi_lt lam hmax⟩
        | some h =>
          rw [FreeM.eval_liftBind]
          change match (if decide (p ≤ h) = true then resolveBatch L lo (some p)
              else resolveBatch L lo (some h)).eval ora with
            | .inl r => IsLagrangianMaximizer F f c b r
            | .inr (lo', hi') => _
          split_ifs with hph
          · have hph' : p ≤ h := of_decide_eq_true hph
            exact hgo p le_rfl (fun _ hh ↦ by cases hh; exact hph') fun lam hmax ↦
              ⟨(hinv lam hmax).1, hhi_lt lam hmax⟩
          · have hhp : h ≤ p := le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr hph))
            exact hgo h hhp (fun _ hh ↦ by cases hh; exact le_rfl) hinv

private theorem eval_resolveOutcomes [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (b lo : ℝ) (hi : Option ℝ) (ts : List ℝ)
    (hexcl : ∀ r ∈ ts, r ≤ lo ∨ ∃ h, hi = some h ∧ h ≤ r)
    {x : ℝ} (hx : InOpenInterval lo hi x) :
    (resolveOutcomes ts lo).eval (paramOracle F f c b) = ts.map (fun r ↦ compare x r) := by
  classical
  induction ts with
  | nil => rfl
  | cons r rs ih =>
    simp only [resolveOutcomes, List.map_cons, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure]
    congr 1
    · change (if decide (r ≤ lo) = true then Ordering.gt else Ordering.lt) = compare x r
      split_ifs with hle
      · have hgt : r < x := lt_of_le_of_lt (of_decide_eq_true hle) hx.1
        exact (compare_gt_iff_gt.mpr hgt).symm
      · have hnot : ¬ r ≤ lo := of_decide_eq_false (Bool.eq_false_iff.mpr hle)
        rcases hexcl r (List.mem_cons_self ..) with h1 | ⟨h, hh, hhr⟩
        · exact absurd h1 hnot
        · have hxlt : x < h := by simpa [InOpenInterval, hh] using hx.2
          exact (compare_lt_iff_lt.mpr (lt_of_lt_of_le hxlt hhr)).symm
    · exact ih (fun r' hr' ↦ hexcl r' (List.mem_cons_of_mem _ hr'))

private theorem parSearchAux_correct [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} {b : ℝ}
    (hex : ∃ lam, IsLagrangianMaximizer F f c b lam)
    (t : ParDecisionTree) {lo : ℝ} {hi : Option ℝ}
    (hlo : 0 ≤ lo)
    (hinv : ∀ lam, IsLagrangianMaximizer F f c b lam → InOpenInterval lo hi lam)
    (hcomp : ∀ x, InOpenInterval lo hi x → t.evalAt x = innerMin F f c x) :
    IsLagrangianMaximizer F f c b ((parSearchAux t lo hi).eval (paramOracle F f c b)) := by
  classical
  induction t generalizing lo hi with
  | leaf a d =>
    simp only [parSearchAux, FreeM.eval_pure]
    exact affine_on_openInterval_midpoint_isMaximizer hF hlo hex hinv fun x hx ↦ (hcomp x hx).symm
  | round ts next ih =>
    simp only [parSearchAux]
    rw [FreeM.eval_bind]
    have hbatch := resolveBatch_correct hF f c b ts lo hi hlo hinv
    cases hres : (resolveBatch ts lo hi).eval (paramOracle F f c b) with
    | inl r =>
      rw [hres] at hbatch
      simp only [FreeM.eval_pure]
      exact hbatch
    | inr q =>
      rw [hres] at hbatch
      rcases q with ⟨lo', hi'⟩
      obtain ⟨hlo_le, hhi_le, hinv', hexcl⟩ := hbatch
      rw [FreeM.eval_bind]
      refine ih ((resolveOutcomes ts lo').eval (paramOracle F f c b))
        (le_trans hlo hlo_le) hinv' fun x hx ↦ ?_
      have houts := eval_resolveOutcomes F f c b lo' hi' ts hexcl hx
      rw [houts]
      have hx_old : InOpenInterval lo hi x := by
        refine ⟨lt_of_le_of_lt hlo_le hx.1, ?_⟩
        cases hh : hi with
        | none => trivial
        | some h =>
          obtain ⟨h', hh', hle⟩ := hhi_le h hh
          have hx' : x < h' := by simpa [InOpenInterval, hh'] using hx.2
          exact lt_of_lt_of_le hx' hle
      simpa [ParDecisionTree.evalAt] using hcomp x hx_old

/-- **Lemma 4.1, Part 2 (correctness)** (`lem:para`, `main.tex:751`):
if `t` computes `L(λ)` for all `λ ≥ 0` and a finite maximizer exists, then
`parParametricSearch t` returns an exact maximizer `λ*` of `Φ`. -/
theorem parParametricSearch_correct [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} {b : ℝ}
    (hex : ∃ lam, IsLagrangianMaximizer F f c b lam)
    {t : ParDecisionTree} (ht : t.Computes (innerMin F f c)) :
    IsLagrangianMaximizer F f c b ((parParametricSearch t).eval (paramOracle F f c b)) := by
  simp only [parParametricSearch]
  rw [FreeM.eval_liftBind]
  cases hdec : paramOracle F f c b (.decide 0) with
  | eq =>
    simp only [FreeM.eval_pure]
    exact maximizerCompare_eq hF f c b 0 hdec
  | gt =>
    exact parSearchAux_correct hF hex t le_rfl
      (fun lam hmax ↦ ⟨maximizerCompare_gt hF f c b 0 hdec hmax, trivial⟩)
      (fun x hx ↦ ht x hx.1.le)
  | lt =>
    obtain ⟨lam, hmax⟩ := hex
    have hlt := maximizerCompare_lt hF f c b 0 hdec hmax
    linarith [hmax.nonneg]

/-! ### Universal inhabitation of `SeqDecisionTree` and `ParDecisionTree` -/

/-- Pairwise intersection breakpoints of the affine functions `x ↦ f(S \ R) + x * c(R)`
defining `L(λ)`. -/
private noncomputable def envelopeBreakpoints [DecidableEq E] (F : Finset (Finset E))
    (f c : Finset E → ℝ) : List ℝ :=
  (pairs F).toList.flatMap fun p ↦
    (pairs F).toList.map fun q ↦
      if c p.2 = c q.2 then 0 else (f (q.1 \ q.2) - f (p.1 \ p.2)) / (c p.2 - c q.2)

/-- On any open interval avoiding all pairwise intersection breakpoints, `innerMin F f c` is
represented by a single affine function `c(R*) * x + f(S* \ R*)`. -/
private theorem exists_affine_on_avoiding_breakpoints [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) {I : Set ℝ}
    (hI_conv : ∀ x ∈ I, ∀ y ∈ I, ∀ z : ℝ, x < z → z < y → z ∈ I)
    (hI_avoid : ∀ r ∈ envelopeBreakpoints F f c, r ∉ I) :
    ∃ a d : ℝ, ∀ x ∈ I, a * x + d = innerMin F f c x := by
  by_cases hne : I.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨S₀, hS₀, R₀, hR₀, hval₀⟩ := exists_innerMin_attainer hF f c x₀
    refine ⟨c R₀, f (S₀ \ R₀), fun x hx ↦ ?_⟩
    apply le_antisymm
    · rw [le_innerMin_iff hF]
      intro S hS R hR
      by_contra hlt
      push Not at hlt
      have hx₀_le : f (S₀ \ R₀) + x₀ * c R₀ ≤ f (S \ R) + x₀ * c R := by
        rw [hval₀]
        exact innerMin_le f c x₀ hS hR
      have hne_c : c R₀ ≠ c R := by
        intro heq
        rw [heq] at hx₀_le hlt
        linarith
      set r := (f (S \ R) - f (S₀ \ R₀)) / (c R₀ - c R)
      have hr_mem : r ∈ envelopeBreakpoints F f c := by
        simp only [envelopeBreakpoints, List.mem_flatMap, List.mem_map, Finset.mem_toList]
        refine ⟨(S₀, R₀), mem_pairs.mpr ⟨hS₀, hR₀⟩, (S, R), mem_pairs.mpr ⟨hS, hR⟩, ?_⟩
        simp [hne_c, r]
      have hdiff_ne : c R₀ - c R ≠ 0 := sub_ne_zero.mpr hne_c
      have hr_eq : (c R₀ - c R) * r = f (S \ R) - f (S₀ \ R₀) :=
        mul_div_cancel₀ _ hdiff_ne
      have hprod_x : (c R₀ - c R) * (x - r) > 0 := by linarith
      have hprod_x₀ : (c R₀ - c R) * (x₀ - r) ≤ 0 := by linarith
      rcases lt_or_gt_of_ne hne_c with hclt | hcgt
      · have hxr : x < r := by nlinarith
        have hrx₀ : r ≤ x₀ := by nlinarith
        rcases eq_or_lt_of_le hrx₀ with rfl | hlt'
        · exact hI_avoid r hr_mem hx₀
        · exact hI_avoid r hr_mem (hI_conv x hx x₀ hx₀ r hxr hlt')
      · have hrx : r < x := by nlinarith
        have hx₀r : x₀ ≤ r := by nlinarith
        rcases eq_or_lt_of_le hx₀r with rfl | hlt'
        · exact hI_avoid r hr_mem hx₀
        · exact hI_avoid r hr_mem (hI_conv x₀ hx₀ x hx r hlt' hrx)
    · have hle := innerMin_le f c x hS₀ hR₀
      linarith
  · exact ⟨0, 0, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩

/-- Build a sequential decision tree from a finite list of breakpoints by recursively splitting on
each threshold and returning an affine leaf on every surviving cell. -/
private noncomputable def buildSeqTree [DecidableEq E] (F : Finset (Finset E))
    (f c : Finset E → ℝ) : List ℝ → (Set ℝ) → SeqDecisionTree
  | [], I =>
    by
      classical
      exact
        if h : ∃ a d : ℝ, ∀ x ∈ I, a * x + d = innerMin F f c x then
          .leaf h.choose h.choose_spec.choose
        else
          .leaf 0 0
  | r :: rs, I =>
    .branch r
      (buildSeqTree F f c rs {x | x ∈ I ∧ x < r})
      (.leaf 0 (innerMin F f c r))
      (buildSeqTree F f c rs {x | x ∈ I ∧ r < x})

private theorem buildSeqTree_evalAt [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (rs : List ℝ) (I : Set ℝ)
    (hconv : ∀ x ∈ I, ∀ y ∈ I, ∀ z : ℝ, x < z → z < y → z ∈ I)
    (hcov : ∀ r ∈ envelopeBreakpoints F f c, r ∈ I → r ∈ rs) :
    ∀ x ∈ I, (buildSeqTree F f c rs I).evalAt x = innerMin F f c x := by
  classical
  induction rs generalizing I with
  | nil =>
    intro x hx
    have havoid : ∀ r ∈ envelopeBreakpoints F f c, r ∉ I := fun r hr hI ↦ by
      simpa using hcov r hr hI
    have hex := exists_affine_on_avoiding_breakpoints hF f c hconv havoid
    simp only [buildSeqTree, hex, ↓reduceDIte, SeqDecisionTree.evalAt]
    exact hex.choose_spec.choose_spec x hx
  | cons r rs ih =>
    intro x hx
    simp only [buildSeqTree, SeqDecisionTree.evalAt]
    split_ifs with hlt heq
    · refine ih {y | y ∈ I ∧ y < r} ?_ ?_ x ⟨hx, hlt⟩
      · intro a ha b' hb' z haz hzb
        exact ⟨hconv a ha.1 b' hb'.1 z haz hzb, lt_trans hzb hb'.2⟩
      · intro r' hr' hr'I
        rcases List.mem_cons.mp (hcov r' hr' hr'I.1) with rfl | hmem
        · exact absurd hr'I.2 (lt_irrefl r')
        · exact hmem
    · subst heq
      simp
    · have hgt : r < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      refine ih {y | y ∈ I ∧ r < y} ?_ ?_ x ⟨hx, hgt⟩
      · intro a ha b' hb' z haz hzb
        exact ⟨hconv a ha.1 b' hb'.1 z haz hzb, lt_trans ha.2 haz⟩
      · intro r' hr' hr'I
        rcases List.mem_cons.mp (hcov r' hr' hr'I.1) with rfl | hmem
        · exact absurd hr'I.2 (lt_irrefl r')
        · exact hmem

/-- **Universal inhabitation (sequential)**: every interdiction instance admits a
`SeqDecisionTree` computing `L(λ)` for all `λ ≥ 0`. -/
theorem exists_seqDecisionTree_computes [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) :
    ∃ t : SeqDecisionTree, t.Computes (innerMin F f c) := by
  refine ⟨buildSeqTree F f c (envelopeBreakpoints F f c) (Set.Ici 0), fun x hx ↦ ?_⟩
  exact buildSeqTree_evalAt hF f c (envelopeBreakpoints F f c) (Set.Ici 0)
    (fun a ha _ _ z haz _ ↦ le_trans ha haz.le)
    (fun _ hr _ ↦ hr) x hx

/-- **Universal inhabitation (parallel)**: every interdiction instance admits a `1`-round
`ParDecisionTree` computing `L(λ)` for all `λ ≥ 0`. -/
theorem exists_parDecisionTree_computes [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) :
    ∃ (P : ℕ) (t : ParDecisionTree), t.HasBounds P 1 ∧ t.Computes (innerMin F f c) := by
  classical
  let bs := envelopeBreakpoints F f c
  let cell (outs : List Ordering) : Set ℝ :=
    {x : ℝ | 0 ≤ x ∧ bs.map (fun r ↦ compare x r) = outs}
  let mkLeaf (outs : List Ordering) : ParDecisionTree :=
    if h : ∃ a d : ℝ, ∀ x ∈ cell outs, a * x + d = innerMin F f c x then
      .leaf h.choose h.choose_spec.choose
    else
      .leaf 0 0
  let t : ParDecisionTree := .round bs mkLeaf
  refine ⟨bs.length, t, ParDecisionTree.HasBounds.round bs mkLeaf 0 le_rfl (fun outs ↦ ?_), ?_⟩
  · dsimp only [mkLeaf]
    split_ifs <;> exact ParDecisionTree.HasBounds.leaf _ _ 0
  · intro x hx
    simp only [t, ParDecisionTree.evalAt]
    set outs := bs.map (fun r ↦ compare x r)
    have hcell_x : x ∈ cell outs := ⟨hx, rfl⟩
    by_cases hhit : ∃ r ∈ bs, x = r
    · obtain ⟨r₀, hr₀, hx_eq⟩ := hhit
      have hsub : ∀ y ∈ cell outs, y = x := by
        intro y hy
        have hmap := hy.2
        have hmem : ∀ i (hi : i < bs.length), compare y bs[i] = compare x bs[i] := by
          intro i hi
          have h1 := congrArg (fun l ↦ l[i]?) hmap
          simp only [outs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
            Option.some.injEq] at h1
          exact h1
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hr₀
        have hself : compare x bs[i] = Ordering.eq :=
          compare_eq_iff_eq.mpr (hx_eq.trans hi_eq.symm)
        have heq : compare y bs[i] = Ordering.eq := (hmem i hi).trans hself
        exact (compare_eq_iff_eq.mp heq).trans (hi_eq.trans hx_eq.symm)
      have hex : ∃ a d : ℝ, ∀ y ∈ cell outs, a * y + d = innerMin F f c y :=
        ⟨0, innerMin F f c x, fun y hy ↦ by rw [hsub y hy]; simp⟩
      simp only [mkLeaf, hex, ↓reduceDIte, ParDecisionTree.evalAt]
      exact hex.choose_spec.choose_spec x hcell_x
    · push Not at hhit
      have havoid : ∀ r ∈ bs, r ∉ cell outs := by
        intro r hr hr_mem
        have hmap := hr_mem.2
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hr
        have h1 := congrArg (fun l ↦ l[i]?) hmap
        simp only [outs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
          Option.some.injEq] at h1
        have hself : compare r bs[i] = Ordering.eq := compare_eq_iff_eq.mpr hi_eq.symm
        have hxeq : compare x bs[i] = Ordering.eq := h1.symm.trans hself
        exact hhit bs[i] (List.getElem_mem hi) (compare_eq_iff_eq.mp hxeq)
      have hconv : ∀ a ∈ cell outs, ∀ b' ∈ cell outs, ∀ z : ℝ, a < z → z < b' → z ∈ cell outs := by
        intro a ha b' hb' z haz hzb
        refine ⟨le_trans ha.1 haz.le, ?_⟩
        apply List.ext_getElem
        · simp [outs]
        · intro i hi1 hi2
          have hi : i < bs.length := by simpa using hi1
          have ha_i : compare a bs[i] = outs[i]'(by simpa [outs] using hi) := by
            have := congrArg (fun l ↦ l[i]?) ha.2
            simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] using this
          have hb_i : compare b' bs[i] = outs[i]'(by simpa [outs] using hi) := by
            have := congrArg (fun l ↦ l[i]?) hb'.2
            simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] using this
          simp only [List.getElem_map]
          cases hcmp : outs[i]'(by simpa [outs] using hi) with
          | lt =>
            rw [hcmp] at hb_i
            exact compare_lt_iff_lt.mpr (lt_trans hzb (compare_lt_iff_lt.mp hb_i))
          | eq =>
            rw [hcmp] at ha_i hb_i
            have : a = b' := (compare_eq_iff_eq.mp ha_i).trans (compare_eq_iff_eq.mp hb_i).symm
            linarith
          | gt =>
            rw [hcmp] at ha_i
            exact compare_gt_iff_gt.mpr (lt_trans (compare_gt_iff_gt.mp ha_i) haz)
      have hex := exists_affine_on_avoiding_breakpoints hF f c hconv havoid
      simp only [mkLeaf, hex, ↓reduceDIte, ParDecisionTree.evalAt]
      exact hex.choose_spec.choose_spec x hcell_x

end Papers.arxiv_2604_23334

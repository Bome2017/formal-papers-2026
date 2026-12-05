module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RootFinding.Multisection.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_00910.CapacityAllocation
public import Papers.arxiv_2603_00910.LayerPruning

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# One-Dimensional Dual Bisection for Capacity Allocation and Layer Pruning

Formalization in Lean with standard Lean axioms of Section 3.2 (`\label{sec:algorithms}`, Remark
1 budget flexibility, and
$O(K\log(1/\varepsilon))$ dual bisection convergence and primal error guarantees) from
`camera_ready.tex` of:

* Theophilus Amaefuna, Hitesh Vaidya, Anshuman Chhabra, Ankur Mali,
  *Curvature-Weighted Capacity Allocation: A Minimum Description Length Framework for
  Layer-Adaptive Large Language Model Optimization*, `arXiv:2603.00910v3`.

## Main declarations

* **Allocation dual search**: `allocDualSum`, `allocDualResidual`, `allocBracketMax`,
  `allocBisectLam`, `allocWaterfill_eq_zero_of_allocBracketMax_le`,
  `allocWaterfill_eq_zero_of_le_allocBracketMax`, `allocDualSum_allocBracketMax_eq_zero`,
  `allocDualResidual_sign_change`, `allocBisectLam_error_le`, `allocBisectLam_steps_le`,
  `allocBisect_ops_le`, `allocBisectLam_tendsto`, `allocBisectBracket_width_le_iff`,
  `abs_allocWaterfill_sub_le`, `lipschitzWith_allocWaterfill`, `allocBisect_primal_error_le`,
  `allocBisect_primal_error_of_steps_le`.
* **Pruning dual search**: `pruneDualSum`, `pruneDualResidual`, `pruneBracketMax`,
  `pruneBisectLam`, `pruneClosedForm_eq_rhoMax_of_pruneBracketMax_le`,
  `pruneClosedForm_eq_rhoMax_of_le_pruneBracketMax`,
  `pruneDualSum_pruneBracketMax_eq_rhoMax_mul_sum`, `pruneDualResidual_sign_change`,
  `pruneBisectLam_error_le`, `pruneBisectLam_steps_le`, `pruneBisect_ops_le`,
  `pruneBisectLam_tendsto`, `pruneBisectBracket_width_le_iff`, `abs_pruneClosedForm_sub_le`,
  `lipschitzWith_pruneClosedForm`, `pruneBisect_primal_error_le`,
  `pruneBisect_primal_error_of_steps_le`.
* **Joint witness**: `fin2_dual_bisection_witness`.

## Source correspondence

Anchored to `camera_ready.tex` (`arXiv:2603.00910v3`):

* Section 3.2: `allocDualSum`, `allocDualResidual`, `pruneDualSum`,
  `pruneDualResidual`, `lipschitzWith_allocWaterfill`, `allocBisect_primal_error_le`,
  `lipschitzWith_pruneClosedForm`, `pruneBisect_primal_error_le`.
* `\label{alg:alloc}` (MDL-Inspired Expert Allocation): `allocBracketMax`, `allocBisectLam`,
  `allocWaterfill_eq_zero_of_allocBracketMax_le`, `allocWaterfill_eq_zero_of_le_allocBracketMax`,
  `allocDualSum_allocBracketMax_eq_zero`, `allocDualResidual_sign_change`,
  `allocBisectLam_error_le`, `allocBisectLam_steps_le`, `allocBisect_ops_le`.
* `\label{alg:prune}` (MDL-Inspired Layer-wise Pruning): `pruneBracketMax`, `pruneBisectLam`,
  `pruneClosedForm_eq_rhoMax_of_pruneBracketMax_le`,
  `pruneClosedForm_eq_rhoMax_of_le_pruneBracketMax`,
  `pruneDualSum_pruneBracketMax_eq_rhoMax_mul_sum`, `pruneDualResidual_sign_change`,
  `pruneBisectLam_error_le`, `pruneBisectLam_steps_le`, `pruneBisect_ops_le`.
* Remark 1 (Budget flexibility): `allocBisectLam_error_le` and `allocBisectLam_steps_le` hold for
  every positive budget `B > 0` across both active and inactive regimes.
* Complexity $O(K\log(1/\varepsilon))$: `allocBisectLam_steps_le`, `allocBisect_ops_le`,
  `pruneBisectLam_steps_le`, `pruneBisect_ops_le`, `allocBisect_primal_error_of_steps_le`,
  `pruneBisect_primal_error_of_steps_le`, `fin2_dual_bisection_witness`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2603_00910

section Helpers

private lemma left_le_multisectionBracket {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    a ≤ (NumericalAnalysis.multisectionBracket f N a b k).1 ∧
      (NumericalAnalysis.multisectionBracket f N a b k).1 ≤
        (NumericalAnalysis.multisectionBracket f N a b k).2 := by
  induction k with
  | zero =>
    rw [NumericalAnalysis.multisectionBracket_zero]
    exact ⟨le_rfl, hab⟩
  | succ k ih =>
    rw [NumericalAnalysis.multisectionBracket_succ,
      NumericalAnalysis.multisectionStep_of_pos f hN]
    set x := (NumericalAnalysis.multisectionBracket f N a b k).1
    set y := (NumericalAnalysis.multisectionBracket f N a b k).2
    set j := NumericalAnalysis.multisectionIndex f N x y
    refine ⟨ih.1.trans ?_, NumericalAnalysis.multisectionNode_mono ih.2 N (Nat.le_succ j)⟩
    simpa only [NumericalAnalysis.multisectionNode_zero] using
      NumericalAnalysis.multisectionNode_mono ih.2 N (Nat.zero_le j)

private lemma left_le_multisectionMidpoint {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    a ≤ NumericalAnalysis.multisectionMidpoint f N a b k := by
  obtain ⟨ha, hxy⟩ := left_le_multisectionBracket (f := f) hab hN k
  rw [NumericalAnalysis.multisectionMidpoint_apply]
  linarith

private lemma div_two_pow_le_of_natCeil_le {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) {M : ℕ}
    (hM : Nat.ceil (Real.log (L / (2 * ε)) / Real.log 2) ≤ M) :
    L / (2 * (2 : ℝ) ^ M) ≤ ε := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [hε.le]
  · have h2ε : 0 < 2 * ε := by positivity
    have hdiv : (L - 0) / ((2 : ℕ) : ℝ) ^ M ≤ 2 * ε :=
      (NumericalAnalysis.div_pow_le_iff_natCeil_le hL_pos h2ε le_rfl M).mpr
        (by simpa only [sub_zero, Nat.cast_ofNat] using hM)
    rw [sub_zero, Nat.cast_ofNat] at hdiv
    rw [mul_comm 2 ((2 : ℝ) ^ M), div_mul_eq_div_div, div_le_iff₀ two_pos]
    linarith

end Helpers

section AllocationDualSearch

variable {K : ℕ}

/-- Dual resource usage function $\lambda \mapsto \sum_{k=1}^K c_k e_k(\lambda)$ for the
logarithmic capacity allocation program. -/
@[expose] noncomputable def allocDualSum (q c : Fin K → ℝ) (α γ β lam : ℝ) : ℝ :=
  ∑ k, c k * allocWaterfill q c α γ β lam k

/-- Definitional unfolding of `allocDualSum`. -/
@[grind =]
theorem allocDualSum_def (q c : Fin K → ℝ) (α γ β lam : ℝ) :
    allocDualSum q c α γ β lam = ∑ k, c k * allocWaterfill q c α γ β lam k :=
  rfl

/-- Dual budget residual $\lambda \mapsto \sum_{k=1}^K c_k e_k(\lambda) - B$ whose root on
$[0, \infty)$ gives the active KKT dual multiplier. -/
@[expose] noncomputable def allocDualResidual (q c : Fin K → ℝ) (B α γ β lam : ℝ) : ℝ :=
  allocDualSum q c α γ β lam - B

/-- Definitional unfolding of `allocDualResidual`. -/
@[grind =]
theorem allocDualResidual_def (q c : Fin K → ℝ) (B α γ β lam : ℝ) :
    allocDualResidual q c B α γ β lam = allocDualSum q c α γ β lam - B :=
  rfl

/-- Upper bisection bracket $\max\{0, \max_k (\gamma q_k^\beta / c_k - \alpha)\}$ for capacity
allocation, ensuring $e_k(\lambda_{\max}) = 0$ for every layer when
`0 < α` and `∀ k, 0 < c k`. -/
@[expose] noncomputable def allocBracketMax (q c : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (α γ β : ℝ) : ℝ :=
  max 0 (Finset.univ.sup' hK fun k ↦ γ * q k ^ β / c k - α)

/-- Definitional unfolding of `allocBracketMax`. -/
@[grind =]
theorem allocBracketMax_def (q c : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (α γ β : ℝ) :
    allocBracketMax q c hK α γ β =
      max 0 (Finset.univ.sup' hK fun k ↦ γ * q k ^ β / c k - α) :=
  rfl

/-- Nonnegativity of the allocation upper bracket `allocBracketMax`. -/
theorem allocBracketMax_nonneg (q c : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (α γ β : ℝ) :
    0 ≤ allocBracketMax q c hK α γ β :=
  le_max_left _ _

/-- Dual multiplier produced after `M` bisection steps for the capacity allocation program:
returns `0` when the unconstrained optimum is budget-feasible (`allocDualSum q c α γ β 0 ≤ B`),
and otherwise returns the `M`-th bisection midpoint of `allocDualResidual q c B α γ β` on
`[0, allocBracketMax q c hK α γ β]`. -/
@[expose] noncomputable def allocBisectLam (q c : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (B α γ β : ℝ) (M : ℕ) : ℝ :=
  if allocDualSum q c α γ β 0 ≤ B then 0
  else NumericalAnalysis.multisectionMidpoint
    (allocDualResidual q c B α γ β) 2 0 (allocBracketMax q c hK α γ β) M

/-- Definitional unfolding of `allocBisectLam`. -/
@[grind =]
theorem allocBisectLam_def (q c : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (B α γ β : ℝ) (M : ℕ) :
    allocBisectLam q c hK B α γ β M =
      if allocDualSum q c α γ β 0 ≤ B then 0
      else NumericalAnalysis.multisectionMidpoint
        (allocDualResidual q c B α γ β) 2 0 (allocBracketMax q c hK α γ β) M :=
  rfl

/-- Nonnegativity of the bisection dual iterate `allocBisectLam`. -/
theorem allocBisectLam_nonneg (q c : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (B α γ β : ℝ) (M : ℕ) :
    0 ≤ allocBisectLam q c hK B α γ β M := by
  rw [allocBisectLam_def]
  split_ifs
  · exact le_rfl
  · exact left_le_multisectionMidpoint (allocBracketMax_nonneg q c hK α γ β) (by norm_num) M

/-- At any dual variable `lam` at least `allocBracketMax q c hK α γ β`, every coordinate of
`allocWaterfill` vanishes when `0 < α` and `∀ k, 0 < c k`. -/
theorem allocWaterfill_eq_zero_of_allocBracketMax_le {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β lam : ℝ}
    (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hlam : allocBracketMax q c hK α γ β ≤ lam) (k : Fin K) :
    allocWaterfill q c α γ β lam k = 0 := by
  have hlam0 : 0 ≤ lam := (allocBracketMax_nonneg q c hK α γ β).trans hlam
  have hden : 0 < (α + lam) * c k := mul_pos (by linarith) (hc k)
  rw [allocWaterfill_eq_zero_iff hden]
  have hk_sup : γ * q k ^ β / c k - α ≤
      Finset.univ.sup' hK (fun j ↦ γ * q j ^ β / c j - α) :=
    Finset.le_sup' (fun j ↦ γ * q j ^ β / c j - α) (Finset.mem_univ k)
  have hk_le : γ * q k ^ β / c k - α ≤ lam := hk_sup.trans ((le_max_right _ _).trans hlam)
  exact (div_le_iff₀ (hc k)).mp (by linarith)

/-- At `lam = allocBracketMax q c hK α γ β`, every coordinate of `allocWaterfill` vanishes when
`0 < α` and `∀ k, 0 < c k`. -/
theorem allocWaterfill_eq_zero_of_le_allocBracketMax {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β : ℝ}
    (hα : 0 < α) (hc : ∀ k, 0 < c k) (k : Fin K) :
    allocWaterfill q c α γ β (allocBracketMax q c hK α γ β) k = 0 :=
  allocWaterfill_eq_zero_of_allocBracketMax_le hK hα hc le_rfl k

/-- At `lam = allocBracketMax q c hK α γ β`, total dual resource usage `allocDualSum`
vanishes. -/
theorem allocDualSum_allocBracketMax_eq_zero {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β : ℝ}
    (hα : 0 < α) (hc : ∀ k, 0 < c k) :
    allocDualSum q c α γ β (allocBracketMax q c hK α γ β) = 0 := by
  simp only [allocDualSum_def,
    allocWaterfill_eq_zero_of_le_allocBracketMax hK hα hc, mul_zero,
    Finset.sum_const_zero]

/-- Bracket sign-change condition for allocation dual bisection: whenever
`0 < B < allocDualSum q c α γ β 0`, the residual `allocDualResidual q c B α γ β` has opposite
signs at `0` and `allocBracketMax q c hK α γ β`. -/
theorem allocDualResidual_sign_change {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B : ℝ}
    (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hB0 : 0 < B) (hB_lt : B < allocDualSum q c α γ β 0) :
    allocDualResidual q c B α γ β 0 *
      allocDualResidual q c B α γ β (allocBracketMax q c hK α γ β) ≤ 0 := by
  have h0 : 0 ≤ allocDualResidual q c B α γ β 0 := by
    rw [allocDualResidual_def]
    linarith
  have hmax : allocDualResidual q c B α γ β (allocBracketMax q c hK α γ β) ≤ 0 := by
    rw [allocDualResidual_def, allocDualSum_allocBracketMax_eq_zero hK hα hc]
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos h0 hmax

/-- Quantitative dual error bound for `allocBisectLam` valid for any positive budget `B > 0`
(covering both inactive and active budget regimes): if `lamStar ≥ 0` satisfies the KKT conditions
from `existsUnique_alloc_kkt_multiplier`, then after `M` bisection steps,
`|allocBisectLam q c hK B α γ β M - lamStar| ≤ allocBracketMax q c hK α γ β / (2 * 2 ^ M)`. -/
theorem allocBisectLam_error_le {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B lamStar : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hq0 : ∀ k, 0 ≤ q k) (hc : ∀ k, 0 < c k) (hB : 0 < B)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    (hslack : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0)
    (M : ℕ) :
    |allocBisectLam q c hK B α γ β M - lamStar| ≤
      allocBracketMax q c hK α γ β / (2 * (2 : ℝ) ^ M) := by
  obtain ⟨_, _, huniq⟩ := existsUnique_alloc_kkt_multiplier hα hγ hc hq0 hB
  rw [allocBisectLam_def]
  split_ifs with h0
  · have hlam_zero : lamStar = 0 :=
      (huniq lamStar ⟨hlamStar, hfeas, hslack⟩).trans
        (huniq 0 ⟨le_rfl, h0, zero_mul _⟩).symm
    rw [hlam_zero, sub_self, abs_zero]
    have hmax_nonneg : 0 ≤ allocBracketMax q c hK α γ β := allocBracketMax_nonneg q c hK α γ β
    positivity
  · push Not at h0
    have hcont : ContinuousOn (allocDualResidual q c B α γ β)
        (Set.Icc 0 (allocBracketMax q c hK α γ β)) := by
      have hsum_cont : ContinuousOn (fun lam ↦ ∑ k, c k * allocWaterfill q c α γ β lam k)
          (Set.Icc 0 (allocBracketMax q c hK α γ β)) :=
        (continuousOn_allocWaterfill_sum hα hc).mono Set.Icc_subset_Ici_self
      exact hsum_cont.sub continuousOn_const
    have hsign : allocDualResidual q c B α γ β 0 *
        allocDualResidual q c B α γ β (allocBracketMax q c hK α γ β) ≤ 0 :=
      allocDualResidual_sign_change hK hα hc hB h0
    obtain ⟨p, hp_mem, hp_root, hp_bounds, _⟩ :=
      NumericalAnalysis.exists_root_forall_abs_multisectionMidpoint_sub_le
        hcont (allocBracketMax_nonneg q c hK α γ β) le_rfl hsign
    have hp_sum : ∑ k, c k * allocWaterfill q c α γ β p k = B := by
      have hres : allocDualSum q c α γ β p - B = 0 := hp_root
      linarith [allocDualSum_def q c α γ β p]
    have hp_slack : p * (∑ k, c k * allocWaterfill q c α γ β p k - B) = 0 := by
      rw [hp_sum, sub_self, mul_zero]
    have hp_eq : p = lamStar :=
      (huniq p ⟨hp_mem.1, hp_sum.le, hp_slack⟩).trans
        (huniq lamStar ⟨hlamStar, hfeas, hslack⟩).symm
    have hbound := (hp_bounds M).1
    rw [hp_eq, sub_zero, Nat.cast_ofNat] at hbound
    exact hbound

/-- Logarithmic $O(K\log(1/\varepsilon))$ iteration bound for allocation dual bisection: for any
positive budget `B > 0` and target dual tolerance `ε > 0`, performing at least
`Nat.ceil (Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2)` bisection steps
guarantees `|allocBisectLam q c hK B α γ β M - lamStar| ≤ ε`. -/
theorem allocBisectLam_steps_le {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B lamStar ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hq0 : ∀ k, 0 ≤ q k) (hc : ∀ k, 0 < c k) (hB : 0 < B)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    (hslack : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0)
    (hε : 0 < ε) {M : ℕ}
    (hM : Nat.ceil (Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2) ≤ M) :
    |allocBisectLam q c hK B α γ β M - lamStar| ≤ ε := by
  have herr := allocBisectLam_error_le hK hα hγ hq0 hc hB hlamStar hfeas hslack M
  exact herr.trans
    (div_two_pow_le_of_natCeil_le (allocBracketMax_nonneg q c hK α γ β) hε hM)

/-- Total $O(K\log(1/\varepsilon))$ operation bound for allocation dual bisection: with
`M := Nat.ceil (Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2)` steps and
`2 * ε ≤ allocBracketMax q c hK α γ β`, the dual error satisfies `|lamM - lamStar| ≤ ε` and the
total $O(K)$-per-step work satisfies
`(K : ℝ) * M < K * (Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2 + 1)`. -/
theorem allocBisect_ops_le {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B lamStar ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hq0 : ∀ k, 0 ≤ q k) (hc : ∀ k, 0 < c k) (hB : 0 < B)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    (hslack : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0)
    (hε : 0 < ε) (hε_le : 2 * ε ≤ allocBracketMax q c hK α γ β) :
    let M := Nat.ceil (Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2)
    |allocBisectLam q c hK B α γ β M - lamStar| ≤ ε ∧
      (K : ℝ) * M <
        K * (Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2 + 1) := by
  intro M
  refine ⟨allocBisectLam_steps_le hK hα hγ hq0 hc hB hlamStar hfeas hslack hε le_rfl, ?_⟩
  have hK_pos : (0 : ℝ) < K :=
    Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr (Finset.univ_nonempty_iff.mp hK))
  have h2ε : 0 < 2 * ε := by positivity
  have hμb : 2 * ε ≤ allocBracketMax q c hK α γ β - 0 := by simpa only [sub_zero] using hε_le
  have hceil :
      (M : ℝ) < Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2 + 1 := by
    simpa only [sub_zero, Nat.cast_ofNat] using
      NumericalAnalysis.natCeil_log_div_lt_add_one h2ε hμb (le_rfl : 2 ≤ 2)
  exact mul_lt_mul_of_pos_left hceil hK_pos

/-- Asymptotic convergence of `allocBisectLam` to the unique KKT dual multiplier `lamStar` as the
iteration count `M → ∞`. -/
theorem allocBisectLam_tendsto {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B lamStar : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hq0 : ∀ k, 0 ≤ q k) (hc : ∀ k, 0 < c k) (hB : 0 < B)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    (hslack : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0) :
    Tendsto (allocBisectLam q c hK B α γ β) atTop (𝓝 lamStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (Real.log (allocBracketMax q c hK α γ β / (2 * (ε / 2))) / Real.log 2),
    fun M hM ↦ ?_⟩
  rw [Real.dist_eq]
  have hle := allocBisectLam_steps_le hK hα hγ hq0 hc hB hlamStar hfeas hslack
    (half_pos hε) hM
  linarith

/-- Exact bisection bracket-width characterization for allocation dual search when
`0 < allocBracketMax q c hK α γ β`. -/
theorem allocBisectBracket_width_le_iff {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B ε : ℝ}
    (hmax : 0 < allocBracketMax q c hK α γ β) (hε : 0 < ε) (M : ℕ) :
    (NumericalAnalysis.multisectionBracket
      (allocDualResidual q c B α γ β) 2 0 (allocBracketMax q c hK α γ β) M).2 -
      (NumericalAnalysis.multisectionBracket
        (allocDualResidual q c B α γ β) 2 0 (allocBracketMax q c hK α γ β) M).1 ≤ ε ↔
      Nat.ceil (Real.log (allocBracketMax q c hK α γ β / ε) / Real.log 2) ≤ M := by
  rw [NumericalAnalysis.multisectionBracket_length _ (by norm_num)]
  simpa only [sub_zero, Nat.cast_ofNat] using
    NumericalAnalysis.div_pow_le_iff_natCeil_le hmax hε le_rfl M

/-- Pointwise Lipschitz bound on `[0, ∞)` for the water-filling coordinate map
`lam ↦ allocWaterfill q c α γ β lam k` with explicit constant `γ * q k ^ β / (α ^ 2 * c k)`. -/
theorem abs_allocWaterfill_sub_le (q c : Fin K → ℝ) {α γ β lam₁ lam₂ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) {k : Fin K} (hq : 0 ≤ q k) (hc : 0 < c k)
    (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂) :
    |allocWaterfill q c α γ β lam₁ k - allocWaterfill q c α γ β lam₂ k| ≤
      (γ * q k ^ β / (α ^ 2 * c k)) * |lam₁ - lam₂| := by
  rw [allocWaterfill_def, allocWaterfill_def]
  set u : ℝ := γ * q k ^ β / ((α + lam₁) * c k)
  set v : ℝ := γ * q k ^ β / ((α + lam₂) * c k)
  have hmax_le : |max (u - 1) 0 - max (v - 1) 0| ≤ |u - v| := by
    rw [show u - v = (u - 1) - (v - 1) by ring]
    exact abs_max_sub_max_le_abs (u - 1) (v - 1) 0
  have hal1 : 0 < α + lam₁ := by linarith
  have hal2 : 0 < α + lam₂ := by linarith
  have huv_eq : u - v =
      (γ * q k ^ β / ((α + lam₁) * (α + lam₂) * c k)) * (lam₂ - lam₁) := by
    dsimp only [u, v]
    field_simp [hal1.ne', hal2.ne', hc.ne']
    ring
  have hcoeff_nonneg : 0 ≤ γ * q k ^ β / ((α + lam₁) * (α + lam₂) * c k) := by
    have hqpow : 0 ≤ q k ^ β := Real.rpow_nonneg hq β
    positivity
  have huv_abs : |u - v| =
      (γ * q k ^ β / ((α + lam₁) * (α + lam₂) * c k)) * |lam₁ - lam₂| := by
    rw [huv_eq, abs_mul, abs_of_nonneg hcoeff_nonneg, abs_sub_comm]
  have hden_pos : 0 < α ^ 2 * c k := by positivity
  have hden_le : α ^ 2 * c k ≤ (α + lam₁) * (α + lam₂) * c k := by
    have hmul : α * α ≤ (α + lam₁) * (α + lam₂) :=
      mul_le_mul (by linarith) (by linarith) hα.le hal1.le
    rw [sq]
    exact mul_le_mul_of_nonneg_right hmul hc.le
  have hcoeff_le : γ * q k ^ β / ((α + lam₁) * (α + lam₂) * c k) ≤
      γ * q k ^ β / (α ^ 2 * c k) :=
    div_le_div_of_nonneg_left (mul_nonneg hγ (Real.rpow_nonneg hq β)) hden_pos hden_le
  exact hmax_le.trans (huv_abs ▸ mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _))

/-- `LipschitzOnWith` bound on `[0, ∞)` for `lam ↦ allocWaterfill q c α γ β lam k` with
Lipschitz constant `Real.toNNReal (γ * q k ^ β / (α ^ 2 * c k))`. -/
theorem lipschitzWith_allocWaterfill (q c : Fin K → ℝ) {α γ β : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) {k : Fin K} (hq : 0 ≤ q k) (hc : 0 < c k) :
    LipschitzOnWith (Real.toNNReal (γ * q k ^ β / (α ^ 2 * c k)))
      (fun lam ↦ allocWaterfill q c α γ β lam k) (Set.Ici (0 : ℝ)) := by
  refine LipschitzOnWith.of_dist_le_mul fun lam₁ h1 lam₂ h2 ↦ ?_
  have hnonneg : 0 ≤ γ * q k ^ β / (α ^ 2 * c k) := by
    have hqpow : 0 ≤ q k ^ β := Real.rpow_nonneg hq β
    positivity
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hnonneg]
  exact abs_allocWaterfill_sub_le q c hα hγ hq hc h1 h2

/-- Primal allocation error and budget violation bounds: any dual error bound
`|allocBisectLam q c hK B α γ β M - lamStar| ≤ ε` translates directly into coordinatewise primal
error `|e_M k - eStar k| ≤ (γ * q k ^ β / (α ^ 2 * c k)) * ε` and total budget violation
`allocDualSum q c α γ β (allocBisectLam q c hK B α γ β M) - B ≤ (∑ k, γ * q k ^ β / α ^ 2) * ε`. -/
theorem allocBisect_primal_error_le {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B lamStar ε : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hq : ∀ k, 0 ≤ q k) (hc : ∀ k, 0 < c k)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    {M : ℕ} (hlam_err : |allocBisectLam q c hK B α γ β M - lamStar| ≤ ε) :
    (∀ k : Fin K,
      |allocWaterfill q c α γ β (allocBisectLam q c hK B α γ β M) k -
        allocWaterfill q c α γ β lamStar k| ≤ (γ * q k ^ β / (α ^ 2 * c k)) * ε) ∧
    |allocDualSum q c α γ β (allocBisectLam q c hK B α γ β M) -
      allocDualSum q c α γ β lamStar| ≤ (∑ k, γ * q k ^ β / α ^ 2) * ε ∧
    allocDualSum q c α γ β (allocBisectLam q c hK B α γ β M) - B ≤
      (∑ k, γ * q k ^ β / α ^ 2) * ε := by
  set lamM := allocBisectLam q c hK B α γ β M
  have hlamM : 0 ≤ lamM := allocBisectLam_nonneg q c hK B α γ β M
  have hcoord : ∀ k : Fin K,
      |allocWaterfill q c α γ β lamM k - allocWaterfill q c α γ β lamStar k| ≤
        (γ * q k ^ β / (α ^ 2 * c k)) * ε := by
    intro k
    have hlip := abs_allocWaterfill_sub_le q c hα hγ (hq k) (hc k) hlamM hlamStar (β := β)
    have hnonneg : 0 ≤ γ * q k ^ β / (α ^ 2 * c k) := by
      have hqpow : 0 ≤ q k ^ β := Real.rpow_nonneg (hq k) β
      have hck : 0 < c k := hc k
      positivity
    exact hlip.trans (mul_le_mul_of_nonneg_left hlam_err hnonneg)
  have hsum_err : |allocDualSum q c α γ β lamM - allocDualSum q c α γ β lamStar| ≤
      (∑ k, γ * q k ^ β / α ^ 2) * ε := by
    simp only [allocDualSum_def, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ k, c k * (allocWaterfill q c α γ β lamM k - allocWaterfill q c α γ β lamStar k)|
          ≤ ∑ k, |c k *
              (allocWaterfill q c α γ β lamM k - allocWaterfill q c α γ β lamStar k)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, c k *
            |allocWaterfill q c α γ β lamM k - allocWaterfill q c α γ β lamStar k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_pos (hc k)]
      _ ≤ ∑ k, c k * ((γ * q k ^ β / (α ^ 2 * c k)) * ε) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcoord k) (hc k).le
      _ = (∑ k, γ * q k ^ β / α ^ 2) * ε := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [(hc k).ne']
  have hviol : allocDualSum q c α γ β lamM - B ≤ (∑ k, γ * q k ^ β / α ^ 2) * ε := by
    have hle1 : allocDualSum q c α γ β lamM - allocDualSum q c α γ β lamStar ≤
        (∑ k, γ * q k ^ β / α ^ 2) * ε := (le_abs_self _).trans hsum_err
    have hstar_le : allocDualSum q c α γ β lamStar ≤ B := hfeas
    linarith
  exact ⟨hcoord, hsum_err, hviol⟩

/-- End-to-end $O(K\log(1/\varepsilon))$ primal error and budget violation guarantee for
allocation dual bisection. -/
theorem allocBisect_primal_error_of_steps_le {q c : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {α γ β B lamStar ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ)
    (hq0 : ∀ k, 0 ≤ q k) (hc : ∀ k, 0 < c k) (hB : 0 < B)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : ∑ k, c k * allocWaterfill q c α γ β lamStar k ≤ B)
    (hslack : lamStar * (∑ k, c k * allocWaterfill q c α γ β lamStar k - B) = 0)
    (hε : 0 < ε) {M : ℕ}
    (hM : Nat.ceil (Real.log (allocBracketMax q c hK α γ β / (2 * ε)) / Real.log 2) ≤ M) :
    (∀ k : Fin K,
      |allocWaterfill q c α γ β (allocBisectLam q c hK B α γ β M) k -
        allocWaterfill q c α γ β lamStar k| ≤ (γ * q k ^ β / (α ^ 2 * c k)) * ε) ∧
    |allocDualSum q c α γ β (allocBisectLam q c hK B α γ β M) -
      allocDualSum q c α γ β lamStar| ≤ (∑ k, γ * q k ^ β / α ^ 2) * ε ∧
    allocDualSum q c α γ β (allocBisectLam q c hK B α γ β M) - B ≤
      (∑ k, γ * q k ^ β / α ^ 2) * ε :=
  allocBisect_primal_error_le hK hα hγ.le hq0 hc hlamStar hfeas
    (allocBisectLam_steps_le hK hα hγ hq0 hc hB hlamStar hfeas hslack hε hM)

end AllocationDualSearch

section PruningDualSearch

variable {K : ℕ}

/-- Dual pruned parameter count $\lambda \mapsto \sum_{k=1}^K n_k \rho_k(\lambda)$ for the
quadratic layer-wise pruning program with upper cap `ρ_max`. -/
@[expose] noncomputable def pruneDualSum (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ) : ℝ :=
  ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam k

/-- Definitional unfolding of `pruneDualSum`. -/
@[grind =]
theorem pruneDualSum_def (q n : Fin K → ℝ) (b η κ ρ_max lam : ℝ) :
    pruneDualSum q n b η κ ρ_max lam = ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam k :=
  rfl

/-- Dual sparsity residual $\lambda \mapsto \sum_{k=1}^K n_k \rho_k(\lambda) - S$ whose root on
$[0, \infty)$ gives the active KKT dual multiplier for pruning. -/
@[expose] noncomputable def pruneDualResidual (q n : Fin K → ℝ) (S b η κ ρ_max lam : ℝ) : ℝ :=
  pruneDualSum q n b η κ ρ_max lam - S

/-- Definitional unfolding of `pruneDualResidual`. -/
@[grind =]
theorem pruneDualResidual_def (q n : Fin K → ℝ) (S b η κ ρ_max lam : ℝ) :
    pruneDualResidual q n S b η κ ρ_max lam = pruneDualSum q n b η κ ρ_max lam - S :=
  rfl

/-- Upper bisection bracket $\max\{0, \max_k(2\eta q_k^\kappa \rho_{\max} / n_k - b)\}$ for
layer pruning, ensuring $\rho_k(\lambda_{\max}) = \rho_{\max}$ for every
layer `k` when `0 < η`, `0 ≤ ρ_max`, `∀ k, 0 < n k`, and `∀ k, 0 < q k ^ κ`. -/
@[expose] noncomputable def pruneBracketMax (q n : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (b η κ ρ_max : ℝ) : ℝ :=
  max 0 (Finset.univ.sup' hK fun k ↦ 2 * η * q k ^ κ * ρ_max / n k - b)

/-- Definitional unfolding of `pruneBracketMax`. -/
@[grind =]
theorem pruneBracketMax_def (q n : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (b η κ ρ_max : ℝ) :
    pruneBracketMax q n hK b η κ ρ_max =
      max 0 (Finset.univ.sup' hK fun k ↦ 2 * η * q k ^ κ * ρ_max / n k - b) :=
  rfl

/-- Nonnegativity of the pruning upper bracket `pruneBracketMax`. -/
theorem pruneBracketMax_nonneg (q n : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (b η κ ρ_max : ℝ) :
    0 ≤ pruneBracketMax q n hK b η κ ρ_max :=
  le_max_left _ _

/-- Dual multiplier produced after `M` bisection steps for the layer pruning program: returns `0`
when the unconstrained solution meets the sparsity target (`S ≤ pruneDualSum q n b η κ ρ_max 0`),
and otherwise returns the `M`-th bisection midpoint of `pruneDualResidual q n S b η κ ρ_max` on
`[0, pruneBracketMax q n hK b η κ ρ_max]`. -/
@[expose] noncomputable def pruneBisectLam (q n : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (S b η κ ρ_max : ℝ) (M : ℕ) : ℝ :=
  if S ≤ pruneDualSum q n b η κ ρ_max 0 then 0
  else NumericalAnalysis.multisectionMidpoint
    (pruneDualResidual q n S b η κ ρ_max) 2 0 (pruneBracketMax q n hK b η κ ρ_max) M

/-- Definitional unfolding of `pruneBisectLam`. -/
@[grind =]
theorem pruneBisectLam_def (q n : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (S b η κ ρ_max : ℝ) (M : ℕ) :
    pruneBisectLam q n hK S b η κ ρ_max M =
      if S ≤ pruneDualSum q n b η κ ρ_max 0 then 0
      else NumericalAnalysis.multisectionMidpoint
        (pruneDualResidual q n S b η κ ρ_max) 2 0 (pruneBracketMax q n hK b η κ ρ_max) M :=
  rfl

/-- Nonnegativity of the pruning bisection dual iterate `pruneBisectLam`. -/
theorem pruneBisectLam_nonneg (q n : Fin K → ℝ)
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) (S b η κ ρ_max : ℝ) (M : ℕ) :
    0 ≤ pruneBisectLam q n hK S b η κ ρ_max M := by
  rw [pruneBisectLam_def]
  split_ifs
  · exact le_rfl
  · exact left_le_multisectionMidpoint (pruneBracketMax_nonneg q n hK b η κ ρ_max)
      (by norm_num) M

/-- At any dual variable `lam` at least `pruneBracketMax q n hK b η κ ρ_max`, every coordinate of
`pruneClosedForm` equals `ρ_max` when `0 < η`, `0 ≤ ρ_max`, `∀ k, 0 < n k`, and
`∀ k, 0 < q k ^ κ`. -/
theorem pruneClosedForm_eq_rhoMax_of_pruneBracketMax_le {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {b η κ ρ_max lam : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hlam : pruneBracketMax q n hK b η κ ρ_max ≤ lam) (k : Fin K) :
    pruneClosedForm q n b η κ ρ_max lam k = ρ_max := by
  have hk_sup : 2 * η * q k ^ κ * ρ_max / n k - b ≤
      Finset.univ.sup' hK (fun j ↦ 2 * η * q j ^ κ * ρ_max / n j - b) :=
    Finset.le_sup' (fun j ↦ 2 * η * q j ^ κ * ρ_max / n j - b) (Finset.mem_univ k)
  have hbl : 2 * η * q k ^ κ * ρ_max / n k ≤ b + lam := by
    have hsub : 2 * η * q k ^ κ * ρ_max / n k - b ≤ lam :=
      hk_sup.trans ((le_max_right _ _).trans hlam)
    linarith
  have hden : 0 < 2 * η * q k ^ κ := mul_pos (mul_pos zero_lt_two hη) (hq k)
  have hge_rho : ρ_max ≤ (b + lam) * n k / (2 * η * q k ^ κ) := by
    rw [le_div_iff₀ hden]
    calc
      ρ_max * (2 * η * q k ^ κ) = (2 * η * q k ^ κ * ρ_max / n k) * n k := by
        rw [div_mul_cancel₀ _ (hn k).ne', mul_comm]
      _ ≤ (b + lam) * n k := mul_le_mul_of_nonneg_right hbl (hn k).le
  rw [pruneClosedForm_def, min_eq_left hge_rho, max_eq_right hρ]

/-- At `lam = pruneBracketMax q n hK b η κ ρ_max`, every coordinate of `pruneClosedForm` equals
`ρ_max` when `0 < η`, `0 ≤ ρ_max`, `∀ k, 0 < n k`, and `∀ k, 0 < q k ^ κ`. -/
theorem pruneClosedForm_eq_rhoMax_of_le_pruneBracketMax {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {b η κ ρ_max : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ) (k : Fin K) :
    pruneClosedForm q n b η κ ρ_max (pruneBracketMax q n hK b η κ ρ_max) k = ρ_max :=
  pruneClosedForm_eq_rhoMax_of_pruneBracketMax_le hK hη hρ hn hq le_rfl k

/-- At `lam = pruneBracketMax q n hK b η κ ρ_max`, the total pruned parameter count `pruneDualSum`
equals `ρ_max * ∑ k, n k`. -/
theorem pruneDualSum_pruneBracketMax_eq_rhoMax_mul_sum {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {b η κ ρ_max : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ) :
    pruneDualSum q n b η κ ρ_max (pruneBracketMax q n hK b η κ ρ_max) = ρ_max * ∑ k, n k := by
  simp only [pruneDualSum_def,
    pruneClosedForm_eq_rhoMax_of_le_pruneBracketMax hK hη hρ hn hq]
  rw [← Finset.sum_mul, mul_comm]

/-- Bracket sign-change condition for pruning dual bisection: whenever
`pruneDualSum q n b η κ ρ_max 0 < S < ρ_max * ∑ k, n k`, the residual
`pruneDualResidual q n S b η κ ρ_max` has opposite signs at `0` and
`pruneBracketMax q n hK b η κ ρ_max`. -/
theorem pruneDualResidual_sign_change {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hS0 : pruneDualSum q n b η κ ρ_max 0 < S) (hS_lt : S < ρ_max * ∑ k, n k) :
    pruneDualResidual q n S b η κ ρ_max 0 *
      pruneDualResidual q n S b η κ ρ_max (pruneBracketMax q n hK b η κ ρ_max) ≤ 0 := by
  have h0 : pruneDualResidual q n S b η κ ρ_max 0 ≤ 0 := by
    rw [pruneDualResidual_def]
    linarith
  have hmax :
      0 ≤ pruneDualResidual q n S b η κ ρ_max (pruneBracketMax q n hK b η κ ρ_max) := by
    rw [pruneDualResidual_def, pruneDualSum_pruneBracketMax_eq_rhoMax_mul_sum hK hη hρ hn hq]
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg h0 hmax

/-- Quantitative dual error bound for `pruneBisectLam` valid for any sparsity target
`S < ρ_max * ∑ k, n k` (covering both inactive and active sparsity regimes): if `lamStar ≥ 0`
satisfies the KKT conditions from `existsUnique_prune_kkt_multiplier`, then after `M` bisection
steps,
`|pruneBisectLam q n hK S b η κ ρ_max M - lamStar| ≤
  pruneBracketMax q n hK b η κ ρ_max / (2 * 2 ^ M)`. -/
theorem pruneBisectLam_error_le {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max lamStar : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hS : S < ρ_max * ∑ k, n k)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    (hslack : lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0)
    (M : ℕ) :
    |pruneBisectLam q n hK S b η κ ρ_max M - lamStar| ≤
      pruneBracketMax q n hK b η κ ρ_max / (2 * (2 : ℝ) ^ M) := by
  obtain ⟨_, _, huniq⟩ := existsUnique_prune_kkt_multiplier hb hη hρ hn hq hS
  rw [pruneBisectLam_def]
  split_ifs with h0
  · have hlam_zero : lamStar = 0 :=
      (huniq lamStar ⟨hlamStar, hfeas, hslack⟩).trans
        (huniq 0 ⟨le_rfl, h0, zero_mul _⟩).symm
    rw [hlam_zero, sub_self, abs_zero]
    have hmax_nonneg : 0 ≤ pruneBracketMax q n hK b η κ ρ_max :=
      pruneBracketMax_nonneg q n hK b η κ ρ_max
    positivity
  · push Not at h0
    have hcont : ContinuousOn (pruneDualResidual q n S b η κ ρ_max)
        (Set.Icc 0 (pruneBracketMax q n hK b η κ ρ_max)) := by
      have hsum_cont :
          Continuous (fun lam ↦ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lam k) :=
        continuous_finsetSum _ fun k _ ↦
          continuous_const.mul (continuous_pruneClosedForm_lam q n b η κ ρ_max k)
      exact (hsum_cont.sub continuous_const).continuousOn
    have hsign : pruneDualResidual q n S b η κ ρ_max 0 *
        pruneDualResidual q n S b η κ ρ_max (pruneBracketMax q n hK b η κ ρ_max) ≤ 0 :=
      pruneDualResidual_sign_change hK hη hρ.le hn hq h0 hS
    obtain ⟨p, hp_mem, hp_root, hp_bounds, _⟩ :=
      NumericalAnalysis.exists_root_forall_abs_multisectionMidpoint_sub_le
        hcont (pruneBracketMax_nonneg q n hK b η κ ρ_max) le_rfl hsign
    have hp_sum : ∑ k, n k * pruneClosedForm q n b η κ ρ_max p k = S := by
      have hres : pruneDualSum q n b η κ ρ_max p - S = 0 := hp_root
      linarith [pruneDualSum_def q n b η κ ρ_max p]
    have hp_slack : p * (∑ k, n k * pruneClosedForm q n b η κ ρ_max p k - S) = 0 := by
      rw [hp_sum, sub_self, mul_zero]
    have hp_eq : p = lamStar :=
      (huniq p ⟨hp_mem.1, hp_sum.ge, hp_slack⟩).trans
        (huniq lamStar ⟨hlamStar, hfeas, hslack⟩).symm
    have hbound := (hp_bounds M).1
    rw [hp_eq, sub_zero, Nat.cast_ofNat] at hbound
    exact hbound

/-- Logarithmic $O(K\log(1/\varepsilon))$ iteration bound for pruning dual bisection: for any
sparsity target `S < ρ_max * ∑ k, n k` and tolerance `ε > 0`, performing at least
`Nat.ceil (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2)` bisection steps
guarantees `|pruneBisectLam q n hK S b η κ ρ_max M - lamStar| ≤ ε`. -/
theorem pruneBisectLam_steps_le {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max lamStar ε : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hS : S < ρ_max * ∑ k, n k)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    (hslack : lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0)
    (hε : 0 < ε) {M : ℕ}
    (hM : Nat.ceil (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2) ≤ M) :
    |pruneBisectLam q n hK S b η κ ρ_max M - lamStar| ≤ ε := by
  have herr := pruneBisectLam_error_le hK hb hη hρ hn hq hS hlamStar hfeas hslack M
  exact herr.trans
    (div_two_pow_le_of_natCeil_le (pruneBracketMax_nonneg q n hK b η κ ρ_max) hε hM)

/-- Total $O(K\log(1/\varepsilon))$ operation bound for pruning dual bisection: with
`M := Nat.ceil (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2)` steps and
`2 * ε ≤ pruneBracketMax q n hK b η κ ρ_max`, the dual error satisfies `|lamM - lamStar| ≤ ε` and
the total $O(K)$-per-step work satisfies
`(K : ℝ) * M < K * (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2 + 1)`. -/
theorem pruneBisect_ops_le {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max lamStar ε : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hS : S < ρ_max * ∑ k, n k)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    (hslack : lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0)
    (hε : 0 < ε) (hε_le : 2 * ε ≤ pruneBracketMax q n hK b η κ ρ_max) :
    let M := Nat.ceil (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2)
    |pruneBisectLam q n hK S b η κ ρ_max M - lamStar| ≤ ε ∧
      (K : ℝ) * M <
        K * (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2 + 1) := by
  intro M
  refine ⟨pruneBisectLam_steps_le hK hb hη hρ hn hq hS hlamStar hfeas hslack hε le_rfl, ?_⟩
  have hK_pos : (0 : ℝ) < K :=
    Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr (Finset.univ_nonempty_iff.mp hK))
  have h2ε : 0 < 2 * ε := by positivity
  have hμb : 2 * ε ≤ pruneBracketMax q n hK b η κ ρ_max - 0 := by
    simpa only [sub_zero] using hε_le
  have hceil :
      (M : ℝ) < Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2 + 1 := by
    simpa only [sub_zero, Nat.cast_ofNat] using
      NumericalAnalysis.natCeil_log_div_lt_add_one h2ε hμb (le_rfl : 2 ≤ 2)
  exact mul_lt_mul_of_pos_left hceil hK_pos

/-- Asymptotic convergence of `pruneBisectLam` to the unique KKT dual multiplier `lamStar` as the
iteration count `M → ∞`. -/
theorem pruneBisectLam_tendsto {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max lamStar : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hS : S < ρ_max * ∑ k, n k)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    (hslack : lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0) :
    Tendsto (pruneBisectLam q n hK S b η κ ρ_max) atTop (𝓝 lamStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * (ε / 2))) / Real.log 2),
    fun M hM ↦ ?_⟩
  rw [Real.dist_eq]
  have hle := pruneBisectLam_steps_le hK hb hη hρ hn hq hS hlamStar hfeas hslack (half_pos hε) hM
  linarith

/-- Exact bisection bracket-width characterization for pruning dual search when
`0 < pruneBracketMax q n hK b η κ ρ_max`. -/
theorem pruneBisectBracket_width_le_iff {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max ε : ℝ}
    (hmax : 0 < pruneBracketMax q n hK b η κ ρ_max) (hε : 0 < ε) (M : ℕ) :
    (NumericalAnalysis.multisectionBracket
      (pruneDualResidual q n S b η κ ρ_max) 2 0 (pruneBracketMax q n hK b η κ ρ_max) M).2 -
      (NumericalAnalysis.multisectionBracket
        (pruneDualResidual q n S b η κ ρ_max) 2 0
        (pruneBracketMax q n hK b η κ ρ_max) M).1 ≤ ε ↔
      Nat.ceil (Real.log (pruneBracketMax q n hK b η κ ρ_max / ε) / Real.log 2) ≤ M := by
  rw [NumericalAnalysis.multisectionBracket_length _ (by norm_num)]
  simpa only [sub_zero, Nat.cast_ofNat] using
    NumericalAnalysis.div_pow_le_iff_natCeil_le hmax hε le_rfl M

/-- Pointwise Lipschitz bound on `ℝ` for the pruning closed-form coordinate map
`lam ↦ pruneClosedForm q n b η κ ρ_max lam k` with explicit constant `n k / (2 * η * q k ^ κ)`. -/
theorem abs_pruneClosedForm_sub_le (q n : Fin K → ℝ) {b η κ ρ_max lam₁ lam₂ : ℝ}
    (hη : 0 < η) {k : Fin K} (hn : 0 ≤ n k) (hq : 0 < q k ^ κ) :
    |pruneClosedForm q n b η κ ρ_max lam₁ k - pruneClosedForm q n b η κ ρ_max lam₂ k| ≤
      (n k / (2 * η * q k ^ κ)) * |lam₁ - lam₂| := by
  rw [pruneClosedForm_def, pruneClosedForm_def]
  set u : ℝ := (b + lam₁) * n k / (2 * η * q k ^ κ)
  set v : ℝ := (b + lam₂) * n k / (2 * η * q k ^ κ)
  have hmin_le : |min ρ_max u - min ρ_max v| ≤ |u - v| := by
    rcases le_total ρ_max u with hu | hu <;> rcases le_total ρ_max v with hv | hv
    · simp [min_eq_left hu, min_eq_left hv]
    · rw [min_eq_left hu, min_eq_right hv, abs_le]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · rw [min_eq_right hu, min_eq_left hv, abs_le]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · simp [min_eq_right hu, min_eq_right hv]
  have hclip_le : |max 0 (min ρ_max u) - max 0 (min ρ_max v)| ≤ |u - v| := by
    rw [max_comm 0 (min ρ_max u), max_comm 0 (min ρ_max v)]
    exact (abs_max_sub_max_le_abs (min ρ_max u) (min ρ_max v) 0).trans hmin_le
  have hden : 0 < 2 * η * q k ^ κ := mul_pos (mul_pos zero_lt_two hη) hq
  have huv_eq : u - v = (n k / (2 * η * q k ^ κ)) * (lam₁ - lam₂) := by
    dsimp only [u, v]
    ring
  have hcoeff_nonneg : 0 ≤ n k / (2 * η * q k ^ κ) := div_nonneg hn hden.le
  rw [huv_eq, abs_mul, abs_of_nonneg hcoeff_nonneg] at hclip_le
  exact hclip_le

/-- Global `LipschitzWith` bound on `ℝ` for `lam ↦ pruneClosedForm q n b η κ ρ_max lam k` with
Lipschitz constant `Real.toNNReal (n k / (2 * η * q k ^ κ))`. -/
theorem lipschitzWith_pruneClosedForm (q n : Fin K → ℝ) {b η κ ρ_max : ℝ}
    (hη : 0 < η) {k : Fin K} (hn : 0 ≤ n k) (hq : 0 < q k ^ κ) :
    LipschitzWith (Real.toNNReal (n k / (2 * η * q k ^ κ)))
      (fun lam ↦ pruneClosedForm q n b η κ ρ_max lam k) := by
  refine LipschitzWith.of_dist_le_mul fun lam₁ lam₂ ↦ ?_
  have hden : 0 < 2 * η * q k ^ κ := mul_pos (mul_pos zero_lt_two hη) hq
  have hnonneg : 0 ≤ n k / (2 * η * q k ^ κ) := div_nonneg hn hden.le
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hnonneg]
  exact abs_pruneClosedForm_sub_le q n hη hn hq

/-- Primal pruning error and sparsity violation bounds: any dual error bound
`|pruneBisectLam q n hK S b η κ ρ_max M - lamStar| ≤ ε` translates directly into coordinatewise
primal error `|ρ_M k - ρStar k| ≤ (n k / (2 * η * q k ^ κ)) * ε` and global sparsity shortfall
`S - pruneDualSum q n b η κ ρ_max (pruneBisectLam q n hK S b η κ ρ_max M) ≤`
`(∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε`. -/
theorem pruneBisect_primal_error_le {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max lamStar ε : ℝ}
    (hη : 0 < η) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hfeas : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    {M : ℕ} (hlam_err : |pruneBisectLam q n hK S b η κ ρ_max M - lamStar| ≤ ε) :
    (∀ k : Fin K,
      |pruneClosedForm q n b η κ ρ_max (pruneBisectLam q n hK S b η κ ρ_max M) k -
        pruneClosedForm q n b η κ ρ_max lamStar k| ≤ (n k / (2 * η * q k ^ κ)) * ε) ∧
    |pruneDualSum q n b η κ ρ_max (pruneBisectLam q n hK S b η κ ρ_max M) -
      pruneDualSum q n b η κ ρ_max lamStar| ≤ (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε ∧
    S - pruneDualSum q n b η κ ρ_max (pruneBisectLam q n hK S b η κ ρ_max M) ≤
      (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε := by
  set lamM := pruneBisectLam q n hK S b η κ ρ_max M
  have hcoord : ∀ k : Fin K,
      |pruneClosedForm q n b η κ ρ_max lamM k - pruneClosedForm q n b η κ ρ_max lamStar k| ≤
        (n k / (2 * η * q k ^ κ)) * ε := by
    intro k
    have hlip := abs_pruneClosedForm_sub_le q n hη (hn k).le (hq k) (b := b) (κ := κ)
      (ρ_max := ρ_max) (lam₁ := lamM) (lam₂ := lamStar)
    have hden : 0 < 2 * η * q k ^ κ := mul_pos (mul_pos zero_lt_two hη) (hq k)
    have hnonneg : 0 ≤ n k / (2 * η * q k ^ κ) := div_nonneg (hn k).le hden.le
    exact hlip.trans (mul_le_mul_of_nonneg_left hlam_err hnonneg)
  have hsum_err : |pruneDualSum q n b η κ ρ_max lamM - pruneDualSum q n b η κ ρ_max lamStar| ≤
      (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε := by
    simp only [pruneDualSum_def, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ k, n k *
          (pruneClosedForm q n b η κ ρ_max lamM k -
            pruneClosedForm q n b η κ ρ_max lamStar k)|
          ≤ ∑ k, |n k *
              (pruneClosedForm q n b η κ ρ_max lamM k -
                pruneClosedForm q n b η κ ρ_max lamStar k)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, n k *
            |pruneClosedForm q n b η κ ρ_max lamM k -
              pruneClosedForm q n b η κ ρ_max lamStar k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_pos (hn k)]
      _ ≤ ∑ k, n k * ((n k / (2 * η * q k ^ κ)) * ε) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcoord k) (hn k).le
      _ = (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
  have hviol : S - pruneDualSum q n b η κ ρ_max lamM ≤
      (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε := by
    have hle1 : pruneDualSum q n b η κ ρ_max lamStar - pruneDualSum q n b η κ ρ_max lamM ≤
        (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε :=
      (le_abs_self _).trans
        (abs_sub_comm (pruneDualSum q n b η κ ρ_max lamM)
          (pruneDualSum q n b η κ ρ_max lamStar) ▸ hsum_err)
    have hS_le : S ≤ pruneDualSum q n b η κ ρ_max lamStar := hfeas
    linarith
  exact ⟨hcoord, hsum_err, hviol⟩

/-- End-to-end $O(K\log(1/\varepsilon))$ primal error and sparsity shortfall guarantee for
pruning dual bisection. -/
theorem pruneBisect_primal_error_of_steps_le {q n : Fin K → ℝ}
    (hK : (Finset.univ : Finset (Fin K)).Nonempty) {S b η κ ρ_max lamStar ε : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hρ : 0 < ρ_max) (hn : ∀ k, 0 < n k) (hq : ∀ k, 0 < q k ^ κ)
    (hS : S < ρ_max * ∑ k, n k)
    (hlamStar : 0 ≤ lamStar)
    (hfeas : S ≤ ∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k)
    (hslack : lamStar * (∑ k, n k * pruneClosedForm q n b η κ ρ_max lamStar k - S) = 0)
    (hε : 0 < ε) {M : ℕ}
    (hM : Nat.ceil (Real.log (pruneBracketMax q n hK b η κ ρ_max / (2 * ε)) / Real.log 2) ≤ M) :
    (∀ k : Fin K,
      |pruneClosedForm q n b η κ ρ_max (pruneBisectLam q n hK S b η κ ρ_max M) k -
        pruneClosedForm q n b η κ ρ_max lamStar k| ≤ (n k / (2 * η * q k ^ κ)) * ε) ∧
    |pruneDualSum q n b η κ ρ_max (pruneBisectLam q n hK S b η κ ρ_max M) -
      pruneDualSum q n b η κ ρ_max lamStar| ≤ (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε ∧
    S - pruneDualSum q n b η κ ρ_max (pruneBisectLam q n hK S b η κ ρ_max M) ≤
      (∑ k, n k ^ 2 / (2 * η * q k ^ κ)) * ε :=
  pruneBisect_primal_error_le hK hη hn hq hfeas
    (pruneBisectLam_steps_le hK hb hη hρ hn hq hS hlamStar hfeas hslack hε hM)

end PruningDualSearch

section Witnesses

/-- Positive joint-hypothesis witness verifying `allocBisectLam_steps_le`, `allocBisect_ops_le`,
`pruneBisectLam_steps_le`, and `pruneBisect_ops_le` simultaneously on concrete 2-layer active
instances:
- Allocation: $K = 2$, $q = (3/4, 1/4)$, $c = (1, 1)$, $\alpha = 1$, $\gamma = 5$, $\beta = 1$,
  $B = 5/2 < 3 = \sum_k c_k e_k(0)$, $\lambda^\star = 1/9 > 0$, $\lambda_{\max} = 11/4$, and
  $\varepsilon = 1/4$ ($M = 3$).
- Pruning: $K = 2$, $q = (3/5, 2/5)$, $n = (10, 10)$, $b = 1$, $\eta = 25$, $\kappa = 1$,
  $\rho_{\max} = 4/5$, $25/3 = \sum_k n_k \rho_k(0) < S = 10 < 16 = \rho_{\max} \sum_k n_k$,
  $\lambda^\star = 1/5 > 0$, $\lambda_{\max} = 7/5$, and $\varepsilon = 1/4$ ($M = 2$). -/
theorem fin2_dual_bisection_witness :
    let hK : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    let qAlloc : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let c : Fin 2 → ℝ := ![1, 1]
    let α : ℝ := 1
    let γ : ℝ := 5
    let β : ℝ := 1
    let B : ℝ := 5 / 2
    let lamAlloc : ℝ := 1 / 9
    let εAlloc : ℝ := 1 / 4
    let MAlloc : ℕ :=
      Nat.ceil (Real.log (allocBracketMax qAlloc c hK α γ β / (2 * εAlloc)) / Real.log 2)
    let qPrune : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    let n : Fin 2 → ℝ := ![10, 10]
    let b : ℝ := 1
    let η : ℝ := 25
    let κ : ℝ := 1
    let ρ_max : ℝ := 4 / 5
    let S : ℝ := 10
    let lamPrune : ℝ := 1 / 5
    let εPrune : ℝ := 1 / 4
    let MPrune : ℕ :=
      Nat.ceil
        (Real.log (pruneBracketMax qPrune n hK b η κ ρ_max / (2 * εPrune)) / Real.log 2)
    (0 < α ∧ 0 < γ ∧ 0 < β ∧ (∀ k, 0 < qAlloc k) ∧ ∑ k, qAlloc k = 1 ∧ (∀ k, 0 < c k) ∧
      0 < B ∧ B < allocDualSum qAlloc c α γ β 0 ∧ 0 < lamAlloc ∧
      ∑ k, c k * allocWaterfill qAlloc c α γ β lamAlloc k = B ∧
      allocBracketMax qAlloc c hK α γ β = 11 / 4 ∧ MAlloc = 3 ∧
      |allocBisectLam qAlloc c hK B α γ β MAlloc - lamAlloc| ≤ εAlloc ∧
      (2 : ℝ) * MAlloc <
        2 * (Real.log (allocBracketMax qAlloc c hK α γ β / (2 * εAlloc)) / Real.log 2 + 1)) ∧
    (0 < b ∧ 0 < η ∧ 0 < κ ∧ 0 < ρ_max ∧ (∀ k, 0 < qPrune k) ∧ ∑ k, qPrune k = 1 ∧
      (∀ k, 0 < n k) ∧
      pruneDualSum qPrune n b η κ ρ_max 0 < S ∧ S < ρ_max * ∑ k, n k ∧ 0 < lamPrune ∧
      ∑ k, n k * pruneClosedForm qPrune n b η κ ρ_max lamPrune k = S ∧
      pruneBracketMax qPrune n hK b η κ ρ_max = 7 / 5 ∧ MPrune = 2 ∧
      |pruneBisectLam qPrune n hK S b η κ ρ_max MPrune - lamPrune| ≤ εPrune ∧
      (2 : ℝ) * MPrune <
        2 * (Real.log (pruneBracketMax qPrune n hK b η κ ρ_max / (2 * εPrune)) /
          Real.log 2 + 1)) := by
  intro hK qAlloc c α γ β B lamAlloc εAlloc MAlloc qPrune n b η κ ρ_max S lamPrune εPrune
    MPrune
  have hqA_pos : ∀ k : Fin 2, 0 < qAlloc k := fun k ↦ by fin_cases k <;> norm_num [qAlloc]
  have hqA_0 : ∀ k : Fin 2, 0 ≤ qAlloc k := fun k ↦ (hqA_pos k).le
  have hqA_sum : ∑ k : Fin 2, qAlloc k = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [qAlloc]
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hAllocSup : Finset.univ.sup' hK (fun k ↦ γ * qAlloc k ^ β / c k - α) = 11 / 4 := by
    have h1 : Finset.univ.sup' hK (fun k ↦ γ * qAlloc k ^ β / c k - α) ≤ 11 / 4 :=
      (Finset.sup'_le_iff hK _).mpr fun k _ ↦ by fin_cases k <;> norm_num [qAlloc, c, α, γ, β]
    have h2 : 11 / 4 ≤ Finset.univ.sup' hK (fun k ↦ γ * qAlloc k ^ β / c k - α) := by
      have hle := Finset.le_sup' (fun k ↦ γ * qAlloc k ^ β / c k - α)
        (Finset.mem_univ (0 : Fin 2))
      have h0_eq : γ * qAlloc 0 ^ β / c 0 - α = 11 / 4 := by norm_num [qAlloc, c, α, γ, β]
      exact h0_eq.symm.trans_le hle
    exact le_antisymm h1 h2
  have hAllocMax : allocBracketMax qAlloc c hK α γ β = 11 / 4 := by
    rw [allocBracketMax_def, hAllocSup]
    norm_num
  have hAllocSum0 : allocDualSum qAlloc c α γ β 0 = 3 := by
    rw [allocDualSum_def, Fin.sum_univ_two]
    simp only [allocWaterfill_def]
    norm_num [qAlloc, c, α, γ, β]
  have hAllocFeas : ∑ k : Fin 2, c k * allocWaterfill qAlloc c α γ β lamAlloc k = B := by
    rw [Fin.sum_univ_two]
    simp only [allocWaterfill_def]
    norm_num [qAlloc, c, α, γ, β, B, lamAlloc]
  have hAllocSlack :
      lamAlloc * (∑ k : Fin 2, c k * allocWaterfill qAlloc c α γ β lamAlloc k - B) = 0 := by
    rw [hAllocFeas, sub_self, mul_zero]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hMAlloc_eq : MAlloc = 3 := by
    dsimp only [MAlloc]
    rw [hAllocMax]
    have hdiv : (11 / 4 : ℝ) / (2 * εAlloc) = 11 / 2 := by norm_num [εAlloc]
    rw [hdiv, Nat.ceil_eq_iff (by norm_num : (3 : ℕ) ≠ 0)]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hlog2_pos]
      have hlog : Real.log ((2 : ℝ) ^ (2 : ℕ)) < Real.log (11 / 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlog
      norm_num at hlog ⊢
      linarith
    · rw [div_le_iff₀ hlog2_pos]
      have hlog : Real.log (11 / 2) ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlog
      norm_num at hlog ⊢
      linarith
  have hAllocSteps : |allocBisectLam qAlloc c hK B α γ β MAlloc - lamAlloc| ≤ εAlloc :=
    allocBisectLam_steps_le hK (by norm_num) (by norm_num) hqA_0 hc_pos (by norm_num)
      (by norm_num [lamAlloc]) hAllocFeas.le hAllocSlack (by norm_num [εAlloc]) le_rfl
  have hAllocOps : (2 : ℝ) * MAlloc <
      2 * (Real.log (allocBracketMax qAlloc c hK α γ β / (2 * εAlloc)) / Real.log 2 + 1) :=
    (allocBisect_ops_le hK (by norm_num) (by norm_num) hqA_0 hc_pos (by norm_num)
      (by norm_num [lamAlloc]) hAllocFeas.le hAllocSlack (by norm_num [εAlloc])
      (by rw [hAllocMax]; norm_num [εAlloc])).2
  have hqP_pos : ∀ k : Fin 2, 0 < qPrune k := fun k ↦ by fin_cases k <;> norm_num [qPrune]
  have hqP_pow : ∀ k : Fin 2, 0 < qPrune k ^ κ := fun k ↦ by
    fin_cases k <;> norm_num [qPrune, κ]
  have hqP_sum : ∑ k : Fin 2, qPrune k = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [qPrune]
  have hn_pos : ∀ k : Fin 2, 0 < n k := fun k ↦ by fin_cases k <;> norm_num [n]
  have hn_sum : ∑ k : Fin 2, n k = 20 := by
    rw [Fin.sum_univ_two]
    norm_num [n]
  have hρ_pos : 0 < ρ_max := by norm_num [ρ_max]
  have hS_lt : S < ρ_max * ∑ k : Fin 2, n k := by
    rw [hn_sum]
    norm_num [S, ρ_max]
  have hsup_eq :
      Finset.univ.sup' hK (fun k ↦ 2 * η * qPrune k ^ κ * ρ_max / n k - b) = 7 / 5 := by
    have h1 : Finset.univ.sup' hK (fun k ↦ 2 * η * qPrune k ^ κ * ρ_max / n k - b) ≤ 7 / 5 :=
      (Finset.sup'_le_iff hK _).mpr fun k _ ↦ by
        fin_cases k <;> norm_num [qPrune, n, b, η, κ, ρ_max]
    have h2 : 7 / 5 ≤ Finset.univ.sup' hK (fun k ↦ 2 * η * qPrune k ^ κ * ρ_max / n k - b) := by
      have hle := Finset.le_sup' (fun k ↦ 2 * η * qPrune k ^ κ * ρ_max / n k - b)
        (Finset.mem_univ (0 : Fin 2))
      have h0_eq : 2 * η * qPrune 0 ^ κ * ρ_max / n 0 - b = 7 / 5 := by
        norm_num [qPrune, n, b, η, κ, ρ_max]
      exact h0_eq.symm.trans_le hle
    exact le_antisymm h1 h2
  have hPruneMax : pruneBracketMax qPrune n hK b η κ ρ_max = 7 / 5 := by
    rw [pruneBracketMax_def, hsup_eq]
    norm_num
  have hPruneSum0 : pruneDualSum qPrune n b η κ ρ_max 0 = 25 / 3 := by
    rw [pruneDualSum_def, Fin.sum_univ_two]
    simp only [pruneClosedForm_def]
    norm_num [qPrune, n, b, η, κ, ρ_max]
  have hPruneFeas : ∑ k : Fin 2, n k * pruneClosedForm qPrune n b η κ ρ_max lamPrune k = S := by
    rw [Fin.sum_univ_two]
    simp only [pruneClosedForm_def]
    norm_num [qPrune, n, b, η, κ, ρ_max, S, lamPrune]
  have hPruneSlack :
      lamPrune * (∑ k : Fin 2, n k * pruneClosedForm qPrune n b η κ ρ_max lamPrune k - S) = 0 := by
    rw [hPruneFeas, sub_self, mul_zero]
  have hMPrune_eq : MPrune = 2 := by
    dsimp only [MPrune]
    rw [hPruneMax]
    have hdiv : (7 / 5 : ℝ) / (2 * εPrune) = 14 / 5 := by norm_num [εPrune]
    rw [hdiv, Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hlog2_pos]
      have hlog : Real.log ((2 : ℝ) ^ (1 : ℕ)) < Real.log (14 / 5) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlog
      norm_num at hlog ⊢
      linarith
    · rw [div_le_iff₀ hlog2_pos]
      have hlog : Real.log (14 / 5) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlog
      norm_num at hlog ⊢
      linarith
  have hPruneSteps : |pruneBisectLam qPrune n hK S b η κ ρ_max MPrune - lamPrune| ≤ εPrune :=
    pruneBisectLam_steps_le hK (by norm_num) (by norm_num) hρ_pos hn_pos hqP_pow
      hS_lt (by norm_num [lamPrune]) hPruneFeas.ge hPruneSlack (by norm_num [εPrune]) le_rfl
  have hPruneOps : (2 : ℝ) * MPrune <
      2 * (Real.log (pruneBracketMax qPrune n hK b η κ ρ_max / (2 * εPrune)) / Real.log 2 + 1) :=
    (pruneBisect_ops_le hK (by norm_num) (by norm_num) hρ_pos hn_pos hqP_pow
      hS_lt (by norm_num [lamPrune]) hPruneFeas.ge hPruneSlack (by norm_num [εPrune])
      (by rw [hPruneMax]; norm_num [εPrune])).2
  refine ⟨⟨by norm_num, by norm_num, by norm_num, hqA_pos, hqA_sum, hc_pos, by norm_num,
      by rw [hAllocSum0]; norm_num [B], by norm_num [lamAlloc], hAllocFeas, hAllocMax,
      hMAlloc_eq, hAllocSteps, hAllocOps⟩,
    ⟨by norm_num, by norm_num, by norm_num, hρ_pos, hqP_pos, hqP_sum, hn_pos,
      by rw [hPruneSum0]; norm_num [S], hS_lt,
      by norm_num [lamPrune], hPruneFeas, hPruneMax, hMPrune_eq, hPruneSteps, hPruneOps⟩⟩

end Witnesses

end Papers.arxiv_2603_00910

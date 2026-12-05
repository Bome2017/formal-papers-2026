module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Schulz, Jakob Ternes, Henning
   Woydt, "Advances in Exact and Approximate Group Closeness Centrality Maximization",
   arXiv:2603.25642, https://arxiv.org/abs/2603.25642. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25642.Defs
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inapproximability of `Greedy` and Vanishing Submodularity Ratio

This module formalizes the second part of Section 5 (`sec:approximation-results`,
`main.tex:686-821`) of Christian Schulz, Jakob Ternes, and Henning Woydt, *Advances in Exact and
Approximate Group Closeness Centrality Maximization* (`arXiv:2603.25642`), including:

* **Greedy algorithm characterization** (`IsGreedyStep`, `IsGreedyRun`) and its bridge
  (`submodularGreedy_isGreedyRun`) to `Cslib.Algorithms.Lean.Submodular.submodularGreedy`.
* **Submodularity ratio and generic submodularity ratio** (`HasSubmodularityRatio`,
  `HasGenericSubmodularityRatio`), equivalence at $\gamma = 1$ with
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, and a self-contained proof of Gong et al.
  (2021)'s $(1 - e^{-\gamma})$ greedy guarantee (`greedy_approx_of_submodularityRatio`).
* **Theorem 2 (`greedy_no_approximation_guarantee`,
  `main.tex:697-808`)**: the graph family $(G_r)_{r \ge 2}$ (`greedyCounterGraph`) demonstrating
  that `Greedy` has no constant-factor approximation guarantee for $k = 2$, independently of the
  closeness numerator (`main.tex:808`), both for arbitrary tie-breaking (`IsGreedyRun`) and for
  `Cslib.Algorithms.Lean.Submodular.submodularGreedy`.
* **Corollary 1 (`groupCloseness_submodularityRatio_arbitrarily_small`, `main.tex:815-821`)**:
  the group closeness centrality function can have a (generic) submodularity ratio $\gamma$
  arbitrarily close to zero.

The generalization to arbitrary fixed $k \ge 2$ via $k$-flower graphs (`main.tex:809-811`) lives
in `Papers.arxiv_2603_25642.FlowerLowerBound`. All results are proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2603_25642

open SimpleGraph
open Cslib.Algorithms.Lean.Submodular
  (IsSubmodular marginalGain submodularGreedy submodularGreedyStep submodularGreedy_zero
    submodularGreedy_succ submodularGreedyStep_max scanCandidates_fst_mem
    card_submodularGreedy_eq_min isSubmodular_iff_marginalGain_le)

/-! ### Greedy Trajectories and Bridge to `CslibFrontier` -/

section GreedyTrajectories

variable {α : Type*} [DecidableEq α]

/-- One step of the `Greedy` algorithm (`main.tex:259, 688`): selects an element `x ∉ S`
maximizing `f (insert x S)` (equivalently maximizing the marginal gain $\Delta(x \mid S)$). -/
def IsGreedyStep (f : Finset α → ℝ) (S : Finset α) (x : α) : Prop :=
  x ∉ S ∧ ∀ y : α, y ∉ S → f (insert y S) ≤ f (insert x S)

/-- Characterization of `IsGreedyStep`. -/
theorem isGreedyStep_iff {f : Finset α → ℝ} {S : Finset α} {x : α} :
    IsGreedyStep f S x ↔ x ∉ S ∧ ∀ y : α, y ∉ S → f (insert y S) ≤ f (insert x S) := by
  rfl

/-- An arbitrary tie-breaking `k`-step trajectory of `Greedy` starting from `S₀ = ∅`
(`main.tex:259, 687-688`). -/
inductive IsGreedyRun (f : Finset α → ℝ) : ℕ → Finset α → Prop
  | zero : IsGreedyRun f 0 ∅
  | succ {k : ℕ} {S : Finset α} {x : α} :
      IsGreedyRun f k S → IsGreedyStep f S x → IsGreedyRun f (k + 1) (insert x S)

/-- A `k`-step greedy trajectory produces a set of cardinality `k`. -/
theorem IsGreedyRun.card_eq {f : Finset α → ℝ} {k : ℕ} {S : Finset α}
    (h : IsGreedyRun f k S) : S.card = k := by
  induction h with
  | zero => simp
  | @succ m T x _ hstep ih =>
    rw [Finset.card_insert_of_notMem hstep.1, ih]

/-- Bridge to `CslibFrontier`: for any full enumeration `xs` of a finite ground type `α` and any
`k ≤ |α|`, the deterministic `Cslib.Algorithms.Lean.Submodular.submodularGreedy f xs k` produces
a valid `k`-step greedy run. -/
theorem submodularGreedy_isGreedyRun [Fintype α] (f : Finset α → ℝ) (xs : List α)
    (hfull : ∀ a : α, a ∈ xs) {k : ℕ} (hk : k ≤ Fintype.card α) :
    IsGreedyRun f k (submodularGreedy f xs k) := by
  have hu_mem : ∀ a : α, a ∈ xs.eraseDups :=
    fun a ↦ List.mem_eraseDups.mpr (hfull a)
  induction k with
  | zero =>
    rw [submodularGreedy_zero]
    exact IsGreedyRun.zero
  | succ m ih =>
    have hm_lt : m < Fintype.card α := Nat.lt_of_succ_le hk
    have hrun_m : IsGreedyRun f m (submodularGreedy f xs m) := ih (Nat.le_of_succ_le hk)
    have hcard_m : (submodularGreedy f xs m).card = m := hrun_m.card_eq
    rw [submodularGreedy_succ]
    set S := submodularGreedy f xs m
    set u := xs.eraseDups
    cases hfilt : u.filter (· ∉ S) with
    | nil =>
      exfalso
      have hcard_lt : S.card < (Finset.univ : Finset α).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨a, -, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hmem : a ∈ u.filter (· ∉ S) := List.mem_filter.mpr ⟨hu_mem a, decide_eq_true haS⟩
      rw [hfilt] at hmem
      cases hmem
    | cons c₀ cs =>
      have hstep_eq : submodularGreedyStep f u S =
          insert (Cslib.Algorithms.Lean.Submodular.scanCandidates f S c₀
            (f (insert c₀ S)) cs).1 S := by
        unfold submodularGreedyStep
        rw [hfilt]
      let x := (Cslib.Algorithms.Lean.Submodular.scanCandidates f S c₀
        (f (insert c₀ S)) cs).1
      have hx_filt : x ∈ u.filter (· ∉ S) := by
        rw [hfilt]
        exact scanCandidates_fst_mem f S c₀ (f (insert c₀ S)) cs
      have hxS : x ∉ S := of_decide_eq_true (List.mem_filter.mp hx_filt).2
      rw [hstep_eq]
      refine IsGreedyRun.succ hrun_m ⟨hxS, fun y hyS ↦ ?_⟩
      rw [← hstep_eq]
      exact submodularGreedyStep_max f u S (hu_mem y) hyS

end GreedyTrajectories

/-! ### Submodularity Ratio and Gong et al. (2021) Greedy Guarantee (`main.tex:813-821`) -/

section SubmodularityRatio

variable {α : Type*} [DecidableEq α]

/-- **Submodularity ratio** $\gamma \in [0, 1]$ (Das–Kempe 2011; Bian et al. 2017):
for all `S, T : Finset α`, $\gamma (f(S \cup T) - f(S)) \le \sum_{e \in T \setminus S}
\Delta(e \mid S)$. -/
def HasSubmodularityRatio (f : Finset α → ℝ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧
    ∀ S T : Finset α, γ * (f (S ∪ T) - f S) ≤ ∑ e ∈ T \ S, marginalGain f S e

/-- Characterization of `HasSubmodularityRatio`. -/
theorem hasSubmodularityRatio_iff {f : Finset α → ℝ} {γ : ℝ} :
    HasSubmodularityRatio f γ ↔
      0 ≤ γ ∧ γ ≤ 1 ∧
        ∀ S T : Finset α, γ * (f (S ∪ T) - f S) ≤ ∑ e ∈ T \ S, marginalGain f S e := by
  rfl

/-- **Generic submodularity ratio** $\gamma \in [0, 1]$ (Gong et al. 2021, cited at
`main.tex:813-821`): for all `A ⊆ B` and `e ∉ B`, $\gamma \cdot \Delta(e \mid B) \le
\Delta(e \mid A)$. -/
def HasGenericSubmodularityRatio (f : Finset α → ℝ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧
    ∀ A B : Finset α, A ⊆ B → ∀ e : α, e ∉ B → γ * marginalGain f B e ≤ marginalGain f A e

/-- Characterization of `HasGenericSubmodularityRatio`. -/
theorem hasGenericSubmodularityRatio_iff {f : Finset α → ℝ} {γ : ℝ} :
    HasGenericSubmodularityRatio f γ ↔
      0 ≤ γ ∧ γ ≤ 1 ∧
        ∀ A B : Finset α, A ⊆ B → ∀ e : α, e ∉ B → γ * marginalGain f B e ≤ marginalGain f A e := by
  rfl

/-- A set function has generic submodularity ratio `1` if and only if it is submodular
(`main.tex:813`). -/
theorem hasGenericSubmodularityRatio_one_iff_isSubmodular (f : Finset α → ℝ) :
    HasGenericSubmodularityRatio f 1 ↔ IsSubmodular f := by
  rw [hasGenericSubmodularityRatio_iff, isSubmodular_iff_marginalGain_le]
  simp only [zero_le_one, le_refl, true_and, one_mul]
  exact ⟨fun h A B e hAB he ↦ h A B hAB e he, fun h A B hAB e he ↦ h e hAB he⟩

/-- Generic submodularity ratio $\gamma$ implies Das–Kempe–Bian submodularity ratio $\gamma$. -/
theorem HasGenericSubmodularityRatio.to_hasSubmodularityRatio {f : Finset α → ℝ} {γ : ℝ}
    (hγ : HasGenericSubmodularityRatio f γ) : HasSubmodularityRatio f γ := by
  rcases hasGenericSubmodularityRatio_iff.mp hγ with ⟨h0, h1, hgen⟩
  rw [hasSubmodularityRatio_iff]
  refine ⟨h0, h1, fun S T ↦ ?_⟩
  have haux : ∀ U : Finset α, Disjoint S U →
      γ * (f (S ∪ U) - f S) ≤ ∑ e ∈ U, marginalGain f S e := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | @insert x U' hxU' ih =>
      intro hdisj
      have hdisj' : Disjoint S U' :=
        Finset.disjoint_of_subset_right (Finset.subset_insert x U') hdisj
      have hxS : x ∉ S := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x U')
      have hxSU' : x ∉ S ∪ U' := by simp [hxS, hxU']
      have hunion : S ∪ insert x U' = insert x (S ∪ U') := by
        ext y; simp
      rw [hunion, Finset.sum_insert hxU']
      have hstep : γ * marginalGain f (S ∪ U') x ≤ marginalGain f S x :=
        hgen S (S ∪ U') Finset.subset_union_left x hxSU'
      have hih := ih hdisj'
      unfold marginalGain at hstep hih ⊢
      linarith
  have hEq : S ∪ T = S ∪ (T \ S) := (Finset.union_sdiff_self_eq_union (s := S) (t := T)).symm
  rw [hEq]
  exact haux (T \ S) Finset.disjoint_sdiff

/-- **Gong et al. (2021) / Bian et al. (2017) greedy approximation guarantee**
(`main.tex:819-820`, proved unconditionally here under standard Lean axioms): for any monotone
set function `f : Finset α → ℝ` with `0 ≤ f ∅` and submodularity ratio $\gamma \in [0, 1]$,
any `k`-step greedy output `S_G` ($k \ge 1$) satisfies
$(1 - e^{-\gamma}) f(\mathrm{OPT}) \le f(S_G)$ for every `OPT` of cardinality at most `k`. -/
theorem greedy_approx_of_submodularityRatio {f : Finset α → ℝ}
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {γ : ℝ} (hγ : HasSubmodularityRatio f γ)
    {k : ℕ} (hk : 1 ≤ k) {S_G : Finset α} (hrun : IsGreedyRun f k S_G)
    {OPT : Finset α} (hOPT : OPT.card ≤ k) :
    (1 - Real.exp (-γ)) * f OPT ≤ f S_G := by
  rcases hasSubmodularityRatio_iff.mp hγ with ⟨hγ0, hγ1, hratio⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_nonneg : 0 ≤ 1 - γ / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv_le : γ / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (hγ1.trans hk1)
    linarith
  have hrec : ∀ m : ℕ, ∀ S : Finset α, IsGreedyRun f m S →
      f OPT - f S ≤ (1 - γ / (k : ℝ)) ^ m * (f OPT - f ∅) := by
    intro m S hm
    induction hm with
    | zero => simp
    | @succ t T x hT hstep ih =>
      have hT_next : f T ≤ f (insert x T) := hmono (Finset.subset_insert x T)
      have hgain_nonneg : 0 ≤ f (insert x T) - f T := sub_nonneg.mpr hT_next
      have hsum : γ * (f OPT - f T) ≤ (k : ℝ) * (f (insert x T) - f T) := by
        calc γ * (f OPT - f T)
            ≤ γ * (f (T ∪ OPT) - f T) :=
              mul_le_mul_of_nonneg_left
                (sub_le_sub_right (hmono Finset.subset_union_right) (f T)) hγ0
          _ ≤ ∑ e ∈ OPT \ T, marginalGain f T e := hratio T OPT
          _ ≤ ∑ _e ∈ OPT \ T, (f (insert x T) - f T) :=
              Finset.sum_le_sum fun e he ↦
                sub_le_sub_right (hstep.2 e (Finset.mem_sdiff.mp he).2) (f T)
          _ = ((OPT \ T).card : ℝ) * (f (insert x T) - f T) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * (f (insert x T) - f T) := by
              have hcard_le : ((OPT \ T).card : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hOPT
              exact mul_le_mul_of_nonneg_right hcard_le hgain_nonneg
      have hdiv : (γ / (k : ℝ)) * (f OPT - f T) ≤ f (insert x T) - f T := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
        linarith
      have hstep_gap : f OPT - f (insert x T) ≤ (1 - γ / (k : ℝ)) * (f OPT - f T) := by
        linarith
      rw [pow_succ', mul_assoc]
      exact hstep_gap.trans (mul_le_mul_of_nonneg_left ih hfac_nonneg)
  have hpow_le : (1 - γ / (k : ℝ)) ^ k ≤ Real.exp (-γ) := by
    calc (1 - γ / (k : ℝ)) ^ k
        ≤ (Real.exp (-(γ / (k : ℝ)))) ^ k :=
          pow_le_pow_left₀ hfac_nonneg (Real.one_sub_le_exp_neg (γ / (k : ℝ))) k
      _ = Real.exp ((k : ℝ) * (-(γ / (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-γ) := by
          congr 1
          field_simp [hk_pos.ne']
  have hOPT_nonneg : 0 ≤ f OPT := hf0.trans (hmono (Finset.empty_subset OPT))
  have hk_gap := hrec k S_G hrun
  have hdrop : (1 - γ / (k : ℝ)) ^ k * (f OPT - f ∅) ≤ (1 - γ / (k : ℝ)) ^ k * f OPT :=
    mul_le_mul_of_nonneg_left (sub_le_self (f OPT) hf0) (pow_nonneg hfac_nonneg k)
  have hexp_mul : (1 - γ / (k : ℝ)) ^ k * f OPT ≤ Real.exp (-γ) * f OPT :=
    mul_le_mul_of_nonneg_right hpow_le hOPT_nonneg
  linarith

/-- Specialization of `greedy_approx_of_submodularityRatio` to generic submodularity ratio and
`Cslib.Algorithms.Lean.Submodular.submodularGreedy`. -/
theorem submodularGreedy_approx_of_genericSubmodularityRatio [Fintype α] {f : Finset α → ℝ}
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {γ : ℝ} (hγ : HasGenericSubmodularityRatio f γ)
    (xs : List α) (hfull : ∀ a : α, a ∈ xs) {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card α)
    {OPT : Finset α} (hOPT : OPT.card ≤ k) :
    (1 - Real.exp (-γ)) * f OPT ≤ f (submodularGreedy f xs k) :=
  greedy_approx_of_submodularityRatio hmono hf0 hγ.to_hasSubmodularityRatio hk
    (submodularGreedy_isGreedyRun f xs hfull hkV) hOPT

end SubmodularityRatio

/-! ### Theorem 2 (`greedy_theorem`, `main.tex:697-808`): Graph Family $(G_r)_{r \ge 2}$ -/

section CounterexampleFamily

/-- Vertex type of the counterexample graph $G_r$ (`main.tex:703-705`, Figure 2):
a path $P$ of $2r - 1$ vertices with $r^2$ leaves attached to each endpoint $e_1$ and $e_2$. -/
inductive CounterVertex (r : ℕ) where
  | path (i : Fin (2 * r - 1))
  | leftLeaf (j : Fin (r ^ 2))
  | rightLeaf (j : Fin (r ^ 2))
  deriving DecidableEq

/-- Canonical equivalence placing `CounterVertex r` in bijection with a finite sum type. -/
def counterVertexEquiv (r : ℕ) :
    CounterVertex r ≃ Fin (2 * r - 1) ⊕ (Fin (r ^ 2) ⊕ Fin (r ^ 2)) where
  toFun
    | .path i => .inl i
    | .leftLeaf j => .inr (.inl j)
    | .rightLeaf j => .inr (.inr j)
  invFun
    | .inl i => .path i
    | .inr (.inl j) => .leftLeaf j
    | .inr (.inr j) => .rightLeaf j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with i | (j | j) <;> rfl

/-- `Fintype` instance for `CounterVertex r`. -/
instance instFintypeCounterVertex (r : ℕ) : Fintype (CounterVertex r) :=
  Fintype.ofEquiv _ (counterVertexEquiv r).symm

/-- Exact vertex count $|V(G_r)| = (2r - 1) + 2r^2$. -/
theorem card_counterVertex (r : ℕ) :
    Fintype.card (CounterVertex r) = (2 * r - 1) + 2 * r ^ 2 := by
  rw [Fintype.card_congr (counterVertexEquiv r)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

/-- Sum splitting over the three vertex parts of `CounterVertex r`. -/
theorem sum_counterVertex {r : ℕ} (f : CounterVertex r → ℕ) :
    ∑ v : CounterVertex r, f v =
      (∑ i : Fin (2 * r - 1), f (.path i)) +
      (∑ j : Fin (r ^ 2), f (.leftLeaf j)) +
      (∑ j : Fin (r ^ 2), f (.rightLeaf j)) := by
  rw [Fintype.sum_equiv (counterVertexEquiv r) f
    (fun x ↦ f ((counterVertexEquiv r).symm x)) (fun v ↦ by simp)]
  simp only [Fintype.sum_sum_type, counterVertexEquiv, Equiv.coe_fn_symm_mk]
  omega

/-- The counterexample graph $G_r$ (`main.tex:703-705`): a path $P$ of $2r - 1$ vertices with
endpoints $e_1 = \mathrm{path}(0)$ and $e_2 = \mathrm{path}(2r - 2)$, central vertex
$c = \mathrm{path}(r - 1)$, and $r^2$ degree-1 leaves attached to each of $e_1$ and $e_2$. -/
def greedyCounterGraph (r : ℕ) : SimpleGraph (CounterVertex r) where
  Adj u v :=
    match u, v with
    | .path i, .path j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .leftLeaf _, .path i => i.val = 0
    | .path i, .leftLeaf _ => i.val = 0
    | .rightLeaf _, .path i => i.val = 2 * r - 2
    | .path i, .rightLeaf _ => i.val = 2 * r - 2
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp_all only [or_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | path i => dsimp only at h; omega
    | leftLeaf _ => exact h
    | rightLeaf _ => exact h⟩

/-- Endpoint $e_1 = \mathrm{path}(0)$ of the path $P$ in $G_r$. -/
def counterE1 (r : ℕ) (hr : 2 ≤ r) : CounterVertex r := .path ⟨0, by omega⟩

/-- Central vertex $c = \mathrm{path}(r - 1)$ of the path $P$ in $G_r$. -/
def counterCenter (r : ℕ) (hr : 2 ≤ r) : CounterVertex r := .path ⟨r - 1, by omega⟩

/-- Endpoint $e_2 = \mathrm{path}(2r - 2)$ of the path $P$ in $G_r$. -/
def counterE2 (r : ℕ) (hr : 2 ≤ r) : CounterVertex r := .path ⟨2 * r - 2, by omega⟩

/-- Closed-form tree distance on `CounterVertex r` ($r \ge 2$). -/
private def counterDist (r : ℕ) : CounterVertex r → CounterVertex r → ℕ
  | .path i, .path j => Nat.dist i.val j.val
  | .path i, .leftLeaf _ => i.val + 1
  | .leftLeaf _, .path j => j.val + 1
  | .path i, .rightLeaf _ => 2 * r - 1 - i.val
  | .rightLeaf _, .path j => 2 * r - 1 - j.val
  | .leftLeaf a, .leftLeaf b => if a = b then 0 else 2
  | .rightLeaf a, .rightLeaf b => if a = b then 0 else 2
  | .leftLeaf _, .rightLeaf _ => 2 * r
  | .rightLeaf _, .leftLeaf _ => 2 * r

private theorem path_dist_le (r : ℕ) (hr : 2 ≤ r) :
    ∀ d : ℕ, ∀ i j : Fin (2 * r - 1), Nat.dist i.val j.val = d →
      (greedyCounterGraph r).Reachable (.path i) (.path j) ∧
        (greedyCounterGraph r).dist (.path i) (.path j) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro i j hd
    have hij : i = j := Fin.ext (by simp only [Nat.dist] at hd; omega)
    subst hij
    exact ⟨Reachable.refl _, by simp⟩
  | succ d ih =>
    intro i j hd
    by_cases hlt : i.val < j.val
    · let i' : Fin (2 * r - 1) := ⟨i.val + 1, by omega⟩
      have hadj : (greedyCounterGraph r).Adj (.path i) (.path i') := Or.inl rfl
      have hdist' : Nat.dist i'.val j.val = d := by
        simp only [Nat.dist, i'] at hd ⊢
        omega
      obtain ⟨hreach', hle'⟩ := ih i' j hdist'
      refine ⟨hadj.reachable.trans hreach', ?_⟩
      have htri := hadj.reachable.dist_triangle_left (.path j)
      have h1 : (greedyCounterGraph r).dist (.path i) (.path i') = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
    · have hlt' : j.val < i.val := by simp only [Nat.dist] at hd; omega
      let j' : Fin (2 * r - 1) := ⟨j.val + 1, by omega⟩
      have hadj : (greedyCounterGraph r).Adj (.path j) (.path j') := Or.inl rfl
      have hdist' : Nat.dist i.val j'.val = d := by
        simp only [Nat.dist, j'] at hd ⊢
        omega
      obtain ⟨hreach', hle'⟩ := ih i j' hdist'
      refine ⟨hreach'.trans hadj.reachable.symm, ?_⟩
      have htri := hadj.reachable.symm.dist_triangle_right (.path i)
      have h1 : (greedyCounterGraph r).dist (.path j') (.path j) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      omega

/-- Every graph $G_r$ ($r \ge 2$) is connected. -/
theorem greedyCounterGraph_connected {r : ℕ} (hr : 2 ≤ r) :
    (greedyCounterGraph r).Connected := by
  have : Nonempty (CounterVertex r) := ⟨counterE1 r hr⟩
  have htoE1 : ∀ v : CounterVertex r, (greedyCounterGraph r).Reachable v (counterE1 r hr) := by
    intro v
    cases v with
    | path i => exact (path_dist_le r hr _ i ⟨0, by omega⟩ rfl).1
    | leftLeaf j =>
      exact Adj.reachable (show (greedyCounterGraph r).Adj (.leftLeaf j) (counterE1 r hr) from rfl)
    | rightLeaf j =>
      have hadj : (greedyCounterGraph r).Adj (.rightLeaf j) (counterE2 r hr) := rfl
      exact hadj.reachable.trans (path_dist_le r hr _ ⟨2 * r - 2, by omega⟩ ⟨0, by omega⟩ rfl).1
  refine Connected.mk fun u v ↦ (htoE1 u).trans (htoE1 v).symm

private theorem counterDist_lip {r : ℕ} (hr : 2 ≤ r) {u v : CounterVertex r} (w : CounterVertex r)
    (hadj : (greedyCounterGraph r).Adj u v) :
    counterDist r u w ≤ counterDist r v w + 1 := by
  cases u <;> cases v <;> cases w <;>
    simp only [greedyCounterGraph, counterDist, Nat.dist] at hadj ⊢
  all_goals
    first
    | (split_ifs <;> omega)
    | omega

private theorem counterDist_le_dist {r : ℕ} (hr : 2 ≤ r) (u v : CounterVertex r) :
    counterDist r u v ≤ (greedyCounterGraph r).dist u v := by
  obtain ⟨p, hp⟩ := (greedyCounterGraph_connected hr).exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil =>
    rename_i x
    cases x <;> simp [counterDist, Nat.dist]
  | @cons a b c hadj q ih =>
    have hlip := counterDist_lip hr c hadj
    simp only [Walk.length_cons]
    omega

private theorem dist_le_counterDist {r : ℕ} (hr : 2 ≤ r) (u v : CounterVertex r) :
    (greedyCounterGraph r).dist u v ≤ counterDist r u v := by
  have hconn := greedyCounterGraph_connected hr
  have hl_e1 : ∀ j : Fin (r ^ 2), (greedyCounterGraph r).dist (.leftLeaf j) (counterE1 r hr) = 1 :=
    fun j ↦ SimpleGraph.dist_eq_one_iff_adj.mpr rfl
  have hr_e2 : ∀ j : Fin (r ^ 2), (greedyCounterGraph r).dist (.rightLeaf j) (counterE2 r hr) = 1 :=
    fun j ↦ SimpleGraph.dist_eq_one_iff_adj.mpr rfl
  cases u with
  | path i =>
    cases v with
    | path j => exact (path_dist_le r hr _ i j rfl).2
    | leftLeaf j =>
      have htri := hconn.dist_triangle (u := .path i) (v := counterE1 r hr) (w := .leftLeaf j)
      have hp := (path_dist_le r hr _ i ⟨0, by omega⟩ rfl).2
      have h1 : (greedyCounterGraph r).dist (counterE1 r hr) (.leftLeaf j) = 1 := by
        rw [SimpleGraph.dist_comm]; exact hl_e1 j
      simp only [counterE1, counterDist, Nat.dist] at htri hp h1 ⊢
      omega
    | rightLeaf j =>
      have htri := hconn.dist_triangle (u := .path i) (v := counterE2 r hr) (w := .rightLeaf j)
      have hp := (path_dist_le r hr _ i ⟨2 * r - 2, by omega⟩ rfl).2
      have h1 : (greedyCounterGraph r).dist (counterE2 r hr) (.rightLeaf j) = 1 := by
        rw [SimpleGraph.dist_comm]; exact hr_e2 j
      simp only [counterE2, counterDist, Nat.dist] at htri hp h1 ⊢
      omega
  | leftLeaf a =>
    cases v with
    | path j =>
      have htri := hconn.dist_triangle (u := .leftLeaf a) (v := counterE1 r hr) (w := .path j)
      have hp := (path_dist_le r hr _ ⟨0, by omega⟩ j rfl).2
      have h1 := hl_e1 a
      simp only [counterE1, counterDist, Nat.dist] at htri hp h1 ⊢
      omega
    | leftLeaf b =>
      by_cases hab : a = b
      · subst hab; simp [counterDist]
      · have htri := hconn.dist_triangle (u := .leftLeaf a) (v := counterE1 r hr) (w := .leftLeaf b)
        have h1 := hl_e1 a
        have h2 : (greedyCounterGraph r).dist (counterE1 r hr) (.leftLeaf b) = 1 := by
          rw [SimpleGraph.dist_comm]; exact hl_e1 b
        simp only [counterDist, hab, ↓reduceIte]
        omega
    | rightLeaf b =>
      have htri1 := hconn.dist_triangle (u := .leftLeaf a) (v := counterE1 r hr) (w := .rightLeaf b)
      have htri2 := hconn.dist_triangle (u := counterE1 r hr) (v := counterE2 r hr)
        (w := .rightLeaf b)
      have hp := (path_dist_le r hr _ ⟨0, by omega⟩ ⟨2 * r - 2, by omega⟩ rfl).2
      have h1 := hl_e1 a
      have h2 : (greedyCounterGraph r).dist (counterE2 r hr) (.rightLeaf b) = 1 := by
        rw [SimpleGraph.dist_comm]; exact hr_e2 b
      simp only [counterE1, counterE2, counterDist, Nat.dist] at htri1 htri2 hp h1 h2 ⊢
      omega
  | rightLeaf a =>
    cases v with
    | path j =>
      have htri := hconn.dist_triangle (u := .rightLeaf a) (v := counterE2 r hr) (w := .path j)
      have hp := (path_dist_le r hr _ ⟨2 * r - 2, by omega⟩ j rfl).2
      have h1 := hr_e2 a
      simp only [counterE2, counterDist, Nat.dist] at htri hp h1 ⊢
      omega
    | leftLeaf b =>
      have htri1 := hconn.dist_triangle (u := .rightLeaf a) (v := counterE2 r hr) (w := .leftLeaf b)
      have htri2 := hconn.dist_triangle (u := counterE2 r hr) (v := counterE1 r hr)
        (w := .leftLeaf b)
      have hp := (path_dist_le r hr _ ⟨2 * r - 2, by omega⟩ ⟨0, by omega⟩ rfl).2
      have h1 := hr_e2 a
      have h2 : (greedyCounterGraph r).dist (counterE1 r hr) (.leftLeaf b) = 1 := by
        rw [SimpleGraph.dist_comm]; exact hl_e1 b
      simp only [counterE1, counterE2, counterDist, Nat.dist] at htri1 htri2 hp h1 h2 ⊢
      omega
    | rightLeaf b =>
      by_cases hab : a = b
      · subst hab; simp [counterDist]
      · have htri := hconn.dist_triangle (u := .rightLeaf a) (v := counterE2 r hr)
          (w := .rightLeaf b)
        have h1 := hr_e2 a
        have h2 : (greedyCounterGraph r).dist (counterE2 r hr) (.rightLeaf b) = 1 := by
          rw [SimpleGraph.dist_comm]; exact hr_e2 b
        simp only [counterDist, hab, ↓reduceIte]
        omega

private theorem greedyCounterGraph_dist_eq {r : ℕ} (hr : 2 ≤ r) (u v : CounterVertex r) :
    (greedyCounterGraph r).dist u v = counterDist r u v :=
  le_antisymm (dist_le_counterDist hr u v) (counterDist_le_dist hr u v)

/-- Step 1 of `Greedy` on $G_r$ (`main.tex:793`): the central vertex `c` is the unique strict
minimizer of singleton group farness $f(\{v\})$ for every $r \ge 2$. -/
theorem counter_step1_unique_min {r : ℕ} (hr : 2 ≤ r) (v : CounterVertex r)
    (hv : v ≠ counterCenter r hr) :
    groupFarness (greedyCounterGraph r) {counterCenter r hr} <
      groupFarness (greedyCounterGraph r) {v} := by
  have hpath_min : ∀ m : Fin (2 * r - 1), m.val ≠ r - 1 →
      groupFarness (greedyCounterGraph r) {counterCenter r hr} <
        groupFarness (greedyCounterGraph r) {.path m} := by
    intro m hm
    rw [groupFarness_singleton, groupFarness_singleton, sum_counterVertex, sum_counterVertex]
    simp only [greedyCounterGraph_dist_eq hr, counterCenter, counterDist]
    have hleaves_c :
        (∑ _j : Fin (r ^ 2), (r - 1 + 1)) + (∑ _j : Fin (r ^ 2), (2 * r - 1 - (r - 1))) =
          2 * r ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : r - 1 + 1 = r := by omega
      have h2 : 2 * r - 1 - (r - 1) = r := by omega
      rw [h1, h2]
      ring
    have hleaves_m :
        (∑ _j : Fin (r ^ 2), (m.val + 1)) + (∑ _j : Fin (r ^ 2), (2 * r - 1 - m.val)) =
          2 * r ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hsum_val : (m.val + 1) + (2 * r - 1 - m.val) = 2 * r := by omega
      calc r ^ 2 * (m.val + 1) + r ^ 2 * (2 * r - 1 - m.val)
          = r ^ 2 * ((m.val + 1) + (2 * r - 1 - m.val)) := by ring
        _ = r ^ 2 * (2 * r) := by rw [hsum_val]
        _ = 2 * r ^ 3 := by ring
    -- Reflection pairing `t ↔ Fin.rev t` proves path farness is strictly minimized at `r - 1`.
    have hpath_strict :
        ∑ t : Fin (2 * r - 1), Nat.dist t.val (r - 1) <
          ∑ t : Fin (2 * r - 1), Nat.dist t.val m.val := by
      have hrev_eq : ∀ k : ℕ,
          2 * ∑ t : Fin (2 * r - 1), Nat.dist t.val k =
            ∑ t : Fin (2 * r - 1), (Nat.dist t.val k + Nat.dist (t.rev).val k) := by
        intro k
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        exact (Equiv.sum_comp Fin.revPerm (fun t : Fin (2 * r - 1) ↦ Nat.dist t.val k)).symm
      suffices h2 : 2 * ∑ t : Fin (2 * r - 1), Nat.dist t.val (r - 1) <
          2 * ∑ t : Fin (2 * r - 1), Nat.dist t.val m.val by omega
      rw [hrev_eq (r - 1), hrev_eq m.val]
      refine Finset.sum_lt_sum ?_ ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      · intro t _
        have hrev : t.rev.val = 2 * r - 2 - t.val := by
          simp only [Fin.val_rev]
          omega
        rw [hrev]
        simp only [Nat.dist]
        omega
      · have hrev : (⟨r - 1, by omega⟩ : Fin (2 * r - 1)).rev.val = r - 1 := by
          simp only [Fin.val_rev]
          omega
        rw [hrev]
        simp only [Nat.dist]
        omega
    omega
  cases v with
  | path m =>
    have hm : m.val ≠ r - 1 := by
      intro heq
      apply hv
      simp only [counterCenter, CounterVertex.path.injEq]
      exact Fin.ext heq
    exact hpath_min m hm
  | leftLeaf j =>
    have he1_lt := hpath_min ⟨0, by omega⟩ (by dsimp only; omega)
    have hleaf_gt : groupFarness (greedyCounterGraph r) {counterE1 r hr} <
        groupFarness (greedyCounterGraph r) {.leftLeaf j} := by
      rw [groupFarness_singleton, groupFarness_singleton, sum_counterVertex, sum_counterVertex]
      simp only [greedyCounterGraph_dist_eq hr, counterE1, counterDist]
      have hpath_le : ∑ t : Fin (2 * r - 1), Nat.dist t.val 0 <
          ∑ t : Fin (2 * r - 1), (t.val + 1) := by
        refine Finset.sum_lt_sum (fun t _ ↦ by simp [Nat.dist])
          ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [Nat.dist]⟩
      have hleft_le : ∑ _a : Fin (r ^ 2), (0 + 1) ≤
          ∑ a : Fin (r ^ 2), (if a = j then 0 else 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        have hpt : ∀ a ∈ Finset.univ.erase j, (if a = j then 0 else 2) = 2 :=
          fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have hr4 : 4 ≤ r ^ 2 := by nlinarith
        simp only [smul_eq_mul]
        omega
      have hright_le : ∑ _a : Fin (r ^ 2), (2 * r - 1 - 0) ≤ ∑ _a : Fin (r ^ 2), (2 * r) :=
        Finset.sum_le_sum fun _ _ ↦ by omega
      omega
    exact he1_lt.trans hleaf_gt
  | rightLeaf j =>
    have he2_lt := hpath_min ⟨2 * r - 2, by omega⟩ (by dsimp only; omega)
    have hleaf_gt : groupFarness (greedyCounterGraph r) {counterE2 r hr} <
        groupFarness (greedyCounterGraph r) {.rightLeaf j} := by
      rw [groupFarness_singleton, groupFarness_singleton, sum_counterVertex, sum_counterVertex]
      simp only [greedyCounterGraph_dist_eq hr, counterE2, counterDist]
      have hpath_le : ∑ t : Fin (2 * r - 1), Nat.dist t.val (2 * r - 2) <
          ∑ t : Fin (2 * r - 1), (2 * r - 1 - t.val) := by
        refine Finset.sum_lt_sum (fun t _ ↦ by simp only [Nat.dist]; omega)
          ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp only [Nat.dist]; omega⟩
      have hright_le : ∑ _a : Fin (r ^ 2), (2 * r - 1 - (2 * r - 2)) ≤
          ∑ a : Fin (r ^ 2), (if a = j then 0 else 2) := by
        have h1eq : 2 * r - 1 - (2 * r - 2) = 1 := by omega
        simp only [h1eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        have hpt : ∀ a ∈ Finset.univ.erase j, (if a = j then 0 else 2) = 2 :=
          fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have hr4 : 4 ≤ r ^ 2 := by nlinarith
        simp only [smul_eq_mul]
        omega
      have hleft_le : ∑ _a : Fin (r ^ 2), (2 * r - 2 + 1) ≤ ∑ _a : Fin (r ^ 2), (2 * r) :=
        Finset.sum_le_sum fun _ _ ↦ by omega
      omega
    exact he2_lt.trans hleaf_gt

/-- Symmetry between `{c, e₁}` and `{c, e₂}` in $G_r$ (`main.tex:794`). -/
theorem counter_step2_e1_eq_e2 {r : ℕ} (hr : 2 ≤ r) :
    groupFarness (greedyCounterGraph r) {counterE1 r hr, counterCenter r hr} =
      groupFarness (greedyCounterGraph r) {counterE2 r hr, counterCenter r hr} := by
  rw [groupFarness_eq_sum, groupFarness_eq_sum, sum_counterVertex, sum_counterVertex]
  have hd_pair : ∀ v w : CounterVertex r,
      distToSet (greedyCounterGraph r) v {w, counterCenter r hr} =
        min (counterDist r v w) (counterDist r v (counterCenter r hr)) := by
    intro v w
    rw [distToSet_insert _ v w (Finset.singleton_nonempty _), distToSet_singleton,
      greedyCounterGraph_dist_eq hr, greedyCounterGraph_dist_eq hr]
  simp only [hd_pair]
  simp only [counterE1, counterE2, counterCenter, counterDist]
  have hpath :
      ∑ i : Fin (2 * r - 1), min (Nat.dist i.val 0) (Nat.dist i.val (r - 1)) =
        ∑ i : Fin (2 * r - 1), min (Nat.dist i.val (2 * r - 2)) (Nat.dist i.val (r - 1)) := by
    rw [← Equiv.sum_comp Fin.revPerm
      (fun i : Fin (2 * r - 1) ↦ min (Nat.dist i.val 0) (Nat.dist i.val (r - 1)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrev : i.rev.val = 2 * r - 2 - i.val := by simp only [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply, hrev, Nat.dist]
    omega
  have hl1 : ∑ _j : Fin (r ^ 2), min (0 + 1) (r - 1 + 1) = r ^ 2 := by
    have hmin : min (0 + 1) (r - 1 + 1) = 1 := by omega
    simp only [hmin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hr1 : ∑ _j : Fin (r ^ 2), min (2 * r - 1 - 0) (2 * r - 1 - (r - 1)) = r ^ 3 := by
    have hmin : min (2 * r - 1 - 0) (2 * r - 1 - (r - 1)) = r := by omega
    simp only [hmin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hl2 : ∑ _j : Fin (r ^ 2), min (2 * r - 2 + 1) (r - 1 + 1) = r ^ 3 := by
    have hmin : min (2 * r - 2 + 1) (r - 1 + 1) = r := by omega
    simp only [hmin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hr2 : ∑ _j : Fin (r ^ 2), min (2 * r - 1 - (2 * r - 2)) (2 * r - 1 - (r - 1)) = r ^ 2 := by
    have hmin : min (2 * r - 1 - (2 * r - 2)) (2 * r - 1 - (r - 1)) = 1 := by omega
    simp only [hmin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hpath, hl1, hr1, hl2, hr2]
  ring

/-- Step 2 of `Greedy` on $G_r$ (`main.tex:794`): after selecting `c`, `e₁` and `e₂` strictly
beat every other vertex `v ∉ {c, e₁, e₂}` in minimizing `groupFarness G {v, c}`. -/
theorem counter_step2_strict_min {r : ℕ} (hr : 2 ≤ r) (v : CounterVertex r)
    (hvc : v ≠ counterCenter r hr) (hve1 : v ≠ counterE1 r hr) (hve2 : v ≠ counterE2 r hr) :
    groupFarness (greedyCounterGraph r) {counterE1 r hr, counterCenter r hr} <
      groupFarness (greedyCounterGraph r) {v, counterCenter r hr} := by
  have hd_pair : ∀ u w : CounterVertex r,
      distToSet (greedyCounterGraph r) u {w, counterCenter r hr} =
        min (counterDist r u w) (counterDist r u (counterCenter r hr)) := by
    intro u w
    rw [distToSet_insert _ u w (Finset.singleton_nonempty _), distToSet_singleton,
      greedyCounterGraph_dist_eq hr, greedyCounterGraph_dist_eq hr]
  cases v with
  | leftLeaf j =>
    rw [groupFarness_eq_sum, groupFarness_eq_sum, sum_counterVertex, sum_counterVertex]
    simp only [hd_pair]
    simp only [counterE1, counterCenter, counterDist]
    have hpath :
        ∑ i : Fin (2 * r - 1), min (Nat.dist i.val 0) (Nat.dist i.val (r - 1)) ≤
          ∑ i : Fin (2 * r - 1), min (i.val + 1) (Nat.dist i.val (r - 1)) :=
      Finset.sum_le_sum fun i _ ↦ by simp only [Nat.dist]; omega
    have hright :
        ∑ _a : Fin (r ^ 2), min (2 * r - 1 - 0) (2 * r - 1 - (r - 1)) ≤
          ∑ _a : Fin (r ^ 2), min (2 * r) (2 * r - 1 - (r - 1)) :=
      Finset.sum_le_sum fun _ _ ↦ by omega
    have hleft :
        ∑ _a : Fin (r ^ 2), min (0 + 1) (r - 1 + 1) <
          ∑ a : Fin (r ^ 2), min (if a = j then 0 else 2) (r - 1 + 1) := by
      have h1 : ∑ _a : Fin (r ^ 2), min (0 + 1) (r - 1 + 1) = r ^ 2 := by
        have hm : min (0 + 1) (r - 1 + 1) = 1 := by omega
        simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, Nat.zero_min, zero_add]
      have hpt : ∀ a ∈ Finset.univ.erase j,
          min (if a = j then 0 else 2) (r - 1 + 1) = 2 := fun a ha ↦ by
        simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have hr4 : 4 ≤ r ^ 2 := by nlinarith
      omega
    omega
  | rightLeaf j =>
    rw [counter_step2_e1_eq_e2 hr, groupFarness_eq_sum, groupFarness_eq_sum,
      sum_counterVertex, sum_counterVertex]
    simp only [hd_pair]
    simp only [counterE2, counterCenter, counterDist]
    have hpath :
        ∑ i : Fin (2 * r - 1), min (Nat.dist i.val (2 * r - 2)) (Nat.dist i.val (r - 1)) ≤
          ∑ i : Fin (2 * r - 1), min (2 * r - 1 - i.val) (Nat.dist i.val (r - 1)) :=
      Finset.sum_le_sum fun i _ ↦ by simp only [Nat.dist]; omega
    have hleft :
        ∑ _a : Fin (r ^ 2), min (2 * r - 2 + 1) (r - 1 + 1) ≤
          ∑ _a : Fin (r ^ 2), min (2 * r) (r - 1 + 1) :=
      Finset.sum_le_sum fun _ _ ↦ by omega
    have hright :
        ∑ _a : Fin (r ^ 2), min (2 * r - 1 - (2 * r - 2)) (2 * r - 1 - (r - 1)) <
          ∑ a : Fin (r ^ 2), min (if a = j then 0 else 2) (2 * r - 1 - (r - 1)) := by
      have h1 : ∑ _a : Fin (r ^ 2), min (2 * r - 1 - (2 * r - 2)) (2 * r - 1 - (r - 1)) =
          r ^ 2 := by
        have hm : min (2 * r - 1 - (2 * r - 2)) (2 * r - 1 - (r - 1)) = 1 := by omega
        simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, Nat.zero_min, zero_add]
      have hpt : ∀ a ∈ Finset.univ.erase j,
          min (if a = j then 0 else 2) (2 * r - 1 - (r - 1)) = 2 := fun a ha ↦ by
        simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have hr4 : 4 ≤ r ^ 2 := by nlinarith
      omega
    omega
  | path m =>
    have hm_ne_c : m.val ≠ r - 1 := fun h ↦
      hvc (by simp only [counterCenter, CounterVertex.path.injEq]; exact Fin.ext h)
    have hm_ne_0 : m.val ≠ 0 := fun h ↦
      hve1 (by simp only [counterE1, CounterVertex.path.injEq]; exact Fin.ext h)
    have hm_ne_end : m.val ≠ 2 * r - 2 := fun h ↦
      hve2 (by simp only [counterE2, CounterVertex.path.injEq]; exact Fin.ext h)
    by_cases hleft_side : m.val < r - 1
    · rw [groupFarness_eq_sum, groupFarness_eq_sum, sum_counterVertex, sum_counterVertex]
      simp only [hd_pair]
      simp only [counterE1, counterCenter, counterDist]
      -- Right leaves have identical distance `r` to both `{e₁, c}` and `{path m, c}`.
      have hright_eq :
          ∑ _a : Fin (r ^ 2), min (2 * r - 1 - 0) (2 * r - 1 - (r - 1)) =
            ∑ _a : Fin (r ^ 2), min (2 * r - 1 - m.val) (2 * r - 1 - (r - 1)) :=
        Finset.sum_congr rfl fun _ _ ↦ by omega
      -- Left leaves cost `r ^ 2` for `{e₁, c}` and at least `2 * r ^ 2` for `{path m, c}`.
      have hleft_e1 : ∑ _a : Fin (r ^ 2), min (0 + 1) (r - 1 + 1) = r ^ 2 := by
        have hm : min (0 + 1) (r - 1 + 1) = 1 := by omega
        simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hleft_m : 2 * r ^ 2 ≤ ∑ _a : Fin (r ^ 2), min (m.val + 1) (r - 1 + 1) := by
        have hm : 2 ≤ min (m.val + 1) (r - 1 + 1) := by omega
        calc 2 * r ^ 2 = ∑ _a : Fin (r ^ 2), 2 := by
              simp [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ _a : Fin (r ^ 2), min (m.val + 1) (r - 1 + 1) := Finset.sum_le_sum fun _ _ ↦ hm
      -- Split path into `i.val < r - 1` and `r - 1 ≤ i.val`.
      let L : Finset (Fin (2 * r - 1)) := Finset.univ.filter fun i ↦ i.val < r - 1
      let R : Finset (Fin (2 * r - 1)) := Finset.univ.filter fun i ↦ ¬(i.val < r - 1)
      have hpart : ∀ f : Fin (2 * r - 1) → ℕ,
          ∑ i : Fin (2 * r - 1), f i = (∑ i ∈ L, f i) + (∑ i ∈ R, f i) := fun f ↦
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r - 1) ↦ i.val < r - 1)
          f).symm
      rw [hpart, hpart]
      have hR_eq :
          ∑ i ∈ R, min (Nat.dist i.val 0) (Nat.dist i.val (r - 1)) =
            ∑ i ∈ R, min (Nat.dist i.val m.val) (Nat.dist i.val (r - 1)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hiR : ¬(i.val < r - 1) := (Finset.mem_filter.mp hi).2
          simp only [Nat.dist]
          omega
      have hL_card : L.card ≤ r - 1 := by
        have hmap : L.image Fin.val ⊆ Finset.range (r - 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        have hinj : L.card = (L.image Fin.val).card :=
          (Finset.card_image_of_injective L Fin.val_injective).symm
        rw [hinj]
        exact (Finset.card_le_card hmap).trans (by simp)
      have hL_bound :
          ∑ i ∈ L, min (Nat.dist i.val 0) (Nat.dist i.val (r - 1)) < r ^ 2 := by
        have hle1 : ∑ i ∈ L, min (Nat.dist i.val 0) (Nat.dist i.val (r - 1)) ≤
            ∑ _i ∈ L, (r - 1) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hiL : i.val < r - 1 := (Finset.mem_filter.mp hi).2
            simp only [Nat.dist]
            omega
        rw [Finset.sum_const, smul_eq_mul] at hle1
        have hsq : (r - 1) * (r - 1) < r ^ 2 := by
          have : r = (r - 1) + 1 := by omega
          nlinarith
        exact lt_of_le_of_lt (hle1.trans (Nat.mul_le_mul_right (r - 1) hL_card)) hsq
      omega
    · have hright_side : r - 1 < m.val := by omega
      rw [counter_step2_e1_eq_e2 hr, groupFarness_eq_sum, groupFarness_eq_sum,
        sum_counterVertex, sum_counterVertex]
      simp only [hd_pair]
      simp only [counterE2, counterCenter, counterDist]
      have hleft_eq :
          ∑ _a : Fin (r ^ 2), min (2 * r - 2 + 1) (r - 1 + 1) =
            ∑ _a : Fin (r ^ 2), min (m.val + 1) (r - 1 + 1) :=
        Finset.sum_congr rfl fun _ _ ↦ by omega
      have hright_e2 :
          ∑ _a : Fin (r ^ 2), min (2 * r - 1 - (2 * r - 2)) (2 * r - 1 - (r - 1)) = r ^ 2 := by
        have hm : min (2 * r - 1 - (2 * r - 2)) (2 * r - 1 - (r - 1)) = 1 := by omega
        simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hright_m :
          2 * r ^ 2 ≤ ∑ _a : Fin (r ^ 2), min (2 * r - 1 - m.val) (2 * r - 1 - (r - 1)) := by
        have hm : 2 ≤ min (2 * r - 1 - m.val) (2 * r - 1 - (r - 1)) := by omega
        calc 2 * r ^ 2 = ∑ _a : Fin (r ^ 2), 2 := by
              simp [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ _a : Fin (r ^ 2), min (2 * r - 1 - m.val) (2 * r - 1 - (r - 1)) :=
              Finset.sum_le_sum fun _ _ ↦ hm
      let L : Finset (Fin (2 * r - 1)) := Finset.univ.filter fun i ↦ i.val ≤ r - 1
      let R : Finset (Fin (2 * r - 1)) := Finset.univ.filter fun i ↦ ¬(i.val ≤ r - 1)
      have hpart : ∀ f : Fin (2 * r - 1) → ℕ,
          ∑ i : Fin (2 * r - 1), f i = (∑ i ∈ L, f i) + (∑ i ∈ R, f i) := fun f ↦
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r - 1) ↦ i.val ≤ r - 1)
          f).symm
      rw [hpart, hpart]
      have hL_eq :
          ∑ i ∈ L, min (Nat.dist i.val (2 * r - 2)) (Nat.dist i.val (r - 1)) =
            ∑ i ∈ L, min (Nat.dist i.val m.val) (Nat.dist i.val (r - 1)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hiL : i.val ≤ r - 1 := (Finset.mem_filter.mp hi).2
          simp only [Nat.dist]
          omega
      have hR_card : R.card ≤ r - 1 := by
        have hmap : R.image (fun i : Fin (2 * r - 1) ↦ 2 * r - 2 - i.val) ⊆
            Finset.range (r - 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hiR : ¬(i.val ≤ r - 1) := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun i : Fin (2 * r - 1) ↦ 2 * r - 2 - i.val) (R : Set _) := by
          intro i _ j _ h
          dsimp only at h
          exact Fin.ext (by omega)
        have hcard_eq : R.card = (R.image fun i : Fin (2 * r - 1) ↦ 2 * r - 2 - i.val).card :=
          (Finset.card_image_of_injOn hinj).symm
        rw [hcard_eq]
        exact (Finset.card_le_card hmap).trans (by simp)
      have hR_bound :
          ∑ i ∈ R, min (Nat.dist i.val (2 * r - 2)) (Nat.dist i.val (r - 1)) < r ^ 2 := by
        have hle1 : ∑ i ∈ R, min (Nat.dist i.val (2 * r - 2)) (Nat.dist i.val (r - 1)) ≤
            ∑ _i ∈ R, (r - 1) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hiR : ¬(i.val ≤ r - 1) := (Finset.mem_filter.mp hi).2
            simp only [Nat.dist]
            omega
        rw [Finset.sum_const, smul_eq_mul] at hle1
        have hsq : (r - 1) * (r - 1) < r ^ 2 := by
          have : r = (r - 1) + 1 := by omega
          nlinarith
        exact lt_of_le_of_lt (hle1.trans (Nat.mul_le_mul_right (r - 1) hR_card)) hsq
      omega

/-- Exact characterization of any 2-step greedy output on $G_r$ for any objective strictly
antitone in `groupFarness` (`main.tex:793-794`): `S_G = {e₁, c}` or `S_G = {e₂, c}`. -/
theorem counter_greedy_run_eq {r : ℕ} (hr : 2 ≤ r) {obj : Finset (CounterVertex r) → ℝ}
    (h1 : ∀ u v : CounterVertex r,
      (obj {u} ≤ obj {v} ↔ groupFarness (greedyCounterGraph r) {v} ≤
        groupFarness (greedyCounterGraph r) {u}))
    (h2 : ∀ u v : CounterVertex r, u ≠ counterCenter r hr → v ≠ counterCenter r hr →
      (obj {u, counterCenter r hr} ≤ obj {v, counterCenter r hr} ↔
        groupFarness (greedyCounterGraph r) {v, counterCenter r hr} ≤
          groupFarness (greedyCounterGraph r) {u, counterCenter r hr}))
    {S_G : Finset (CounterVertex r)} (hrun : IsGreedyRun obj 2 S_G) :
    S_G = {counterE1 r hr, counterCenter r hr} ∨ S_G = {counterE2 r hr, counterCenter r hr} := by
  cases hrun with
  | @succ _ S₁ v₂ hrun1 hstep2 =>
    cases hrun1 with
    | @succ _ S₀ v₁ hrun0 hstep1 =>
      cases hrun0 with
      | zero =>
        have hv1_eq : v₁ = counterCenter r hr := by
          by_contra hne
          have hlt := counter_step1_unique_min hr v₁ hne
          have hle := (h1 (counterCenter r hr) v₁).mp
            (by simpa using hstep1.2 (counterCenter r hr) (Finset.notMem_empty _))
          omega
        subst hv1_eq
        have hv2_ne_c : v₂ ≠ counterCenter r hr := by
          intro h; exact hstep2.1 (by simp [h])
        by_cases he1 : v₂ = counterE1 r hr
        · left; simp [he1]
        · by_cases he2 : v₂ = counterE2 r hr
          · right; simp [he2]
          · exfalso
            have hlt := counter_step2_strict_min hr v₂ hv2_ne_c he1 he2
            have he1_notMem :
                counterE1 r hr ∉ ({counterCenter r hr} : Finset (CounterVertex r)) := by
              simp [counterE1, counterCenter, Fin.ext_iff]
              omega
            have hle := (h2 (counterE1 r hr) v₂
              (by simp [counterE1, counterCenter, Fin.ext_iff]; omega) hv2_ne_c).mp
              (by simpa using hstep2.2 (counterE1 r hr) he1_notMem)
            omega

/-- Lower bound on greedy farness (`main.tex:795-796`): $f(S^G_r) \ge r^3$. -/
theorem counter_greedy_farness_ge {r : ℕ} (hr : 2 ≤ r) :
    r ^ 3 ≤ groupFarness (greedyCounterGraph r) {counterE1 r hr, counterCenter r hr} := by
  rw [groupFarness_eq_sum, sum_counterVertex]
  have hr_sum :
      ∑ j : Fin (r ^ 2), distToSet (greedyCounterGraph r) (.rightLeaf j)
        {counterE1 r hr, counterCenter r hr} = r ^ 3 := by
    have hpt : ∀ j : Fin (r ^ 2),
        distToSet (greedyCounterGraph r) (.rightLeaf j)
          {counterE1 r hr, counterCenter r hr} = r := fun j ↦ by
      rw [distToSet_insert _ _ _ (Finset.singleton_nonempty _), distToSet_singleton,
        greedyCounterGraph_dist_eq hr, greedyCounterGraph_dist_eq hr]
      simp only [counterE1, counterCenter, counterDist]
      omega
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  omega

private theorem two_mul_sum_range_id (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Upper bound on the benchmark solution $S_e = \{e_1, e_2\}$ (`main.tex:800-802`):
$f(\{e_1, e_2\}) \le 3 r^2 - r$. -/
theorem counter_opt_farness_le {r : ℕ} (hr : 2 ≤ r) :
    groupFarness (greedyCounterGraph r) {counterE1 r hr, counterE2 r hr} ≤ 3 * r ^ 2 - r := by
  rw [groupFarness_eq_sum, sum_counterVertex]
  have hd_pair : ∀ u : CounterVertex r,
      distToSet (greedyCounterGraph r) u {counterE1 r hr, counterE2 r hr} =
        min (counterDist r u (counterE1 r hr)) (counterDist r u (counterE2 r hr)) := fun u ↦ by
    rw [distToSet_insert _ _ _ (Finset.singleton_nonempty _), distToSet_singleton,
      greedyCounterGraph_dist_eq hr, greedyCounterGraph_dist_eq hr]
  simp only [hd_pair]
  simp only [counterE1, counterE2, counterDist]
  have hl : ∑ _j : Fin (r ^ 2), min (0 + 1) (2 * r - 2 + 1) = r ^ 2 := by
    have hm : min (0 + 1) (2 * r - 2 + 1) = 1 := by omega
    simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hr_sum : ∑ _j : Fin (r ^ 2), min (2 * r - 1 - 0) (2 * r - 1 - (2 * r - 2)) = r ^ 2 := by
    have hm : min (2 * r - 1 - 0) (2 * r - 1 - (2 * r - 2)) = 1 := by omega
    simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hpath :
      ∑ i : Fin (2 * r - 1), min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2)) ≤ r ^ 2 - r := by
    have hsplit :
        ∑ i : Fin (2 * r - 1), min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2)) ≤
          2 * ∑ k ∈ Finset.range r, k := by
      let L : Finset (Fin (2 * r - 1)) := Finset.univ.filter fun i ↦ i.val < r
      let R : Finset (Fin (2 * r - 1)) := Finset.univ.filter fun i ↦ ¬(i.val < r)
      have hpart :
          ∑ i : Fin (2 * r - 1), min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2)) =
            (∑ i ∈ L, min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2))) +
            (∑ i ∈ R, min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2))) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (2 * r - 1) ↦ i.val < r) _).symm
      rw [hpart]
      have hL : ∑ i ∈ L, min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2)) ≤
          ∑ k ∈ Finset.range r, k := by
        have h1 : ∑ i ∈ L, min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2)) ≤
            ∑ i ∈ L, i.val :=
          Finset.sum_le_sum fun i _ ↦ by simp only [Nat.dist]; omega
        have h2 : ∑ i ∈ L, i.val = ∑ k ∈ L.image Fin.val, k :=
          (Finset.sum_image (f := id) (fun _ _ _ _ h ↦ Fin.ext h)).symm
        have hsub : L.image Fin.val ⊆ Finset.range r := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        exact h1.trans (h2 ▸ Finset.sum_le_sum_of_subset hsub)
      have hR : ∑ i ∈ R, min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2)) ≤
          ∑ k ∈ Finset.range r, k := by
        have h1 : ∑ i ∈ R, min (Nat.dist i.val 0) (Nat.dist i.val (2 * r - 2)) ≤
            ∑ i ∈ R, (2 * r - 2 - i.val) :=
          Finset.sum_le_sum fun i _ ↦ by simp only [Nat.dist]; omega
        have hinj : Set.InjOn (fun i : Fin (2 * r - 1) ↦ 2 * r - 2 - i.val) (R : Set _) := by
          intro i _ j _ h
          dsimp only at h
          exact Fin.ext (by omega)
        have h2 : ∑ i ∈ R, (2 * r - 2 - i.val) =
            ∑ k ∈ R.image (fun i : Fin (2 * r - 1) ↦ 2 * r - 2 - i.val), k :=
          (Finset.sum_image (f := id) hinj).symm
        have hsub : R.image (fun i : Fin (2 * r - 1) ↦ 2 * r - 2 - i.val) ⊆ Finset.range r := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          have hiR : ¬(i.val < r) := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by omega)
        exact h1.trans (h2 ▸ Finset.sum_le_sum_of_subset hsub)
      omega
    have hquad : 2 * ∑ k ∈ Finset.range r, k = r ^ 2 - r := by
      rw [two_mul_sum_range_id r]
      have : r * (r - 1) + r = r ^ 2 := by
        have hr1 : r = (r - 1) + 1 := by omega
        nlinarith
      omega
    omega
  rw [hl, hr_sum]
  have hsq : r ≤ r ^ 2 := by nlinarith
  omega

/-- Ratio bound on $G_r$ (`main.tex:804-806`): for every `r ≥ 2`, every 2-step greedy output `S_G`
(maximizing `groupCloseness` or `groupClosenessConst G x` with `x > 0`) and every optimal
solution `S_star` satisfy $f(S^G_r) \ge r^3$ and $f(S^*_r) \le 3r^2 - r$. -/
theorem counter_farness_ratio {r : ℕ} (hr : 2 ≤ r) {S_G S_star : Finset (CounterVertex r)}
    (hG : IsGreedyRun (groupCloseness (greedyCounterGraph r)) 2 S_G)
    (hopt : IsOptimalGCCM (greedyCounterGraph r) 2 S_star) :
    r ^ 3 ≤ groupFarness (greedyCounterGraph r) S_G ∧
      groupFarness (greedyCounterGraph r) S_star ≤ 3 * r ^ 2 - r := by
  have hconn := greedyCounterGraph_connected hr
  have hcard : 2 < Fintype.card (CounterVertex r) := by
    rw [card_counterVertex]; nlinarith
  have h1 : ∀ u v : CounterVertex r,
      groupCloseness (greedyCounterGraph r) {u} ≤ groupCloseness (greedyCounterGraph r) {v} ↔
        groupFarness (greedyCounterGraph r) {v} ≤ groupFarness (greedyCounterGraph r) {u} :=
    fun u v ↦ groupCloseness_le_iff_groupFarness_ge hconn le_rfl (by omega)
      (Finset.card_singleton u) (Finset.card_singleton v)
  have h2 : ∀ u v : CounterVertex r, u ≠ counterCenter r hr → v ≠ counterCenter r hr →
      (groupCloseness (greedyCounterGraph r) {u, counterCenter r hr} ≤
          groupCloseness (greedyCounterGraph r) {v, counterCenter r hr} ↔
        groupFarness (greedyCounterGraph r) {v, counterCenter r hr} ≤
          groupFarness (greedyCounterGraph r) {u, counterCenter r hr}) := by
    intro u v hu hv
    exact groupCloseness_le_iff_groupFarness_ge hconn (by omega) hcard
      (Finset.card_pair hu) (Finset.card_pair hv)
  have hSG_eq := counter_greedy_run_eq hr h1 h2 hG
  have hSG_ge : r ^ 3 ≤ groupFarness (greedyCounterGraph r) S_G := by
    rcases hSG_eq with rfl | rfl
    · exact counter_greedy_farness_ge hr
    · rw [← counter_step2_e1_eq_e2 hr]
      exact counter_greedy_farness_ge hr
  have he12_card : ({counterE1 r hr, counterE2 r hr} : Finset (CounterVertex r)).card = 2 :=
    Finset.card_pair (by simp [counterE1, counterE2, Fin.ext_iff]; omega)
  have hSstar_le : groupFarness (greedyCounterGraph r) S_star ≤ 3 * r ^ 2 - r :=
    ((isOptimalGCCM_iff.mp hopt).2 _ he12_card).trans (counter_opt_farness_le hr)
  exact ⟨hSG_ge, hSstar_le⟩

/-- **Theorem 2 (`greedy_theorem`, `main.tex:697-808`)**: `Greedy` does not have any positive
constant approximation guarantee for GCCM (even for `k = 2`), both when optimizing normalized group
closeness centrality (Eq. (2)) and when optimizing constant-numerator group closeness centrality
$c_x(S) = x / f(S)$ (`main.tex:808`), under every tie-breaking rule (including `CslibFrontier`'s
`submodularGreedy`). -/
theorem greedy_no_approximation_guarantee {α : ℝ} (hα : 0 < α) :
    ∃ (r : ℕ) (_hr : 2 ≤ r),
      (greedyCounterGraph r).Connected ∧
      (∀ (S_G S_star : Finset (CounterVertex r)),
        IsGreedyRun (groupCloseness (greedyCounterGraph r)) 2 S_G →
        IsOptimalGCCM (greedyCounterGraph r) 2 S_star →
          groupCloseness (greedyCounterGraph r) S_G <
            α * groupCloseness (greedyCounterGraph r) S_star) ∧
      (∀ (x : ℝ), 0 < x →
        ∀ (S_G S_star : Finset (CounterVertex r)),
          IsGreedyRun (groupClosenessConst (greedyCounterGraph r) x) 2 S_G →
          IsOptimalGCCM (greedyCounterGraph r) 2 S_star →
            groupClosenessConst (greedyCounterGraph r) x S_G <
              α * groupClosenessConst (greedyCounterGraph r) x S_star) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / α)
  let r := max 2 N
  have hr : 2 ≤ r := le_max_left 2 N
  have hr_gt : 3 / α < (r : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 2 N)
  have hconn := greedyCounterGraph_connected hr
  have hcard : 2 < Fintype.card (CounterVertex r) := by
    rw [card_counterVertex]; nlinarith
  have hratio_of : ∀ {S_G S_star : Finset (CounterVertex r)},
      r ^ 3 ≤ groupFarness (greedyCounterGraph r) S_G →
      groupFarness (greedyCounterGraph r) S_star ≤ 3 * r ^ 2 - r →
        (groupFarness (greedyCounterGraph r) S_star : ℝ) <
          α * (groupFarness (greedyCounterGraph r) S_G : ℝ) := by
    intro S_G S_star hSG_ge hSstar_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have h1 : (groupFarness (greedyCounterGraph r) S_star : ℝ) ≤ (3 * r ^ 2 - r : ℕ) := by
      exact_mod_cast hSstar_le
    have h2 : ((3 * r ^ 2 - r : ℕ) : ℝ) < 3 * (r : ℝ) ^ 2 := by
      have hle : r ≤ 3 * r ^ 2 := by nlinarith
      rw [Nat.cast_sub hle]
      push_cast
      linarith
    have h3 : 3 * (r : ℝ) ^ 2 < α * (r : ℝ) ^ 3 := by
      have h3r : 3 < α * (r : ℝ) := by linarith [(div_lt_iff₀ hα).mp hr_gt]
      nlinarith
    have h4 : (r : ℝ) ^ 3 ≤ (groupFarness (greedyCounterGraph r) S_G : ℝ) := by
      exact_mod_cast hSG_ge
    nlinarith
  refine ⟨r, hr, hconn, ?_, ?_⟩
  · intro S_G S_star hrun hopt
    obtain ⟨hSG_ge, hSstar_le⟩ := counter_farness_ratio hr hrun hopt
    have hSG_card : S_G.card = 2 := hrun.card_eq
    have hSstar_card : S_star.card = 2 := (isOptimalGCCM_iff.mp hopt).1
    have hSG_ne : S_G.Nonempty := Finset.card_pos.mp (by omega)
    have hSstar_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
    have hfSG_pos : (0 : ℝ) < (groupFarness (greedyCounterGraph r) S_G : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSG_ne (hSG_card ▸ hcard)
    have hfStar_pos : (0 : ℝ) < (groupFarness (greedyCounterGraph r) S_star : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSstar_ne (hSstar_card ▸ hcard)
    have hratio := hratio_of hSG_ge hSstar_le
    rw [groupCloseness_eq_div _ hSG_ne, groupCloseness_eq_div _ hSstar_ne, hSG_card, hSstar_card,
      mul_div_assoc', div_lt_div_iff₀ hfSG_pos hfStar_pos]
    have hnum_pos : (0 : ℝ) < ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hcard
    have hmul := mul_lt_mul_of_pos_left hratio hnum_pos
    linarith
  · intro x hx S_G S_star hrun hopt
    have h1_const : ∀ u v : CounterVertex r,
        (groupClosenessConst (greedyCounterGraph r) x {u} ≤
            groupClosenessConst (greedyCounterGraph r) x {v} ↔
          groupFarness (greedyCounterGraph r) {v} ≤ groupFarness (greedyCounterGraph r) {u}) :=
      fun u v ↦ groupClosenessConst_le_iff_groupFarness_ge hconn hx
        (Finset.singleton_nonempty u) (Finset.singleton_nonempty v) (by simp; omega)
        (by simp; omega)
    have h2_const : ∀ u v : CounterVertex r, u ≠ counterCenter r hr → v ≠ counterCenter r hr →
        (groupClosenessConst (greedyCounterGraph r) x {u, counterCenter r hr} ≤
            groupClosenessConst (greedyCounterGraph r) x {v, counterCenter r hr} ↔
          groupFarness (greedyCounterGraph r) {v, counterCenter r hr} ≤
            groupFarness (greedyCounterGraph r) {u, counterCenter r hr}) :=
      fun u v hu hv ↦ groupClosenessConst_le_iff_groupFarness_ge hconn hx
        (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
        (by rw [Finset.card_pair hu]; exact hcard) (by rw [Finset.card_pair hv]; exact hcard)
    have hSG_ge : r ^ 3 ≤ groupFarness (greedyCounterGraph r) S_G := by
      rcases counter_greedy_run_eq hr h1_const h2_const hrun with rfl | rfl
      · exact counter_greedy_farness_ge hr
      · rw [← counter_step2_e1_eq_e2 hr]
        exact counter_greedy_farness_ge hr
    have he12_card : ({counterE1 r hr, counterE2 r hr} : Finset (CounterVertex r)).card = 2 :=
      Finset.card_pair (by simp [counterE1, counterE2, Fin.ext_iff]; omega)
    have hSstar_le : groupFarness (greedyCounterGraph r) S_star ≤ 3 * r ^ 2 - r :=
      ((isOptimalGCCM_iff.mp hopt).2 _ he12_card).trans (counter_opt_farness_le hr)
    have hSG_card : S_G.card = 2 := hrun.card_eq
    have hSstar_card : S_star.card = 2 := (isOptimalGCCM_iff.mp hopt).1
    have hSG_ne : S_G.Nonempty := Finset.card_pos.mp (by omega)
    have hSstar_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
    have hfSG_pos : (0 : ℝ) < (groupFarness (greedyCounterGraph r) S_G : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSG_ne (hSG_card ▸ hcard)
    have hfStar_pos : (0 : ℝ) < (groupFarness (greedyCounterGraph r) S_star : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSstar_ne (hSstar_card ▸ hcard)
    have hratio := hratio_of hSG_ge hSstar_le
    rw [groupClosenessConst_eq_div x hSG_ne (hSG_card ▸ hcard),
      groupClosenessConst_eq_div x hSstar_ne (hSstar_card ▸ hcard),
      mul_div_assoc', div_lt_div_iff₀ hfSG_pos hfStar_pos]
    have hmul := mul_lt_mul_of_pos_left hratio hx
    linarith

/-- Concrete instantiation of Theorem 2 for `Cslib.Algorithms.Lean.Submodular.submodularGreedy`
on any full vertex enumeration `xs` of $G_r$. -/
theorem submodularGreedy_no_approximation_guarantee {α : ℝ} (hα : 0 < α) :
    ∃ (r : ℕ) (_hr : 2 ≤ r),
      (greedyCounterGraph r).Connected ∧
      ∀ (xs : List (CounterVertex r)), (∀ v, v ∈ xs) →
      ∀ (S_star : Finset (CounterVertex r)),
        IsOptimalGCCM (greedyCounterGraph r) 2 S_star →
          groupCloseness (greedyCounterGraph r)
              (submodularGreedy (groupCloseness (greedyCounterGraph r)) xs 2) <
            α * groupCloseness (greedyCounterGraph r) S_star := by
  obtain ⟨r, hr, hconn, hmain, -⟩ := greedy_no_approximation_guarantee hα
  refine ⟨r, hr, hconn, fun xs hfull S_star hopt ↦ ?_⟩
  have hcard : 2 ≤ Fintype.card (CounterVertex r) := by
    rw [card_counterVertex]; nlinarith
  exact hmain _ S_star (submodularGreedy_isGreedyRun _ xs hfull hcard) hopt

/-! ### Corollary 1 (`main.tex:815-821`): Vanishing Submodularity Ratio -/

/-- **Corollary 1** (`main.tex:815-821`): for every $\varepsilon > 0$ and every constant
numerator $x > 0$, there exists a finite connected graph $G$ (namely $G_r$ for large $r$) on
which the monotone nonnegative group closeness centrality function $c_x(S) = x / f(S)$ admits
no submodularity ratio (and hence no generic submodularity ratio) $\gamma \ge \varepsilon$.
The proof follows the paper's exact reduction via Gong et al. (2021)'s $(1 - e^{-\gamma})$
greedy guarantee and Theorem 2. -/
theorem groupCloseness_submodularityRatio_arbitrarily_small {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    ∃ (r : ℕ) (_hr : 2 ≤ r),
      (greedyCounterGraph r).Connected ∧
      Monotone (groupClosenessConst (greedyCounterGraph r) x) ∧
      (∀ S, 0 ≤ groupClosenessConst (greedyCounterGraph r) x S) ∧
      (∀ γ : ℝ, HasSubmodularityRatio (groupClosenessConst (greedyCounterGraph r) x) γ →
        γ < ε) ∧
      (∀ γ : ℝ, HasGenericSubmodularityRatio (groupClosenessConst (greedyCounterGraph r) x) γ →
        γ < ε) := by
  let δ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hα_pos : 0 < 1 - Real.exp (-δ) := by
    have hlt : Real.exp (-δ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at hlt
    linarith
  obtain ⟨r, hr, hconn, -, hthm2_const⟩ := greedy_no_approximation_guarantee hα_pos
  have hmono := groupClosenessConst_monotone hconn hx.le
  have hnonneg := groupClosenessConst_nonneg (greedyCounterGraph r) hx.le
  have hcard : 2 < Fintype.card (CounterVertex r) := by
    rw [card_counterVertex]; nlinarith
  let xs : List (CounterVertex r) := (Finset.univ : Finset (CounterVertex r)).toList
  have hfull : ∀ v : CounterVertex r, v ∈ xs := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  let S_G := submodularGreedy (groupClosenessConst (greedyCounterGraph r) x) xs 2
  have hrun_const : IsGreedyRun (groupClosenessConst (greedyCounterGraph r) x) 2 S_G :=
    submodularGreedy_isGreedyRun _ xs hfull (by omega)
  obtain ⟨S_star, -, hopt⟩ := exists_optimalGCCM_subset_compl hconn
    (isDominatedSet_empty (greedyCounterGraph r)) (by simp; omega : 2 ≤ _)
  have hSstar_card : S_star.card = 2 := (isOptimalGCCM_iff.mp hopt).1
  have hSstar_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
  have hSstar_pos : 0 < groupClosenessConst (greedyCounterGraph r) x S_star := by
    rw [groupClosenessConst_eq_div x hSstar_ne (hSstar_card ▸ hcard)]
    have hfpos : (0 : ℝ) < (groupFarness (greedyCounterGraph r) S_star : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSstar_ne (hSstar_card ▸ hcard)
    exact div_pos hx hfpos
  have hstrict :
      groupClosenessConst (greedyCounterGraph r) x S_G <
        (1 - Real.exp (-δ)) * groupClosenessConst (greedyCounterGraph r) x S_star :=
    hthm2_const x hx S_G S_star hrun_const hopt
  have hsub_lt : ∀ γ : ℝ, HasSubmodularityRatio (groupClosenessConst (greedyCounterGraph r) x) γ →
      γ < ε := by
    intro γ hγ
    have happrox := greedy_approx_of_submodularityRatio hmono
      (by rw [groupClosenessConst_empty]) hγ (by omega : 1 ≤ 2) hrun_const hSstar_card.le
    have hcoeff : 1 - Real.exp (-γ) < 1 - Real.exp (-δ) := by
      have hmul : (1 - Real.exp (-γ)) * groupClosenessConst (greedyCounterGraph r) x S_star <
          (1 - Real.exp (-δ)) * groupClosenessConst (greedyCounterGraph r) x S_star :=
        lt_of_le_of_lt happrox hstrict
      exact lt_of_mul_lt_mul_right hmul hSstar_pos.le
    have hexp : Real.exp (-δ) < Real.exp (-γ) := by linarith
    have hneg : -δ < -γ := Real.exp_lt_exp.mp hexp
    have hlt_δ : γ < δ := by linarith
    exact lt_of_lt_of_le hlt_δ (min_le_left ε 1)
  exact ⟨r, hr, hconn, hmono, hnonneg, hsub_lt,
    fun γ hγ ↦ hsub_lt γ hγ.to_hasSubmodularityRatio⟩

/-- Direct vanishing submodularity-ratio bound for Eq. (2)'s variable-numerator group closeness
centrality `groupCloseness`: for every $\varepsilon > 0$, on $G_r$ for large $r$, any $\gamma$
satisfying `HasSubmodularityRatio (groupCloseness (greedyCounterGraph r)) γ` satisfies
$\gamma < \varepsilon$. -/
theorem groupCloseness_norm_submodularityRatio_arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (_hr : 2 ≤ r),
      (greedyCounterGraph r).Connected ∧
      ∀ γ : ℝ, HasSubmodularityRatio (groupCloseness (greedyCounterGraph r)) γ → γ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
  let r := max 3 N
  have hr : 2 ≤ r := by omega
  have hr3 : 3 ≤ r := le_max_left 3 N
  have hr_gt : 6 / ε < (r : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 3 N)
  refine ⟨r, hr, greedyCounterGraph_connected hr, fun γ hγ ↦ ?_⟩
  have hspec := (hasSubmodularityRatio_iff.mp hγ).2.2 ∅ {counterE1 r hr, counterE2 r hr}
  simp only [Finset.empty_union, Finset.sdiff_empty, groupCloseness_empty, sub_zero] at hspec
  have he12_ne : counterE1 r hr ≠ counterE2 r hr := by
    simp [counterE1, counterE2, Fin.ext_iff]; omega
  rw [Finset.sum_pair he12_ne] at hspec
  simp only [marginalGain, groupCloseness_empty, sub_zero] at hspec
  have hspec' : γ * groupCloseness (greedyCounterGraph r) {counterE1 r hr, counterE2 r hr} ≤
      groupCloseness (greedyCounterGraph r) {counterE1 r hr} +
        groupCloseness (greedyCounterGraph r) {counterE2 r hr} := hspec
  have hcard : 2 < Fintype.card (CounterVertex r) := by
    rw [card_counterVertex]; nlinarith
  have hf_e1_ge : 2 * r ^ 3 ≤ groupFarness (greedyCounterGraph r) {counterE1 r hr} := by
    rw [groupFarness_singleton, sum_counterVertex]
    simp only [greedyCounterGraph_dist_eq hr, counterE1, counterDist]
    have hsum : (∑ _j : Fin (r ^ 2), (0 + 1)) + (∑ _j : Fin (r ^ 2), (2 * r - 1 - 0)) =
        2 * r ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : (0 + 1) + (2 * r - 1 - 0) = 2 * r := by omega
      calc r ^ 2 * (0 + 1) + r ^ 2 * (2 * r - 1 - 0)
          = r ^ 2 * ((0 + 1) + (2 * r - 1 - 0)) := by ring
        _ = r ^ 2 * (2 * r) := by rw [h1]
        _ = 2 * r ^ 3 := by ring
    omega
  have hf_e2_ge : 2 * r ^ 3 ≤ groupFarness (greedyCounterGraph r) {counterE2 r hr} := by
    rw [groupFarness_singleton, sum_counterVertex]
    simp only [greedyCounterGraph_dist_eq hr, counterE2, counterDist]
    have hsum : (∑ _j : Fin (r ^ 2), (2 * r - 2 + 1)) +
        (∑ _j : Fin (r ^ 2), (2 * r - 1 - (2 * r - 2))) = 2 * r ^ 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : (2 * r - 2 + 1) + (2 * r - 1 - (2 * r - 2)) = 2 * r := by omega
      calc r ^ 2 * (2 * r - 2 + 1) + r ^ 2 * (2 * r - 1 - (2 * r - 2))
          = r ^ 2 * ((2 * r - 2 + 1) + (2 * r - 1 - (2 * r - 2))) := by ring
        _ = r ^ 2 * (2 * r) := by rw [h1]
        _ = 2 * r ^ 3 := by ring
    omega
  have hf_pair_le : groupFarness (greedyCounterGraph r) {counterE1 r hr, counterE2 r hr} ≤
      3 * r ^ 2 := (counter_opt_farness_le hr).trans (Nat.sub_le _ _)
  have hf_pair_pos : (0 : ℝ) <
      (groupFarness (greedyCounterGraph r) {counterE1 r hr, counterE2 r hr} : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt (greedyCounterGraph_connected hr)
      (Finset.insert_nonempty _ _) (by rw [Finset.card_pair he12_ne]; exact hcard)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hnum_le : ((Fintype.card (CounterVertex r) - 1 : ℕ) : ℝ) ≤
      2 * ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) := by
    have hnat : Fintype.card (CounterVertex r) - 1 ≤ 2 * (Fintype.card (CounterVertex r) - 2) := by
      omega
    exact_mod_cast hnat
  have hnum_pos : (0 : ℝ) < ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hcard
  have hc1_le : groupCloseness (greedyCounterGraph r) {counterE1 r hr} ≤
      ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (r : ℝ) ^ 3 := by
    rw [groupCloseness_eq_div _ (Finset.singleton_nonempty _), Finset.card_singleton]
    have hden : 2 * (r : ℝ) ^ 3 ≤ (groupFarness (greedyCounterGraph r) {counterE1 r hr} : ℝ) := by
      exact_mod_cast hf_e1_ge
    calc ((Fintype.card (CounterVertex r) - 1 : ℕ) : ℝ) /
            (groupFarness (greedyCounterGraph r) {counterE1 r hr} : ℝ)
        ≤ ((Fintype.card (CounterVertex r) - 1 : ℕ) : ℝ) / (2 * (r : ℝ) ^ 3) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
      _ ≤ (2 * ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ)) / (2 * (r : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (r : ℝ) ^ 3 := by
          field_simp [hr_pos.ne']
  have hc2_le : groupCloseness (greedyCounterGraph r) {counterE2 r hr} ≤
      ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (r : ℝ) ^ 3 := by
    rw [groupCloseness_eq_div _ (Finset.singleton_nonempty _), Finset.card_singleton]
    have hden : 2 * (r : ℝ) ^ 3 ≤ (groupFarness (greedyCounterGraph r) {counterE2 r hr} : ℝ) := by
      exact_mod_cast hf_e2_ge
    calc ((Fintype.card (CounterVertex r) - 1 : ℕ) : ℝ) /
            (groupFarness (greedyCounterGraph r) {counterE2 r hr} : ℝ)
        ≤ ((Fintype.card (CounterVertex r) - 1 : ℕ) : ℝ) / (2 * (r : ℝ) ^ 3) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
      _ ≤ (2 * ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ)) / (2 * (r : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (r : ℝ) ^ 3 := by
          field_simp [hr_pos.ne']
  have hcpair_ge : ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (3 * (r : ℝ) ^ 2) ≤
      groupCloseness (greedyCounterGraph r) {counterE1 r hr, counterE2 r hr} := by
    rw [groupCloseness_eq_div _ (Finset.insert_nonempty _ _), Finset.card_pair he12_ne]
    exact div_le_div_of_nonneg_left hnum_pos.le hf_pair_pos (by exact_mod_cast hf_pair_le)
  have hγ0 : 0 ≤ γ := (hasSubmodularityRatio_iff.mp hγ).1
  have hineq : γ * (((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (3 * (r : ℝ) ^ 2)) ≤
      2 * (((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (r : ℝ) ^ 3) := by
    calc γ * (((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (3 * (r : ℝ) ^ 2))
        ≤ γ * groupCloseness (greedyCounterGraph r) {counterE1 r hr, counterE2 r hr} :=
          mul_le_mul_of_nonneg_left hcpair_ge hγ0
      _ ≤ groupCloseness (greedyCounterGraph r) {counterE1 r hr} +
            groupCloseness (greedyCounterGraph r) {counterE2 r hr} := hspec'
      _ ≤ 2 * (((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (r : ℝ) ^ 3) := by linarith
  have hγ_le : γ ≤ 6 / (r : ℝ) := by
    have hmul : γ / (3 * (r : ℝ) ^ 2) ≤ 2 / (r : ℝ) ^ 3 := by
      have h1 : ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) * (γ / (3 * (r : ℝ) ^ 2)) ≤
          ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) * (2 / (r : ℝ) ^ 3) := by
        have hl : γ * (((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (3 * (r : ℝ) ^ 2)) =
            ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) * (γ / (3 * (r : ℝ) ^ 2)) := by ring
        have hr_eq : 2 * (((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) / (r : ℝ) ^ 3) =
            ((Fintype.card (CounterVertex r) - 2 : ℕ) : ℝ) * (2 / (r : ℝ) ^ 3) := by ring
        linarith
      exact le_of_mul_le_mul_left h1 hnum_pos
    rw [div_le_iff₀ (by positivity)] at hmul
    rw [le_div_iff₀ hr_pos]
    have hsimp : 2 / (r : ℝ) ^ 3 * (3 * (r : ℝ) ^ 2) * (r : ℝ) = 6 := by
      field_simp [hr_pos.ne']
      ring
    nlinarith
  have h6lt : 6 / (r : ℝ) < ε := (div_lt_iff₀ hr_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hr_gt])
  exact lt_of_le_of_lt hγ_le h6lt

end CounterexampleFamily

end Papers.arxiv_2603_25642

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2607_25427.PhysicalModels
public import Papers.arxiv_2607_25427.SecondOrderScheme

import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps

/-!
# Second-Order Diagrammatic Evolution (Algorithm 3.2) and Appendix E Example

Formalization of Section 3.3.2, Algorithm `\ref{alg:second_order_nmqsd}`,
and Appendix E of Zhenning Cai and Quanhui Zhu, *A General
First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion*
(`arXiv:2607.25427v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_25427.secondOrderDiagramStep`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_def`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_support`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_eq_retained_on_old`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_eq_retained_empty`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_eq_retained_new_single_of_retained`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_eq_retained_new_single`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_eq_retained_new_double`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_eq_retained_double_empty`,
  `Papers.arxiv_2607_25427.secondOrderDiagramStep_double_empty_zero`.
* `Papers.arxiv_2607_25427.secondOrder_example_step_one`,
  `Papers.arxiv_2607_25427.appendixE_ordinaryPairing_term_ne_zero`,
  `Papers.arxiv_2607_25427.appendixE_mixedPairing_term_ne_zero`,
  `Papers.arxiv_2607_25427.appendixE_graphical_omission_ne`.

## Source correspondence

* Section 3.3.2 & Algorithm `\ref{alg:second_order_nmqsd}` (`doc_arxiv.tex:1510-1604`):
  `secondOrderDiagramStep`, `secondOrderDiagramStep_support`,
  `secondOrderDiagramStep_eq_retained_on_old`, `secondOrderDiagramStep_eq_retained_empty`,
  `secondOrderDiagramStep_eq_retained_new_single_of_retained`,
  `secondOrderDiagramStep_eq_retained_new_single`,
  `secondOrderDiagramStep_eq_retained_new_double`,
  `secondOrderDiagramStep_eq_retained_double_empty`.
* Appendix E:
  `secondOrder_example_step_one`, `appendixE_ordinaryPairing_term_ne_zero`,
  `appendixE_mixedPairing_term_ne_zero`.

## Formalization notes

In Appendix E (`\label{sec:second_order_example}`, `arXiv:2607.25427v1`), the graphical expansion
for step `n = 1` omits two pairing contributions originating from `\{t_{1/2}, t_{1/2}\}`: the
Step-3(i) ordinary pairing term onto `\{t_{1/2}\}` (`doc_arxiv.tex:3587`) and the Step-3(ii)
mixed insertion--pairing term onto `\{t_{1/2}, t_{3/2}\}` (`doc_arxiv.tex:3593`) prescribed by
Algorithm `\ref{alg:second_order_nmqsd}`. Both omitted terms are proved strictly nonzero on the
spin--boson carrier of Example `\ref{eg:exp_bath}`; see `Papers/arxiv_2607_25427/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2607_25427

section DiagrammaticImplementation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma if_true_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.2 fun h ↦ absurd hp h

private lemma if_false_eq {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.2 fun h ↦ absurd h hp

/-- One-step diagrammatic update of Algorithm `\ref{alg:second_order_nmqsd}`
(`doc_arxiv.tex:1510-1604`). -/
def secondOrderDiagramStep [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (τ : ℝ) (n : ℕ) (ψ : Multiset ℕ → H) (σ' : Multiset ℕ) : H :=
  let tMid := midpointTime τ n; let U := halfStepPropagator L z τ n
  let LMid := L tMid; let Ladj := ContinuousLinearMap.adjoint LMid
  ∑ σ ∈ retainedSecondOrderFinset n,
    ((if σ' = σ then
        U (U (ψ σ) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α tMid tMid) • Ladj (LMid (U (ψ σ)))) else 0) +
     (if σ' = n ::ₘ σ then U (LMid (U (ψ σ))) else 0) +
     (if isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧ σ' = n ::ₘ n ::ₘ σ then
        U ((LMid ^ 2) (U (ψ σ))) else 0) +
     ∑ s ∈ σ.toFinset,
       ((if σ' = σ.erase s then
           U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • Ladj (U (ψ σ))) else 0) +
        (if σ' = n ::ₘ σ.erase s then
           U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • LMid (Ladj (U (ψ σ))))
         else 0)))

/-- Unfolding equation for `secondOrderDiagramStep`. -/
theorem secondOrderDiagramStep_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (τ : ℝ) (n : ℕ) (ψ : Multiset ℕ → H) (σ' : Multiset ℕ) :
    secondOrderDiagramStep L α z τ n ψ σ' =
      let tMid := midpointTime τ n; let U := halfStepPropagator L z τ n
      let LMid := L tMid; let Ladj := ContinuousLinearMap.adjoint LMid
      ∑ σ ∈ retainedSecondOrderFinset n,
        ((if σ' = σ then
            U (U (ψ σ) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α tMid tMid) • Ladj (LMid (U (ψ σ)))) else 0) +
         (if σ' = n ::ₘ σ then U (LMid (U (ψ σ))) else 0) +
         (if isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧ σ' = n ::ₘ n ::ₘ σ then
            U ((LMid ^ 2) (U (ψ σ))) else 0) +
         ∑ s ∈ σ.toFinset,
           ((if σ' = σ.erase s then
               U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • Ladj (U (ψ σ))) else 0) +
            (if σ' = n ::ₘ σ.erase s then
               U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • LMid (Ladj (U (ψ σ))))
             else 0))) := by unfold secondOrderDiagramStep; rfl

private lemma isRetainedSecondOrderConfig_erase {n s : ℕ} {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig n σ) : isRetainedSecondOrderConfig n (σ.erase s) := by
  rw [isRetainedSecondOrderConfig_iff] at hσ ⊢
  have hle : σ.erase s ≤ σ := Multiset.erase_le s σ
  refine ⟨fun j hj ↦ hσ.1 j (Multiset.mem_of_le hle hj),
    fun j ↦ (Multiset.le_iff_count.1 hle j).trans (hσ.2.1 j),
    (Finset.card_le_card fun j hj ↦ ?_).trans hσ.2.2⟩
  obtain ⟨hj_in, hj_cnt⟩ := Finset.mem_filter.1 hj
  have h1 := Multiset.le_iff_count.1 hle j
  have h2 := hσ.2.1 j
  exact Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
    (Multiset.mem_of_le hle (Multiset.mem_toFinset.1 hj_in)), by omega⟩

private lemma isRetainedSecondOrderConfig_cons_erase {n s : ℕ} {σ : Multiset ℕ}
    (hσ : isRetainedSecondOrderConfig n σ) :
    isRetainedSecondOrderConfig (n + 1) (n ::ₘ σ.erase s) :=
  isRetainedSecondOrderConfig_cons_self (isRetainedSecondOrderConfig_erase hσ)

private lemma isRetainedSecondOrderConfig_cons_of_distinct_lt {n s : ℕ} {σ : Multiset ℕ}
    (hσ : isDistinctSecondOrderConfig n σ) (hs : s < n) :
    isRetainedSecondOrderConfig n (s ::ₘ σ) := by
  rw [isDistinctSecondOrderConfig_iff] at hσ
  rw [isRetainedSecondOrderConfig_iff_distinct_or_pair]
  by_cases hmem : s ∈ σ
  · exact Or.inr ⟨σ.erase s, s, isDistinctSecondOrderConfig_iff _ _ |>.2 ⟨hσ.1.erase s,
      fun x hx ↦ hσ.2 x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)⟩, hs,
      fun hx ↦ (Multiset.nodup_cons.1 ((Multiset.cons_erase hmem).symm ▸ hσ.1)).1 hx,
      (Multiset.cons_erase hmem).symm ▸ rfl⟩
  · refine Or.inl (isDistinctSecondOrderConfig_iff _ _ |>.2 ⟨Multiset.nodup_cons.2 ⟨hmem, hσ.1⟩,
      fun x hx ↦ ?_⟩)
    rcases Multiset.mem_cons.1 hx with rfl | hx' <;> [exact hs; exact hσ.2 x hx']

/-- Support property of `secondOrderDiagramStep`: every push-forward diagrammatic transition from
`\mathcal{D}_n^{[2]}` vanishes outside `\mathcal{D}_{n+1}^{[2]}`. -/
theorem secondOrderDiagramStep_support [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (τ : ℝ) (n : ℕ) (ψ : Multiset ℕ → H) {σ' : Multiset ℕ}
    (hσ' : σ' ∉ retainedSecondOrderFinset (n + 1)) :
    secondOrderDiagramStep L α z τ n ψ σ' = 0 := by
  have hnot : ¬ isRetainedSecondOrderConfig (n + 1) σ' := mt mem_retainedSecondOrderFinset.2 hσ'
  rw [secondOrderDiagramStep_def]; dsimp only
  refine Finset.sum_eq_zero fun σ hσ_mem ↦ ?_
  have hσ := mem_retainedSecondOrderFinset.1 hσ_mem
  have h1 : σ' ≠ σ := fun h ↦ hnot (h ▸ isRetainedSecondOrderConfig_mono (Nat.le_succ n) hσ)
  have h2 : σ' ≠ n ::ₘ σ := fun h ↦ hnot (h ▸ isRetainedSecondOrderConfig_cons_self hσ)
  have h3 : ¬ (isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧ σ' = n ::ₘ n ::ₘ σ) :=
    fun ⟨hc, heq⟩ ↦ hnot (heq ▸ hc)
  have h4 : ∀ s ∈ σ.toFinset, σ' ≠ σ.erase s := fun s _ h ↦
    hnot (h ▸ isRetainedSecondOrderConfig_mono (Nat.le_succ n)
      (isRetainedSecondOrderConfig_erase hσ))
  have h5 : ∀ s ∈ σ.toFinset, σ' ≠ n ::ₘ σ.erase s := fun s _ h ↦
    hnot (h ▸ isRetainedSecondOrderConfig_cons_erase hσ)
  rw [if_false_eq h1, if_false_eq h2, if_false_eq h3, add_zero, add_zero, zero_add]
  exact Finset.sum_eq_zero fun s hs ↦ by
    rw [if_false_eq (h4 s hs), if_false_eq (h5 s hs), add_zero]

/-- Exact agreement between Algorithm `\ref{alg:second_order_nmqsd}` (`secondOrderDiagramStep`)
and the retained second-order hierarchy update (`retainedSecondOrderState`) on every pre-existing
configuration `\sigma' \in \mathcal{D}_n^{[2]}`. -/
theorem secondOrderDiagramStep_eq_retained_on_old [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ)
    {σ' : Multiset ℕ} (hσ' : σ' ∈ retainedSecondOrderFinset n) :
    secondOrderDiagramStep L α z τ n (retainedSecondOrderState L α z ψ₀ τ n) σ' =
      retainedSecondOrderState L α z ψ₀ τ (n + 1) σ' := by
  have hret_n := mem_retainedSecondOrderFinset.1 hσ'
  have hret_succ := isRetainedSecondOrderConfig_mono (Nat.le_succ n) hret_n
  have hn_not : n ∉ σ' := fun hn ↦
    ((isRetainedSecondOrderConfig_iff n σ').1 hret_n |>.1 n hn).ne rfl
  let tMid := midpointTime τ n; let U := halfStepPropagator L z τ n
  let LMid := L tMid; let Ladj := ContinuousLinearMap.adjoint LMid
  let ψn := retainedSecondOrderState L α z ψ₀ τ n
  let selfTerm σ := U (U (ψn σ) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α tMid tMid) • Ladj (LMid (U (ψn σ))))
  let pairTerm σ s := U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • Ladj (U (ψn σ)))
  rw [secondOrderDiagramStep_def]; dsimp only
  have hterm : ∀ σ ∈ retainedSecondOrderFinset n,
      ((if σ' = σ then selfTerm σ else 0) + (if σ' = n ::ₘ σ then U (LMid (U (ψn σ))) else 0) +
       (if isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧ σ' = n ::ₘ n ::ₘ σ then
          U ((LMid ^ 2) (U (ψn σ))) else 0) +
       ∑ s ∈ σ.toFinset, ((if σ' = σ.erase s then pairTerm σ s else 0) +
         (if σ' = n ::ₘ σ.erase s then U (-(((τ ^ 2 : ℝ) : ℂ) *
            α tMid (midpointTime τ s)) • LMid (Ladj (U (ψn σ)))) else 0))) =
      (if σ = σ' then selfTerm σ else 0) +
        ∑ s ∈ Finset.range n, if σ = s ::ₘ σ' then pairTerm σ s else 0 := fun σ hσ_mem ↦ by
    have hσ_lt := (isRetainedSecondOrderConfig_iff n σ |>.1
      (mem_retainedSecondOrderFinset.1 hσ_mem)).1
    rw [if_false_eq (fun h : σ' = n ::ₘ σ ↦ hn_not (h ▸ Multiset.mem_cons_self n σ)),
      if_false_eq (fun h : _ ∧ σ' = n ::ₘ n ::ₘ σ ↦ hn_not (h.2 ▸ Multiset.mem_cons_self n _)),
      add_zero, add_zero, show (if σ' = σ then selfTerm σ else 0) =
        if σ = σ' then selfTerm σ else 0 by
          by_cases h : σ = σ' <;> [rw [if_true_eq h.symm, if_true_eq h];
            rw [if_false_eq (Ne.symm h), if_false_eq h]]]
    congr 1
    have hpair : ∑ s ∈ σ.toFinset, ((if σ' = σ.erase s then pairTerm σ s else 0) +
          (if σ' = n ::ₘ σ.erase s then U (-(((τ ^ 2 : ℝ) : ℂ) *
            α tMid (midpointTime τ s)) • LMid (Ladj (U (ψn σ)))) else 0)) =
        ∑ s ∈ σ.toFinset, if σ = s ::ₘ σ' then pairTerm σ s else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [if_false_eq (fun h : σ' = n ::ₘ σ.erase s ↦ hn_not (h ▸ Multiset.mem_cons_self n _)),
          add_zero]
        have hiff : σ' = σ.erase s ↔ σ = s ::ₘ σ' :=
          ⟨fun h ↦ h ▸ (Multiset.cons_erase (Multiset.mem_toFinset.1 hs)).symm,
           fun h ↦ (h ▸ Multiset.erase_cons_head s σ').symm⟩
        by_cases h1 : σ' = σ.erase s <;>
          [rw [if_true_eq h1, if_true_eq (hiff.1 h1)];
           rw [if_false_eq h1, if_false_eq (mt hiff.2 h1)]]
    rw [hpair]
    exact Finset.sum_subset (fun s hs ↦ Finset.mem_range.2 (hσ_lt s (Multiset.mem_toFinset.1 hs)))
      fun s _ hs_not ↦ if_false_eq (fun h : σ = s ::ₘ σ' ↦
        hs_not (Multiset.mem_toFinset.2 (h ▸ Multiset.mem_cons_self s σ'))) _ _
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (retainedSecondOrderFinset n) σ', if_true_eq hσ', Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range n,
      (∑ x ∈ retainedSecondOrderFinset n, if x = j ::ₘ σ' then pairTerm x j else 0) =
      if isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ') then pairTerm (j ::ₘ σ') j else 0 :=
    fun j hj ↦ by
      rw [Finset.sum_ite_eq' (retainedSecondOrderFinset n) (j ::ₘ σ')]
      have hj_iff : j ::ₘ σ' ∈ retainedSecondOrderFinset n ↔
          isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ') :=
        mem_retainedSecondOrderFinset.trans ⟨isRetainedSecondOrderConfig_mono (Nat.le_succ n),
          fun h ↦ (isRetainedSecondOrderConfig_iff _ _).2 ⟨fun x hx ↦
            (Multiset.mem_cons.1 hx).elim (fun e ↦ e ▸ Finset.mem_range.1 hj)
              (((isRetainedSecondOrderConfig_iff _ _).1 hret_n).1 x),
            ((isRetainedSecondOrderConfig_iff _ _).1 h).2⟩⟩
      by_cases h1 : j ::ₘ σ' ∈ retainedSecondOrderFinset n <;>
        [rw [if_true_eq h1, if_true_eq (hj_iff.1 h1)];
         rw [if_false_eq h1, if_false_eq (mt hj_iff.2 h1)]]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, retainedSecondOrderState_succ,
    if_true_eq hret_succ, secondOrderRetainedMemoryOp_def,
    if_true_eq (isRetainedSecondOrderConfig_cons_self hret_n)]
  have hfilt_self : σ'.filter (· ≠ n) = σ' :=
    Multiset.filter_eq_self.2 fun x hx hxn ↦ hn_not (hxn ▸ hx)
  have hmid_old : retainedSecondOrderMidState L α z ψ₀ τ n σ' = U (ψn σ') := by
    rw [retainedSecondOrderMidState_def, if_true_eq hret_succ, Multiset.count_eq_zero.2 hn_not,
      hfilt_self]; simp [U, ψn]
  have hmid_new : retainedSecondOrderMidState L α z ψ₀ τ n (n ::ₘ σ') = LMid (U (ψn σ')) := by
    rw [retainedSecondOrderMidState_def,
      if_true_eq (isRetainedSecondOrderConfig_cons_self hret_n),
      Multiset.count_cons_self, Multiset.count_eq_zero.2 hn_not, zero_add, pow_one,
      Multiset.filter_cons, if_false_eq (by simp), zero_add, hfilt_self]
  let S := (Finset.range n).filter fun j ↦ isRetainedSecondOrderConfig (n + 1) (j ::ₘ σ')
  have hsum_past : ∑ j ∈ S, α tMid (midpointTime τ j) •
      retainedSecondOrderMidState L α z ψ₀ τ n (j ::ₘ σ') =
      ∑ j ∈ S, α tMid (midpointTime τ j) • U (ψn (j ::ₘ σ')) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hn_j : n ∉ j ::ₘ σ' := fun hx ↦ (Multiset.mem_cons.1 hx).elim
        (fun e ↦ (Finset.mem_range.1 (Finset.mem_filter.1 hj).1).ne e.symm) hn_not
      rw [retainedSecondOrderMidState_def, if_true_eq (Finset.mem_filter.1 hj).2,
        Multiset.count_eq_zero.2 hn_j, show (j ::ₘ σ').filter (· ≠ n) = j ::ₘ σ' from
          Multiset.filter_eq_self.2 fun x hx hxn ↦ hn_j (hxn ▸ hx)]; simp [U, ψn]
  rw [hmid_old, hmid_new, hsum_past]; dsimp only [selfTerm, pairTerm]
  change U _ + ∑ j ∈ _, U _ = U _; rw [← map_sum, ← map_add]; congr 1
  have hsum_eq : ∑ j ∈ S, (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ j))) •
        Ladj (U (ψn (j ::ₘ σ'))) =
      (τ : ℂ) • -(τ : ℂ) • Ladj (∑ j ∈ S, α tMid (midpointTime τ j) • U (ψn (j ::ₘ σ'))) := by
    rw [map_sum, Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, neg_smul, neg_smul, smul_neg, smul_smul, smul_smul]; congr 2; push_cast; ring
  have hself_eq : (τ : ℂ) • ((((τ / 2 : ℝ) : ℂ) * α tMid tMid) • Ladj (LMid (U (ψn σ')))) =
      (((τ ^ 2 / 2 : ℝ) : ℂ) * α tMid tMid) • Ladj (LMid (U (ψn σ'))) := by
    rw [smul_smul]; congr 1; push_cast; ring
  dsimp only [tMid, U, LMid, Ladj, ψn] at hsum_eq hself_eq ⊢
  rw [hsum_eq, smul_sub, hself_eq, smul_neg, neg_smul, sub_eq_add_neg]; simp only [smul_neg]; abel

/-- Specialization of `secondOrderDiagramStep_eq_retained_on_old` to the physical state
`\sigma' = \emptyset`. -/
theorem secondOrderDiagramStep_eq_retained_empty [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) :
    secondOrderDiagramStep L α z τ n (retainedSecondOrderState L α z ψ₀ τ n) 0 =
      retainedSecondOrderState L α z ψ₀ τ (n + 1) 0 :=
  secondOrderDiagramStep_eq_retained_on_old L α z ψ₀ τ n (by simp [isRetainedSecondOrderConfig_iff])

/-- General formula for `secondOrderDiagramStep` on a newly inserted single-copy configuration
`n ::ₘ σ'` with `σ' ∈ retainedSecondOrderFinset n`: single insertion from `σ'` plus all
Step-3(ii) mixed insertion--pairing contributions from admissible `s ::ₘ σ' ∈ \mathcal{D}_n^{[2]}`.
-/
theorem secondOrderDiagramStep_eq_retained_new_single_of_retained [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (ψ : Multiset ℕ → H) {σ' : Multiset ℕ} (hσ' : σ' ∈ retainedSecondOrderFinset n) :
    let tMid := midpointTime τ n; let U := halfStepPropagator L z τ n
    let LMid := L tMid; let Ladj := ContinuousLinearMap.adjoint LMid
    secondOrderDiagramStep L α z τ n ψ (n ::ₘ σ') =
      U (LMid (U (ψ σ'))) +
        ∑ s ∈ (Finset.range n).filter (fun s ↦ isRetainedSecondOrderConfig n (s ::ₘ σ')),
          U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • LMid (Ladj (U (ψ (s ::ₘ σ')))))
            := by
  have hret := mem_retainedSecondOrderFinset.1 hσ'
  have hσ'_lt := (isRetainedSecondOrderConfig_iff n σ').1 hret |>.1
  have hn_not : n ∉ σ' := fun hn ↦ (hσ'_lt n hn).ne rfl
  let tMid := midpointTime τ n; let U := halfStepPropagator L z τ n
  let LMid := L tMid; let Ladj := ContinuousLinearMap.adjoint LMid
  let mixedTerm σ s :=
    U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • LMid (Ladj (U (ψ σ))))
  have hterm : ∀ σ ∈ retainedSecondOrderFinset n,
      ((if n ::ₘ σ' = σ then
          U (U (ψ σ) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α tMid tMid) • Ladj (LMid (U (ψ σ)))) else 0) +
       (if n ::ₘ σ' = n ::ₘ σ then U (LMid (U (ψ σ))) else 0) +
       (if isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧ n ::ₘ σ' = n ::ₘ n ::ₘ σ then
          U ((LMid ^ 2) (U (ψ σ))) else 0) +
       ∑ s ∈ σ.toFinset,
         ((if n ::ₘ σ' = σ.erase s then
             U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • Ladj (U (ψ σ))) else 0) +
          (if n ::ₘ σ' = n ::ₘ σ.erase s then mixedTerm σ s else 0))) =
      (if σ = σ' then U (LMid (U (ψ σ))) else 0) +
        ∑ s ∈ Finset.range n, if σ = s ::ₘ σ' then mixedTerm σ s else 0 := fun σ hσ_mem ↦ by
    have hσ_lt := ((isRetainedSecondOrderConfig_iff n σ).1
      (mem_retainedSecondOrderFinset.1 hσ_mem)).1
    have hn_not_σ : n ∉ σ := fun hn ↦ (hσ_lt n hn).ne rfl
    have h1 : n ::ₘ σ' ≠ σ := fun h ↦ hn_not_σ (h ▸ Multiset.mem_cons_self n σ')
    have h2_iff : n ::ₘ σ' = n ::ₘ σ ↔ σ = σ' :=
      ⟨fun h ↦ ((Multiset.cons_inj_right n).1 h).symm, fun h ↦ h ▸ rfl⟩
    have h3 : ¬ (isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧
        n ::ₘ σ' = n ::ₘ n ::ₘ σ) := fun ⟨_, heq⟩ ↦ by
      have heq' := (Multiset.cons_inj_right n).1 heq
      exact hn_not (heq' ▸ Multiset.mem_cons_self n σ)
    rw [if_false_eq h1, zero_add, if_false_eq h3, add_zero]
    rw [show (if n ::ₘ σ' = n ::ₘ σ then U (LMid (U (ψ σ))) else 0) =
        if σ = σ' then U (LMid (U (ψ σ))) else 0 by
      by_cases h : σ = σ' <;>
        [rw [if_true_eq (h2_iff.2 h), if_true_eq h];
         rw [if_false_eq (mt h2_iff.1 h), if_false_eq h]]]
    congr 1
    have hpair : ∑ s ∈ σ.toFinset,
          ((if n ::ₘ σ' = σ.erase s then
              U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • Ladj (U (ψ σ))) else 0) +
           (if n ::ₘ σ' = n ::ₘ σ.erase s then mixedTerm σ s else 0)) =
        ∑ s ∈ σ.toFinset, if σ = s ::ₘ σ' then mixedTerm σ s else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        have h4 : n ::ₘ σ' ≠ σ.erase s := fun h ↦
          hn_not_σ (Multiset.mem_of_mem_erase (h ▸ Multiset.mem_cons_self n σ'))
        have h5_iff : n ::ₘ σ' = n ::ₘ σ.erase s ↔ σ = s ::ₘ σ' :=
          ⟨fun h ↦ ((Multiset.cons_inj_right n).1 h) ▸
              (Multiset.cons_erase (Multiset.mem_toFinset.1 hs)).symm,
           fun h ↦ by rw [h, Multiset.erase_cons_head]⟩
        rw [if_false_eq h4, zero_add]
        by_cases h5 : n ::ₘ σ' = n ::ₘ σ.erase s <;>
          [rw [if_true_eq h5, if_true_eq (h5_iff.1 h5)];
           rw [if_false_eq h5, if_false_eq (mt h5_iff.2 h5)]]
    rw [hpair]
    exact Finset.sum_subset (fun s hs ↦ Finset.mem_range.2 (hσ_lt s (Multiset.mem_toFinset.1 hs)))
      fun s _ hs_not ↦ if_false_eq (fun h : σ = s ::ₘ σ' ↦
        hs_not (Multiset.mem_toFinset.2 (h ▸ Multiset.mem_cons_self s σ'))) _ _
  rw [secondOrderDiagramStep_def]; dsimp only
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (retainedSecondOrderFinset n) σ', if_true_eq hσ', Finset.sum_comm]
  congr 1
  have hinner : ∀ s ∈ Finset.range n,
      (∑ σ ∈ retainedSecondOrderFinset n, if σ = s ::ₘ σ' then mixedTerm σ s else 0) =
      if isRetainedSecondOrderConfig n (s ::ₘ σ') then mixedTerm (s ::ₘ σ') s else 0 :=
    fun s _ ↦ by
      rw [Finset.sum_ite_eq' (retainedSecondOrderFinset n) (s ::ₘ σ')]
      by_cases hs : isRetainedSecondOrderConfig n (s ::ₘ σ')
      · rw [if_true_eq (mem_retainedSecondOrderFinset.2 hs), if_true_eq hs]
      · rw [if_false_eq (mt mem_retainedSecondOrderFinset.1 hs), if_false_eq hs]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]

/-- Exact formula for `secondOrderDiagramStep` on a newly inserted distinct single-copy
configuration `n ::ₘ σ'` with `σ' ∈ distinctSecondOrderFinset n`: single insertion from `σ'` plus
all Step-3(ii) mixed insertion--pairing contributions from `s ::ₘ σ'` across every `s < n`. -/
theorem secondOrderDiagramStep_eq_retained_new_single [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (ψ : Multiset ℕ → H) {σ' : Multiset ℕ} (hσ' : σ' ∈ distinctSecondOrderFinset n) :
    let tMid := midpointTime τ n; let U := halfStepPropagator L z τ n
    let LMid := L tMid; let Ladj := ContinuousLinearMap.adjoint LMid
    secondOrderDiagramStep L α z τ n ψ (n ::ₘ σ') =
      U (LMid (U (ψ σ'))) +
        ∑ s ∈ Finset.range n,
          U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • LMid (Ladj (U (ψ (s ::ₘ σ')))))
            := by
  have hdist := mem_distinctSecondOrderFinset.1 hσ'
  have hret : σ' ∈ retainedSecondOrderFinset n :=
    mem_retainedSecondOrderFinset.2 ((isRetainedSecondOrderConfig_iff_distinct_or_pair n σ').2
      (Or.inl hdist))
  rw [secondOrderDiagramStep_eq_retained_new_single_of_retained L α z τ n ψ hret,
    Finset.filter_eq_self.2 fun s hs ↦
      isRetainedSecondOrderConfig_cons_of_distinct_lt hdist (Finset.mem_range.1 hs)]

/-- Exact formula for `secondOrderDiagramStep` on a newly inserted double-copy configuration
`n ::ₘ n ::ₘ σ'` with `σ' ∈ distinctSecondOrderFinset n`: only the Step-2(ii) double insertion
contributes (`U (L_{n+1/2}^2 U ψ_n^{σ'})`). -/
theorem secondOrderDiagramStep_eq_retained_new_double [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (ψ : Multiset ℕ → H) {σ' : Multiset ℕ} (hσ' : σ' ∈ distinctSecondOrderFinset n) :
    secondOrderDiagramStep L α z τ n ψ (n ::ₘ n ::ₘ σ') =
      halfStepPropagator L z τ n
        (((L (midpointTime τ n)) ^ 2) (halfStepPropagator L z τ n (ψ σ'))) := by
  have hdist := mem_distinctSecondOrderFinset.1 hσ'
  have hret_σ' : σ' ∈ retainedSecondOrderFinset n :=
    mem_retainedSecondOrderFinset.2 ((isRetainedSecondOrderConfig_iff_distinct_or_pair n σ').2
      (Or.inl hdist))
  have hnd := (isDistinctSecondOrderConfig_iff n σ').1 hdist
  have hn_not : n ∉ σ' := fun hn ↦ (hnd.2 n hn).ne rfl
  have hret_nn : isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ') :=
    (isRetainedSecondOrderConfig_iff_distinct_or_pair (n + 1) _).2
      (Or.inr ⟨σ', n, (isDistinctSecondOrderConfig_iff _ _).2
        ⟨hnd.1, fun x hx ↦ (hnd.2 x hx).trans_le (Nat.le_succ n)⟩, Nat.lt_succ_self n, hn_not, rfl⟩)
  let tMid := midpointTime τ n; let U := halfStepPropagator L z τ n
  let LMid := L tMid; let Ladj := ContinuousLinearMap.adjoint LMid
  have hterm : ∀ σ ∈ retainedSecondOrderFinset n,
      ((if n ::ₘ n ::ₘ σ' = σ then
          U (U (ψ σ) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α tMid tMid) • Ladj (LMid (U (ψ σ)))) else 0) +
       (if n ::ₘ n ::ₘ σ' = n ::ₘ σ then U (LMid (U (ψ σ))) else 0) +
       (if isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧ n ::ₘ n ::ₘ σ' = n ::ₘ n ::ₘ σ then
          U ((LMid ^ 2) (U (ψ σ))) else 0) +
       ∑ s ∈ σ.toFinset,
         ((if n ::ₘ n ::ₘ σ' = σ.erase s then
             U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • Ladj (U (ψ σ))) else 0) +
          (if n ::ₘ n ::ₘ σ' = n ::ₘ σ.erase s then
             U (-(((τ ^ 2 : ℝ) : ℂ) * α tMid (midpointTime τ s)) • LMid (Ladj (U (ψ σ))))
           else 0))) =
      if σ = σ' then U ((LMid ^ 2) (U (ψ σ))) else 0 := fun σ hσ_mem ↦ by
    have hσ_lt := ((isRetainedSecondOrderConfig_iff n σ).1
      (mem_retainedSecondOrderFinset.1 hσ_mem)).1
    have hn_not_σ : n ∉ σ := fun hn ↦ (hσ_lt n hn).ne rfl
    have h1 : n ::ₘ n ::ₘ σ' ≠ σ := fun h ↦
      hn_not_σ (h ▸ Multiset.mem_cons_self n (n ::ₘ σ'))
    have h2 : n ::ₘ n ::ₘ σ' ≠ n ::ₘ σ := fun h ↦
      hn_not_σ (((Multiset.cons_inj_right n).1 h) ▸ Multiset.mem_cons_self n σ')
    have h3_iff : (isRetainedSecondOrderConfig (n + 1) (n ::ₘ n ::ₘ σ) ∧
        n ::ₘ n ::ₘ σ' = n ::ₘ n ::ₘ σ) ↔ σ = σ' :=
      ⟨fun ⟨_, heq⟩ ↦ ((Multiset.cons_inj_right n).1 ((Multiset.cons_inj_right n).1 heq)).symm,
       fun h ↦ by subst h; exact ⟨hret_nn, rfl⟩⟩
    have h4 : ∀ s ∈ σ.toFinset, n ::ₘ n ::ₘ σ' ≠ σ.erase s := fun s _ h ↦
      hn_not_σ (Multiset.mem_of_mem_erase (h ▸ Multiset.mem_cons_self n (n ::ₘ σ')))
    have h5 : ∀ s ∈ σ.toFinset, n ::ₘ n ::ₘ σ' ≠ n ::ₘ σ.erase s := fun s _ h ↦
      hn_not_σ (Multiset.mem_of_mem_erase
        (((Multiset.cons_inj_right n).1 h) ▸ Multiset.mem_cons_self n σ'))
    rw [if_false_eq h1, if_false_eq h2, zero_add, zero_add]
    rw [Finset.sum_eq_zero fun s hs ↦ by rw [if_false_eq (h4 s hs), if_false_eq (h5 s hs),
      add_zero],
      add_zero]
    by_cases h : σ = σ'
    · rw [if_true_eq (h3_iff.2 h), if_true_eq h]
    · rw [if_false_eq (mt h3_iff.1 h), if_false_eq h]
  rw [secondOrderDiagramStep_def]; dsimp only
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (retainedSecondOrderFinset n) σ',
    if_true_eq hret_σ']

/-- Specialization of `secondOrderDiagramStep_eq_retained_new_double` to `σ' = 0`: on the double
current-label configuration `\{t_{n+1/2}, t_{n+1/2}\}`, `secondOrderDiagramStep` agrees with the
half-step propagation of `retainedSecondOrderMidState L α z ψ₀ τ n (n ::ₘ {n})`. -/
theorem secondOrderDiagramStep_eq_retained_double_empty [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) :
    secondOrderDiagramStep L α z τ n (retainedSecondOrderState L α z ψ₀ τ n) (n ::ₘ {n}) =
      halfStepPropagator L z τ n (retainedSecondOrderMidState L α z ψ₀ τ n (n ::ₘ {n})) := by
  have hret_nn : isRetainedSecondOrderConfig (n + 1) (n ::ₘ {n}) :=
    (isRetainedSecondOrderConfig_iff_distinct_or_pair (n + 1) _).2
      (Or.inr ⟨0, n, by simp [isDistinctSecondOrderConfig_iff], Nat.lt_succ_self n, by simp, rfl⟩)
  rw [retainedSecondOrderMidState_def, if_true_eq hret_nn,
    show (n ::ₘ {n} : Multiset ℕ).count n = 2 from by
      rw [Multiset.count_cons_self, Multiset.count_singleton]; simp,
    show (n ::ₘ {n} : Multiset ℕ).filter (· ≠ n) = 0 from
      Multiset.filter_eq_nil.2 fun a ha ↦ by simp at ha; simp [ha]]
  simpa using secondOrderDiagramStep_eq_retained_new_double L α z τ n
    (retainedSecondOrderState L α z ψ₀ τ n) (σ' := 0) (by simp [isDistinctSecondOrderConfig_iff])

/-- At step `n = 0`, `secondOrderDiagramStep` on `\{0, 0\}` matches `retainedSecondOrderState`
exactly (`U_{1/2} L_{1/2}^2 U_{1/2} ψ₀`). -/
theorem secondOrderDiagramStep_double_empty_zero [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) :
    secondOrderDiagramStep L α z τ 0 (retainedSecondOrderState L α z ψ₀ τ 0) (0 ::ₘ {0}) =
      retainedSecondOrderState L α z ψ₀ τ 1 (0 ::ₘ {0}) := by
  have hret00 : isRetainedSecondOrderConfig 1 (0 ::ₘ {0}) :=
    (isRetainedSecondOrderConfig_iff_distinct_or_pair 1 _).2
      (Or.inr ⟨0, 0, by simp [isDistinctSecondOrderConfig_iff], zero_lt_one, by simp, rfl⟩)
  have hnot000 : ¬ isRetainedSecondOrderConfig 1 (0 ::ₘ 0 ::ₘ {0}) := by
    rw [isRetainedSecondOrderConfig_iff]; rintro ⟨_, hle2, _⟩
    exact absurd (hle2 0) (by decide)
  rw [secondOrderDiagramStep_eq_retained_double_empty, retainedSecondOrderState_succ,
    if_true_eq hret00, secondOrderRetainedMemoryOp_def, Finset.range_zero, Finset.filter_empty,
    Finset.sum_empty, map_zero, smul_zero, neg_zero, if_false_eq hnot000, sub_zero, smul_zero,
    add_zero]

/-- Explicit closed-form one-step expansion of Algorithm `\ref{alg:second_order_nmqsd}` at `n = 1`
(Appendix E), evaluating `secondOrderDiagramStep` from
`\mathcal{D}_1^{[2]} = \{\emptyset, \{0\}, \{0, 0\}\}` onto all eight configurations of
`\mathcal{D}_2^{[2]}`. -/
theorem secondOrder_example_step_one [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (τ : ℝ) (ψ₁ : Multiset ℕ → H) :
    let U := halfStepPropagator L z τ 1; let t₀ := midpointTime τ 0; let t₁ := midpointTime τ 1
    let L₁ := L t₁; let L₁adj := ContinuousLinearMap.adjoint L₁
    (secondOrderDiagramStep L α z τ 1 ψ₁ 0 =
      U (U (ψ₁ 0) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α t₁ t₁) • L₁adj (L₁ (U (ψ₁ 0)))) +
        U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) • L₁adj (U (ψ₁ {0})))) ∧
    (secondOrderDiagramStep L α z τ 1 ψ₁ {0} =
      U (U (ψ₁ {0}) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α t₁ t₁) • L₁adj (L₁ (U (ψ₁ {0})))) +
        U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) • L₁adj (U (ψ₁ (0 ::ₘ {0}))))) ∧
    (secondOrderDiagramStep L α z τ 1 ψ₁ {1} =
      U (L₁ (U (ψ₁ 0))) + U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) • L₁ (L₁adj (U (ψ₁ {0}))))) ∧
    (secondOrderDiagramStep L α z τ 1 ψ₁ (1 ::ₘ {0}) =
      U (L₁ (U (ψ₁ {0}))) +
        U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) • L₁ (L₁adj (U (ψ₁ (0 ::ₘ {0})))))) ∧
    (secondOrderDiagramStep L α z τ 1 ψ₁ (0 ::ₘ {0}) =
      U (U (ψ₁ (0 ::ₘ {0})) -
        (((τ ^ 2 / 2 : ℝ) : ℂ) * α t₁ t₁) • L₁adj (L₁ (U (ψ₁ (0 ::ₘ {0})))))) ∧
    (secondOrderDiagramStep L α z τ 1 ψ₁ (1 ::ₘ {1}) = U ((L₁ ^ 2) (U (ψ₁ 0)))) ∧
    (secondOrderDiagramStep L α z τ 1 ψ₁ (1 ::ₘ 1 ::ₘ {0}) = U ((L₁ ^ 2) (U (ψ₁ {0})))) ∧
    (secondOrderDiagramStep L α z τ 1 ψ₁ (1 ::ₘ 0 ::ₘ {0}) = U (L₁ (U (ψ₁ (0 ::ₘ {0}))))) := by
  have ne_by_cs : ∀ {a b : Multiset ℕ}, (a.card ≠ b.card ∨ a.sum ≠ b.sum) → a ≠ b := by
    rintro a b (hc | hs) h; exacts [hc (congrArg Multiset.card h), hs (congrArg Multiset.sum h)]
  have hne0 : (0 : Multiset ℕ) ∉ (insert ({0} : Multiset ℕ) {0 ::ₘ {0}} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_by_cs (by simp), ne_by_cs (by simp)⟩
  have hne1 : ({0} : Multiset ℕ) ∉ ({0 ::ₘ {0}} : Finset _) := by
    simp only [Finset.mem_singleton]; exact ne_by_cs (by simp)
  have hret11 : isRetainedSecondOrderConfig 2 (1 ::ₘ {1}) :=
    (isRetainedSecondOrderConfig_iff_distinct_or_pair 2 _).2
      (Or.inr ⟨0, 1, by simp [isDistinctSecondOrderConfig_iff], by omega, by simp, rfl⟩)
  have hret110 : isRetainedSecondOrderConfig 2 (1 ::ₘ 1 ::ₘ {0}) :=
    (isRetainedSecondOrderConfig_iff_distinct_or_pair 2 _).2 (Or.inr ⟨{0}, 1,
      (isDistinctSecondOrderConfig_iff _ _).2 ⟨Multiset.nodup_singleton 0,
        fun j hj ↦ by simp at hj; omega⟩, by omega, by simp, rfl⟩)
  have hand_ne : ∀ {p : Prop} {a b : Multiset ℕ}, (a.card ≠ b.card ∨ a.sum ≠ b.sum) →
      ¬ (p ∧ a = b) := fun h q ↦ ne_by_cs h q.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    rw [secondOrderDiagramStep_def, retainedSecondOrderFinset_one_eq,
      Finset.sum_insert hne0, Finset.sum_insert hne1, Finset.sum_singleton,
      show (0 : Multiset ℕ).toFinset = ∅ by simp,
      show ({0} : Multiset ℕ).toFinset = {0} by simp,
      show (0 ::ₘ {0} : Multiset ℕ).toFinset = {0} by simp,
      Finset.sum_empty, Finset.sum_singleton, Finset.sum_singleton,
      Multiset.erase_singleton, Multiset.erase_cons_head 0 {0}, Multiset.cons_zero]
    repeat first | rw [if_true_eq rfl] | rw [if_true_eq (And.intro hret11 rfl)] |
      rw [if_true_eq (And.intro hret110 rfl)] | rw [if_false_eq (hand_ne (by simp))] |
      rw [if_false_eq (ne_by_cs (by simp))]
    simp only [add_zero, zero_add] }

private lemma spinBosonExampleCLM_adjoint :
    ContinuousLinearMap.adjoint
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2))) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact congrArg _ (spinBosonCoupling_isHermitian (Real.sqrt 2))

private lemma spinBosonExampleCLM_ofLp_zero (v : EuclideanSpace ℂ (Fin 2)) :
    WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
      (spinBosonCoupling (Real.sqrt 2)) v) 0 = (Real.sqrt 2 : ℂ) * WithLp.ofLp v 0 := by
  rw [Matrix.ofLp_toEuclideanCLM, spinBosonCoupling_def, TauCeti.pauli_apply]
  simp [Matrix.mulVec, dotProduct]

private lemma expBathExampleState_zero_ne_zero : expBathExampleState 0 ≠ 0 := by
  change (1 + 2 * Complex.I) / Real.sqrt 7 ≠ 0
  refine div_ne_zero (fun h ↦ ?_) (Complex.ofReal_ne_zero.2 (by positivity))
  have hre := congrArg Complex.re h; norm_num at hre

private lemma spinBoson_scale_ofLp_zero_ne {c : ℂ} (hc : c ≠ 0) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : WithLp.ofLp v 0 ≠ 0) : c • v ≠ 0 := fun hz ↦
  mul_ne_zero hc hv (by simpa [WithLp.ofLp_smul] using congrFun (congrArg WithLp.ofLp hz) 0)

private lemma example_step0_diag_eq
    (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (ψ₀ : EuclideanSpace ℂ (Fin 2)) :
    let ψ₁ := secondOrderDiagramStep (fun _ ↦ L) (expBathKernel 1) 0 (1 / 10) 0
      (fun σ ↦ if σ = 0 then ψ₀ else 0)
    ψ₁ {0} = L ψ₀ ∧ ψ₁ (0 ::ₘ {0}) = (L ^ 2) ψ₀ := by
  have hret00 : isRetainedSecondOrderConfig 1 (0 ::ₘ {0}) :=
    (isRetainedSecondOrderConfig_iff_distinct_or_pair 1 _).2
      (Or.inr ⟨0, 0, by simp [isDistinctSecondOrderConfig_iff], zero_lt_one, by simp, rfl⟩)
  have hne : ∀ {a b : Multiset ℕ}, a.card ≠ b.card → a ≠ b := fun h heq ↦ h (congrArg _ heq)
  constructor <;> {
    rw [secondOrderDiagramStep_def, retainedSecondOrderFinset_zero_eq, Finset.sum_singleton,
      show (0 : Multiset ℕ).toFinset = ∅ by simp, Finset.sum_empty, Multiset.cons_zero]
    try rw [if_false_eq (hne (by simp)), if_true_eq rfl,
      if_false_eq (fun h : _ ∧ ({0} : Multiset ℕ) = 0 ::ₘ {0} ↦ hne (by simp) h.2)]
    try rw [if_false_eq (hne (by simp)), if_false_eq (hne (by simp)),
      if_true_eq (And.intro hret00 rfl)]
    simp [halfStepPropagator_zero_noise] }

private lemma example_step0_ret_00_eq
    (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (ψ₀ : EuclideanSpace ℂ (Fin 2)) :
    retainedSecondOrderState (fun _ ↦ L) (expBathKernel 1) 0 ψ₀ (1 / 10) 1 (0 ::ₘ {0}) =
      (L ^ 2) ψ₀ := by
  have hret00 : isRetainedSecondOrderConfig 1 (0 ::ₘ {0}) :=
    (isRetainedSecondOrderConfig_iff_distinct_or_pair 1 _).2
      (Or.inr ⟨0, 0, by simp [isDistinctSecondOrderConfig_iff], zero_lt_one, by simp, rfl⟩)
  have hnot000 : ¬ isRetainedSecondOrderConfig 1 (0 ::ₘ 0 ::ₘ {0}) := by
    rw [isRetainedSecondOrderConfig_iff]; rintro ⟨_, hle2, _⟩
    exact absurd (hle2 0) (by decide)
  rw [retainedSecondOrderState_succ, if_true_eq hret00, secondOrderRetainedMemoryOp_def,
    Finset.range_zero, Finset.filter_empty, Finset.sum_empty, map_zero, smul_zero, neg_zero,
    if_false_eq hnot000, sub_zero, smul_zero, add_zero,
    retainedSecondOrderMidState_def, if_true_eq hret00,
    show (0 ::ₘ {0} : Multiset ℕ).count 0 = 2 from rfl,
    show (0 ::ₘ {0} : Multiset ℕ).filter (· ≠ 0) = 0 by decide,
    halfStepPropagator_zero_noise, one_apply_eq_self, one_apply_eq_self,
    retainedSecondOrderState_zero, if_true_eq rfl]

/-- Genuine-carrier witness on the spin--boson model of Example `\ref{eg:exp_bath}`
(`L = \sqrt{2}\sigma_z`, `\alpha = \text{expBathKernel } 1`, `\tau = 1/10`, `z = 0`,
`\psi_0 = \text{expBathExampleState}`) proving that at step `n = 1` on configuration `\{0\}`
(`\{t_{1/2}\}`), the Step-3(i) ordinary pairing contribution from `\{0, 0\}` (`\{t_{1/2},
t_{1/2}\}`) omitted from the graphical display in Appendix E (`doc_arxiv.tex:3587`) is
strictly nonzero. See `Papers/arxiv_2607_25427/README.md` (`## Formalization Notes`). -/
theorem appendixE_ordinaryPairing_term_ne_zero :
    let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2))
    let Lop : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ L
    let α := expBathKernel 1; let τ : ℝ := 1 / 10
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 expBathExampleState
    let ψ₁_diag := secondOrderDiagramStep Lop α 0 τ 0 (fun σ ↦ if σ = 0 then ψ₀ else 0)
    let ψ₁_ret := retainedSecondOrderState Lop α 0 ψ₀ τ 1
    let U := halfStepPropagator Lop 0 τ 1; let t₀ := midpointTime τ 0
    let t₁ := midpointTime τ 1
    U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) •
        (ContinuousLinearMap.adjoint (Lop t₁)) (U (ψ₁_diag (0 ::ₘ {0})))) ≠ 0 ∧
      U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) •
        (ContinuousLinearMap.adjoint (Lop t₁)) (U (ψ₁_ret (0 ::ₘ {0})))) ≠ 0 := by
  simp only [halfStepPropagator_zero_noise, one_apply_eq_self, spinBosonExampleCLM_adjoint]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2))
  have hne : (-((((1 / 10 : ℝ) ^ 2 : ℝ) : ℂ) *
      expBathKernel 1 (midpointTime (1 / 10) 1) (midpointTime (1 / 10) 0))) •
      L ((L ^ 2) (WithLp.toLp 2 expBathExampleState)) ≠ 0 := by
    rw [show (L ^ 2) (WithLp.toLp 2 expBathExampleState) =
      L (L (WithLp.toLp 2 expBathExampleState)) by rw [sq]; rfl]
    refine spinBoson_scale_ofLp_zero_ne (neg_ne_zero.2 (mul_ne_zero (by push_cast; norm_num) (by
      rw [expBathKernel_def]
      exact Complex.ofReal_ne_zero.2 (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')))) ?_
    dsimp only [L]; simp only [spinBosonExampleCLM_ofLp_zero]
    exact mul_ne_zero hsq2 (mul_ne_zero hsq2 (mul_ne_zero hsq2 expBathExampleState_zero_ne_zero))
  refine ⟨?_, ?_⟩
  · rw [(example_step0_diag_eq L (WithLp.toLp 2 expBathExampleState)).2]; exact hne
  · rw [example_step0_ret_00_eq L (WithLp.toLp 2 expBathExampleState)]; exact hne

/-- Genuine-carrier witness on Example `\ref{eg:exp_bath}` proving that at step `n = 1` on
configuration `\{0, 1\}` (`\{t_{1/2}, t_{3/2}\}`), the Step-3(ii) mixed insertion--pairing
contribution from `\{0, 0\}` (`\{t_{1/2}, t_{1/2}\}`) omitted in Appendix E
(`doc_arxiv.tex:3593`) is also strictly nonzero. See `Papers/arxiv_2607_25427/README.md`
(`## Formalization Notes`). -/
theorem appendixE_mixedPairing_term_ne_zero :
    let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2))
    let Lop : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ L
    let α := expBathKernel 1; let τ : ℝ := 1 / 10
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 expBathExampleState
    let ψ₁_diag := secondOrderDiagramStep Lop α 0 τ 0 (fun σ ↦ if σ = 0 then ψ₀ else 0)
    let ψ₁_ret := retainedSecondOrderState Lop α 0 ψ₀ τ 1
    let U := halfStepPropagator Lop 0 τ 1; let t₀ := midpointTime τ 0
    let t₁ := midpointTime τ 1
    U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) •
        Lop t₁ ((ContinuousLinearMap.adjoint (Lop t₁)) (U (ψ₁_diag (0 ::ₘ {0}))))) ≠ 0 ∧
      U (-(((τ ^ 2 : ℝ) : ℂ) * α t₁ t₀) •
        Lop t₁ ((ContinuousLinearMap.adjoint (Lop t₁)) (U (ψ₁_ret (0 ::ₘ {0}))))) ≠ 0 := by
  simp only [halfStepPropagator_zero_noise, one_apply_eq_self, spinBosonExampleCLM_adjoint]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2))
  have hne : (-((((1 / 10 : ℝ) ^ 2 : ℝ) : ℂ) *
      expBathKernel 1 (midpointTime (1 / 10) 1) (midpointTime (1 / 10) 0))) •
      L (L ((L ^ 2) (WithLp.toLp 2 expBathExampleState))) ≠ 0 := by
    rw [show (L ^ 2) (WithLp.toLp 2 expBathExampleState) =
      L (L (WithLp.toLp 2 expBathExampleState)) by rw [sq]; rfl]
    refine spinBoson_scale_ofLp_zero_ne (neg_ne_zero.2 (mul_ne_zero (by push_cast; norm_num) (by
      rw [expBathKernel_def]
      exact Complex.ofReal_ne_zero.2 (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')))) ?_
    dsimp only [L]; simp only [spinBosonExampleCLM_ofLp_zero]
    exact mul_ne_zero hsq2 (mul_ne_zero hsq2 (mul_ne_zero hsq2
      (mul_ne_zero hsq2 expBathExampleState_zero_ne_zero)))
  refine ⟨?_, ?_⟩
  · rw [(example_step0_diag_eq L (WithLp.toLp 2 expBathExampleState)).2]; exact hne
  · rw [example_step0_ret_00_eq L (WithLp.toLp 2 expBathExampleState)]; exact hne

/-- Concrete counterexample on Example `\ref{eg:exp_bath}` proving that the incomplete
graphical displays in Appendix E (`doc_arxiv.tex:3587` and `doc_arxiv.tex:3593`) strictly
differ from the full Algorithm `\ref{alg:second_order_nmqsd}` update `secondOrderDiagramStep`
on `\{0\}` (`\{t_{1/2}\}`) and `\{0, 1\}` (`\{t_{1/2}, t_{3/2}\}`). See
`Papers/arxiv_2607_25427/README.md` (`## Formalization Notes`). -/
theorem appendixE_graphical_omission_ne :
    let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2))
    let Lop : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ L
    let α := expBathKernel 1; let τ : ℝ := 1 / 10
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 expBathExampleState
    let ψ₁ := secondOrderDiagramStep Lop α 0 τ 0 (fun σ ↦ if σ = 0 then ψ₀ else 0)
    let U := halfStepPropagator Lop 0 τ 1
    let t₁ := midpointTime τ 1; let L₁ := Lop t₁; let L₁adj := ContinuousLinearMap.adjoint L₁
    secondOrderDiagramStep Lop α 0 τ 1 ψ₁ {0} ≠
        U (U (ψ₁ {0}) - (((τ ^ 2 / 2 : ℝ) : ℂ) * α t₁ t₁) • L₁adj (L₁ (U (ψ₁ {0})))) ∧
      secondOrderDiagramStep Lop α 0 τ 1 ψ₁ (1 ::ₘ {0}) ≠ U (L₁ (U (ψ₁ {0}))) := by
  dsimp only
  have hex := secondOrder_example_step_one
    (fun _ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2)))
    (expBathKernel 1) 0 (1 / 10)
    (secondOrderDiagramStep
      (fun _ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (spinBosonCoupling (Real.sqrt 2)))
      (expBathKernel 1) 0 (1 / 10) 0
      (fun σ ↦ if σ = 0 then WithLp.toLp 2 expBathExampleState else 0))
  refine ⟨fun h ↦ appendixE_ordinaryPairing_term_ne_zero.1 ?_,
    fun h ↦ appendixE_mixedPairing_term_ne_zero.1 ?_⟩
  · exact add_eq_left.1 (hex.2.1.symm.trans h)
  · exact add_eq_left.1 (hex.2.2.2.1.symm.trans h)

end DiagrammaticImplementation

end Papers.arxiv_2607_25427

end

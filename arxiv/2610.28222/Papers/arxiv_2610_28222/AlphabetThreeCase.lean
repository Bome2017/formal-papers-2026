module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2610_28222.LocalInequalities

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_28222.SierpinskiCodes

/-!
# Secure Domination Number of $S_3^n$

This module formalizes Section 3.2 of `Sierpinski_graph_odd_k.tex`
(`arXiv:2610.28222v1`), recalling Hamiltonicity of $S_3^m$ (`lem:ham`, from
`SimpleGraph.exists_isHamiltonian_walk_sierpinskiExtreme` and
`SimpleGraph.isHamiltonian_sierpinskiGraph_top` in
`PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete`) and proving
$\gamma_s(S_3^n) = (3^n + 1) / 2$ for every $n \ge 1$ (`thm:k3`).

## Main declarations

- **Hamiltonicity of $S_3^m$**: `exists_hamiltonian_walk_extremeVertex`, `lem_ham`.
- **Main theorem for $k = 3$**: `thm_k3`.

## Source correspondence

`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`, Section 3.2):
- `\label{lem:ham}`: `lem_ham` (via `SimpleGraph.isHamiltonian_sierpinskiGraph_top`).
- `\label{thm:k3}`: `thm_k3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Hamiltonicity of $S_3^m$ (`lem:ham`) -/

/-- For every `m` and distinct `i j : Fin 3`, there is a Hamiltonian walk in `sierpinskiGraph 3 m`
from `extremeVertex 3 m i` to `extremeVertex 3 m j`. -/
theorem exists_hamiltonian_walk_extremeVertex (m : ℕ) (_hm : 1 ≤ m) (i j : Fin 3) (hij : i ≠ j) :
    ∃ p : (sierpinskiGraph 3 m).Walk (extremeVertex 3 m i) (extremeVertex 3 m j),
      p.IsHamiltonian :=
  SimpleGraph.exists_isHamiltonian_walk_sierpinskiExtreme hij

/-- Lemma `lem:ham` (`\cite{Klavzar2008}`): for every `m ≥ 1`, `sierpinskiGraph 3 m` has a
Hamiltonian cycle. -/
theorem lem_ham (m : ℕ) (_hm : 1 ≤ m) : (sierpinskiGraph 3 m).IsHamiltonian :=
  SimpleGraph.isHamiltonian_sierpinskiGraph_top (p := 3) (n := m) (by decide)

/-! ### 2. Cycle-Bridge Construction and Main Theorem (`thm:k3`) -/

private theorem not_isExtremeVertex_bridgeEndpoint {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    ¬ IsExtremeVertex k (m + 1) (bridgeEndpoint huv) := by
  refine (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique _).mpr
    ⟨bridgeEndpoint huv.symm, ?_, bridgeEndpoint_adj_swap huv⟩
  rw [init_bridgeEndpoint, mem_terminalClique_iff, init_bridgeEndpoint]; exact huv.ne'

private theorem outNeighbor_bridgeEndpoint {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    outNeighbor (not_isExtremeVertex_bridgeEndpoint huv) = bridgeEndpoint huv.symm := by
  refine (eq_outNeighbor_of_adj (not_isExtremeVertex_bridgeEndpoint huv) ?_
    (bridgeEndpoint_adj_swap huv)).symm
  rw [init_bridgeEndpoint, mem_terminalClique_iff, init_bridgeEndpoint]; exact huv.ne'

private theorem fin_succ_val {q : ℕ} [NeZero q] (i : Fin q) :
    (i + 1 : Fin q).1 = if i.1 + 1 < q then i.1 + 1 else 0 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · rw [Fin.val_add, show (1 : Fin q).1 = 1 from Nat.mod_eq_of_lt hq1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i.1 + 1 = q by omega, Nat.mod_self]

private theorem fin_pred_val {q : ℕ} [NeZero q] (i : Fin q) :
    (i - 1 : Fin q).1 = if i.1 = 0 then q - 1 else i.1 - 1 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let p : Fin q := if i.1 = 0 then ⟨q - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hp : p + 1 = i := by
    apply Fin.ext; rw [fin_succ_val p]
    by_cases hi0 : i.1 = 0 <;> simp only [p, hi0, ↓reduceIte] <;> split_ifs <;> omega
  rw [sub_eq_of_eq_add hp.symm]; by_cases hi0 : i.1 = 0 <;> simp [p, hi0]

private theorem bridgeEndpoint_eq_swap_imp {k m : ℕ} {u u' v₁ v₂ : Fin m → Fin k}
    (h₁ : (sierpinskiGraph k m).Adj u v₁) (h₂ : (sierpinskiGraph k m).Adj u' v₂)
    (hu : u' = u) (heq : bridgeEndpoint h₁ = bridgeEndpoint h₂) : v₁ = v₂ := by
  subst hu; exact bridgeEndpoint_inj_right h₁ h₂ heq

private noncomputable def cycleBridgeSet {m q : ℕ} [NeZero q] {v : Fin q → Fin m → Fin 3}
    (hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1)))
    (S_edge : Finset (Fin q)) : Finset (Fin (m + 1) → Fin 3) :=
  (S_edge.image fun i ↦ bridgeEndpoint (hadj i)) ∪
    (S_edge.image fun i ↦ bridgeEndpoint (hadj i).symm)

private theorem mem_cycleBridgeSet {m q : ℕ} [NeZero q] {v : Fin q → Fin m → Fin 3}
    {hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1))}
    {S_edge : Finset (Fin q)} {x : Fin (m + 1) → Fin 3} :
    x ∈ cycleBridgeSet hadj S_edge ↔
      (∃ i ∈ S_edge, x = bridgeEndpoint (hadj i)) ∨
      (∃ i ∈ S_edge, x = bridgeEndpoint (hadj i).symm) := by
  simp only [cycleBridgeSet, Finset.mem_union, Finset.mem_image, eq_comm]

private theorem not_isExtremeVertex_of_mem_cycleBridgeSet {m q : ℕ} [NeZero q]
    {v : Fin q → Fin m → Fin 3}
    {hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1))}
    {S_edge : Finset (Fin q)} {x : Fin (m + 1) → Fin 3}
    (hx : x ∈ cycleBridgeSet hadj S_edge) : ¬ IsExtremeVertex 3 (m + 1) x := by
  rcases mem_cycleBridgeSet.mp hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact not_isExtremeVertex_bridgeEndpoint (hadj i)
  · exact not_isExtremeVertex_bridgeEndpoint (hadj i).symm

private theorem outNeighbor_mem_cycleBridgeSet {m q : ℕ} [NeZero q]
    {v : Fin q → Fin m → Fin 3}
    {hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1))}
    {S_edge : Finset (Fin q)} {x : Fin (m + 1) → Fin 3}
    (hxB : x ∈ cycleBridgeSet hadj S_edge) (hx : ¬ IsExtremeVertex 3 (m + 1) x) :
    outNeighbor hx ∈ cycleBridgeSet hadj S_edge := by
  rcases mem_cycleBridgeSet.mp hxB with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [outNeighbor_bridgeEndpoint (hadj i)]; exact mem_cycleBridgeSet.mpr (Or.inr ⟨i, hi, rfl⟩)
  · rw [outNeighbor_bridgeEndpoint (hadj i).symm]
    exact mem_cycleBridgeSet.mpr (Or.inl ⟨i, hi, rfl⟩)

private theorem mem_cycleBridgeSet_inter_terminalClique {m q : ℕ} [NeZero q]
    {v : Fin q → Fin m → Fin 3} (hv_inj : Function.Injective v)
    (hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1)))
    (S_edge : Finset (Fin q)) (i : Fin q) (x : Fin (m + 1) → Fin 3) :
    x ∈ cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i) ↔
      (i ∈ S_edge ∧ x = bridgeEndpoint (hadj i)) ∨
      (i - 1 ∈ S_edge ∧ x = bridgeEndpoint (hadj (i - 1)).symm) := by
  rw [Finset.mem_inter, mem_cycleBridgeSet, mem_terminalClique_iff]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, hxinit⟩
    · rw [init_bridgeEndpoint] at hxinit; obtain rfl : j = i := hv_inj hxinit
      exact Or.inl ⟨hj, rfl⟩
    · rw [init_bridgeEndpoint] at hxinit
      obtain rfl : j = i - 1 := eq_sub_of_add_eq (hv_inj hxinit); exact Or.inr ⟨hj, rfl⟩
  · rintro (⟨hi, rfl⟩ | ⟨hi, rfl⟩)
    · exact ⟨Or.inl ⟨i, hi, rfl⟩, init_bridgeEndpoint _⟩
    · exact ⟨Or.inr ⟨i - 1, hi, rfl⟩, by rw [init_bridgeEndpoint, sub_add_cancel]⟩

private theorem cycleBridgeLeft_ne_right {m q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {v : Fin q → Fin m → Fin 3} (hv_inj : Function.Injective v)
    (hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1))) (i : Fin q) :
    bridgeEndpoint (hadj i) ≠ bridgeEndpoint (hadj (i - 1)).symm := fun heq ↦ by
  have hv := hv_inj (bridgeEndpoint_eq_swap_imp (hadj i) (hadj (i - 1)).symm
    (congrArg v (sub_add_cancel i 1)) heq)
  have hval := congrArg Fin.val hv
  rw [fin_succ_val i, fin_pred_val i] at hval; split_ifs at hval <;> omega

private theorem card_cycleBridgeSet_inter_terminalClique {m q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {v : Fin q → Fin m → Fin 3} (hv_inj : Function.Injective v)
    (hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1)))
    (S_edge : Finset (Fin q)) (i : Fin q) :
    (cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i)).card =
      (if i ∈ S_edge then 1 else 0) + (if i - 1 ∈ S_edge then 1 else 0) := by
  classical
  have hmem := mem_cycleBridgeSet_inter_terminalClique hv_inj hadj S_edge i
  by_cases hi : i ∈ S_edge <;> by_cases hip : i - 1 ∈ S_edge
  · have hEq : cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i) =
        {bridgeEndpoint (hadj i), bridgeEndpoint (hadj (i - 1)).symm} := by
      ext x; simp [hmem x, hi, hip]
    rw [hEq, Finset.card_pair (cycleBridgeLeft_ne_right hq hv_inj hadj i)]; simp [hi, hip]
  · have hEq : cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i) =
        {bridgeEndpoint (hadj i)} := by
      ext x; simp [hmem x, hi, hip]
    simp [hEq, hi, hip]
  · have hEq : cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i) =
        {bridgeEndpoint (hadj (i - 1)).symm} := by
      ext x; simp [hmem x, hi, hip]
    simp [hEq, hi, hip]
  · have hEq : cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i) = ∅ := by
      ext x; simp [hmem x, hi, hip]
    simp [hEq, hi, hip]

private theorem cycleBridgeSet_card {m q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {v : Fin q ≃ (Fin m → Fin 3)}
    (hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1)))
    (S_edge : Finset (Fin q)) : (cycleBridgeSet hadj S_edge).card = 2 * S_edge.card := by
  rw [← sum_cliqueCount_eq_card 3 m (cycleBridgeSet hadj S_edge),
    Fintype.sum_equiv v.symm _
      (fun i ↦ (cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i)).card)
      fun u ↦ by simp [cliqueCount_def]]
  simp_rw [card_cycleBridgeSet_inter_terminalClique hq v.injective hadj S_edge]
  have h1 : (∑ i : Fin q, if i ∈ S_edge then 1 else 0) = S_edge.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
  have h2 : (∑ i : Fin q, if i - 1 ∈ S_edge then 1 else 0) = S_edge.card := by
    rw [Fintype.sum_equiv (Equiv.subRight (1 : Fin q))
      (fun i ↦ if i - 1 ∈ S_edge then 1 else 0) (fun i ↦ if i ∈ S_edge then 1 else 0)
      fun _ ↦ rfl]
    exact h1
  rw [Finset.sum_add_distrib, h1, h2]; ring

private theorem outUnselectedCount_eq_zero_of_cycleBridge {m q : ℕ} [NeZero q]
    {v : Fin q → Fin m → Fin 3}
    {hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1))}
    {S_edge : Finset (Fin q)} {D : Finset (Fin (m + 1) → Fin 3)}
    (hD : ∀ x ∈ D, IsExtremeVertex 3 (m + 1) x ∨ x ∈ cycleBridgeSet hadj S_edge)
    (hB : cycleBridgeSet hadj S_edge ⊆ D) (u : Fin m → Fin 3) :
    outUnselectedCount 3 m D u = 0 := by
  rw [outUnselectedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxD, -, hx_ne, houtD⟩ := (mem_outUnselectedSet 3 m D u x).mp hx
  exact (hD x hxD).elim hx_ne fun hxB ↦ houtD (hB (outNeighbor_mem_cycleBridgeSet hxB hx_ne))

private theorem minOccBridgeCount_le_one_of_eq_cycleBridge {m q : ℕ} [NeZero q]
    {v : Fin q → Fin m → Fin 3} (hv_inj : Function.Injective v)
    (hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1)))
    (S_edge : Finset (Fin q)) (D : Finset (Fin (m + 1) → Fin 3)) (i : Fin q)
    (hDQ : D ∩ terminalClique 3 m (v i) =
      cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i))
    (hnot : cliqueCount 3 m D (v (i - 1)) ≠ 1 ∨ cliqueCount 3 m D (v (i + 1)) ≠ 1) :
    minOccBridgeCount 3 m 1 D (v i) ≤ 1 := by
  have hmem : ∀ w ∈ minOccBridgeSet 3 m 1 D (v i),
      cliqueCount 3 m D w = 1 ∧ (w = v (i + 1) ∨ w = v (i - 1)) := fun w hw ↦ by
    obtain ⟨hw_cnt, huw, hbrD, -⟩ := (mem_minOccBridgeSet 3 m 1 D (v i) w).mp hw
    have hbr_mem : bridgeEndpoint huw ∈ D ∩ terminalClique 3 m (v i) :=
      Finset.mem_inter.mpr ⟨hbrD, bridgeEndpoint_mem huw⟩
    rw [hDQ, mem_cycleBridgeSet_inter_terminalClique hv_inj hadj S_edge i] at hbr_mem
    refine ⟨hw_cnt, hbr_mem.elim (fun ⟨_, h⟩ ↦ Or.inl (bridgeEndpoint_inj_right huw (hadj i) h))
      fun ⟨_, h⟩ ↦ Or.inr (bridgeEndpoint_eq_swap_imp huw (hadj (i - 1)).symm
        (congrArg v (sub_add_cancel i 1)) h)⟩
  rw [minOccBridgeCount_def]
  rcases hnot with hprev | hnext
  · exact (Finset.card_le_card fun w hw ↦ Finset.mem_singleton.mpr
      ((hmem w hw).2.resolve_right fun h ↦ hprev (h ▸ (hmem w hw).1))).trans_eq
      (Finset.card_singleton _)
  · exact (Finset.card_le_card fun w hw ↦ Finset.mem_singleton.mpr
      ((hmem w hw).2.resolve_left fun h ↦ hnext (h ▸ (hmem w hw).1))).trans_eq
      (Finset.card_singleton _)

private theorem isSecureDominatingSet_of_cycleBridge_rules {m q : ℕ} [NeZero q] (hm : 1 ≤ m)
    (hq : 3 ≤ q) {v : Fin q ≃ (Fin m → Fin 3)} (hv0 : v 0 = extremeVertex 3 m 0)
    (hadj : ∀ i : Fin q, (sierpinskiGraph 3 m).Adj (v i) (v (i + 1)))
    (S_edge : Finset (Fin q)) (D : Finset (Fin (m + 1) → Fin 3))
    (hD_sub : ∀ x ∈ D, IsExtremeVertex 3 (m + 1) x ∨ x ∈ cycleBridgeSet hadj S_edge)
    (hB_sub : cycleBridgeSet hadj S_edge ⊆ D)
    (hDQ_eq : ∀ i : Fin q, cliqueCount 3 m D (v i) ≠ 3 →
      D ∩ terminalClique 3 m (v i) = cycleBridgeSet hadj S_edge ∩ terminalClique 3 m (v i))
    (hThree : ∀ i : Fin q, cliqueCount 3 m D (v i) = 3 → i = 0)
    (h1 : ∀ i : Fin q, i ∈ S_edge ∨ i - 1 ∈ S_edge)
    (h2 : ∀ i : Fin q, i ∈ S_edge → i - 1 ∉ S_edge → i + 1 ∈ S_edge)
    (h3 : ∀ i : Fin q, i ∉ S_edge → i - 1 ∈ S_edge → (i - 1) - 1 ∈ S_edge)
    (h4 : ∀ i : Fin q, cliqueCount 3 m D (v i) ≠ 3 → i ∈ S_edge → i - 1 ∈ S_edge →
      i + 1 ∈ S_edge ∨ (i - 1) - 1 ∈ S_edge) :
    (sierpinskiGraph 3 (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin 3)) := by
  have hcnt_ge : ∀ i : Fin q,
      (if i ∈ S_edge then 1 else 0) + (if i - 1 ∈ S_edge then 1 else 0) ≤
        cliqueCount 3 m D (v i) := fun i ↦ by
    rw [← card_cycleBridgeSet_inter_terminalClique hq v.injective hadj S_edge i, cliqueCount_def]
    exact Finset.card_le_card (Finset.inter_subset_inter hB_sub Finset.Subset.rfl)
  have hcnt_eq : ∀ i : Fin q, cliqueCount 3 m D (v i) ≠ 3 →
      cliqueCount 3 m D (v i) =
        (if i ∈ S_edge then 1 else 0) + (if i - 1 ∈ S_edge then 1 else 0) := fun i hne ↦ by
    rw [cliqueCount_def, hDQ_eq i hne]
    exact card_cycleBridgeSet_inter_terminalClique hq v.injective hadj S_edge i
  have hge1 : ∀ u : Fin m → Fin 3, 1 ≤ cliqueCount 3 m D u := fun u ↦ by
    obtain ⟨i, rfl⟩ := v.surjective u
    have hc := hcnt_ge i; rcases h1 i with h | h <;> simp [h] at hc <;> omega
  have hdom : (sierpinskiGraph 3 (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin 3)) := by
    intro x hxD; rw [Finset.mem_coe] at hxD
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [← cliqueCount_def]; exact hge1 (Fin.init x))
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_coe.mpr hy.1,
      terminalClique_isClique 3 m (Fin.init x) (by simp) hy.2 fun hxy ↦ hxD (hxy ▸ hy.1)⟩
  have hbridge : ∀ w, cliqueCount 3 m D w = 1 → ∀ x ∈ D ∩ terminalClique 3 m w,
      ∃ y ∈ D \ terminalClique 3 m w,
        (sierpinskiGraph 3 (m + 1)).Adj x y ∧ 2 ≤ cliqueCount 3 m D (Fin.init y) := by
    intro w hw1 x hx; obtain ⟨i, rfl⟩ := v.surjective w
    have hce := hcnt_eq i (by omega); rw [hw1] at hce
    rw [hDQ_eq i (by omega),
      mem_cycleBridgeSet_inter_terminalClique v.injective hadj S_edge i x] at hx
    rcases hx with ⟨hi, rfl⟩ | ⟨hip, rfl⟩
    · have hnext_in := h2 i hi (fun h ↦ by simp [hi, h] at hce)
      have hc := hcnt_ge (i + 1); rw [add_sub_cancel_right] at hc; simp [hi, hnext_in] at hc
      refine ⟨bridgeEndpoint (hadj i).symm, Finset.mem_sdiff.mpr
        ⟨hB_sub (mem_cycleBridgeSet.mpr (Or.inr ⟨i, hi, rfl⟩)), ?_⟩,
        bridgeEndpoint_adj_swap (hadj i), by rw [init_bridgeEndpoint]; omega⟩
      rw [mem_terminalClique_iff, init_bridgeEndpoint]; exact (hadj i).ne'
    · have hprev_in := h3 i (fun h ↦ by simp [h, hip] at hce) hip
      have hc := hcnt_ge (i - 1); simp [hip, hprev_in] at hc
      refine ⟨bridgeEndpoint (hadj (i - 1)), Finset.mem_sdiff.mpr
        ⟨hB_sub (mem_cycleBridgeSet.mpr (Or.inl ⟨i - 1, hip, rfl⟩)), ?_⟩,
        (bridgeEndpoint_adj_swap (hadj (i - 1))).symm, by rw [init_bridgeEndpoint]; omega⟩
      rw [mem_terminalClique_iff, init_bridgeEndpoint]
      intro h; have hval := congrArg Fin.val (v.injective h)
      rw [fin_pred_val i] at hval; split_ifs at hval <;> omega
  have hcap : ∀ u, 2 ≤ cliqueCount 3 m D u →
      (minOccBridgeCount 3 m 1 D u : ℤ) ≤ cliqueCapacity 3 m D u := by
    intro u hu2; obtain ⟨i, rfl⟩ := v.surjective u
    have hbu := outUnselectedCount_eq_zero_of_cycleBridge hD_sub hB_sub (v i)
    have hle3 := cliqueCount_le_k 3 m D (v i)
    by_cases h3i : cliqueCount 3 m D (v i) = 3
    · obtain rfl : i = 0 := hThree i h3i
      have hsub : minOccBridgeSet 3 m 1 D (v 0) ⊆ (sierpinskiGraph 3 m).neighborFinset (v 0) :=
        fun w hw ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((mem_minOccBridgeSet 3 m 1 D (v 0) w).mp hw).2.choose
      have hdeg : ((sierpinskiGraph 3 m).neighborFinset (v 0)).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hv0]
        exact degree_of_isExtremeVertex hm (isExtremeVertex_extremeVertex 3 m 0)
      have hle2 : minOccBridgeCount 3 m 1 D (v 0) ≤ 2 :=
        (minOccBridgeCount_def 3 m 1 D (v 0)).symm ▸ (Finset.card_le_card hsub).trans_eq hdeg
      rw [cliqueCapacity_def, h3i, hbu]; omega
    · have h2i : cliqueCount 3 m D (v i) = 2 := by omega
      have hce := hcnt_eq i h3i; rw [h2i] at hce
      have hi_in : i ∈ S_edge := by by_contra h; split_ifs at hce <;> omega
      have hip_in : i - 1 ∈ S_edge := by by_contra h; simp [hi_in, h] at hce
      have hnot : cliqueCount 3 m D (v (i - 1)) ≠ 1 ∨ cliqueCount 3 m D (v (i + 1)) ≠ 1 := by
        rcases h4 i h3i hi_in hip_in with hn | hp
        · right; have hc := hcnt_ge (i + 1); rw [add_sub_cancel_right] at hc
          simp [hi_in, hn] at hc; omega
        · left; have hc := hcnt_ge (i - 1); simp [hip_in, hp] at hc; omega
      have hmin := minOccBridgeCount_le_one_of_eq_cycleBridge v.injective hadj S_edge D i
        (hDQ_eq i h3i) hnot
      rw [cliqueCapacity_def, h2i, hbu]; omega
  exact prop_suff_low (k := 3) (r := 1) rfl hdom (fun u _ ↦ hge1 u) hbridge hcap

private theorem exists_hamiltonianCycle_equiv {m : ℕ} (hm : 1 ≤ m) :
    ∃ (v : Fin (3 ^ m) ≃ (Fin m → Fin 3)),
      v 0 = extremeVertex 3 m 0 ∧
      ∀ i : Fin (3 ^ m), (sierpinskiGraph 3 m).Adj (v i) (v (i + 1)) := by
  set q := 3 ^ m
  have hq3 : 3 ≤ q := show 3 ^ 1 ≤ 3 ^ m from Nat.pow_le_pow_right (by decide) hm
  have : NeZero q := ⟨by omega⟩
  have hcardV : Fintype.card (Fin m → Fin 3) = q := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have : Nontrivial (Fin m → Fin 3) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, hp⟩ := (lem_ham m hm).exists_isHamiltonianCycle (extremeVertex 3 m 0)
  have hplen : p.length = q := hp.length_eq.trans hcardV
  let vFun : Fin q → Fin m → Fin 3 := fun i ↦ p.getVert i.1
  have hv_inj : Function.Injective vFun := fun i j hij ↦ Fin.ext
    (hp.isCycle.getVert_injOn' (by rw [hplen]; exact Nat.le_pred_of_lt i.isLt)
      (by rw [hplen]; exact Nat.le_pred_of_lt j.isLt) hij)
  have hv_bij : Function.Bijective vFun :=
    (Fintype.bijective_iff_injective_and_card vFun).mpr ⟨hv_inj, by rw [Fintype.card_fin, hcardV]⟩
  refine ⟨Equiv.ofBijective vFun hv_bij, p.getVert_zero, fun i ↦ ?_⟩
  change (sierpinskiGraph 3 m).Adj (p.getVert i.1) (p.getVert (i + 1).1)
  rw [fin_succ_val i]
  split_ifs with hlt
  · exact p.adj_getVert_succ (by rw [hplen]; exact i.isLt)
  · have hlast := p.adj_getVert_succ (by rw [hplen]; exact i.isLt)
    rw [show i.1 + 1 = p.length by omega, p.getVert_length] at hlast
    simpa [p.getVert_zero] using hlast

private theorem card_range_four_mul_filter_mod (M : ℕ) :
    ((Finset.range (4 * M)).filter fun k ↦ k % 4 < 3).card = 3 * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Finset.range (4 * (M + 1)) =
        Finset.range (4 * M) ∪ {4 * M, 4 * M + 1, 4 * M + 2, 4 * M + 3} := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.range (4 * M)) {4 * M, 4 * M + 1, 4 * M + 2, 4 * M + 3} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    have htail : ({4 * M, 4 * M + 1, 4 * M + 2, 4 * M + 3} : Finset ℕ).filter
        (fun k ↦ k % 4 < 3) = {4 * M, 4 * M + 1, 4 * M + 2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
    have hcard3 : ({4 * M, 4 * M + 1, 4 * M + 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, htail, hcard3]; omega

private theorem card_filter_fin_eq {q : ℕ} (p : ℕ → Prop) [DecidablePred p] (S : Finset ℕ)
    (hS : ∀ k, k ∈ S ↔ k < q ∧ p k) :
    (Finset.univ.filter fun i : Fin q ↦ p i.1).card = S.card := by
  let φ : Fin q ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hIm : (Finset.univ.filter fun i : Fin q ↦ p i.1).map φ = S := by
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, φ,
      Function.Embedding.coeFn_mk, hS]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ⟨a.isLt, ha⟩, fun ⟨hk, hp⟩ ↦ ⟨⟨k, hk⟩, hp, rfl⟩⟩
  rw [← Finset.card_map φ, hIm]

private theorem card_union_shifted_mod4 (M off : ℕ) (A : Finset ℕ)
    (hdisj : ∀ a ∈ A, a < off ∨ off + 4 * M ≤ a) :
    (A ∪ ((Finset.range (4 * M)).filter fun k ↦ k % 4 < 3).image (· + off)).card =
      A.card + 3 * M := by
  rw [Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), card_range_four_mul_filter_mod]
  rw [Finset.disjoint_left]; intro k hk1 hk2
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk2
  have hjlt : j < 4 * M := (Finset.mem_filter.mp hj).1 |> Finset.mem_range.mp
  rcases hdisj _ hk1 with h | h <;> omega

private theorem k3_upper_case1 {m : ℕ} (hm : 1 ≤ m) (hq_mod : 3 ^ m % 4 = 1) :
    ∃ D : Finset (Fin (m + 1) → Fin 3),
      (sierpinskiGraph 3 (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin 3)) ∧
      D.card = (3 ^ (m + 1) + 1) / 2 := by
  set q := 3 ^ m
  have hq3 : 3 ≤ q := show 3 ^ 1 ≤ 3 ^ m from Nat.pow_le_pow_right (by decide) hm
  have hq5 : 5 ≤ q := by omega
  have : NeZero q := ⟨by omega⟩
  obtain ⟨v, hv0, hadj⟩ := exists_hamiltonianCycle_equiv hm
  let S_edge : Finset (Fin q) :=
    Finset.univ.filter fun i : Fin q ↦ i.1 < 4 ∨ (5 ≤ i.1 ∧ (i.1 - 5) % 4 < 3)
  let D := cycleBridgeSet hadj S_edge
  have hS_mem : ∀ i : Fin q, i ∈ S_edge ↔ i.1 < 4 ∨ (5 ≤ i.1 ∧ (i.1 - 5) % 4 < 3) := fun i ↦ by
    simp [S_edge]
  have hThree : ∀ i : Fin q, cliqueCount 3 m D (v i) = 3 → i = 0 := fun i h3 ↦ by
    rw [cliqueCount_def] at h3; dsimp only [D] at h3
    rw [card_cycleBridgeSet_inter_terminalClique hq3 v.injective hadj S_edge i] at h3
    split_ifs at h3 <;> omega
  have h1 : ∀ i : Fin q, i ∈ S_edge ∨ i - 1 ∈ S_edge := fun i ↦ by
    simp only [hS_mem, fin_pred_val i]; have := i.isLt; split_ifs <;> omega
  have h2 : ∀ i : Fin q, i ∈ S_edge → i - 1 ∉ S_edge → i + 1 ∈ S_edge := fun i hi hip ↦ by
    simp only [hS_mem] at hi hip ⊢; rw [fin_pred_val i] at hip; rw [fin_succ_val i]
    have := i.isLt; split_ifs at hip ⊢ <;> omega
  have h3 : ∀ i : Fin q, i ∉ S_edge → i - 1 ∈ S_edge → (i - 1) - 1 ∈ S_edge := fun i hi hip ↦ by
    simp only [hS_mem] at hi hip ⊢; rw [fin_pred_val i] at hip
    rw [fin_pred_val (i - 1), fin_pred_val i]; have := i.isLt; split_ifs at hip ⊢ <;> omega
  have h4 : ∀ i : Fin q, cliqueCount 3 m D (v i) ≠ 3 → i ∈ S_edge → i - 1 ∈ S_edge →
      i + 1 ∈ S_edge ∨ (i - 1) - 1 ∈ S_edge := fun i _ hi hip ↦ by
    simp only [hS_mem] at hi hip ⊢; rw [fin_pred_val i] at hip
    rw [fin_succ_val i, fin_pred_val (i - 1), fin_pred_val i]
    have := i.isLt; split_ifs at hip ⊢ <;> omega
  refine ⟨D, isSecureDominatingSet_of_cycleBridge_rules hm hq3 hv0 hadj S_edge D
    (fun _ hx ↦ Or.inr hx) Finset.Subset.rfl (fun _ _ ↦ rfl) hThree h1 h2 h3 h4, ?_⟩
  have hScard : S_edge.card = 4 + 3 * ((q - 5) / 4) := by
    let M := (q - 5) / 4; have hq_eq : q = 5 + 4 * M := by omega
    rw [card_filter_fin_eq (fun k ↦ k < 4 ∨ (5 ≤ k ∧ (k - 5) % 4 < 3))
      ({0, 1, 2, 3} ∪ ((Finset.range (4 * M)).filter fun k ↦ k % 4 < 3).image (· + 5)),
      card_union_shifted_mod4 M 5 {0, 1, 2, 3} (fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega)]
    · rw [show ({0, 1, 2, 3} : Finset ℕ).card = 4 by decide]
    · intro k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | ⟨j, ⟨hj, hm⟩, rfl⟩)
        · exact ⟨by omega, Or.inl (by omega)⟩
        · exact ⟨by omega, Or.inl (by omega)⟩
        · exact ⟨by omega, Or.inl (by omega)⟩
        · exact ⟨by omega, Or.inl (by omega)⟩
        · exact ⟨by omega, Or.inr ⟨by omega, by simpa using hm⟩⟩
      · rintro ⟨hkq, h4 | ⟨h5, hm⟩⟩
        · left; omega
        · right; exact ⟨k - 5, ⟨by omega, by simpa using hm⟩, by omega⟩
  rw [cycleBridgeSet_card hq3 hadj S_edge, hScard]
  have hpow : 3 ^ (m + 1) = 3 * q := by rw [pow_succ']
  omega

private theorem k3_upper_case2 {m : ℕ} (hm : 1 ≤ m) (hq_mod : 3 ^ m % 4 = 3) :
    ∃ D : Finset (Fin (m + 1) → Fin 3),
      (sierpinskiGraph 3 (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin 3)) ∧
      D.card = (3 ^ (m + 1) + 1) / 2 := by
  set q := 3 ^ m
  have hq3 : 3 ≤ q := show 3 ^ 1 ≤ 3 ^ m from Nat.pow_le_pow_right (by decide) hm
  have : NeZero q := ⟨by omega⟩
  obtain ⟨v, hv0, hadj⟩ := exists_hamiltonianCycle_equiv hm
  let S_edge : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦
    i.1 = q - 1 ∨ i.1 = 0 ∨ (2 ≤ i.1 ∧ i.1 < q - 1 ∧ (i.1 - 2) % 4 < 3)
  let B := cycleBridgeSet hadj S_edge
  let e₀ : Fin (m + 1) → Fin 3 := extremeVertex 3 (m + 1) 0
  let D := insert e₀ B
  have he₀_notB : e₀ ∉ B := fun h ↦
    not_isExtremeVertex_of_mem_cycleBridgeSet h (isExtremeVertex_extremeVertex 3 (m + 1) 0)
  have he₀_memQ0 : e₀ ∈ terminalClique 3 m (v 0) := by
    rw [hv0, mem_terminalClique_iff, init_extremeVertex]
  have he₀_notQ : ∀ i : Fin q, i ≠ 0 → e₀ ∉ terminalClique 3 m (v i) := fun i hi hmem ↦ by
    rw [mem_terminalClique_iff] at hmem
    have hinit : Fin.init e₀ = v 0 := by rw [hv0, init_extremeVertex]
    exact hi (v.injective (hinit.symm.trans hmem)).symm
  have hDQ_eq : ∀ i : Fin q, i ≠ 0 →
      D ∩ terminalClique 3 m (v i) = B ∩ terminalClique 3 m (v i) := fun i hi ↦ by
    ext x; simp only [D, Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hxD, hxQ⟩ ↦ ⟨hxD.resolve_left fun h ↦ he₀_notQ i hi (h ▸ hxQ), hxQ⟩,
      fun ⟨hxB, hxQ⟩ ↦ ⟨Or.inr hxB, hxQ⟩⟩
  have hS_mem : ∀ i : Fin q, i ∈ S_edge ↔
      i.1 = q - 1 ∨ i.1 = 0 ∨ (2 ≤ i.1 ∧ i.1 < q - 1 ∧ (i.1 - 2) % 4 < 3) := fun i ↦ by
    simp [S_edge]
  have hcnt0 : cliqueCount 3 m D (v 0) = 3 := by
    have h0_mem : (0 : Fin q) ∈ S_edge := (hS_mem 0).mpr (Or.inr (Or.inl rfl))
    have hp_mem : (0 - 1 : Fin q) ∈ S_edge := by
      rw [hS_mem, fin_pred_val 0]; exact Or.inl (by simp)
    have hB0 : (B ∩ terminalClique 3 m (v 0)).card = 2 := by
      rw [card_cycleBridgeSet_inter_terminalClique hq3 v.injective hadj S_edge 0,
        ite_eq_left_iff.mpr (fun h ↦ absurd h0_mem h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp_mem h)]
    have hD0 : D ∩ terminalClique 3 m (v 0) = insert e₀ (B ∩ terminalClique 3 m (v 0)) := by
      ext x; simp only [D, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxQ⟩ ↦ hx.elim Or.inl fun h ↦ Or.inr ⟨h, hxQ⟩,
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ he₀_memQ0⟩) fun ⟨h, hQ⟩ ↦ ⟨Or.inr h, hQ⟩⟩
    rw [cliqueCount_def, hD0, Finset.card_insert_of_notMem
      (fun h ↦ he₀_notB (Finset.mem_inter.mp h).1), hB0]
  have hThree : ∀ i : Fin q, cliqueCount 3 m D (v i) = 3 → i = 0 := fun i h3 ↦ by
    by_contra hi
    have hle := card_cycleBridgeSet_inter_terminalClique hq3 v.injective hadj S_edge i
    rw [← hDQ_eq i hi, ← cliqueCount_def] at hle; split_ifs at hle <;> omega
  have h1 : ∀ i : Fin q, i ∈ S_edge ∨ i - 1 ∈ S_edge := fun i ↦ by
    simp only [hS_mem, fin_pred_val i]; have := i.isLt; split_ifs <;> omega
  have h2 : ∀ i : Fin q, i ∈ S_edge → i - 1 ∉ S_edge → i + 1 ∈ S_edge := fun i hi hip ↦ by
    simp only [hS_mem] at hi hip ⊢; rw [fin_pred_val i] at hip; rw [fin_succ_val i]
    have := i.isLt; split_ifs at hip ⊢ <;> omega
  have h3 : ∀ i : Fin q, i ∉ S_edge → i - 1 ∈ S_edge → (i - 1) - 1 ∈ S_edge := fun i hi hip ↦ by
    simp only [hS_mem] at hi hip ⊢; rw [fin_pred_val i] at hip
    rw [fin_pred_val (i - 1), fin_pred_val i]; have := i.isLt; split_ifs at hip ⊢ <;> omega
  have h4 : ∀ i : Fin q, cliqueCount 3 m D (v i) ≠ 3 → i ∈ S_edge → i - 1 ∈ S_edge →
      i + 1 ∈ S_edge ∨ (i - 1) - 1 ∈ S_edge := fun i hne hi hip ↦ by
    have hhi_val : i.1 ≠ 0 := fun h ↦ hne ((Fin.ext h : i = 0) ▸ hcnt0)
    simp only [hS_mem] at hi hip ⊢; rw [fin_pred_val i] at hip
    rw [fin_succ_val i, fin_pred_val (i - 1), fin_pred_val i]
    have := i.isLt; split_ifs at hip ⊢ <;> omega
  refine ⟨D, isSecureDominatingSet_of_cycleBridge_rules hm hq3 hv0 hadj S_edge D
    (fun x hx ↦ (Finset.mem_insert.mp hx).elim
      (fun h ↦ Or.inl (h ▸ isExtremeVertex_extremeVertex 3 (m + 1) 0)) Or.inr)
    (Finset.subset_insert e₀ B) (fun i hne ↦ hDQ_eq i fun h ↦ hne (h ▸ hcnt0))
    hThree h1 h2 h3 h4, ?_⟩
  have hScard : S_edge.card = 2 + 3 * ((q - 3) / 4) := by
    let M := (q - 3) / 4; have hq_eq : q = 3 + 4 * M := by omega
    rw [card_filter_fin_eq (fun k ↦ k = q - 1 ∨ k = 0 ∨ (2 ≤ k ∧ k < q - 1 ∧ (k - 2) % 4 < 3))
      ({0, q - 1} ∪ ((Finset.range (4 * M)).filter fun k ↦ k % 4 < 3).image (· + 2)),
      card_union_shifted_mod4 M 2 {0, q - 1} (fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega)]
    · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    · intro k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((rfl | rfl) | ⟨j, ⟨hj, hm⟩, rfl⟩)
        · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by simpa using hm⟩)⟩
      · rintro ⟨hkq, hq1 | h0 | ⟨h2, hlt, hm⟩⟩
        · exact Or.inl (Or.inr hq1)
        · exact Or.inl (Or.inl h0)
        · exact Or.inr ⟨k - 2, ⟨by omega, by simpa using hm⟩, by omega⟩
  rw [Finset.card_insert_of_notMem he₀_notB, cycleBridgeSet_card hq3 hadj S_edge, hScard]
  have hpow : 3 ^ (m + 1) = 3 * q := by rw [pow_succ']
  omega

/-- Theorem `thm:k3`: for every `n ≥ 1`,
`(sierpinskiGraph 3 n).secureDominationNumber = (3 ^ n + 1) / 2`. -/
theorem thm_k3 {n : ℕ} (hn : 1 ≤ n) :
    (sierpinskiGraph 3 n).secureDominationNumber = (3 ^ n + 1) / 2 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [(sierpinskiGraph_one_iso 3).secureDominationNumber_eq,
        SimpleGraph.secureDominationNumber_top, Fintype.card_fin]
      simp
    | succ m' =>
      set m := m' + 1
      have hm : 1 ≤ m := by omega
      have hlower : (3 ^ (m + 1) + 1) / 2 ≤ (sierpinskiGraph 3 (m + 1)).secureDominationNumber := by
        simpa [Fintype.card_fun, Fintype.card_fin] using lem_half (sierpinskiGraph 3 (m + 1))
      have hmod12 : 3 ^ m % 4 = 1 ∨ 3 ^ m % 4 = 3 := by
        have h2 : 3 ^ m % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
        omega
      obtain ⟨D, hD_sec, hD_card⟩ : ∃ D : Finset (Fin (m + 1) → Fin 3),
          (sierpinskiGraph 3 (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin 3)) ∧
          D.card = (3 ^ (m + 1) + 1) / 2 :=
        hmod12.elim (k3_upper_case1 hm) (k3_upper_case2 hm)
      exact le_antisymm
        (((sierpinskiGraph 3 (m + 1)).secureDominationNumber_le_of_isSecureDominatingSet
          hD_sec).trans_eq hD_card)
        hlower

end Papers.arxiv_2610_28222

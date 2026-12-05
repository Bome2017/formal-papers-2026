module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Fair
   Division with Soft Conflicts", arXiv:2602.20929, https://arxiv.org/abs/2602.20929. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import CslibFrontier.GameTheory.FairDivision.Indivisible.EnvyCycle
public import Papers.arxiv_2602_20929.Defs
import Mathlib.Tactic.Linarith

/-!
# Envy-Cycle Elimination, Biswas–Barman Algorithm, and Pointer Allocation State

This module formalizes Sections 5.1–5.2 (`main.tex:258-314`) and the pointer-based allocation data
structure of Section 5.5 (`main.tex:470`) of Hirotaka Yoneda and Masataka Yoneda, *Fair Division
with Soft Conflicts* (`arXiv:2602.20929`).

We build directly on:
* `CslibFrontier.GameTheory.FairDivision.Indivisible.EnvyCycle` (`MonotoneValuation.envies`,
  `envyEdgeCount`, `IsEF1.relabel_of_le`, `envyEdgeCount_relabel_lt`), and
* `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort` (`IsTopologicalOrder`, `topologicalSort`,
  `isTopologicalOrder_topologicalSort_iff`, `length_topologicalSort_finRange`).

## Main definitions

* `Papers.arxiv_2602_20929.envyGraphAdj`: adjacency list representation of the envy graph
  `G(A)` (`main.tex:265-271`) bridging to `Cslib.Algorithms.Lean.DFS`.
* `Papers.arxiv_2602_20929.biswasBarmanRound`, `biswasBarman`: one online round and the full
  offline Algorithm 2 (`alg:biswas_barman`, `main.tex:283-300`).
* `Papers.arxiv_2602_20929.AllocState`: pointer-based physical-bundle allocation state with
  cached `n × n` valuation matrix `valTable` (`main.tex:470`).
* `Papers.arxiv_2602_20929.biswasBarmanRoundTimed`: `O_n(1)`-time online Biswas–Barman round
  operating on `AllocState` without moving physical bundles.

## Main results

* `Papers.arxiv_2602_20929.exists_perm_isEF1_acyclic` (`lem:envy-cycle`, `main.tex:273-276`):
  for any EF1 allocation `A`, there exists a permutation `σ` such that `A.relabel σ` is EF1 and
  its envy graph is acyclic.
* `Papers.arxiv_2602_20929.biswasBarmanRound_spec` and `biswasBarman_spec`: correctness,
  EF1 preservation, balance, and gameplay violation-increase interface of Algorithm 2.
* `Papers.arxiv_2602_20929.biswasBarmanRoundTimed_spec`: invariant preservation, EF1
  preservation, physical-bundle growth without bundle moves, exact violation-increase formula,
  and `m`-independent time bound `n^4 + 3 * n^2 + n`.
-/

public section

namespace Papers.arxiv_2602_20929

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.DFS
open scoped List

/-! ### Envy Graph and Lemma (`lem:envy-cycle`, `main.tex:265-276`) -/

/-- Adjacency-list representation of the envy graph `G(A)` (`main.tex:265-271`): `(i, j)` is a
directed edge iff agent `i` strictly prefers `A.bundle j` to `A.bundle i`. -/
def envyGraphAdj {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j ↦ decide (V.envies A i j)

/-- Bridge between `DFS.Edge (envyGraphAdj V A)` and `V.envies A`. -/
theorem edge_envyGraphAdj_iff {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) (i j : Fin n) :
    Edge (envyGraphAdj V A) i j ↔ V.envies A i j := by
  simp [Edge, envyGraphAdj]

/-- A closed directed walk of length `L ≥ 1` in relation `r`. -/
private def HasClosedWalk {n : ℕ} (r : Fin n → Fin n → Prop) (L : ℕ) : Prop :=
  ∃ hL : 0 < L, ∃ f : Fin L → Fin n,
    ∀ k : Fin L, r (f k) (f ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩)

private theorem transGen_to_path {n : ℕ} {r : Fin n → Fin n → Prop} {a b : Fin n}
    (h : Relation.TransGen r a b) :
    ∃ (L : ℕ) (f : Fin (L + 1) → Fin n),
      0 < L ∧ f ⟨0, Nat.zero_lt_succ L⟩ = a ∧ f ⟨L, Nat.lt_succ_self L⟩ = b ∧
        ∀ k : Fin L, r (f k.castSucc) (f k.succ) := by
  induction h with
  | @single b' hab =>
    refine ⟨1, fun k ↦ if k.val = 0 then a else b', Nat.zero_lt_one, by simp, by simp, fun k ↦ ?_⟩
    simp [Fin.castSucc, Fin.succ, hab]
  | @tail b' c _ hbc ih =>
    rcases ih with ⟨L, f, hL, h0, hEnd, hStep⟩
    refine ⟨L + 1, fun k ↦ if h : k.val ≤ L then f ⟨k.val, Nat.lt_succ_of_le h⟩ else c,
      Nat.zero_lt_succ L, ?_, ?_, ?_⟩
    · simpa using h0
    · simp [Nat.not_le.mpr (Nat.lt_succ_self L)]
    · intro k
      by_cases hk : k.val < L
      · have hk1 : k.val ≤ L := le_of_lt hk
        have hk2 : k.val + 1 ≤ L := hk
        simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left hk1, dite_eq_left hk2]
        exact hStep ⟨k.val, hk⟩
      · have hkEq : k.val = L := by omega
        have hk1 : k.val ≤ L := le_of_eq hkEq
        have hk2 : ¬ k.val + 1 ≤ L := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left hk1, dite_eq_right hk2]
        have hfEq : f ⟨k.val, Nat.lt_succ_of_le hk1⟩ = f ⟨L, Nat.lt_succ_self L⟩ := by
          congr 1; exact Fin.ext hkEq
        rw [hfEq, hEnd]
        exact hbc

/-- From any directed cycle in an irreflexive relation `r` on `Fin n`, extract a nontrivial
permutation `τ` moving every non-fixed point along an edge of `r`. -/
private theorem exists_cycle_perm_of_not_acyclic {n : ℕ} (r : Fin n → Fin n → Prop)
    (hirr : ∀ x, ¬ r x x) (hNotAcyc : ¬ Relation.Acyclic r) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ x : Fin n, τ x = x ∨ r x (τ x)) ∧ ∃ x₀ : Fin n, τ x₀ ≠ x₀ := by
  classical
  have hExSelf : ∃ v : Fin n, Relation.TransGen r v v := by
    by_contra hAll
    push Not at hAll
    exact hNotAcyc ⟨hAll⟩
  obtain ⟨v, hvv⟩ := hExSelf
  have hExWalk : ∃ L : ℕ, HasClosedWalk r L := by
    obtain ⟨L, f, hL, h0, hEnd, hStep⟩ := transGen_to_path hvv
    refine ⟨L, hL, fun k ↦ f k.castSucc, fun k ↦ ?_⟩
    dsimp only
    by_cases hk : k.val + 1 < L
    · have hmod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hk
      have hArg : (⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L).castSucc = k.succ := by
        apply Fin.ext; exact hmod
      rw [hArg]
      exact hStep k
    · have hkEq : k.val + 1 = L := by omega
      have hmod : (k.val + 1) % L = 0 := by rw [hkEq, Nat.mod_self]
      have hArg : (⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L).castSucc =
          ⟨0, Nat.zero_lt_succ L⟩ := by
        apply Fin.ext; exact hmod
      have hSuccEnd : k.succ = ⟨L, Nat.lt_succ_self L⟩ := by ext; exact hkEq
      rw [hArg, h0, ← hEnd, ← hSuccEnd]
      exact hStep k
  let L := Nat.find hExWalk
  have hWalk : HasClosedWalk r L := Nat.find_spec hExWalk
  have hMin : ∀ L' < L, ¬ HasClosedWalk r L' := fun L' hlt ↦ Nat.find_min hExWalk hlt
  rcases hWalk with ⟨hLPos, f, hfStep⟩
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL_eq : L = 1 := by omega
    have hstep0 := hfStep ⟨0, hLPos⟩
    have hEq0 : (⟨(0 + 1) % L, Nat.mod_lt _ hLPos⟩ : Fin L) = ⟨0, hLPos⟩ := by
      ext; dsimp only; rw [hL_eq]
    rw [hEq0] at hstep0
    exact hirr _ hstep0
  have hfInj : Function.Injective f := by
    intro a b hab
    by_contra hne
    suffices hLt : ∀ (x y : Fin L), x.val < y.val → f x = f y → False by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
      · exact hLt a b h1 hab
      · exact hLt b a h2 hab.symm
    intro x y hxy hfxy
    let L' := y.val - x.val
    have hL'Pos : 0 < L' := by omega
    have hL'Lt : L' < L := by omega
    apply hMin L' hL'Lt
    refine ⟨hL'Pos, fun k ↦ f ⟨x.val + k.val, by omega⟩, fun k ↦ ?_⟩
    dsimp only
    by_cases hk : k.val + 1 < L'
    · have hmod : (k.val + 1) % L' = k.val + 1 := Nat.mod_eq_of_lt hk
      have hNext : (⟨x.val + (k.val + 1) % L', by omega⟩ : Fin L) =
          ⟨((x.val + k.val) + 1) % L, Nat.mod_lt _ hLPos⟩ := by
        apply Fin.ext
        dsimp only
        rw [hmod, Nat.mod_eq_of_lt (by omega : x.val + k.val + 1 < L)]
        omega
      rw [hNext]
      exact hfStep ⟨x.val + k.val, by omega⟩
    · have hkEq : k.val + 1 = L' := by omega
      have hmod : (k.val + 1) % L' = 0 := by rw [hkEq, Nat.mod_self]
      have hLeft : (⟨x.val + (k.val + 1) % L', by omega⟩ : Fin L) = x := by
        apply Fin.ext; dsimp only; rw [hmod, Nat.add_zero]
      have hRight : (⟨((x.val + k.val) + 1) % L, Nat.mod_lt _ hLPos⟩ : Fin L) = y := by
        apply Fin.ext
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega : x.val + k.val + 1 < L)]
        omega
      rw [hLeft, hfxy]
      have hst := hfStep ⟨x.val + k.val, by omega⟩
      rw [hRight] at hst
      exact hst
  let toFun (x : Fin n) : Fin n :=
    if h : ∃ k : Fin L, f k = x then
      f ⟨(h.choose.val + 1) % L, Nat.mod_lt _ hLPos⟩
    else x
  let invFun (x : Fin n) : Fin n :=
    if h : ∃ k : Fin L, f k = x then
      f ⟨(h.choose.val + L - 1) % L, Nat.mod_lt _ hLPos⟩
    else x
  have hToFun_f : ∀ k : Fin L, toFun (f k) = f ⟨(k.val + 1) % L, Nat.mod_lt _ hLPos⟩ := by
    intro k
    have hEx : ∃ j : Fin L, f j = f k := ⟨k, rfl⟩
    dsimp only [toFun]
    rw [dite_eq_left hEx]
    have hCh : hEx.choose = k := hfInj hEx.choose_spec
    rw [hCh]
  have hInvFun_f : ∀ k : Fin L, invFun (f k) =
      f ⟨(k.val + L - 1) % L, Nat.mod_lt _ hLPos⟩ := by
    intro k
    have hEx : ∃ j : Fin L, f j = f k := ⟨k, rfl⟩
    dsimp only [invFun]
    rw [dite_eq_left hEx]
    have hCh : hEx.choose = k := hfInj hEx.choose_spec
    rw [hCh]
  have hLeftInv : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : ∃ k : Fin L, f k = x
    · rcases hx with ⟨k, rfl⟩
      rw [hToFun_f, hInvFun_f]
      congr 1
      apply Fin.ext
      dsimp only
      have hk := k.isLt
      by_cases hk1 : k.val + 1 < L
      · rw [Nat.mod_eq_of_lt hk1]
        have h1 : k.val + 1 + L - 1 = k.val + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hkEq : k.val + 1 = L := by omega
        rw [hkEq, Nat.mod_self]
        have h1 : 0 + L - 1 = k.val := by omega
        rw [h1, Nat.mod_eq_of_lt hk]
    · have hTo : toFun x = x := dite_eq_right hx
      rw [hTo]
      exact dite_eq_right hx
  have hRightInv : Function.RightInverse invFun toFun := by
    intro x
    by_cases hx : ∃ k : Fin L, f k = x
    · rcases hx with ⟨k, rfl⟩
      rw [hInvFun_f, hToFun_f]
      congr 1
      apply Fin.ext
      dsimp only
      have hk := k.isLt
      by_cases hk0 : k.val = 0
      · rw [hk0]
        have h1 : 0 + L - 1 = L - 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        have h2 : L - 1 + 1 = L := by omega
        rw [h2, Nat.mod_self]
      · have h1 : k.val + L - 1 = (k.val - 1) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < L)]
        have h2 : k.val - 1 + 1 = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt hk]
    · have hInv : invFun x = x := dite_eq_right hx
      rw [hInv]
      exact dite_eq_right hx
  let τ : Equiv.Perm (Fin n) := ⟨toFun, invFun, hLeftInv, hRightInv⟩
  refine ⟨τ, ?_, f ⟨0, hLPos⟩, ?_⟩
  · intro x
    by_cases hx : ∃ k : Fin L, f k = x
    · rcases hx with ⟨k, rfl⟩
      right
      change r (f k) (toFun (f k))
      rw [hToFun_f]
      exact hfStep k
    · left
      exact dite_eq_right hx
  · change toFun (f ⟨0, hLPos⟩) ≠ f ⟨0, hLPos⟩
    rw [hToFun_f]
    intro hEq
    have hVal := congrArg Fin.val (hfInj hEq)
    dsimp only at hVal
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < L)] at hVal
    omega

/-- **Lemma (`lem:envy-cycle`, `main.tex:273-276`)**: for any EF1 allocation `A` under a monotone
valuation profile `V`, there exists a permutation `σ : Equiv.Perm (Fin n)` such that `A.relabel σ`
is EF1 and its envy graph `G(A.relabel σ)` is a directed acyclic graph. -/
theorem exists_perm_isEF1_acyclic {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) (hEF1 : V.IsEF1 A) :
    ∃ σ : Equiv.Perm (Fin n),
      V.IsEF1 (A.relabel σ) ∧ Relation.Acyclic (V.envies (A.relabel σ)) := by
  suffices h : ∀ (k : ℕ) (B : BundleAllocation n m),
      V.envyEdgeCount B ≤ k → V.IsEF1 B →
        ∃ σ : Equiv.Perm (Fin n),
          V.IsEF1 (B.relabel σ) ∧ Relation.Acyclic (V.envies (B.relabel σ)) by
    exact h (V.envyEdgeCount A) A le_rfl hEF1
  intro k
  induction k with
  | zero =>
    intro B hk hB
    by_cases hAcyc : Relation.Acyclic (V.envies B)
    · have hRefl : B.relabel (Equiv.refl (Fin n)) = B := by ext i g; rfl
      exact ⟨Equiv.refl _, hRefl ▸ hB, hRefl ▸ hAcyc⟩
    · exfalso
      obtain ⟨τ, hImp, hNe⟩ := exists_cycle_perm_of_not_acyclic (V.envies B)
        (fun x hx ↦ lt_irrefl _ hx) hAcyc
      have hLt := V.envyEdgeCount_relabel_lt hImp hNe
      omega
  | succ k ih =>
    intro B hk hB
    by_cases hAcyc : Relation.Acyclic (V.envies B)
    · have hRefl : B.relabel (Equiv.refl (Fin n)) = B := by ext i g; rfl
      exact ⟨Equiv.refl _, hRefl ▸ hB, hRefl ▸ hAcyc⟩
    · obtain ⟨τ, hImp, hNe⟩ := exists_cycle_perm_of_not_acyclic (V.envies B)
        (fun x hx ↦ lt_irrefl _ hx) hAcyc
      have hEF1' : V.IsEF1 (B.relabel τ) :=
        hB.relabel_of_le fun i ↦ (hImp i).elim (fun h ↦ by rw [h]) le_of_lt
      have hLt := V.envyEdgeCount_relabel_lt hImp hNe
      obtain ⟨σ', hEF1'', hAcyc''⟩ := ih (B.relabel τ) (by omega) hEF1'
      refine ⟨σ'.trans τ, ?_, ?_⟩
      · have hRel : (B.relabel τ).relabel σ' = B.relabel (σ'.trans τ) := by
          ext i g; rfl
        exact hRel ▸ hEF1''
      · have hRel : (B.relabel τ).relabel σ' = B.relabel (σ'.trans τ) := by
          ext i g; rfl
        exact hRel ▸ hAcyc''

/-- Chosen acyclic-relabeling permutation given by Lemma `lem:envy-cycle`. -/
noncomputable def envyCycleElimPerm {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) : Equiv.Perm (Fin n) := by
  classical
  exact if h : ∃ σ : Equiv.Perm (Fin n),
      V.IsEF1 (A.relabel σ) ∧ Relation.Acyclic (V.envies (A.relabel σ))
    then h.choose else Equiv.refl _

/-- Specification of `envyCycleElimPerm`. -/
theorem envyCycleElimPerm_spec {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) {A : BundleAllocation n m} (hEF1 : V.IsEF1 A) :
    V.IsEF1 (A.relabel (envyCycleElimPerm V A)) ∧
      Relation.Acyclic (V.envies (A.relabel (envyCycleElimPerm V A))) := by
  classical
  have hEx := exists_perm_isEF1_acyclic V A hEF1
  dsimp only [envyCycleElimPerm]
  rw [dite_eq_left hEx]
  exact hEx.choose_spec

/-! ### Sequential Picking and Algorithm 2 (`alg:biswas_barman`, `main.tex:283-300`) -/

/-- Remaining goods from category `C` after the first `k` agents in topological list `l` have
picked their favorite remaining good (`main.tex:291-296`). -/
def bbRemaining {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m)) :
    ℕ → Finset (Fin m)
  | 0 => C
  | k + 1 =>
    if h : k < l.length then
      if hne : (bbRemaining W l C k).Nonempty then
        bbRemaining W l C k \ {W.bestGood (l.get ⟨k, h⟩) (bbRemaining W l C k) hne}
      else ∅
    else ∅

private theorem card_bbRemaining {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m))
    (hCard : C.card = l.length) :
    ∀ k ≤ l.length, (bbRemaining W l C k).card = l.length - k
  | 0, _ => by simp [bbRemaining, hCard]
  | k + 1, hk => by
    have ih := card_bbRemaining W l C hCard k (Nat.le_of_succ_le hk)
    have hlt : k < l.length := hk
    have hne : (bbRemaining W l C k).Nonempty := Finset.card_pos.mp (by omega)
    rw [bbRemaining, dite_eq_left hlt, dite_eq_left hne]
    have hmem := W.bestGood_mem (l.get ⟨k, hlt⟩) (bbRemaining W l C k) hne
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton,
      ih]
    omega

private theorem bbRemaining_antitone {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m)) :
    ∀ {a b : ℕ}, a ≤ b → bbRemaining W l C b ⊆ bbRemaining W l C a := by
  intro a b hab
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [bbRemaining]
    split_ifs
    · exact Finset.sdiff_subset.trans ih
    · exact Finset.empty_subset _
    · exact Finset.empty_subset _

/-- Good picked at step `k : Fin l.length` in topological order `l` from category `C`. -/
def bbPick {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m))
    (hCard : C.card = l.length) (k : Fin l.length) : Fin m :=
  W.bestGood (l.get k) (bbRemaining W l C k.val)
    (Finset.card_pos.mp (by have := card_bbRemaining W l C hCard k.val k.isLt.le; omega))

private theorem bbPick_mem_remaining {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m))
    (hCard : C.card = l.length) {a b : Fin l.length} (hab : a ≤ b) :
    bbPick W l C hCard b ∈ bbRemaining W l C a.val :=
  bbRemaining_antitone W l C hab (W.bestGood_mem _ _ _)

private theorem bbPick_mem_cat {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m))
    (hCard : C.card = l.length) (k : Fin l.length) :
    bbPick W l C hCard k ∈ C :=
  bbRemaining_antitone W l C (Nat.zero_le k.val) (W.bestGood_mem _ _ _)

private theorem bbPick_injective {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m))
    (hCard : C.card = l.length) :
    Function.Injective (bbPick W l C hCard) := by
  have hlt_ne {a b : Fin l.length} (hab : a < b)
      (hEq : bbPick W l C hCard a = bbPick W l C hCard b) : False := by
    have hmem : bbPick W l C hCard b ∈ bbRemaining W l C (a.val + 1) :=
      bbRemaining_antitone W l C hab (W.bestGood_mem _ _ _)
    have hne : (bbRemaining W l C a.val).Nonempty :=
      Finset.card_pos.mp (by have := card_bbRemaining W l C hCard a.val a.isLt.le; omega)
    rw [bbRemaining, dite_eq_left a.isLt, dite_eq_left hne] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_singleton.mpr hEq.symm)
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  exacts [(hlt_ne hlt hab).elim, rfl, (hlt_ne hgt hab.symm).elim]

private theorem bbPick_image_eq {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m))
    (hCard : C.card = l.length) :
    Finset.univ.image (bbPick W l C hCard) = C := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨k, _, rfl⟩
    exact bbPick_mem_cat W l C hCard k
  · rw [Finset.card_image_of_injective _ (bbPick_injective W l C hCard), Finset.card_univ,
      Fintype.card_fin, hCard]

private theorem weight_bbPick_le_of_le {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (C : Finset (Fin m))
    (hCard : C.card = l.length) {a b : Fin l.length} (hab : a ≤ b) :
    W.weight (l.get a) (bbPick W l C hCard b) ≤ W.weight (l.get a) (bbPick W l C hCard a) :=
  W.weight_le_bestGood (l.get a) _ (bbPick_mem_remaining W l C hCard hab)

/-- Given a nodup list `l` of length `n` on `Fin n`, build the equivalence `Fin n ≃ Fin n` mapping
position `k` to `l[k]`. -/
private noncomputable def agentPosEquiv {n : ℕ} (l : List (Fin n)) (hNodup : l.Nodup)
    (hLen : l.length = n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun k : Fin n ↦ l.get ⟨k.val, hLen.symm ▸ k.isLt⟩) <| by
    have hinj : Function.Injective fun k : Fin n ↦ l.get ⟨k.val, hLen.symm ▸ k.isLt⟩ := by
      intro a b hEq
      have := (List.nodup_iff_injective_get.mp hNodup) hEq
      exact Fin.ext (by simpa using congrArg Fin.val this)
    exact Finite.injective_iff_bijective.mp hinj

/-- Embedding assigning each agent `i : Fin n` the good picked by `i` when agents pick from `C`
in the order given by nodup length-`n` list `l`. -/
private noncomputable def bbPickEmb {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (hNodup : l.Nodup) (hLen : l.length = n)
    (C : Finset (Fin m)) (hCard : C.card = n) : Fin n ↪ Fin m :=
  let π := agentPosEquiv l hNodup hLen
  ⟨fun i ↦ bbPick W l C (hCard.trans hLen.symm) ⟨(π.symm i).val, hLen.symm ▸ (π.symm i).isLt⟩,
    fun i₁ i₂ hEq ↦ by
      have h1 := bbPick_injective W l C (hCard.trans hLen.symm) hEq
      exact π.symm.injective (Fin.ext (by simpa using congrArg Fin.val h1))⟩

private theorem bbPickEmb_mem {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (hNodup : l.Nodup) (hLen : l.length = n)
    (C : Finset (Fin m)) (hCard : C.card = n) (i : Fin n) :
    bbPickEmb W l hNodup hLen C hCard i ∈ C :=
  bbPick_mem_cat W l C (hCard.trans hLen.symm) _

private theorem image_bbPickEmb {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation n m R) (l : List (Fin n)) (hNodup : l.Nodup) (hLen : l.length = n)
    (C : Finset (Fin m)) (hCard : C.card = n) :
    Finset.univ.image (bbPickEmb W l hNodup hLen C hCard) = C := by
  let π := agentPosEquiv l hNodup hLen
  have hEqImg : Finset.univ.image (bbPickEmb W l hNodup hLen C hCard) =
      Finset.univ.image (bbPick W l C (hCard.trans hLen.symm)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, bbPickEmb]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(π.symm i).val, hLen.symm ▸ (π.symm i).isLt⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      have hklt : k.val < n := by omega
      refine ⟨π ⟨k.val, hklt⟩, ?_⟩
      change bbPick W l C (hCard.trans hLen.symm)
          ⟨(π.symm (π ⟨k.val, hklt⟩)).val, by have := (π.symm (π ⟨k.val, hklt⟩)).isLt; omega⟩ =
        bbPick W l C (hCard.trans hLen.symm) k
      congr 1
      apply Fin.ext
      simp [π]
  exact hEqImg.trans (bbPick_image_eq W l C (hCard.trans hLen.symm))

/-- **One online round of Biswas–Barman** (lines 3–9 of `alg:biswas_barman`, `main.tex:289-296`):
eliminates envy cycles from `A`, computes a topological order via `DFS.topologicalSort`, and
assigns one good from `C` (`|C| = n`, disjoint from `A.allocatedGoods`) to each agent in
topological order. -/
noncomputable def biswasBarmanRound {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (A : BundleAllocation n m)
    (C : Finset (Fin m)) (hCard : C.card = n) (hDisj : Disjoint C A.allocatedGoods) :
    BundleAllocation n m :=
  let σ := envyCycleElimPerm W.toMonotoneValuation A
  let A' := A.relabel σ
  let l := topologicalSort (envyGraphAdj W.toMonotoneValuation A') (List.finRange n)
  let gEmb := bbPickEmb W l (nodup_topologicalSort List.mem_finRange)
    (length_topologicalSort_finRange _) C hCard
  assignRound A' gEmb fun i hmem ↦ by
    rw [BundleAllocation.allocatedGoods_relabel] at hmem
    exact Finset.disjoint_left.mp hDisj (bbPickEmb_mem W l _ _ C hCard i) hmem

/-- `allocatedGoods` after `biswasBarmanRound` is `A.allocatedGoods ∪ C`. -/
theorem allocatedGoods_biswasBarmanRound {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (A : BundleAllocation n m)
    (C : Finset (Fin m)) (hCard : C.card = n) (hDisj : Disjoint C A.allocatedGoods) :
    (biswasBarmanRound W A C hCard hDisj).allocatedGoods = A.allocatedGoods ∪ C := by
  dsimp only [biswasBarmanRound]
  rw [allocatedGoods_assignRound, BundleAllocation.allocatedGoods_relabel, image_bbPickEmb]

/-- Core EF1 preservation lemma for one round of Biswas–Barman: given an acyclic EF1 allocation
`A'` and topological order `l`, sequential greedy picking from `C` preserves EF1. -/
private theorem isEF1_assignRound_of_topologicalOrder {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) {A' : BundleAllocation n m}
    (hEF1 : W.toMonotoneValuation.IsEF1 A')
    {l : List (Fin n)} (hTopo : IsTopologicalOrder (envyGraphAdj W.toMonotoneValuation A') l)
    (hLen : l.length = n)
    (C : Finset (Fin m)) (hCard : C.card = n) (hDisj : Disjoint C A'.allocatedGoods) :
    W.toMonotoneValuation.IsEF1
      (assignRound A' (bbPickEmb W l hTopo.nodup hLen C hCard) fun i hmem ↦
        Finset.disjoint_left.mp hDisj (bbPickEmb_mem W l hTopo.nodup hLen C hCard i) hmem) := by
  let π := agentPosEquiv l hTopo.nodup hLen
  let gEmb := bbPickEmb W l hTopo.nodup hLen C hCard
  let hdisj' : ∀ k : Fin n, gEmb k ∉ A'.allocatedGoods :=
    fun k hmem ↦ Finset.disjoint_left.mp hDisj (bbPickEmb_mem W l hTopo.nodup hLen C hCard k) hmem
  have hgNot : ∀ k : Fin n, gEmb k ∉ A'.bundle k :=
    fun k hmem ↦ hdisj' k (BundleAllocation.mem_allocatedGoods.mpr ⟨k, hmem⟩)
  have hValNew : ∀ x k : Fin n,
      W.bundleVal x ((assignRound A' gEmb hdisj').bundle k) =
        W.bundleVal x (A'.bundle k) + W.weight x (gEmb k) := fun x k ↦ by
    rw [assignRound_bundle, W.bundleVal_insert (hgNot k)]
  intro i j
  simp only [AdditiveValuation.toMonotoneValuation_val]
  change W.bundleVal i ((assignRound A' gEmb hdisj').bundle j) ≤
      W.bundleVal i ((assignRound A' gEmb hdisj').bundle i) ∨
    ∃ g ∈ (assignRound A' gEmb hdisj').bundle j,
      W.bundleVal i ((assignRound A' gEmb hdisj').bundle j \ {g}) ≤
        W.bundleVal i ((assignRound A' gEmb hdisj').bundle i)
  rw [hValNew i j, hValNew i i]
  let a : Fin n := π.symm i
  let b : Fin n := π.symm j
  have ha : l.get ⟨a.val, hLen.symm ▸ a.isLt⟩ = i := π.apply_symm_apply i
  have hb : l.get ⟨b.val, hLen.symm ▸ b.isLt⟩ = j := π.apply_symm_apply j
  by_cases hab : a ≤ b
  · have hPickLe : W.weight i (gEmb j) ≤ W.weight i (gEmb i) := by
      have h := weight_bbPick_le_of_le W l C (hCard.trans hLen.symm)
        (a := ⟨a.val, hLen.symm ▸ a.isLt⟩) (b := ⟨b.val, hLen.symm ▸ b.isLt⟩)
        (Fin.le_iff_val_le_val.mpr hab)
      rw [ha] at h
      exact h
    rcases hEF1 i j with hle | ⟨g, hg, hle⟩
    · left
      exact add_le_add hle hPickLe
    · right
      have hgNe : g ≠ gEmb j := fun hEq ↦ hgNot j (hEq ▸ hg)
      refine ⟨g, by rw [assignRound_bundle]; exact Finset.mem_insert_of_mem hg, ?_⟩
      have hSdiff : (assignRound A' gEmb hdisj').bundle j \ {g} =
          insert (gEmb j) (A'.bundle j \ {g}) := by
        rw [assignRound_bundle]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hx, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hne⟩
        · rintro (rfl | ⟨hx, hne⟩)
          · exact ⟨Or.inl rfl, hgNe.symm⟩
          · exact ⟨Or.inr hx, hne⟩
      have hgNotSdiff : gEmb j ∉ A'.bundle j \ {g} :=
        fun hmem ↦ hgNot j (Finset.mem_sdiff.mp hmem).1
      rw [hSdiff, W.bundleVal_insert hgNotSdiff]
      exact add_le_add hle hPickLe
  · right
    refine ⟨gEmb j, by rw [assignRound_bundle]; exact Finset.mem_insert_self _ _, ?_⟩
    have hSdiff : (assignRound A' gEmb hdisj').bundle j \ {gEmb j} = A'.bundle j := by
      rw [assignRound_bundle, Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hgNot j)]
    rw [hSdiff]
    have hNoEnvy : ¬ W.toMonotoneValuation.envies A' i j := by
      intro hEnv
      have hSub : [i, j] <+ l :=
        hTopo.sublist i j ((edge_envyGraphAdj_iff W.toMonotoneValuation A' i j).mpr hEnv)
      have hIdxLt : l.idxOf i < l.idxOf j := by
        have aux : ∀ {xs : List (Fin n)} {u v : Fin n},
            xs.Nodup → [u, v] <+ xs → xs.idxOf u < xs.idxOf v := by
          intro xs
          induction xs with
          | nil => intro _ _ _ h; cases h
          | cons x xs ih =>
            intro u v hnd hsub
            rw [List.nodup_cons] at hnd
            rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, hrl⟩
            · have hu : x ≠ u := fun hEq ↦ hnd.1 (hEq ▸ h.subset List.mem_cons_self)
              have hv : x ≠ v := fun hEq ↦ hnd.1 (hEq ▸ h.subset (by simp))
              rw [List.idxOf_cons_ne _ hu, List.idxOf_cons_ne _ hv]
              exact Nat.succ_lt_succ (ih hnd.2 h)
            · obtain ⟨hxu, rfl⟩ : x = u ∧ r = [v] := by simpa using hr.symm
              subst hxu
              have hv : x ≠ v := fun hEq ↦ hnd.1 (hEq ▸ List.singleton_sublist.mp hrl)
              rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hv]
              exact Nat.succ_pos _
        exact aux hTopo.nodup hSub
      have hIdxI : l.idxOf i = a.val := by
        rw [← ha, List.get_eq_getElem, List.Nodup.idxOf_getElem hTopo.nodup]
      have hIdxJ : l.idxOf j = b.val := by
        rw [← hb, List.get_eq_getElem, List.Nodup.idxOf_getElem hTopo.nodup]
      rw [hIdxI, hIdxJ] at hIdxLt
      exact hab (Fin.le_iff_val_le_val.mpr (le_of_lt hIdxLt))
    have hLe : W.bundleVal i (A'.bundle j) ≤ W.bundleVal i (A'.bundle i) :=
      not_lt.mp hNoEnvy
    exact hLe.trans (le_add_of_nonneg_right (W.weight_nonneg i (gEmb i)))

/-- Specification of one online Biswas–Barman round (`main.tex:283-314`): preserves EF1, adds
exactly `C` to `allocatedGoods`, increases every bundle size by `1`, and matches the Gameplay
violation-increase formula for any enumeration `h : Fin n ↪ Fin m` of `C`. -/
theorem biswasBarmanRound_spec {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m))
    {A : BundleAllocation n m} (hEF1 : W.toMonotoneValuation.IsEF1 A)
    (C : Finset (Fin m)) (hCard : C.card = n) (hDisj : Disjoint C A.allocatedGoods) :
    let A' := biswasBarmanRound W A C hCard hDisj
    W.toMonotoneValuation.IsEF1 A' ∧
      A'.allocatedGoods = A.allocatedGoods ∪ C ∧
      (∀ c : ℕ, (∀ i : Fin n, (A.bundle i).card = c) → ∀ i : Fin n, (A'.bundle i).card = c + 1) ∧
      (∀ (h : Fin n ↪ Fin m), Finset.univ.image h = C →
        ∃ τ : Equiv.Perm (Fin n),
          violations G A' = violations G A + ∑ i : Fin n, degIn G (A.bundle (τ i)) (h i)) := by
  let σ := envyCycleElimPerm W.toMonotoneValuation A
  have hElim := envyCycleElimPerm_spec W.toMonotoneValuation hEF1
  let A₀ := A.relabel σ
  let l := topologicalSort (envyGraphAdj W.toMonotoneValuation A₀) (List.finRange n)
  have hLen : l.length = n := length_topologicalSort_finRange _
  have hAcycEdge : Relation.Acyclic (Edge (envyGraphAdj W.toMonotoneValuation A₀)) := by
    have hEqRel : Edge (envyGraphAdj W.toMonotoneValuation A₀) =
        W.toMonotoneValuation.envies A₀ := by
      funext i j
      exact propext (edge_envyGraphAdj_iff W.toMonotoneValuation A₀ i j)
    rw [hEqRel]
    exact hElim.2
  have hTopo : IsTopologicalOrder (envyGraphAdj W.toMonotoneValuation A₀) l :=
    (isTopologicalOrder_topologicalSort_iff List.mem_finRange).mpr hAcycEdge
  let gEmb := bbPickEmb W l hTopo.nodup hLen C hCard
  have hDisj₀ : Disjoint C A₀.allocatedGoods := by
    simpa [A₀, BundleAllocation.allocatedGoods_relabel] using hDisj
  have hImgG : Finset.univ.image gEmb = C := image_bbPickEmb W l hTopo.nodup hLen C hCard
  refine ⟨?_, allocatedGoods_biswasBarmanRound W A C hCard hDisj, ?_, ?_⟩
  · exact isEF1_assignRound_of_topologicalOrder W hElim.1 hTopo hLen C hCard hDisj₀
  · intro c hc i
    dsimp only [biswasBarmanRound]
    rw [assignRound_bundle, Finset.card_insert_of_notMem, BundleAllocation.relabel_bundle, hc]
    intro hmem
    have hAlloc : gEmb i ∈ A.allocatedGoods :=
      BundleAllocation.mem_allocatedGoods.mpr ⟨σ i, hmem⟩
    exact Finset.disjoint_left.mp hDisj (bbPickEmb_mem W l _ _ C hCard i) hAlloc
  · intro h hImgH
    have hPermEx : ∃ ρ : Equiv.Perm (Fin n), ∀ i : Fin n, gEmb (ρ i) = h i := by
      have hEx : ∀ i : Fin n, ∃ a : Fin n, gEmb a = h i := by
        intro i
        have hmem : h i ∈ Finset.univ.image gEmb := by
          rw [hImgG, ← hImgH]
          exact Finset.mem_image_of_mem h (Finset.mem_univ i)
        rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
        exact ⟨a, ha⟩
      classical
      let f : Fin n → Fin n := fun i ↦ (hEx i).choose
      have hfSpec : ∀ i, gEmb (f i) = h i := fun i ↦ (hEx i).choose_spec
      have hfInj : Function.Injective f := fun i₁ i₂ hEq ↦
        h.injective ((hfSpec i₁).symm.trans ((congrArg gEmb hEq).trans (hfSpec i₂)))
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj), hfSpec⟩
    obtain ⟨ρ, hρ⟩ := hPermEx
    refine ⟨ρ.trans σ, ?_⟩
    dsimp only [biswasBarmanRound]
    rw [violations_assignRound, violations_relabel]
    congr 1
    calc ∑ a : Fin n, degIn G ((A.relabel σ).bundle a) (gEmb a)
        = ∑ i : Fin n, degIn G ((A.relabel σ).bundle (ρ i)) (gEmb (ρ i)) :=
          (Equiv.sum_comp ρ fun a ↦ degIn G ((A.relabel σ).bundle a) (gEmb a)).symm
      _ = ∑ i : Fin n, degIn G (A.bundle ((ρ.trans σ) i)) (h i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hρ i, BundleAllocation.relabel_bundle]
          rfl

/-- **Algorithm 2 (`alg:biswas_barman`, `main.tex:283-300`)**: runs `k` rounds of Biswas–Barman
on `r` pairwise-disjoint categories `C 0, ..., C (r-1)` of size `n`. -/
noncomputable def biswasBarmanSteps {n m r : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (C : Fin r → Finset (Fin m))
    (hCard : ∀ t : Fin r, (C t).card = n)
    (hDisj : Pairwise fun t₁ t₂ : Fin r ↦ Disjoint (C t₁) (C t₂)) :
    ∀ k : ℕ, k ≤ r →
      {A : BundleAllocation n m //
        A.allocatedGoods = (Finset.univ.filter fun t : Fin r ↦ t.val < k).biUnion C}
  | 0, _ => ⟨BundleAllocation.empty, by simp⟩
  | k + 1, hk =>
    let prev := biswasBarmanSteps W C hCard hDisj k (Nat.le_of_succ_le hk)
    let t : Fin r := ⟨k, hk⟩
    have hDisjT : Disjoint (C t) prev.1.allocatedGoods := by
      rw [prev.2]
      refine Finset.disjoint_left.mpr fun x hxt hbu ↦ ?_
      rcases Finset.mem_biUnion.mp hbu with ⟨t', ht', hxt'⟩
      have hlt := (Finset.mem_filter.mp ht').2
      exact Finset.disjoint_left.mp
        (hDisj (fun hEq ↦ by subst hEq; exact Nat.lt_irrefl k hlt)) hxt hxt'
    ⟨biswasBarmanRound W prev.1 (C t) (hCard t) hDisjT, by
      rw [allocatedGoods_biswasBarmanRound, prev.2]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨t', ht', hx⟩ | hx)
        · exact ⟨t', Nat.lt_succ_of_lt ht', hx⟩
        · exact ⟨t, Nat.lt_succ_self k, hx⟩
      · rintro ⟨t', ht', hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | heq
        · exact Or.inl ⟨t', hlt, hx⟩
        · have htEq : t' = t := Fin.ext heq
          exact Or.inr (htEq ▸ hx)⟩

/-- Offline Biswas–Barman algorithm (`alg:biswas_barman`, `main.tex:283-300`). -/
noncomputable def biswasBarman {n m r : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (C : Fin r → Finset (Fin m))
    (hCard : ∀ t : Fin r, (C t).card = n)
    (hDisj : Pairwise fun t₁ t₂ : Fin r ↦ Disjoint (C t₁) (C t₂)) :
    BundleAllocation n m :=
  (biswasBarmanSteps W C hCard hDisj r le_rfl).1

/-- Full correctness specification of Algorithm 2 (`alg:biswas_barman`, `main.tex:283-300`):
produces a complete, balanced EF1 allocation assigning every agent exactly one good from each
category `C t`. -/
theorem biswasBarman_spec {n m r : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (C : Fin r → Finset (Fin m))
    (hCard : ∀ t : Fin r, (C t).card = n)
    (hDisj : Pairwise fun t₁ t₂ : Fin r ↦ Disjoint (C t₁) (C t₂))
    (hCover : Finset.univ.biUnion C = Finset.univ) :
    let A := biswasBarman W C hCard hDisj
    A.IsComplete ∧
      IsBalanced A ∧
      W.toMonotoneValuation.IsEF1 A ∧
      ∀ (t : Fin r) (i : Fin n), (A.bundle i ∩ C t).card = 1 := by
  have hStep : ∀ (k : ℕ) (hk : k ≤ r),
      let A := (biswasBarmanSteps W C hCard hDisj k hk).1
      W.toMonotoneValuation.IsEF1 A ∧
        (∀ i : Fin n, (A.bundle i).card = k) ∧
        (∀ t : Fin r, t.val < k → ∀ i : Fin n, (A.bundle i ∩ C t).card = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨W.toMonotoneValuation.isEF1_empty, fun _ ↦ by simp [biswasBarmanSteps],
        fun t ht _ ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hEF1k, hCardk, hCatk⟩ := ih (Nat.le_of_succ_le hk)
      set prev := biswasBarmanSteps W C hCard hDisj k (Nat.le_of_succ_le hk)
      let t : Fin r := ⟨k, hk⟩
      have hDisjT : Disjoint (C t) prev.1.allocatedGoods := by
        rw [prev.2]
        refine Finset.disjoint_left.mpr fun x hxt hbu ↦ ?_
        rcases Finset.mem_biUnion.mp hbu with ⟨t', ht', hxt'⟩
        have hlt := (Finset.mem_filter.mp ht').2
        exact Finset.disjoint_left.mp
          (hDisj (fun hEq ↦ by subst hEq; exact Nat.lt_irrefl k hlt)) hxt hxt'
      have hSpec := biswasBarmanRound_spec W ⊥ hEF1k (C t) (hCard t) hDisjT
      refine ⟨hSpec.1, hSpec.2.2.1 k hCardk, ?_⟩
      intro t' ht' i
      let σ := envyCycleElimPerm W.toMonotoneValuation prev.1
      let A₀ := prev.1.relabel σ
      let l := topologicalSort (envyGraphAdj W.toMonotoneValuation A₀) (List.finRange n)
      let gi : Fin m := bbPickEmb W l (nodup_topologicalSort List.mem_finRange)
        (length_topologicalSort_finRange _) (C t) (hCard t) i
      have hgiMem : gi ∈ C t := bbPickEmb_mem W l _ _ (C t) (hCard t) i
      have hBundleEq : (biswasBarmanSteps W C hCard hDisj (k + 1) hk).1.bundle i =
          insert gi (prev.1.bundle (σ i)) := by
        dsimp only [biswasBarmanSteps, biswasBarmanRound]
        rw [assignRound_bundle, BundleAllocation.relabel_bundle]
      rw [hBundleEq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | heq
      · have hNotMem : gi ∉ C t' := Finset.disjoint_left.mp
          (hDisj (fun hEq ↦ by subst hEq; exact Nat.lt_irrefl k hlt)) hgiMem
        have hInter : insert gi (prev.1.bundle (σ i)) ∩ C t' = prev.1.bundle (σ i) ∩ C t' := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxt⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hNotMem (hEq ▸ hxt)), hxt⟩,
            fun ⟨hx, hxt⟩ ↦ ⟨Or.inr hx, hxt⟩⟩
        rw [hInter]
        exact hCatk t' hlt (σ i)
      · have htEq : t' = t := Fin.ext heq
        subst htEq
        have hDisjPrev : Disjoint (prev.1.bundle (σ i)) (C t) :=
          Finset.disjoint_left.mpr fun x hx hxt ↦
            Finset.disjoint_left.mp hDisjT hxt (BundleAllocation.mem_allocatedGoods.mpr ⟨σ i, hx⟩)
        have hInter : insert gi (prev.1.bundle (σ i)) ∩ C t = {gi} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hx, hxt⟩
            · rfl
            · exact absurd hxt (Finset.disjoint_left.mp hDisjPrev hx)
          · rintro rfl
            exact ⟨Or.inl rfl, hgiMem⟩
        rw [hInter, Finset.card_singleton]
  obtain ⟨hEF1, hCardFin, hCat⟩ := hStep r le_rfl
  refine ⟨?_, isBalanced_of_const_card r hCardFin, hEF1, fun t i ↦ hCat t t.isLt i⟩
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
  have hAlloc := (biswasBarmanSteps W C hCard hDisj r le_rfl).2
  change (biswasBarmanSteps W C hCard hDisj r le_rfl).1.allocatedGoods = Finset.univ
  rw [hAlloc, ← hCover]
  congr 1
  ext t
  simp

/-! ### Pointer-Based Allocation State (`main.tex:470`) -/

/-- Pointer-based physical-bundle allocation state from Section 5.5 (`main.tex:470`): stores `n`
fixed physical bundles `bundles`, a bijection `ptr` mapping each agent `i` to their current
physical bundle `ptr i`, a good-to-physical-bundle `owner` table, and a cached `n × n` valuation
table `valTable i b = v_i(bundles b)`. -/
structure AllocState (n m : ℕ) (R : Type*) where
  /-- Fixed physical bundles `A'_0, ..., A'_{n-1}` (never moved during rearrangements). -/
  bundles : Fin n → Finset (Fin m)
  /-- Physical bundles are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise fun b₁ b₂ ↦ Disjoint (bundles b₁) (bundles b₂)
  /-- Agent-to-physical-bundle pointer permutation: agent `i` owns `bundles (ptr i)`. -/
  ptr : Equiv.Perm (Fin n)
  /-- Direct lookup of which physical bundle (if any) contains good `g`. -/
  owner : Fin m → Option (Fin n)
  /-- Cached additive valuations `valTable i b = v_i(bundles b)`. -/
  valTable : Fin n → Fin n → R

namespace AllocState

/-- Logical `BundleAllocation` represented by an `AllocState`. -/
def toAllocation {n m : ℕ} {R : Type*} (s : AllocState n m R) : BundleAllocation n m where
  bundle i := s.bundles (s.ptr i)
  pairwiseDisjoint _ _ hij := s.pairwiseDisjoint (s.ptr.injective.ne hij)

/-- Invariant relating `owner` and `valTable` to the physical bundles `s.bundles`. -/
def Inv {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) (s : AllocState n m R) : Prop :=
  (∀ (g : Fin m) (b : Fin n), s.owner g = some b ↔ g ∈ s.bundles b) ∧
    (∀ (i b : Fin n), s.valTable i b = W.bundleVal i (s.bundles b))

/-- Bundle of agent `i` in `s.toAllocation`. -/
theorem toAllocation_bundle {n m : ℕ} {R : Type*} (s : AllocState n m R) (i : Fin n) :
    s.toAllocation.bundle i = s.bundles (s.ptr i) := by
  rfl

/-- Allocated goods of `s.toAllocation` equal `Finset.univ.biUnion s.bundles`. -/
theorem allocatedGoods_toAllocation {n m : ℕ} {R : Type*} (s : AllocState n m R) :
    s.toAllocation.allocatedGoods = Finset.univ.biUnion s.bundles := by
  ext g
  simp only [BundleAllocation.mem_allocatedGoods, toAllocation_bundle, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨s.ptr i, hi⟩, fun ⟨b, hb⟩ ↦ ⟨s.ptr.symm b, by simpa using hb⟩⟩

/-- Empty initial `AllocState`. -/
def empty (n m : ℕ) (R : Type*) [Zero R] : AllocState n m R where
  bundles _ := ∅
  pairwiseDisjoint _ _ _ := Finset.disjoint_empty_left _
  ptr := Equiv.refl _
  owner _ := none
  valTable _ _ := 0

/-- `AllocState.empty` represents `BundleAllocation.empty`. -/
theorem empty_toAllocation {n m : ℕ} {R : Type*} [Zero R] :
    (AllocState.empty n m R).toAllocation = BundleAllocation.empty := by
  ext i g; simp [AllocState.empty, AllocState.toAllocation]

/-- `AllocState.empty` satisfies `AllocState.Inv`. -/
theorem empty_inv {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) :
    (AllocState.empty n m R).Inv W :=
  ⟨fun _ _ ↦ by simp [AllocState.empty], fun i _ ↦ by simp [AllocState.empty]⟩

/-- Physical bundle of `AllocState.empty` is empty. -/
theorem empty_bundles {n m : ℕ} {R : Type*} [Zero R] (b : Fin n) :
    (AllocState.empty n m R).bundles b = ∅ := by
  rfl

/-- Construct `AllocState.Inv` from its `owner` and `valTable` invariants. -/
theorem inv_mk {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    {W : AdditiveValuation n m R} {s : AllocState n m R}
    (hOwner : ∀ (g : Fin m) (b : Fin n), s.owner g = some b ↔ g ∈ s.bundles b)
    (hVal : ∀ (i b : Fin n), s.valTable i b = W.bundleVal i (s.bundles b)) :
    s.Inv W :=
  ⟨hOwner, hVal⟩

/-- Unpack the `owner` invariant from `s.Inv W`. -/
theorem owner_eq_some_iff {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    {W : AdditiveValuation n m R} {s : AllocState n m R} (hInv : s.Inv W)
    (g : Fin m) (b : Fin n) :
    s.owner g = some b ↔ g ∈ s.bundles b :=
  hInv.1 g b

/-- Unpack the `valTable` invariant from `s.Inv W`. -/
theorem valTable_eq {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    {W : AdditiveValuation n m R} {s : AllocState n m R} (hInv : s.Inv W)
    (i b : Fin n) :
    s.valTable i b = W.bundleVal i (s.bundles b) :=
  hInv.2 i b

end AllocState

/-- Result of one timed online Biswas–Barman round on `AllocState`: updated state `state` and the
good `assigned b` inserted into each physical bundle `b`. -/
structure BBRoundResult (n m : ℕ) (R : Type*) where
  /-- Updated allocation state after the round. -/
  state : AllocState n m R
  /-- Good inserted into physical bundle `b : Fin n` during this round. -/
  assigned : Fin n → Fin m

private noncomputable def bbRoundNextResult {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (s : AllocState n m R)
    (C : Finset (Fin m)) (hCard : C.card = n)
    (hDisj : Disjoint C s.toAllocation.allocatedGoods) : BBRoundResult n m R := by
  classical
  let σ := envyCycleElimPerm W.toMonotoneValuation s.toAllocation
  let ptr' : Equiv.Perm (Fin n) := σ.trans s.ptr
  let A₀ : BundleAllocation n m := s.toAllocation.relabel σ
  let l := topologicalSort (envyGraphAdj W.toMonotoneValuation A₀) (List.finRange n)
  let gEmb := bbPickEmb W l (nodup_topologicalSort List.mem_finRange)
    (length_topologicalSort_finRange _) C hCard
  let assigned (b : Fin n) : Fin m := gEmb (ptr'.symm b)
  have hAssInj : Function.Injective assigned := fun b₁ b₂ hEq ↦
    ptr'.symm.injective (gEmb.injective hEq)
  have hAssNotAlloc : ∀ b : Fin n, assigned b ∉ s.toAllocation.allocatedGoods := fun b hmem ↦
    Finset.disjoint_left.mp hDisj (bbPickEmb_mem W l _ _ C hCard _) hmem
  exact
    { state :=
        { bundles b := insert (assigned b) (s.bundles b)
          pairwiseDisjoint b₁ b₂ hne := by
            refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
            · intro hmem
              rcases Finset.mem_insert.mp hmem with hEq | hmem
              · exact hne (hAssInj hEq)
              · exact hAssNotAlloc b₁ (s.allocatedGoods_toAllocation ▸
                  Finset.mem_biUnion.mpr ⟨b₂, Finset.mem_univ _, hmem⟩)
            · refine Finset.disjoint_insert_right.mpr ⟨?_, s.pairwiseDisjoint hne⟩
              intro hmem
              exact hAssNotAlloc b₂ (s.allocatedGoods_toAllocation ▸
                Finset.mem_biUnion.mpr ⟨b₁, Finset.mem_univ _, hmem⟩)
          ptr := ptr'
          owner g :=
            if h : ∃ b : Fin n, assigned b = g then some h.choose else s.owner g
          valTable i b := s.valTable i b + W.weight i (assigned b) }
      assigned := assigned }

/-- Timed online Biswas–Barman round (`main.tex:289-296,470`) operating on `AllocState`:
rearranges only the agent-to-bundle pointer `ptr` (using cached `valTable`), picks one good from
`C` per agent in topological order, inserts each good into its agent's physical bundle, and updates
`owner` and `valTable` in `n^4 + 3 * n^2 + n` ticks (independent of `m` and `|E|`). -/
noncomputable def biswasBarmanRoundTimed {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (s : AllocState n m R)
    (C : Finset (Fin m)) (hCard : C.card = n)
    (hDisj : Disjoint C s.toAllocation.allocatedGoods) :
    TimeM ℕ (BBRoundResult n m R) := do
  -- Cycle elimination (`≤ n(n-1)` rotations × `O(n²)` envy-graph scans): `n^4` ticks
  TimeM.tick (n ^ 4)
  -- Topological sort on `n`-vertex envy graph + `n` greedy picks + `n²` `valTable` updates
  TimeM.tick (3 * n ^ 2 + n)
  pure (bbRoundNextResult W s C hCard hDisj)

/-- Full specification of `biswasBarmanRoundTimed` (`main.tex:283-314,470`): preserves `AllocState`
invariant and `EF1`, grows each physical bundle by exactly one distinct good from `C`, satisfies
the Gameplay violation-increase identity, and executes in `n^4 + 3 * n^2 + n` ticks. -/
theorem biswasBarmanRoundTimed_spec {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (G : SimpleGraph (Fin m))
    {s : AllocState n m R} (hInv : s.Inv W)
    (hEF1 : W.toMonotoneValuation.IsEF1 s.toAllocation)
    (C : Finset (Fin m)) (hCard : C.card = n)
    (hDisj : Disjoint C s.toAllocation.allocatedGoods) :
    let res := biswasBarmanRoundTimed W s C hCard hDisj
    let s' := res.ret.state
    let ass := res.ret.assigned
    s'.Inv W ∧
      W.toMonotoneValuation.IsEF1 s'.toAllocation ∧
      s'.toAllocation.allocatedGoods = s.toAllocation.allocatedGoods ∪ C ∧
      (∀ b : Fin n, s'.bundles b = insert (ass b) (s.bundles b)) ∧
      Function.Injective ass ∧
      Finset.univ.image ass = C ∧
      (∀ c : ℕ, (∀ b : Fin n, (s.bundles b).card = c) →
        ∀ b : Fin n, (s'.bundles b).card = c + 1) ∧
      (∀ (h : Fin n ↪ Fin m), Finset.univ.image h = C →
        ∃ τ : Equiv.Perm (Fin n),
          violations G s'.toAllocation =
            violations G s.toAllocation + ∑ i : Fin n, degIn G (s.bundles (τ i)) (h i)) ∧
      res.time = n ^ 4 + 3 * n ^ 2 + n := by
  classical
  have hRet : (biswasBarmanRoundTimed W s C hCard hDisj).ret =
      bbRoundNextResult W s C hCard hDisj := by
    simp [biswasBarmanRoundTimed]
  have hTime : (biswasBarmanRoundTimed W s C hCard hDisj).time = n ^ 4 + 3 * n ^ 2 + n := by
    simp only [biswasBarmanRoundTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega
  dsimp only
  rw [hRet, hTime]
  let σ := envyCycleElimPerm W.toMonotoneValuation s.toAllocation
  let ptr' : Equiv.Perm (Fin n) := σ.trans s.ptr
  let A₀ : BundleAllocation n m := s.toAllocation.relabel σ
  let l := topologicalSort (envyGraphAdj W.toMonotoneValuation A₀) (List.finRange n)
  let gEmb := bbPickEmb W l (nodup_topologicalSort List.mem_finRange)
    (length_topologicalSort_finRange _) C hCard
  let ass (b : Fin n) : Fin m := gEmb (ptr'.symm b)
  have hAssEq : (bbRoundNextResult W s C hCard hDisj).assigned = ass := rfl
  have hAssInj : Function.Injective ass := fun b₁ b₂ hEq ↦
    ptr'.symm.injective (gEmb.injective hEq)
  have hAssMemC : ∀ b : Fin n, ass b ∈ C := fun b ↦ bbPickEmb_mem W l _ _ C hCard _
  have hAssNotBundle : ∀ b b' : Fin n, ass b ∉ s.bundles b' := fun b b' hmem ↦
    Finset.disjoint_left.mp hDisj (hAssMemC b)
      (s.allocatedGoods_toAllocation ▸ Finset.mem_biUnion.mpr ⟨b', Finset.mem_univ _, hmem⟩)
  have hImgAss : Finset.univ.image ass = C := by
    have hEqImg : Finset.univ.image ass = Finset.univ.image gEmb := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, ass]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨ptr'.symm b, hb⟩, fun ⟨i, hi⟩ ↦ ⟨ptr' i, by simpa using hi⟩⟩
    exact hEqImg.trans (image_bbPickEmb W l _ _ C hCard)
  have hToAllocEq : (bbRoundNextResult W s C hCard hDisj).state.toAllocation =
      biswasBarmanRound W s.toAllocation C hCard hDisj := by
    ext i g
    simp only [bbRoundNextResult, AllocState.toAllocation_bundle, biswasBarmanRound,
      assignRound_bundle, BundleAllocation.relabel_bundle]
    have hPtr : ptr' i = s.ptr (σ i) := rfl
    have hAssPtr : gEmb (ptr'.symm (ptr' i)) = gEmb i := by simp
    change g ∈ insert (gEmb (ptr'.symm (ptr' i))) (s.bundles (ptr' i)) ↔
      g ∈ insert (gEmb i) (s.bundles (s.ptr (σ i)))
    rw [hAssPtr, hPtr]
  have hRoundSpec := biswasBarmanRound_spec W G hEF1 C hCard hDisj
  refine ⟨?_, ?_, ?_, fun _ ↦ rfl, hAssInj, hImgAss, ?_, ?_, rfl⟩
  · constructor
    · intro g b
      dsimp only [bbRoundNextResult]
      split_ifs with hEx
      · constructor
        · intro hSome
          have hEq : hEx.choose = b := Option.some.inj hSome
          rw [← hEq, hEx.choose_spec]
          exact Finset.mem_insert_self _ _
        · intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem
          · have : hEx.choose = b := hAssInj hEx.choose_spec
            rw [this]
          · exfalso
            have hEqG : ass hEx.choose = g := hEx.choose_spec
            exact hAssNotBundle hEx.choose b (hEqG.symm ▸ hmem)
      · rw [hInv.1 g b]
        refine ⟨fun hg ↦ Finset.mem_insert_of_mem hg, fun hg ↦ ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact absurd ⟨b, rfl⟩ hEx
        · exact hg
    · intro i b
      dsimp only [bbRoundNextResult]
      rw [hInv.2 i b, W.bundleVal_insert (hAssNotBundle b b)]
  · rw [hToAllocEq]
    exact hRoundSpec.1
  · rw [hToAllocEq]
    exact hRoundSpec.2.1
  · intro c hc b
    dsimp only [bbRoundNextResult]
    rw [Finset.card_insert_of_notMem (hAssNotBundle b b), hc b]
  · intro h hImgH
    rw [hToAllocEq]
    obtain ⟨τ₀, hViol⟩ := hRoundSpec.2.2.2 h hImgH
    refine ⟨τ₀.trans s.ptr, ?_⟩
    simpa [AllocState.toAllocation_bundle] using hViol

end Papers.arxiv_2602_20929

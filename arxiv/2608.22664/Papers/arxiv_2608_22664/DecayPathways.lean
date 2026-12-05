module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gombojav O Ariunbold, Vaidyanathan
   Sivaraman, "Time-Resolved Edge Flux on the SU(3) Triangle: A Cooperative-Decay Graph
   Framework with Exact Bateman Solutions", arXiv:2608.22664 (v1),
   https://arxiv.org/abs/2608.22664v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Nat.Choose.Central
public import Papers.arxiv_2608_22664.Lattice
public import Papers.arxiv_2608_22664.PathwayEncoding

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Exact Complete Directed Pathway Counts on the SU(3) Occupation Lattice

This module formalizes exact bijective counts of complete directed decay pathways on the
$N$-atom $\mathrm{SU}(3)$ triangular occupation lattice for all three dipole-allowed topologies
(Ladder, $\Lambda$, and Vee), under standard Lean axioms:

1. **Ladder topology (`catalan N`)**:
   explicit bijection `ladderCompletePathEquivDyckWord` between complete Ladder pathways from
   `topState N` to `groundState N` and semilength-`N` Dyck words, together with its step-list
   evaluation `ladderCompletePathEquivDyckWord_apply_toList`, yielding `card_completePaths_ladder`
   (`catalan N`) and `card_completePaths_ladder_centralBinom` (`Nat.centralBinom N / (N + 1)`).
2. **$\Lambda$ topology (`Nat.choose N k` and `2 ^ N`)**:
   exact binomial pathway count `card_completePaths_lambda_darkState` from `topState N` to each
   dark-manifold state `darkState N k hk`, and exact total count `card_completePaths_lambda`
   (`2 ^ N`) over the absorbing dark manifold `{ q : LatticeState N // q.q 0 = 0 }`.
3. **Vee topology (`Nat.choose N a`)**:
   exact reservoir-interleaving pathway count `card_completePaths_vee` from `veeInitialState a`
   `b hab` to `groundState N`.

## Main declarations

- `ladderCompletePathEquivDyckWord`, `ladderCompletePathEquivDyckWord_semilength`,
  `ladderCompletePathEquivDyckWord_apply_toList`, `card_completePaths_ladder`,
  `card_completePaths_ladder_centralBinom`
- `card_completePaths_lambda_darkState`, `card_completePaths_lambda`
- `card_completePaths_vee`

## Source correspondence

- `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex` (`arXiv:2608.22664v1`):
  - Section 3.4 & Table 1:
    `ladderCompletePathEquivDyckWord`, `card_completePaths_ladder`,
    `card_completePaths_ladder_centralBinom`, `card_completePaths_lambda_darkState`,
    `card_completePaths_lambda`, `card_completePaths_vee`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_22664

open Finset Function

public section

/-! ### Section 1: Ladder Pathway Bijection (`C_N`) -/

private def dyckStepEquivBool : DyckStep ≃ Bool where
  toFun | .U => true | .D => false
  invFun | true => .U | false => .D
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

@[simp] private lemma dyckStepEquivBool_U : dyckStepEquivBool .U = true := by rfl
@[simp] private lemma dyckStepEquivBool_D : dyckStepEquivBool .D = false := by rfl
@[simp] private lemma dyckStepEquivBool_symm_true : dyckStepEquivBool.symm true = .U := by rfl
@[simp] private lemma dyckStepEquivBool_symm_false : dyckStepEquivBool.symm false = .D := by rfl

private lemma count_true_map_dyckStepEquivBool (l : List DyckStep) :
    (l.map dyckStepEquivBool).count true = l.count .U := by
  induction l with | nil => rfl | cons s tl ih => cases s <;> simp [ih]

private lemma count_false_map_dyckStepEquivBool (l : List DyckStep) :
    (l.map dyckStepEquivBool).count false = l.count .D := by
  induction l with | nil => rfl | cons s tl ih => cases s <;> simp [ih]

private lemma count_U_map_dyckStepEquivBool_symm (l : List Bool) :
    (l.map dyckStepEquivBool.symm).count .U = l.count true := by
  induction l with | nil => rfl | cons b tl ih => cases b <;> simp [ih]

private lemma count_D_map_dyckStepEquivBool_symm (l : List Bool) :
    (l.map dyckStepEquivBool.symm).count .D = l.count false := by
  induction l with | nil => rfl | cons b tl ih => cases b <;> simp [ih]

private lemma ladder_walk_coords {N : ℕ} {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph .ladder N).AdjHom s t) :
    t.q 0 + (walkToBools .ladder p).count true = s.q 0 ∧
      t.q 1 + (walkToBools .ladder p).count false =
        s.q 1 + (walkToBools .ladder p).count true ∧
      t.q 2 = s.q 2 + (walkToBools .ladder p).count false := by
  induction p using walkRec with
  | hnil _ => simp
  | hcons q e ih =>
    rw [walkToBools_cons, List.count_append, List.count_append]
    obtain ⟨hm, hy⟩ := eq_stepState_of_adj .ladder e.down
    rcases ladder_stepState_q (stepBool .ladder _ _) _ hm with ⟨h0, h1, h2⟩
    rw [hy, h0, h1, h2, stepBool_stepState]
    cases hb : stepBool .ladder _ _ <;>
      · simp only [hb, chanOfBool_ladder_true, chanOfBool_ladder_false] at hm ⊢
        simp at *; omega

private def LadderValid {N : ℕ} (s : LatticeState N) (l : List Bool) : Prop :=
  l.count true ≤ s.q 0 ∧ ∀ i, (l.take i).count false ≤ s.q 1 + (l.take i).count true

private lemma ladderValid_mk {N : ℕ} {s : LatticeState N} {l : List Bool}
    (h1 : l.count true ≤ s.q 0)
    (h2 : ∀ i, (l.take i).count false ≤ s.q 1 + (l.take i).count true) :
    LadderValid s l := ⟨h1, h2⟩

private lemma ladderValid_h1 {N : ℕ} (s : LatticeState N) (b : Bool) (l : List Bool)
    (hP : LadderValid s (b :: l)) : 1 ≤ s.q (chanOfBool .ladder b).1 := by
  cases b with
  | true =>
    have h := hP.1; rw [count_true_cons_true] at h
    simp only [chanOfBool_ladder_true]; omega
  | false =>
    have h := hP.2 1
    rw [List.take_succ_cons, List.take_zero, count_false_cons_false,
      count_true_cons_false, count_true_nil, count_false_nil] at h
    simp only [chanOfBool_ladder_false]; omega

private lemma ladderValid_h2 {N : ℕ} (s : LatticeState N) (b : Bool) (l : List Bool)
    (hm : 1 ≤ s.q (chanOfBool .ladder b).1) (hP : LadderValid s (b :: l)) :
    LadderValid
      (s.stepState (chanOfBool .ladder b).1 (chanOfBool .ladder b).2
        (chanOfBool_ne .ladder b) hm)
      l := by
  rcases ladder_stepState_q b s hm with ⟨h0, h1, _⟩; rw [LadderValid, h0, h1]
  cases b with
  | true =>
    have hp1 := hP.1; rw [count_true_cons_true] at hp1
    refine ⟨by simp only [↓reduceIte]; omega, fun i ↦ ?_⟩
    have hp2 := hP.2 (i + 1)
    rw [List.take_succ_cons, count_false_cons_true, count_true_cons_true] at hp2
    simp only [↓reduceIte]; omega
  | false =>
    have hp1 := hP.1; rw [count_true_cons_false] at hp1
    refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact hp1, fun i ↦ ?_⟩
    have hp2 := hP.2 (i + 1)
    rw [List.take_succ_cons, count_false_cons_false, count_true_cons_false] at hp2
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

private lemma ladderValid_of_walk {N : ℕ} {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph .ladder N).AdjHom s t) :
    LadderValid s (walkToBools .ladder p) := by
  induction p using walkRec with
  | hnil _ => refine ⟨by simp, fun i ↦ by simp⟩
  | @hcons s' x y q e ih =>
    have hc := ladder_walk_coords (@Quiver.Path.cons (LatticeState N)
      ⟨(topologicalDecayDigraph .ladder N).AdjHom⟩ s' x y q e)
    rcases hc with ⟨hc0, hc1, _⟩; refine ⟨by omega, fun i ↦ ?_⟩
    by_cases hi : i ≤ (walkToBools .ladder q).length
    · rw [walkToBools_cons, List.take_append_of_le_length hi]; exact ih.2 i
    · have hlen : (walkToBools .ladder (@Quiver.Path.cons (LatticeState N)
          ⟨(topologicalDecayDigraph .ladder N).AdjHom⟩ s' x y q e)).length ≤ i := by
        rw [walkToBools_cons]; simp; omega
      rw [List.take_of_length_le hlen]; omega

private def ladderWalkToDyck (N : ℕ)
    (p : CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N)) :
    { w : DyckWord // w.semilength = N } :=
  let p' := completePathEquiv .ladder N (LatticeState.topState N) (LatticeState.groundState N) p
  let l := walkToBools .ladder p'
  have hval := ladderValid_of_walk p'; have hc := ladder_walk_coords p'
  have h0 : l.count true = N := by
    have h := hc.1; simp only [LatticeState.groundState_q_zero, LatticeState.topState_q_zero,
      zero_add] at h; exact h
  have h1 : l.count false = l.count true := by
    have h := hc.2.1; simp only [LatticeState.groundState_q_one, LatticeState.topState_q_one,
      zero_add] at h; exact h
  have hcountU : (l.map dyckStepEquivBool.symm).count .U = N :=
    (count_U_map_dyckStepEquivBool_symm l).trans h0
  have hcountD : (l.map dyckStepEquivBool.symm).count .D = N :=
    (count_D_map_dyckStepEquivBool_symm l).trans (h1.trans h0)
  ⟨{ toList := l.map dyckStepEquivBool.symm
     count_U_eq_count_D := hcountU.trans hcountD.symm
     count_D_le_count_U := fun i ↦ by
       rw [← List.map_take, count_D_map_dyckStepEquivBool_symm,
         count_U_map_dyckStepEquivBool_symm]
       have hpre := hval.2 i; simp only [LatticeState.topState_q_one, zero_add] at hpre
       exact hpre }, hcountU⟩

private lemma dyckToLadderWalk_valid (N : ℕ) (w : { w : DyckWord // w.semilength = N }) :
    LadderValid (LatticeState.topState N) (w.1.toList.map dyckStepEquivBool) :=
  ladderValid_mk (by simp [(count_true_map_dyckStepEquivBool w.1.toList).trans w.2])
    (fun i ↦ by
      rw [← List.map_take, count_false_map_dyckStepEquivBool, count_true_map_dyckStepEquivBool]
      simp only [LatticeState.topState_q_one, zero_add]; exact w.1.count_D_le_count_U i)

private lemma dyckToLadderWalk_target (N : ℕ) (w : { w : DyckWord // w.semilength = N }) :
    (boolsToWalk .ladder LadderValid ladderValid_h1 ladderValid_h2
      (LatticeState.topState N) (w.1.toList.map dyckStepEquivBool)
      (dyckToLadderWalk_valid N w)).1 = LatticeState.groundState N := by
  have hU : (w.1.toList.map dyckStepEquivBool).count true = N :=
    (count_true_map_dyckStepEquivBool w.1.toList).trans w.2
  have hD : (w.1.toList.map dyckStepEquivBool).count false = N :=
    (count_false_map_dyckStepEquivBool w.1.toList).trans (w.1.count_U_eq_count_D.symm.trans w.2)
  have hc := ladder_walk_coords (boolsToWalk .ladder LadderValid ladderValid_h1 ladderValid_h2
    (LatticeState.topState N) (w.1.toList.map dyckStepEquivBool) (dyckToLadderWalk_valid N w)).2
  rw [walkToBools_boolsToWalk, hU, hD] at hc
  simp only [LatticeState.topState_q_zero, LatticeState.topState_q_one, zero_add] at hc
  rw [LatticeState.eq_groundState_iff]; exact ⟨by omega, by omega⟩

private def dyckToLadderWalk (N : ℕ) (w : { w : DyckWord // w.semilength = N }) :
    CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N) :=
  castBoolsToWalk .ladder LadderValid ladderValid_h1 ladderValid_h2
    (LatticeState.topState N) (LatticeState.groundState N)
    (w.1.toList.map dyckStepEquivBool) (dyckToLadderWalk_valid N w)
    (dyckToLadderWalk_target N w)

private lemma ladderWalkToDyck_left_inv (N : ℕ)
    (p : CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N)) :
    dyckToLadderWalk N (ladderWalkToDyck N p) = p := by
  dsimp only [dyckToLadderWalk, ladderWalkToDyck]
  exact castBoolsToWalk_eq .ladder LadderValid ladderValid_h1 ladderValid_h2 p _ _ _
    (by simp [Function.comp_def])

private lemma ladderWalkToDyck_right_inv (N : ℕ) (w : { w : DyckWord // w.semilength = N }) :
    ladderWalkToDyck N (dyckToLadderWalk N w) = w := by
  ext i; dsimp only [ladderWalkToDyck, dyckToLadderWalk]
  rw [walkToBools_castBoolsToWalk, List.map_map]; simp [Function.comp_def]

/-- Explicit bijection between complete Ladder decay pathways from `topState N` to
`groundState N` and Dyck words of semilength `N`. -/
def ladderCompletePathEquivDyckWord (N : ℕ) :
    CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N) ≃
      { w : DyckWord // w.semilength = N } where
  toFun := ladderWalkToDyck N
  invFun := dyckToLadderWalk N
  left_inv := ladderWalkToDyck_left_inv N
  right_inv := ladderWalkToDyck_right_inv N

/-- Every Dyck word produced by `ladderCompletePathEquivDyckWord N` has semilength `N`. -/
@[simp] theorem ladderCompletePathEquivDyckWord_semilength (N : ℕ)
    (p : CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N)) :
    (ladderCompletePathEquivDyckWord N p).1.semilength = N :=
  (ladderCompletePathEquivDyckWord N p).2

/-- Explicit step-list evaluation of `ladderCompletePathEquivDyckWord N p` in terms of traversed
arrows. -/
@[simp] theorem ladderCompletePathEquivDyckWord_apply_toList (N : ℕ)
    (p : CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N)) :
    (ladderCompletePathEquivDyckWord N p).1.toList =
      (completePathEquiv .ladder N (LatticeState.topState N)
        (LatticeState.groundState N) p).arrows.map
        fun a ↦ if a.2.1.q 0 < a.1.q 0 then DyckStep.U else DyckStep.D := by
  change (ladderWalkToDyck N p).1.toList = _; dsimp only [ladderWalkToDyck]
  rw [walkToBools_arrows, List.map_map]; refine List.map_congr_left fun a _ ↦ ?_
  by_cases h : a.2.1.q 0 < a.1.q 0 <;> simp [h]

/-- The number of complete directed pathways in the Ladder topology from `topState N` to
`groundState N` equals the `N`-th Catalan number `catalan N`. -/
theorem card_completePaths_ladder (N : ℕ) :
    Fintype.card
      (CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N)) =
      catalan N := by
  rw [Fintype.card_congr (ladderCompletePathEquivDyckWord N),
    DyckWord.card_dyckWord_semilength_eq_catalan N]

/-- The number of complete directed pathways in the Ladder topology equals
`Nat.centralBinom N / (N + 1)`. -/
theorem card_completePaths_ladder_centralBinom (N : ℕ) :
    Fintype.card
      (CompletePath .ladder N (LatticeState.topState N) (LatticeState.groundState N)) =
      Nat.centralBinom N / (N + 1) := by
  rw [card_completePaths_ladder N, catalan_eq_centralBinom_div N]

/-! ### Section 2: Lambda and Vee Pathway Counts (`2^N`, `\binom{N}{k}`, and `\binom{N}{a}`) -/

private def subtypeFinsetCardEquivPowersetCard (N k : ℕ) :
    { s : Finset (Fin N) // s.card = k } ≃
      (Finset.univ.powersetCard k : Finset (Finset (Fin N))) where
  toFun s := ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
  invFun s := ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_subtype_finset_card (N k : ℕ) :
    Fintype.card { s : Finset (Fin N) // s.card = k } = Nat.choose N k := by
  rw [Fintype.card_congr (subtypeFinsetCardEquivPowersetCard N k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

private lemma lambda_walk_coords {N : ℕ} {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph .lambda N).AdjHom s t) :
    t.q 0 + (walkToBools .lambda p).length = s.q 0 ∧
      t.q 1 = s.q 1 + (walkToBools .lambda p).count true ∧
      t.q 2 = s.q 2 + (walkToBools .lambda p).count false := by
  induction p using walkRec with
  | hnil _ => simp
  | hcons q e ih =>
    rw [walkToBools_cons, List.length_append, List.count_append, List.count_append]
    obtain ⟨hm, hy⟩ := eq_stepState_of_adj .lambda e.down
    rcases lambda_stepState_q (stepBool .lambda _ _) _ hm with ⟨h0, h1, h2⟩
    rw [hy, h0, h1, h2, stepBool_stepState]
    cases hb : stepBool .lambda _ _ <;>
      · simp only [hb, chanOfBool_lambda_true, chanOfBool_lambda_false] at hm ⊢
        simp at *; omega

private def LambdaValid {N : ℕ} (s : LatticeState N) (l : List Bool) : Prop :=
  l.length ≤ s.q 0

private lemma lambdaValid_mk {N : ℕ} {s : LatticeState N} {l : List Bool}
    (h : l.length ≤ s.q 0) : LambdaValid s l := h

private lemma lambdaValid_h1 {N : ℕ} (s : LatticeState N) (b : Bool) (l : List Bool)
    (hP : LambdaValid s (b :: l)) : 1 ≤ s.q (chanOfBool .lambda b).1 := by
  have h : l.length + 1 ≤ s.q 0 := hP
  cases b <;> simp only [chanOfBool_lambda_true, chanOfBool_lambda_false] <;> omega

private lemma lambdaValid_h2 {N : ℕ} (s : LatticeState N) (b : Bool) (l : List Bool)
    (hm : 1 ≤ s.q (chanOfBool .lambda b).1) (hP : LambdaValid s (b :: l)) :
    LambdaValid
      (s.stepState (chanOfBool .lambda b).1 (chanOfBool .lambda b).2
        (chanOfBool_ne .lambda b) hm)
      l := by
  have h : l.length + 1 ≤ s.q 0 := hP
  rcases lambda_stepState_q b s hm with ⟨h0, _, _⟩; rw [LambdaValid, h0]; omega

private lemma walkToBools_lambda_length {N : ℕ} {t : LatticeState N} (ht : t.q 0 = 0)
    (p : CompletePath .lambda N (LatticeState.topState N) t) :
    (walkToBools .lambda
      (completePathEquiv .lambda N (LatticeState.topState N) t p)).length = N := by
  have hc := lambda_walk_coords (completePathEquiv .lambda N (LatticeState.topState N) t p)
  simp only [ht, LatticeState.topState_q_zero, zero_add] at hc; exact hc.1

private def lambdaTotalFwd (N : ℕ)
    (x : Σ t : { q : LatticeState N // q.q 0 = 0 },
      CompletePath .lambda N (LatticeState.topState N) t.1) (i : Fin N) : Bool :=
  (walkToBools .lambda (completePathEquiv .lambda N (LatticeState.topState N) x.1.1 x.2))[i.1]'(
    Nat.lt_of_lt_of_eq i.2 (walkToBools_lambda_length x.1.2 x.2).symm)

private lemma lambdaTotalInv_valid (N : ℕ) (f : Fin N → Bool) :
    LambdaValid (LatticeState.topState N) (List.ofFn f) := lambdaValid_mk (by simp)

private lemma lambdaTotalInv_target (N : ℕ) (f : Fin N → Bool) :
    (boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
      (LatticeState.topState N) (List.ofFn f) (lambdaTotalInv_valid N f)).1.q 0 = 0 := by
  have hc := lambda_walk_coords (boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
    (LatticeState.topState N) (List.ofFn f) (lambdaTotalInv_valid N f)).2
  rw [walkToBools_boolsToWalk] at hc
  simp only [List.length_ofFn, LatticeState.topState_q_zero] at hc; omega

private def lambdaTotalInv (N : ℕ) (f : Fin N → Bool) :
    Σ t : { q : LatticeState N // q.q 0 = 0 },
      CompletePath .lambda N (LatticeState.topState N) t.1 :=
  let res := boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
    (LatticeState.topState N) (List.ofFn f) (lambdaTotalInv_valid N f)
  ⟨⟨res.1, lambdaTotalInv_target N f⟩,
   (completePathEquiv .lambda N (LatticeState.topState N) res.1).symm res.2⟩

private lemma walkToBools_lambdaTotalInv (N : ℕ) (f : Fin N → Bool) :
    walkToBools .lambda (completePathEquiv .lambda N (LatticeState.topState N)
      (lambdaTotalInv N f).1.1 (lambdaTotalInv N f).2) = List.ofFn f := by
  let res := boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
    (LatticeState.topState N) (List.ofFn f) (lambdaTotalInv_valid N f)
  change walkToBools .lambda (completePathEquiv .lambda N (LatticeState.topState N) res.1
    ((completePathEquiv .lambda N (LatticeState.topState N) res.1).symm res.2)) = List.ofFn f
  rw [Equiv.apply_symm_apply]
  exact walkToBools_boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
    (LatticeState.topState N) (List.ofFn f) (lambdaTotalInv_valid N f)

private lemma lambdaTotal_sigma_eq (N : ℕ)
    {x y : Σ t : { q : LatticeState N // q.q 0 = 0 },
      CompletePath .lambda N (LatticeState.topState N) t.1}
    (h : walkToBools .lambda (completePathEquiv .lambda N (LatticeState.topState N) x.1.1 x.2) =
         walkToBools .lambda (completePathEquiv .lambda N (LatticeState.topState N) y.1.1 y.2)) :
    x = y := by
  rcases x with ⟨⟨t₁, ht₁⟩, p₁⟩; rcases y with ⟨⟨t₂, ht₂⟩, p₂⟩
  have hsig := sigma_walk_eq (Q := fun q ↦ q.q 0 = 0) (ht₁ := ht₁) (ht₂ := ht₂)
    (walkToBools_inj_aux .lambda (LatticeState.topState N)
      (completePathEquiv .lambda N (LatticeState.topState N) t₁ p₁)
      (completePathEquiv .lambda N (LatticeState.topState N) t₂ p₂) h)
  simpa only [Equiv.symm_apply_apply] using hsig

private def lambdaTotalPathEquivFun (N : ℕ) :
    (Σ t : { q : LatticeState N // q.q 0 = 0 },
      CompletePath .lambda N (LatticeState.topState N) t.1) ≃ (Fin N → Bool) where
  toFun := lambdaTotalFwd N
  invFun := lambdaTotalInv N
  left_inv x := by
    rcases x with ⟨t, p⟩; apply lambdaTotal_sigma_eq N; rw [walkToBools_lambdaTotalInv]
    apply List.ext_getElem
    · simp only [List.length_ofFn]; exact (walkToBools_lambda_length t.2 p).symm
    · intro i hi1 hi2; simp only [List.getElem_ofFn, lambdaTotalFwd]
  right_inv f := by ext i; dsimp only [lambdaTotalFwd]; simp_rw [walkToBools_lambdaTotalInv]; simp

private lemma lambdaDarkInv_valid (N k : ℕ) (s : { s : Finset (Fin N) // s.card = k }) :
    LambdaValid (LatticeState.topState N) (finsetPathInvList s.1) :=
  lambdaValid_mk (by simp [finsetPathInvList_length])

private lemma lambdaDarkInv_target (N k : ℕ) (hk : k ≤ N)
    (s : { s : Finset (Fin N) // s.card = k }) :
    (boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
      (LatticeState.topState N) (finsetPathInvList s.1) (lambdaDarkInv_valid N k s)).1 =
      LatticeState.darkState N k hk := by
  have hc := lambda_walk_coords (boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
    (LatticeState.topState N) (finsetPathInvList s.1) (lambdaDarkInv_valid N k s)).2
  have hct : (finsetPathInvList s.1).count true = k := by simp [s.2]
  have hcf : (finsetPathInvList s.1).count false = N - k := by simp [s.2]
  have hlen : (finsetPathInvList s.1).length = N := finsetPathInvList_length s.1
  rw [walkToBools_boolsToWalk, hct, hcf, hlen] at hc
  simp only [LatticeState.topState_q_zero, LatticeState.topState_q_one,
    LatticeState.topState_q_two, zero_add] at hc
  have hq0 : (boolsToWalk .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
      (LatticeState.topState N) (finsetPathInvList s.1) (lambdaDarkInv_valid N k s)).1.q 0 = 0 :=
    by omega
  ext i; rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact hq0
  · exact hc.2.1
  · exact hc.2.2
  · omega

/-- In the $\Lambda$ topology, the number of complete directed pathways from `topState N` to the
dark-manifold state `darkState N k hk` equals `Nat.choose N k`. -/
theorem card_completePaths_lambda_darkState (N k : ℕ) (hk : k ≤ N) :
    Fintype.card
      (CompletePath .lambda N (LatticeState.topState N) (LatticeState.darkState N k hk)) =
      Nat.choose N k := by
  refine (Fintype.card_congr (finsetPathEquiv .lambda LambdaValid lambdaValid_h1 lambdaValid_h2
    (LatticeState.topState N) (LatticeState.darkState N k hk) k (walkToBools_lambda_length rfl)
    (fun p ↦ by
      have hc := (lambda_walk_coords (completePathEquiv .lambda N
        (LatticeState.topState N) (LatticeState.darkState N k hk) p)).2.1
      simp only [LatticeState.darkState_q_one, LatticeState.topState_q_one, zero_add] at hc
      exact hc.symm)
    (lambdaDarkInv_valid N k) (lambdaDarkInv_target N k hk))).trans
    (card_subtype_finset_card N k)

/-- In the $\Lambda$ topology, the total number of complete directed pathways from `topState N` to
the absorbing dark manifold `{ q : LatticeState N // q.q 0 = 0 }` equals `2 ^ N`. -/
theorem card_completePaths_lambda (N : ℕ) :
    Fintype.card
      (Σ t : { q : LatticeState N // q.q 0 = 0 },
        CompletePath .lambda N (LatticeState.topState N) t.1) =
      2 ^ N := by
  rw [Fintype.card_congr (lambdaTotalPathEquivFun N), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma vee_walk_coords {N : ℕ} {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph .vee N).AdjHom s t) :
    t.q 0 + (walkToBools .vee p).count true = s.q 0 ∧
      t.q 1 + (walkToBools .vee p).count false = s.q 1 ∧
      t.q 2 = s.q 2 + (walkToBools .vee p).count true + (walkToBools .vee p).count false := by
  induction p using walkRec with
  | hnil _ => simp
  | hcons q e ih =>
    rw [walkToBools_cons, List.count_append, List.count_append]
    obtain ⟨hm, hy⟩ := eq_stepState_of_adj .vee e.down
    rcases vee_stepState_q (stepBool .vee _ _) _ hm with ⟨h0, h1, h2⟩
    rw [hy, h0, h1, h2, stepBool_stepState]
    cases hb : stepBool .vee _ _ <;>
      · simp only [hb, chanOfBool_vee_true, chanOfBool_vee_false] at hm ⊢
        simp at *; omega

private def VeeValid {N : ℕ} (s : LatticeState N) (l : List Bool) : Prop :=
  l.count true ≤ s.q 0 ∧ l.count false ≤ s.q 1

private lemma veeValid_mk {N : ℕ} {s : LatticeState N} {l : List Bool}
    (h1 : l.count true ≤ s.q 0) (h2 : l.count false ≤ s.q 1) : VeeValid s l := ⟨h1, h2⟩

private lemma veeValid_h1 {N : ℕ} (s : LatticeState N) (b : Bool) (l : List Bool)
    (hP : VeeValid s (b :: l)) : 1 ≤ s.q (chanOfBool .vee b).1 := by
  cases b with
  | true =>
    have h := hP.1; rw [count_true_cons_true] at h
    simp only [chanOfBool_vee_true]; omega
  | false =>
    have h := hP.2; rw [count_false_cons_false] at h
    simp only [chanOfBool_vee_false]; omega

private lemma veeValid_h2 {N : ℕ} (s : LatticeState N) (b : Bool) (l : List Bool)
    (hm : 1 ≤ s.q (chanOfBool .vee b).1) (hP : VeeValid s (b :: l)) :
    VeeValid
      (s.stepState (chanOfBool .vee b).1 (chanOfBool .vee b).2 (chanOfBool_ne .vee b) hm) l := by
  rcases vee_stepState_q b s hm with ⟨h0, h1, _⟩; rw [VeeValid, h0, h1]
  cases b with
  | true =>
    have hp1 := hP.1; have hp2 := hP.2
    rw [count_true_cons_true] at hp1; rw [count_false_cons_true] at hp2
    exact ⟨by simp only [↓reduceIte]; omega, by simp only [↓reduceIte]; exact hp2⟩
  | false =>
    have hp1 := hP.1; have hp2 := hP.2
    rw [count_true_cons_false] at hp1; rw [count_false_cons_false] at hp2
    exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact hp1,
      by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩

private lemma walkToBools_vee_length {N a b : ℕ} (hab : a + b = N)
    (p : CompletePath .vee N (LatticeState.veeInitialState a b hab) (LatticeState.groundState N)) :
    (walkToBools .vee
      (completePathEquiv .vee N (LatticeState.veeInitialState a b hab)
        (LatticeState.groundState N) p)).length = N := by
  have hc := vee_walk_coords
    (completePathEquiv .vee N (LatticeState.veeInitialState a b hab) (LatticeState.groundState N) p)
  simp only [LatticeState.groundState_q_zero, LatticeState.groundState_q_one,
    LatticeState.veeInitialState_q_zero, LatticeState.veeInitialState_q_one, zero_add] at hc
  have hsum := count_true_add_count_false
    (walkToBools .vee (completePathEquiv .vee N (LatticeState.veeInitialState a b hab)
      (LatticeState.groundState N) p))
  omega

private lemma veePathInv_valid (N a b : ℕ) (hab : a + b = N)
    (s : { s : Finset (Fin N) // s.card = a }) :
    VeeValid (LatticeState.veeInitialState a b hab) (finsetPathInvList s.1) :=
  veeValid_mk (by simp [s.2]) (by simp [s.2]; omega)

private lemma veePathInv_target (N a b : ℕ) (hab : a + b = N)
    (s : { s : Finset (Fin N) // s.card = a }) :
    (boolsToWalk .vee VeeValid veeValid_h1 veeValid_h2
      (LatticeState.veeInitialState a b hab) (finsetPathInvList s.1)
      (veePathInv_valid N a b hab s)).1 = LatticeState.groundState N := by
  have hc := vee_walk_coords (boolsToWalk .vee VeeValid veeValid_h1 veeValid_h2
    (LatticeState.veeInitialState a b hab) (finsetPathInvList s.1)
    (veePathInv_valid N a b hab s)).2
  have hct : (finsetPathInvList s.1).count true = a := by simp [s.2]
  have hcf : (finsetPathInvList s.1).count false = b := by simp [s.2]; omega
  rw [walkToBools_boolsToWalk, hct, hcf] at hc
  simp only [LatticeState.veeInitialState_q_zero, LatticeState.veeInitialState_q_one] at hc
  rw [LatticeState.eq_groundState_iff]; omega

/-- In the Vee topology, the number of complete directed pathways from `veeInitialState a b hab`
to `groundState N` equals `Nat.choose N a`. -/
theorem card_completePaths_vee (N a b : ℕ) (hab : a + b = N) :
    Fintype.card
      (CompletePath .vee N (LatticeState.veeInitialState a b hab) (LatticeState.groundState N)) =
      Nat.choose N a := by
  refine (Fintype.card_congr (finsetPathEquiv .vee VeeValid veeValid_h1 veeValid_h2
    (LatticeState.veeInitialState a b hab) (LatticeState.groundState N) a
    (walkToBools_vee_length hab)
    (fun p ↦ by
      have hc := (vee_walk_coords (completePathEquiv .vee N
        (LatticeState.veeInitialState a b hab) (LatticeState.groundState N) p)).1
      simp only [LatticeState.groundState_q_zero, LatticeState.veeInitialState_q_zero,
        zero_add] at hc; omega)
    (veePathInv_valid N a b hab) (veePathInv_target N a b hab))).trans
    (card_subtype_finset_card N a)

end

end Papers.arxiv_2608_22664

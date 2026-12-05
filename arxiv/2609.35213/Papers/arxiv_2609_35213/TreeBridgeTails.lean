module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2609_35213.Defs
public import Papers.arxiv_2609_35213.TreeBridgeUpperTail

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Lower-Tail Bounds and $\Theta_{\mathbb{P}}(\sqrt{n})$ Tightness for Tree Bridges

This file completes Lemma `lem:treeheight` of Itai Benjamini, *Very sharp distance and range
transitions for random walk bridges on Ramanujan graphs* (`arXiv:2609.35213`), proving the
path-graph sine spectral expansion, the uniform Dyck and tree-bridge lower-tail bounds
(`\label{eq:uniformdycklower}`, `\label{eq:treeheightlower}`), measure-space compatibility between
`WalkOfLength` on `regularTreeGraph D` and `TreeBridgeWalk D n`, and
$H^{\mathbb{T}}_{2n} = \Theta_{\mathbb{P}}(\sqrt{n})$ (`\label{lem:treeheight}`).

## Main declarations

* **Path-graph counting and sine spectral expansion**:
  `card_dyckWord_maxHeight_le_eq_adjMatrix_pow`, `pathGraph_adjMatrix_pow_zero_zero`.
* **Uniform Dyck and tree-bridge lower tails**:
  `dyckProb_maxHeight_le_bound` (`\label{eq:uniformdycklower}`), `treeBridgeHeight_lower_eps`,
  `treeBridgeHeight_lower` (`\label{eq:treeheightlower}`).
* **Measure-space compatibility, tightness, and Lemma `lem:treeheight`**:
  `walkOfLengthRegularTreeEquiv`, `bridgeMaxDist_eq_treeBridgeMaxDist`,
  `uniformWalkMeasure_real_regularTree_eq_treeBridgeProb`, `treeBridgeMaxDist_tight`,
  `treeBridgeMaxDist_isThetaProb`, `lemma_treeheight` (`\label{lem:treeheight}`).

## Source correspondence

Corresponds to `R-bridges.tex` (`arXiv:2609.35213`), Section 4,
Lemma `\label{lem:treeheight}` (`\label{eq:uniformdycklower}`, `\label{eq:treeheightlower}`,
`\label{eq:treeheightupper}`), lines 462--586, proved under standard Lean axioms.

-/

public section

open Filter Finset Matrix MeasureTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Path-Graph Bijection and Sine Spectral Expansion -/

section LowerTail

private lemma dyckHeight_succ_step' {p : DyckWord} {i : ℕ} (hi : i < p.toList.length) :
    (dyckHeight p (i + 1) : ℤ) =
      (dyckHeight p i : ℤ) + if p.toList[i]'hi = DyckStep.U then 1 else -1 := by
  have hpre2 := p.count_D_le_count_U (i + 1)
  have hpre1 := p.count_D_le_count_U i
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append,
    List.count_append] at hpre2
  rw [dyckHeight_def, dyckHeight_def, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.count_append, List.count_append]
  cases hstep : p.toList[i]'hi <;> simp [hstep] at hpre2 ⊢ <;> omega

private lemma pathGraph_adj_getVert {h : ℕ} {u v : Fin (h + 1)}
    (w : (pathGraph (h + 1)).Walk u v) {k : ℕ} (hk : k < w.length) :
    (pathGraph (h + 1)).Adj (w.getVert k) (w.getVert (k + 1)) := by
  induction w generalizing k with
  | nil => simp at hk
  | cons hadj _ ih =>
    cases k with
    | zero => simpa using hadj
    | succ k => exact ih (by simpa using hk)

private lemma dyckHeight_le_of_le {p : DyckWord} {h k : ℕ} (hp : dyckMaxHeight p ≤ h)
    (hk : k ≤ p.toList.length) : dyckHeight p k ≤ h := by
  have h2 := p.two_mul_semilength_eq_length
  exact dyckMaxHeight_le_iff.mp hp ⟨k, by omega⟩

private noncomputable def pathWalkOfDyckAux (h : ℕ) :
    (k : ℕ) → (p : DyckWord) → (hp : dyckMaxHeight p ≤ h) → (hk : k ≤ p.toList.length) →
      (pathGraph (h + 1)).Walk
        ⟨0, Nat.succ_pos h⟩
        ⟨dyckHeight p k, Nat.lt_succ_of_le (dyckHeight_le_of_le hp hk)⟩
  | 0, _, _, _ =>
    (SimpleGraph.Walk.nil :
        (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩).copy
      rfl (Fin.ext (by simp [dyckHeight_def]))
  | k + 1, p, hp, hk => by
    have hk_lt : k < p.toList.length := hk
    have hk_le : k ≤ p.toList.length := Nat.le_of_lt hk_lt
    have hadj :
        (pathGraph (h + 1)).Adj
          ⟨dyckHeight p k, Nat.lt_succ_of_le (dyckHeight_le_of_le hp hk_le)⟩
          ⟨dyckHeight p (k + 1), Nat.lt_succ_of_le (dyckHeight_le_of_le hp hk)⟩ := by
      rw [SimpleGraph.pathGraph_adj]
      have hstep := dyckHeight_succ_step' hk_lt
      dsimp only
      cases hval : p.toList[k]'hk_lt <;> simp [hval] at hstep
      · left; omega
      · right; omega
    exact (pathWalkOfDyckAux h k p hp hk_le).concat hadj

private lemma length_pathWalkOfDyckAux (h k : ℕ) (p : DyckWord)
    (hp : dyckMaxHeight p ≤ h) (hk : k ≤ p.toList.length) :
    (pathWalkOfDyckAux h k p hp hk).length = k := by
  induction k with
  | zero =>
    simp only [pathWalkOfDyckAux, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]
  | succ k ih =>
    simp only [pathWalkOfDyckAux, SimpleGraph.Walk.length_concat]
    rw [ih (Nat.le_of_lt hk)]

private lemma getVert_pathWalkOfDyckAux (h k : ℕ) (p : DyckWord)
    (hp : dyckMaxHeight p ≤ h) (hk : k ≤ p.toList.length) (j : ℕ) (hj : j ≤ k) :
    ((pathWalkOfDyckAux h k p hp hk).getVert j).1 = dyckHeight p j := by
  induction k generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [pathWalkOfDyckAux, dyckHeight_def]
  | succ k ih =>
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · have hlen := length_pathWalkOfDyckAux h (k + 1) p hp hk
      have hv := SimpleGraph.Walk.getVert_length (pathWalkOfDyckAux h (k + 1) p hp hk)
      rw [hlen] at hv
      rw [hv]
    · have hlen_prev := length_pathWalkOfDyckAux h k p hp (Nat.le_of_lt hk)
      simp only [pathWalkOfDyckAux, SimpleGraph.Walk.concat_eq_append,
        SimpleGraph.Walk.getVert_append]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hj_lt' | rfl
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hj_lt'.trans_eq hlen_prev.symm) hnot]
        exact ih (Nat.le_of_lt hk) j hj_lt'.le
      · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd (hlt.trans_eq hlen_prev) (lt_irrefl _)]
        have hsub : j - (pathWalkOfDyckAux h j p hp (Nat.le_of_lt hk)).length = 0 := by
          rw [hlen_prev, Nat.sub_self]
        rw [hsub, SimpleGraph.Walk.getVert_zero]

private def pathWalkSteps {n h : ℕ}
    (w : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩) : List DyckStep :=
  List.ofFn fun i : Fin (2 * n) ↦
    if (w.getVert (i.1 + 1)).1 = (w.getVert i.1).1 + 1 then DyckStep.U else DyckStep.D

private lemma pathWalkSteps_length {n h : ℕ}
    (w : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩) :
    (pathWalkSteps (n := n) w).length = 2 * n := by
  simp [pathWalkSteps]

private lemma pathWalkSteps_prefix_balance {n h : ℕ}
    (w : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩)
    (hw : w.length = 2 * n) :
    ∀ k ≤ 2 * n,
      (((pathWalkSteps (n := n) w).take k).count DyckStep.U : ℤ) -
        (((pathWalkSteps (n := n) w).take k).count DyckStep.D : ℤ) =
        ((w.getVert k).1 : ℤ) := by
  intro k hk
  induction k with
  | zero =>
    rw [List.take_zero, List.count_nil, SimpleGraph.Walk.getVert_zero]
    rfl
  | succ k ih =>
    have hk_lt : k < 2 * n := hk
    have hlen : k < (pathWalkSteps (n := n) w).length := by rw [pathWalkSteps_length]; exact hk_lt
    have htake : (pathWalkSteps (n := n) w).take (k + 1) =
        (pathWalkSteps (n := n) w).take k ++ [(pathWalkSteps (n := n) w)[k]'hlen] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some]
    have hadj := pathGraph_adj_getVert w (by rw [hw]; exact hk_lt)
    rw [SimpleGraph.pathGraph_adj] at hadj
    have hstep_k : (pathWalkSteps (n := n) w)[k]'hlen =
        if (w.getVert (k + 1)).1 = (w.getVert k).1 + 1 then DyckStep.U else DyckStep.D := by
      simp [pathWalkSteps]
    rw [htake, List.count_append, List.count_append, hstep_k]
    have ih' := ih (Nat.le_of_lt hk_lt)
    rcases hadj with hup | hdn
    · have heq : (w.getVert (k + 1)).1 = (w.getVert k).1 + 1 := hup.symm
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd heq hnot]
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, beq_iff_eq, reduceCtorEq,
        ite_true, ite_false]; omega
    · have hne : (w.getVert (k + 1)).1 ≠ (w.getVert k).1 + 1 := by omega
      rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hne]
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, beq_iff_eq, reduceCtorEq,
        ite_true, ite_false]; omega

private lemma pathWalk_toDyck_list_prop {n h : ℕ}
    (w : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩)
    (hw : w.length = 2 * n) :
    (pathWalkSteps (n := n) w).count DyckStep.U = (pathWalkSteps (n := n) w).count DyckStep.D ∧
      ∀ k : ℕ, ((pathWalkSteps (n := n) w).take k).count DyckStep.D ≤
        ((pathWalkSteps (n := n) w).take k).count DyckStep.U := by
  have hprefix := pathWalkSteps_prefix_balance w hw
  have hlen : (pathWalkSteps (n := n) w).length = 2 * n := pathWalkSteps_length w
  have hlast : (w.getVert (2 * n)).1 = 0 := by rw [← hw, SimpleGraph.Walk.getVert_length]
  have hfull := hprefix (2 * n) le_rfl
  rw [hlast, ← hlen, List.take_length] at hfull
  refine ⟨by omega, fun k ↦ ?_⟩
  by_cases hk : k ≤ 2 * n
  · have hp := hprefix k hk; omega
  · rw [List.take_of_length_le (by rw [hlen]; omega)]; omega

private lemma pathWalk_toDyck_prefix_eq {n h : ℕ}
    (w : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩)
    (hw : w.length = 2 * n) :
    let hprop := pathWalk_toDyck_list_prop w hw
    ∀ k ≤ 2 * n, dyckHeight ⟨pathWalkSteps (n := n) w, hprop.1, hprop.2⟩ k =
      (w.getVert k).1 := by
  intro hprop k hk
  have hbal := pathWalkSteps_prefix_balance w hw k hk
  have hpre := hprop.2 k
  rw [dyckHeight_def]
  change ((pathWalkSteps (n := n) w).take k).count DyckStep.U -
      ((pathWalkSteps (n := n) w).take k).count DyckStep.D = (w.getVert k).1
  omega

private noncomputable def dyckMaxHeightLeEquivPathWalk (n h : ℕ) :
    {p : {p : DyckWord // p.semilength = n} // dyckMaxHeight p.1 ≤ h} ≃
      {w : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩ //
        w.length = 2 * n} where
  toFun p :=
    let w0 := pathWalkOfDyckAux h (2 * n) p.1.1 p.2
      (by have h2 := p.1.1.two_mul_semilength_eq_length; have hp := p.1.2; omega)
    ⟨w0.copy rfl (Fin.ext (by
        have hlen : p.1.1.toList.length = 2 * n := by
          have h2 := p.1.1.two_mul_semilength_eq_length; have hp := p.1.2; omega
        simp [dyckHeight_def, List.take_of_length_le hlen.le, p.1.1.count_U_eq_count_D])),
      by rw [SimpleGraph.Walk.length_copy, length_pathWalkOfDyckAux]⟩
  invFun w :=
    have hprop := pathWalk_toDyck_list_prop w.1 w.2
    let p : DyckWord := ⟨pathWalkSteps (n := n) w.1, hprop.1, hprop.2⟩
    have hp_semi : p.semilength = n := by
      have h2 := p.two_mul_semilength_eq_length
      have hl : p.toList.length = 2 * n := pathWalkSteps_length w.1
      change 2 * p.semilength = p.toList.length at h2; omega
    have hpref_eq := pathWalk_toDyck_prefix_eq w.1 w.2
    have hmax : dyckMaxHeight p ≤ h := by
      rw [dyckMaxHeight_le_iff]; intro i
      have hi : i.1 ≤ 2 * n := by
        have hi2 : i.1 < 2 * p.semilength + 1 := i.2; omega
      rw [hpref_eq i.1 hi]
      exact Nat.le_of_lt_succ (w.1.getVert i.1).2
    ⟨⟨p, hp_semi⟩, hmax⟩
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext; apply DyckWord.ext
    have hlen : p.1.1.toList.length = 2 * n := by
      have h2 := p.1.1.two_mul_semilength_eq_length; have hp := p.1.2; omega
    apply List.ext_getElem (by rw [pathWalkSteps_length, hlen])
    intro i hi1 hi2
    simp only [pathWalkSteps, List.getElem_ofFn, SimpleGraph.Walk.getVert_copy]
    rw [getVert_pathWalkOfDyckAux h (2 * n) p.1.1 p.2 (by rw [hlen]) (i + 1) (by omega),
      getVert_pathWalkOfDyckAux h (2 * n) p.1.1 p.2 (by rw [hlen]) i (by omega)]
    have hstep := dyckHeight_succ_step' hi2
    cases hval : p.1.1.toList[i]'hi2 <;> simp [hval] at hstep
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega) hnot]
    · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (by omega)]
  right_inv w := by
    apply Subtype.ext; dsimp only
    have hprop := pathWalk_toDyck_list_prop w.1 w.2
    let p : DyckWord := ⟨pathWalkSteps (n := n) w.1, hprop.1, hprop.2⟩
    have hp_semi : p.semilength = n := by
      have h2 := p.two_mul_semilength_eq_length
      have hl : p.toList.length = 2 * n := pathWalkSteps_length w.1
      change 2 * p.semilength = p.toList.length at h2; omega
    have hpref_eq := pathWalk_toDyck_prefix_eq w.1 w.2
    have hmax : dyckMaxHeight p ≤ h := by
      rw [dyckMaxHeight_le_iff]; intro i
      have hi : i.1 ≤ 2 * n := by
        have hi2 : i.1 < 2 * p.semilength + 1 := i.2; omega
      rw [hpref_eq i.1 hi]
      exact Nat.le_of_lt_succ (w.1.getVert i.1).2
    have hplen : 2 * n ≤ p.toList.length := (pathWalkSteps_length w.1).ge
    have hlen_aux : (pathWalkOfDyckAux h (2 * n) p hmax hplen).length = 2 * n :=
      length_pathWalkOfDyckAux h (2 * n) p hmax hplen
    have hend :
        (⟨dyckHeight p (2 * n), Nat.lt_succ_of_le (dyckHeight_le_of_le hmax hplen)⟩ : Fin (h + 1)) =
          ⟨0, Nat.succ_pos h⟩ := by
      apply Fin.ext; dsimp only
      have hp2 : p.toList.length = 2 * n := pathWalkSteps_length w.1
      simp [dyckHeight_def, List.take_of_length_le hp2.le, p.count_U_eq_count_D]
    change (pathWalkOfDyckAux h (2 * n) p hmax hplen).copy rfl hend = w.1
    refine SimpleGraph.Walk.ext_support ?_
    have hlen_supp :
        ((pathWalkOfDyckAux h (2 * n) p hmax hplen).copy rfl hend).support.length =
          w.1.support.length := by
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support,
        SimpleGraph.Walk.length_copy, hlen_aux, w.2]
    apply List.ext_getElem hlen_supp
    intro k hk1 hk2
    have hk_le : k ≤ 2 * n := by
      have : k < w.1.support.length := hk2
      rw [SimpleGraph.Walk.length_support, w.2] at this; omega
    have hk_len1 : k ≤ ((pathWalkOfDyckAux h (2 * n) p hmax hplen).copy rfl hend).length := by
      rw [SimpleGraph.Walk.length_copy, hlen_aux]; exact hk_le
    have hk_len2 : k ≤ w.1.length := by rw [w.2]; exact hk_le
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ hk_len1,
      ← SimpleGraph.Walk.getVert_eq_support_getElem _ hk_len2]
    simp only [SimpleGraph.Walk.getVert_copy]; ext
    rw [getVert_pathWalkOfDyckAux h (2 * n) p hmax hplen k hk_le]
    exact hpref_eq k hk_le

/-- The number of `DyckWord`s of semilength `n` with `dyckMaxHeight p ≤ h` equals the
`(0, 0)`-entry of the `(2 * n)`-th power of the adjacency matrix of
`SimpleGraph.pathGraph (h + 1)`. -/
theorem card_dyckWord_maxHeight_le_eq_adjMatrix_pow (n h : ℕ) :
    ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
        dyckMaxHeight p.1 ≤ h).card : ℝ) =
      (((SimpleGraph.pathGraph (h + 1)).adjMatrix ℝ) ^ (2 * n))
        ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩ := by
  classical
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  congr 1
  have heq := dyckMaxHeightLeEquivPathWalk n h
  have hsub1 : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
      dyckMaxHeight p.1 ≤ h : Finset _).card =
      Fintype.card {p : {p : DyckWord // p.semilength = n} // dyckMaxHeight p.1 ≤ h} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsub2 :
      Fintype.card {w : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩ //
          w.length = 2 * n} =
        Fintype.card {p : (pathGraph (h + 1)).Walk ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩ |
          p.length = 2 * n} := rfl
  rw [hsub1, Fintype.card_congr heq, hsub2]

private noncomputable def pathSineMatrix (h : ℕ) : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
  Matrix.of fun i j ↦
    Real.sqrt (2 / ((h : ℝ) + 2)) *
      Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2))

private lemma pathSineMatrix_symm (h : ℕ) (i j : Fin (h + 1)) :
    pathSineMatrix h i j = pathSineMatrix h j i := by
  simp only [pathSineMatrix, Matrix.of_apply]; congr 2; ring

private lemma pathGraph_adjMatrix_mulVec_pathSineMatrix (h : ℕ) (j : Fin (h + 1)) :
    ((SimpleGraph.pathGraph (h + 1)).adjMatrix ℝ) *ᵥ (fun i ↦ pathSineMatrix h i j) =
      (2 * Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2))) •
        (fun i ↦ pathSineMatrix h i j) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  let θ : ℝ := Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2)
  let c : ℝ := Real.sqrt (2 / ((h : ℝ) + 2))
  have hsum_adj : ∀ v : Fin (h + 1),
      ((SimpleGraph.pathGraph (h + 1)).adjMatrix ℝ) i v * pathSineMatrix h v j =
        if (SimpleGraph.pathGraph (h + 1)).Adj i v then pathSineMatrix h v j else 0 := fun v ↦ by
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  simp_rw [hsum_adj]
  have hsin_prev : (if _ : 0 < i.1 then c * Real.sin ((i.1 : ℝ) * θ) else 0) =
      c * Real.sin ((i.1 : ℝ) * θ) := by
    by_cases h0 : 0 < i.1
    · rw [dite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot]
    · have hi0 : i.1 = 0 := by omega
      rw [dite_eq_right_iff.mpr fun hpos ↦ absurd hpos h0, hi0]; simp
  have hsin_next : (if _ : i.1 + 1 < h + 1 then c * Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ) else 0) =
      c * Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ) := by
    by_cases hh : i.1 + 1 < h + 1
    · rw [dite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot]
    · have hi_eq : i.1 = h := by have := i.2; omega
      have harg : (((i.1 + 2 : ℕ) : ℝ) * θ) = ((j.1 + 1 : ℕ) : ℝ) * Real.pi := by
        simp only [θ, hi_eq]; push_cast
        have hpos : (h : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hpos]
      rw [dite_eq_right_iff.mpr fun hpos ↦ absurd hpos hh, harg, Real.sin_nat_mul_pi, mul_zero]
  have hsplit : ∑ v : Fin (h + 1),
      (if (SimpleGraph.pathGraph (h + 1)).Adj i v then pathSineMatrix h v j else 0) =
      (if _ : 0 < i.1 then c * Real.sin ((i.1 : ℝ) * θ) else 0) +
        (if _ : i.1 + 1 < h + 1 then c * Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ) else 0) := by
    have hsplit2 : ∑ v : Fin (h + 1),
        (if (SimpleGraph.pathGraph (h + 1)).Adj i v then pathSineMatrix h v j else 0) =
        (∑ v : Fin (h + 1), if v.1 + 1 = i.1 then pathSineMatrix h v j else 0) +
          (∑ v : Fin (h + 1), if i.1 + 1 = v.1 then pathSineMatrix h v j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : (SimpleGraph.pathGraph (h + 1)).Adj i v
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hadj hnot]
        rcases SimpleGraph.pathGraph_adj.mp hadj with h1 | h2
        · have hne : ¬ v.1 + 1 = i.1 := by omega
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hne,
            ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, zero_add]
        · have hne : ¬ i.1 + 1 = v.1 := by omega
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
            ite_eq_right_iff.mpr fun hp ↦ absurd hp hne, add_zero]
      · have h1 : ¬ v.1 + 1 = i.1 := fun hp ↦ hadj (SimpleGraph.pathGraph_adj.mpr (Or.inr hp))
        have h2 : ¬ i.1 + 1 = v.1 := fun hp ↦ hadj (SimpleGraph.pathGraph_adj.mpr (Or.inl hp))
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hadj,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp h1,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp h2, zero_add]
    rw [hsplit2]
    congr 1
    · by_cases h0 : 0 < i.1
      · rw [dite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot]
        have huniq : ∑ v : Fin (h + 1), (if v.1 + 1 = i.1 then pathSineMatrix h v j else 0) =
            pathSineMatrix h ⟨i.1 - 1, by omega⟩ j := by
          rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
          · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by dsimp; omega) hnot]
          · intro v _ hv; rw [ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by dsimp; omega)) hv]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [huniq]
        simp only [pathSineMatrix, Matrix.of_apply, c, θ]
        have hidx : ((i.1 - 1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) := by
          exact_mod_cast (by omega : i.1 - 1 + 1 = i.1)
        rw [hidx]; ring_nf
      · rw [dite_eq_right_iff.mpr fun hpos ↦ absurd hpos h0]
        refine Finset.sum_eq_zero fun v _ ↦ ?_; rw [ite_eq_right_iff.mpr]; omega
    · by_cases hh : i.1 + 1 < h + 1
      · rw [dite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot]
        have huniq : ∑ v : Fin (h + 1), (if i.1 + 1 = v.1 then pathSineMatrix h v j else 0) =
            pathSineMatrix h ⟨i.1 + 1, hh⟩ j := by
          rw [Finset.sum_eq_single ⟨i.1 + 1, hh⟩]
          · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
          · intro v _ hv; rw [ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by dsimp; omega)) hv]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [huniq]
        simp only [pathSineMatrix, Matrix.of_apply, c, θ]
        have hidx : ((i.1 + 1 + 1 : ℕ) : ℝ) = ((i.1 + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : i.1 + 1 + 1 = i.1 + 2)
        rw [hidx]; ring_nf
      · rw [dite_eq_right_iff.mpr fun hpos ↦ absurd hpos hh]
        refine Finset.sum_eq_zero fun v _ ↦ ?_; rw [ite_eq_right_iff.mpr]; have := v.2; omega
  rw [hsplit, hsin_prev, hsin_next]
  have hprod : 2 * Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ =
      Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ - θ) + Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ + θ) :=
    Real.two_mul_sin_mul_cos _ _
  have hm1 : ((i.1 + 1 : ℕ) : ℝ) * θ - θ = (i.1 : ℝ) * θ := by push_cast; ring
  have hp1 : ((i.1 + 1 : ℕ) : ℝ) * θ + θ = ((i.1 + 2 : ℕ) : ℝ) * θ := by push_cast; ring
  rw [hm1, hp1] at hprod
  have hRHS : pathSineMatrix h i j = c * Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) := by
    simp only [pathSineMatrix, Matrix.of_apply, c, θ]; ring_nf
  rw [hRHS]
  have hscale := congrArg (c * ·) hprod
  change c * (2 * Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ) =
      c * (Real.sin ((i.1 : ℝ) * θ) + Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ)) at hscale
  linarith

private lemma sum_Icc_cos_nat_mul_eq {M : ℕ} (hM : 1 ≤ M) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0)
    (hzero : Real.sin ((M : ℝ) * θ - θ / 2) + Real.sin (θ / 2) = 0) :
    ∑ m ∈ Finset.Icc 1 (M - 1), Real.cos ((m : ℝ) * θ) = -(1 : ℝ) := by
  have htel : 2 * Real.sin (θ / 2) * ∑ m ∈ Finset.Icc 1 (M - 1), Real.cos ((m : ℝ) * θ) =
      ∑ m ∈ Finset.Icc 1 (M - 1),
        (Real.sin (((m + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((m : ℝ) * θ - θ / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hps := Real.two_mul_sin_mul_cos (θ / 2) ((m : ℝ) * θ)
    have ha1 : θ / 2 - (m : ℝ) * θ = -((m : ℝ) * θ - θ / 2) := by ring
    have ha2 : θ / 2 + (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
    rw [ha1, ha2, Real.sin_neg] at hps; linarith
  have htelescoped :
      ∑ m ∈ Finset.Icc 1 (M - 1),
          (Real.sin (((m + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((m : ℝ) * θ - θ / 2)) =
        Real.sin ((M : ℝ) * θ - θ / 2) - Real.sin (θ / 2) := by
    have heq : Finset.Icc 1 (M - 1) = Finset.Ico 1 M := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [heq, Finset.sum_Ico_sub (fun m ↦ Real.sin ((m : ℝ) * θ - θ / 2)) hM]
    congr 2; push_cast; ring
  rw [htelescoped] at htel
  have hdiff : Real.sin ((M : ℝ) * θ - θ / 2) - Real.sin (θ / 2) = -2 * Real.sin (θ / 2) := by
    linarith
  rw [hdiff] at htel
  have hmul : 2 * Real.sin (θ / 2) * ∑ m ∈ Finset.Icc 1 (M - 1), Real.cos ((m : ℝ) * θ) =
      2 * Real.sin (θ / 2) * (-(1 : ℝ)) := by
    rw [htel]; ring
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin) hmul

private lemma pathSineMatrix_mul_self (h : ℕ) :
    pathSineMatrix h * pathSineMatrix h = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  let M : ℕ := h + 2
  have hM_pos : (0 : ℝ) < M := by positivity
  have hcos_sum : ∀ r : ℕ, 1 ≤ r → r < 2 * M →
      ∑ j ∈ Finset.Icc 1 (h + 1), Real.cos (Real.pi * (r : ℝ) * (j : ℝ) / (M : ℝ)) =
        if r % 2 = 0 then -1 else 0 := by
    intro r hr1 hrM
    let θ : ℝ := Real.pi * (r : ℝ) / (M : ℝ)
    have hsin_half : Real.sin (θ / 2) ≠ 0 := by
      have hpos : 0 < θ / 2 := by dsimp [θ]; positivity
      have hlt : θ / 2 < Real.pi := by
        dsimp [θ]; rw [div_div, div_lt_iff₀ (by positivity)]
        have hrR : (r : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hrM
        nlinarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    have hMth : (M : ℝ) * θ - θ / 2 = (r : ℝ) * Real.pi - θ / 2 := by
      dsimp [θ]; field_simp [hM_pos.ne']
    have hzero : Real.sin ((M : ℝ) * θ - θ / 2) + Real.sin (θ / 2) =
        if r % 2 = 0 then 0 else 2 * Real.sin (θ / 2) := by
      rw [hMth, show (r : ℝ) * Real.pi - θ / 2 = -(θ / 2) + (r : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_neg]
      rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
      · simp [pow_mul]
      · simp [pow_add, pow_mul]; ring
    have hIcc_eq : Finset.Icc 1 (h + 1) = Finset.Icc 1 (M - 1) := by
      ext m; simp only [Finset.mem_Icc, M]; omega
    by_cases hev : r % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hzero0 : Real.sin ((M : ℝ) * θ - θ / 2) + Real.sin (θ / 2) = 0 := by
        simpa [hev] using hzero
      have hsum := sum_Icc_cos_nat_mul_eq (by omega : 1 ≤ M) hsin_half hzero0
      rw [hIcc_eq]
      have hcongr : ∑ j ∈ Finset.Icc 1 (M - 1),
          Real.cos (Real.pi * (r : ℝ) * (j : ℝ) / (M : ℝ)) =
          ∑ j ∈ Finset.Icc 1 (M - 1), Real.cos ((j : ℝ) * θ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [θ]; congr 1; ring
      rw [hcongr, hsum]
    · simp only [hev, ↓reduceIte]
      have htel : 2 * Real.sin (θ / 2) *
          ∑ j ∈ Finset.Icc 1 (h + 1), Real.cos (Real.pi * (r : ℝ) * (j : ℝ) / (M : ℝ)) = 0 := by
        have hcongr :
            ∑ j ∈ Finset.Icc 1 (h + 1), Real.cos (Real.pi * (r : ℝ) * (j : ℝ) / (M : ℝ)) =
              ∑ j ∈ Finset.Icc 1 (M - 1), Real.cos ((j : ℝ) * θ) := by
          rw [hIcc_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [θ]; congr 1; ring
        rw [hcongr, Finset.mul_sum]
        have htel' : ∑ j ∈ Finset.Icc 1 (M - 1), 2 * Real.sin (θ / 2) * Real.cos ((j : ℝ) * θ) =
            ∑ j ∈ Finset.Ico 1 M,
              (Real.sin (((j + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((j : ℝ) * θ - θ / 2)) := by
          have hIco : Finset.Icc 1 (M - 1) = Finset.Ico 1 M := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIco]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hps := Real.two_mul_sin_mul_cos (θ / 2) ((j : ℝ) * θ)
          have ha1 : θ / 2 - (j : ℝ) * θ = -((j : ℝ) * θ - θ / 2) := by ring
          have ha2 : θ / 2 + (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
          rw [ha1, ha2, Real.sin_neg] at hps; linarith
        rw [htel', Finset.sum_Ico_sub (fun m ↦ Real.sin ((m : ℝ) * θ - θ / 2))
          (by omega : 1 ≤ M)]
        simp only [Nat.cast_one, one_mul, show θ - θ / 2 = θ / 2 by ring]
        rw [hMth, show (r : ℝ) * Real.pi - θ / 2 = -(θ / 2) + (r : ℝ) * Real.pi by ring,
          Real.sin_add_nat_mul_pi, Real.sin_neg]
        rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
        · omega
        · simp [pow_add, pow_mul]
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero two_ne_zero hsin_half) htel
  have hreindex :
      ∑ j : Fin (h + 1), pathSineMatrix h i j * pathSineMatrix h j k =
        (1 / (M : ℝ)) * ∑ j ∈ Finset.Icc 1 (h + 1),
          (Real.cos (Real.pi * (((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) -
            Real.cos (Real.pi * ((i.1 + 1 + (k.1 + 1) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) := by
    have hM_cast : ((h : ℝ) + 2) = (M : ℝ) := by simp [M]
    have hfin_Icc : ∑ j : Fin (h + 1), pathSineMatrix h i j * pathSineMatrix h j k =
        ∑ j ∈ Finset.Icc 1 (h + 1),
          (2 / (M : ℝ)) *
            (Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) *
              Real.sin (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) := by
      have hbij : ∑ j : Fin (h + 1), pathSineMatrix h i j * pathSineMatrix h j k =
          ∑ j ∈ Finset.Icc 1 (h + 1),
            (Real.sqrt (2 / (M : ℝ)) *
              Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) *
            (Real.sqrt (2 / (M : ℝ)) *
              Real.sin (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) := by
        refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
          (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := j.2; omega⟩)
          (fun j₁ _ j₂ _ heq ↦ Fin.ext (by omega))
          (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
            by rw [Finset.mem_Icc] at hj; exact Nat.sub_add_cancel hj.1⟩)
          (fun j _ ↦ ?_)
        simp only [pathSineMatrix, Matrix.of_apply, hM_cast]; congr 2; congr 1; ring
      rw [hbij]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ)) = 2 / (M : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc
        (Real.sqrt (2 / (M : ℝ)) * Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) *
            (Real.sqrt (2 / (M : ℝ)) *
              Real.sin (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)))
          = (Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ))) *
              (Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) *
                Real.sin (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) := by ring
        _ = (2 / (M : ℝ)) * (Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) *
              Real.sin (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) := by rw [hsq]
    rw [hfin_Icc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hps := Real.two_mul_sin_mul_sin
      (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))
      (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))
    have h1 : Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ) -
        Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ) =
        Real.pi * (((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ) := by
      push_cast; ring
    have h2 : Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ) +
        Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ) =
        Real.pi * ((i.1 + 1 + (k.1 + 1) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ) := by
      push_cast; ring
    rw [h1, h2] at hps
    calc
      (2 / (M : ℝ)) * (Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) *
          Real.sin (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)))
          = (2 * Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) *
              Real.sin (Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) / (M : ℝ) := by ring
      _ = (Real.cos (Real.pi * (((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) -
            Real.cos (Real.pi * ((i.1 + 1 + (k.1 + 1) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) /
            (M : ℝ) := by rw [hps]
      _ = (1 / (M : ℝ)) *
            (Real.cos (Real.pi * (((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) -
              Real.cos (Real.pi * ((i.1 + 1 + (k.1 + 1) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ))) := by ring
  rw [hreindex, Finset.sum_sub_distrib]
  have hsum2 :
      ∑ j ∈ Finset.Icc 1 (h + 1),
          Real.cos (Real.pi * ((i.1 + 1 + (k.1 + 1) : ℕ) : ℝ) * (j : ℝ) / (M : ℝ)) =
        if (i.1 + 1 + (k.1 + 1)) % 2 = 0 then -1 else 0 :=
    hcos_sum (i.1 + 1 + (k.1 + 1)) (by omega) (by have := i.2; have := k.2; omega)
  rw [hsum2]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
    have hev : (i.1 + 1 + (i.1 + 1)) % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hev hnot]
    have h0 : ∑ j ∈ Finset.Icc 1 (h + 1),
        Real.cos (Real.pi * (((i.1 + 1 : ℤ) - (i.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) =
        (h : ℝ) + 1 := by
      have hterm : ∀ j ∈ Finset.Icc 1 (h + 1),
          Real.cos (Real.pi * (((i.1 + 1 : ℤ) - (i.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) = 1 :=
        fun _ _ ↦ by simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]; push_cast; ring
    rw [h0]
    have hM_eq : (M : ℝ) = (h : ℝ) + 2 := by simp [M]
    field_simp [hM_pos.ne']; linarith
  · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hik]
    have hne : i.1 ≠ k.1 := fun hval ↦ hik (Fin.ext hval)
    let r : ℕ := if i.1 < k.1 then k.1 - i.1 else i.1 - k.1
    have hr1 : 1 ≤ r := by dsimp [r]; split_ifs <;> omega
    have hrM : r < 2 * M := by dsimp [r]; have := i.2; have := k.2; split_ifs <;> omega
    have hcos_abs :
        ∑ j ∈ Finset.Icc 1 (h + 1),
            Real.cos (Real.pi * (((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) =
          ∑ j ∈ Finset.Icc 1 (h + 1), Real.cos (Real.pi * (r : ℝ) * (j : ℝ) / (M : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hlt : i.1 < k.1
      · have hr_eq : (r : ℝ) = -(((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) := by
          dsimp [r]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot, Nat.cast_sub hlt.le]
          push_cast; ring
        rw [hr_eq,
          show Real.pi * -(((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ) =
            -(Real.pi * (((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) by ring,
          Real.cos_neg]
      · have hr_eq : (r : ℝ) = (((i.1 + 1 : ℤ) - (k.1 + 1 : ℤ) : ℤ) : ℝ) := by
          dsimp [r]; rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hlt,
            Nat.cast_sub (by omega : k.1 ≤ i.1)]
          push_cast; ring
        rw [hr_eq]
    rw [hcos_abs, hcos_sum r hr1 hrM]
    have hpar : r % 2 = 0 ↔ (i.1 + 1 + (k.1 + 1)) % 2 = 0 := by
      dsimp [r]; split_ifs <;> omega
    by_cases hr2 : r % 2 = 0
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hr2 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (hpar.mp hr2) hn]; ring
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hr2,
        ite_eq_right_iff.mpr fun hp ↦ absurd (hpar.mpr hp) hr2]; ring

/-- Sine spectral formula for the `(0, 0)`-entry of the `(2 * n)`-th power of the adjacency matrix
of `SimpleGraph.pathGraph (h + 1)`. -/
theorem pathGraph_adjMatrix_pow_zero_zero (n h : ℕ) :
    (((SimpleGraph.pathGraph (h + 1)).adjMatrix ℝ) ^ (2 * n))
        ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩ =
      (4 : ℝ) ^ n * (2 / ((h : ℝ) + 2)) *
        ∑ j ∈ Finset.Icc 1 (h + 1),
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) := by
  let A := (SimpleGraph.pathGraph (h + 1)).adjMatrix ℝ
  let S := pathSineMatrix h
  let lam : Fin (h + 1) → ℝ := fun j ↦
    2 * Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2))
  have hS : S * S = 1 := pathSineMatrix_mul_self h
  have hAS : A * S = S * Matrix.diagonal lam := by
    ext i j
    have hcol := congrFun (pathGraph_adjMatrix_mulVec_pathSineMatrix h j) i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
    change (∑ x : Fin (h + 1), A i x * S x j) = S i j * lam j
    have hcol' : (∑ x : Fin (h + 1), A i x * S x j) = lam j * S i j := hcol
    linarith [hcol']
  have hA_eq : A = S * Matrix.diagonal lam * S := by
    calc
      A = A * (S * S) := by rw [hS, Matrix.mul_one]
      _ = (A * S) * S := (Matrix.mul_assoc A S S).symm
      _ = S * Matrix.diagonal lam * S := by rw [hAS]
  have hpow : ∀ m : ℕ, A ^ m = S * (Matrix.diagonal lam) ^ m * S := by
    intro m; induction m with
    | zero => simpa [Matrix.mul_one] using hS.symm
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, hA_eq]
      calc
        S * Matrix.diagonal lam ^ m * S * (S * Matrix.diagonal lam * S)
            = S * Matrix.diagonal lam ^ m * (S * S) * Matrix.diagonal lam * S := by
              simp only [Matrix.mul_assoc]
        _ = S * (Matrix.diagonal lam ^ m * Matrix.diagonal lam) * S := by
              rw [hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h00 := congrArg (fun M : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ ↦
      M ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩) (hpow (2 * n))
  rw [Matrix.diagonal_pow, Matrix.mul_assoc, Matrix.mul_apply] at h00
  simp only [Matrix.diagonal_mul] at h00
  have hsum :
      ∑ j : Fin (h + 1),
          S ⟨0, Nat.succ_pos h⟩ j * ((lam ^ (2 * n)) j * S j ⟨0, Nat.succ_pos h⟩) =
        (4 : ℝ) ^ n * (2 / ((h : ℝ) + 2)) *
          ∑ j ∈ Finset.Icc 1 (h + 1),
            Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
              Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) := by
    have hbij :
        ∑ j : Fin (h + 1),
            S ⟨0, Nat.succ_pos h⟩ j * ((lam ^ (2 * n)) j * S j ⟨0, Nat.succ_pos h⟩) =
          ∑ j ∈ Finset.Icc 1 (h + 1),
            (2 / ((h : ℝ) + 2)) * (2 : ℝ) ^ (2 * n) *
              (Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
                Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n)) := by
      refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := j.2; omega⟩)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
          by rw [Finset.mem_Icc] at hj; exact Nat.sub_add_cancel hj.1⟩)
        (fun j _ ↦ ?_)
      have hS0 : S ⟨0, Nat.succ_pos h⟩ j =
          Real.sqrt (2 / ((h : ℝ) + 2)) *
            Real.sin (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2)) := by
        simp [S, pathSineMatrix]
      have hSj0 : S j ⟨0, Nat.succ_pos h⟩ = S ⟨0, Nat.succ_pos h⟩ j :=
        pathSineMatrix_symm h j ⟨0, Nat.succ_pos h⟩
      rw [hSj0, hS0]; simp only [Pi.pow_apply, lam]
      rw [mul_pow, show (Real.sqrt (2 / ((h : ℝ) + 2)) *
          Real.sin (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2))) *
          (_ * (Real.sqrt (2 / ((h : ℝ) + 2)) *
          Real.sin (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2)))) =
          (Real.sqrt (2 / ((h : ℝ) + 2)) * Real.sqrt (2 / ((h : ℝ) + 2))) *
            (2 : ℝ) ^ (2 * n) *
            (Real.sin (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2)) ^ 2 *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((h : ℝ) + 2)) ^ (2 * n)) by ring,
        Real.mul_self_sqrt (by positivity)]
    rw [hbij, ← Finset.mul_sum, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by
      rw [pow_mul]; norm_num]
    ring
  exact h00.trans hsum

/-! ### 2. Uniform Dyck and Tree-Bridge Lower-Tail Bounds (`eq:uniformdycklower`,
`eq:treeheightlower`) -/

private lemma cos_le_exp_neg_sq {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    0 ≤ Real.cos x ∧ Real.cos x ≤ Real.exp (-(2 / Real.pi ^ 2) * x ^ 2) := by
  have hnn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi⟩
  have hsin : (1 / Real.pi) * x ≤ Real.sin (x / 2) := by
    have h := Real.mul_le_sin (by positivity) (by linarith : x / 2 ≤ Real.pi / 2)
    have hpi : 2 / Real.pi * (x / 2) = 1 / Real.pi * x := by field_simp [Real.pi_pos.ne']
    linarith
  have hsin_sq : ((1 / Real.pi) * x) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hcos_eq : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hc; linarith
  have hexp := Real.add_one_le_exp (-(2 / Real.pi ^ 2) * x ^ 2)
  have hpi_sq : ((1 / Real.pi) * x) ^ 2 = x ^ 2 / Real.pi ^ 2 := by ring
  have h1 : Real.cos x ≤ 1 - (2 / Real.pi ^ 2) * x ^ 2 := by
    rw [hcos_eq]; rw [hpi_sq] at hsin_sq
    linarith [show (2 / Real.pi ^ 2) * x ^ 2 = 2 * (x ^ 2 / Real.pi ^ 2) by ring]
  exact ⟨hnn, by linarith⟩

private lemma nat_sq_le_four_mul_two_pow {j : ℕ} (hj : 1 ≤ j) :
    j ^ 2 ≤ 4 * 2 ^ (j - 1) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hk := ih (Nat.succ_pos k)
      rcases k with _ | k
      · norm_num
      · rcases k with _ | k
        · norm_num
        · have hstep : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by nlinarith
          have hpow : 2 ^ (k + 4 - 1) = 2 * 2 ^ (k + 3 - 1) := by
            rw [show k + 4 - 1 = (k + 3 - 1) + 1 by omega, pow_succ']
          nlinarith

private lemma sum_nat_sq_exp_neg_mul_le {α : ℝ} (hα : 1 ≤ α) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ 2 * Real.exp (-α * (j : ℝ) ^ 2) ≤
      12 * Real.exp (-α) := by
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hterm : ∀ j ∈ Finset.Icc 1 M,
      (j : ℝ) ^ 2 * Real.exp (-α * (j : ℝ) ^ 2) ≤
        Real.exp (-α) * (4 : ℝ) * (1 / 4 : ℝ) ^ (j - 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hdiff : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    have h3 : 3 * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 - 1 := by
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · norm_num
      · have hjR2 : (2 : ℝ) ≤ j := Nat.cast_le.mpr hj2; nlinarith
    have hsq_exp : -α * (j : ℝ) ^ 2 ≤ -α + -(3 * ((j - 1 : ℕ) : ℝ)) := by
      rw [hdiff]; nlinarith
    have hj2 : (j : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ (j - 1) := by
      exact_mod_cast nat_sq_le_four_mul_two_pow hj1
    have hexp_3 : Real.exp (-(3 * ((j - 1 : ℕ) : ℝ))) ≤ (1 / 8 : ℝ) ^ (j - 1) := by
      rw [show -(3 * ((j - 1 : ℕ) : ℝ)) = ((j - 1 : ℕ) : ℝ) * (-3 : ℝ) by ring,
        Real.exp_nat_mul, show (-3 : ℝ) = (3 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
      calc
        ((Real.exp (-1 : ℝ)) ^ 3) ^ (j - 1) ≤ ((1 / 2 : ℝ) ^ 3) ^ (j - 1) :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg1 3) _
        _ = (1 / 8 : ℝ) ^ (j - 1) := by norm_num
    have hexp_le := (Real.exp_le_exp.mpr hsq_exp).trans_eq (Real.exp_add _ _)
    calc
      (j : ℝ) ^ 2 * Real.exp (-α * (j : ℝ) ^ 2)
          ≤ (4 * (2 : ℝ) ^ (j - 1)) * (Real.exp (-α) * Real.exp (-(3 * ((j - 1 : ℕ) : ℝ)))) :=
            mul_le_mul hj2 hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ (4 * (2 : ℝ) ^ (j - 1)) * (Real.exp (-α) * (1 / 8 : ℝ) ^ (j - 1)) := by gcongr
      _ = Real.exp (-α) * 4 * ((2 : ℝ) * (1 / 8 : ℝ)) ^ (j - 1) := by rw [mul_pow]; ring
      _ = Real.exp (-α) * 4 * (1 / 4 : ℝ) ^ (j - 1) := by norm_num
  calc
    ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ 2 * Real.exp (-α * (j : ℝ) ^ 2)
        ≤ ∑ j ∈ Finset.Icc 1 M, Real.exp (-α) * 4 * (1 / 4 : ℝ) ^ (j - 1) :=
          Finset.sum_le_sum hterm
    _ = 4 * Real.exp (-α) * ∑ j ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ (j - 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 4 * Real.exp (-α) * ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ k := by
          gcongr
          have hbij : ∑ j ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ (j - 1) =
              ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ k :=
            Finset.sum_bij (fun j _ ↦ j - 1)
              (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
              (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
              (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by
                rw [Finset.mem_range] at hk; omega⟩, by simp⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]
    _ ≤ 4 * Real.exp (-α) * (4 / 3 : ℝ) := by
          gcongr
          have hgeom : (1 - (1 / 4 : ℝ)) * ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ k =
              1 - (1 / 4 : ℝ) ^ M := by
            rw [Finset.mul_sum]
            have hstep : ∀ k ∈ Finset.range M, (1 - (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k =
                -((1 / 4 : ℝ) ^ (k + 1) - (1 / 4 : ℝ) ^ k) := fun k _ ↦ by rw [pow_succ]; ring
            rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib,
              Finset.sum_range_sub (fun k ↦ (1 / 4 : ℝ) ^ k) M]
            simp
          have hpow0 : 0 ≤ (1 / 4 : ℝ) ^ M := by positivity
          linarith
    _ ≤ 12 * Real.exp (-α) := by nlinarith [Real.exp_pos (-α)]

/-- Uniform Dyck lower-tail bound (`\label{eq:uniformdycklower}`): when $h + 2 \le \sqrt{n}$,
$\mathsf{D}_n(M \le h) \le 2100 \left(\frac{\sqrt{n}}{h + 2}\right)^3
\exp\!\left(-\frac{4 n}{(h + 2)^2}\right)$. -/
theorem dyckProb_maxHeight_le_bound {n h : ℕ} (hn : 1 ≤ n)
    (hh : ((h : ℝ) + 2) ≤ Real.sqrt (n : ℝ)) :
    dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h) ≤
      2100 * (Real.sqrt (n : ℝ) / ((h : ℝ) + 2)) ^ 3 *
        Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (h : ℝ) + 2 := by positivity
  let K : ℕ := (h + 2) / 2
  have hdyck_eq :
      dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h) =
        (((SimpleGraph.pathGraph (h + 1)).adjMatrix ℝ) ^ (2 * n))
          ⟨0, Nat.succ_pos h⟩ ⟨0, Nat.succ_pos h⟩ / (catalan n : ℝ) := by
    rw [dyckProb_eq_card_filter_div, card_dyckWord_maxHeight_le_eq_adjMatrix_pow]
  rw [hdyck_eq, pathGraph_adjMatrix_pow_zero_zero]
  have hpair :
      ∑ j ∈ Finset.Icc 1 (h + 1),
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) ≤
        2 * ∑ j ∈ Finset.Icc 1 K,
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) := by
    have hsplit : ∑ j ∈ Finset.Icc 1 (h + 1),
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) =
        (∑ j ∈ Finset.Icc 1 K,
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n)) +
        (∑ j ∈ Finset.Icc (K + 1) (h + 1),
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n)) := by
      have hIcc : Finset.Icc 1 (h + 1) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (h + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hIcc, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc] at hj1 hj2; omega)]
    have hrev_le :
        ∑ j ∈ Finset.Icc (K + 1) (h + 1),
            Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
              Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) ≤
          ∑ j ∈ Finset.Icc 1 K,
            Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
              Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) := by
      have hbij :
          ∑ j ∈ Finset.Icc (K + 1) (h + 1),
              Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
                Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) =
            ∑ i ∈ Finset.Icc 1 (h + 1 - K),
              Real.sin (Real.pi * (i : ℝ) / ((h : ℝ) + 2)) ^ 2 *
                Real.cos (Real.pi * (i : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) := by
        refine Finset.sum_bij (fun j _ ↦ h + 2 - j)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun i hi ↦ ⟨h + 2 - i, by rw [Finset.mem_Icc] at hi ⊢; omega, by
            rw [Finset.mem_Icc] at hi; omega⟩)
          (fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            have hjR : ((h + 2 - j : ℕ) : ℝ) = (h : ℝ) + 2 - (j : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have harg : Real.pi * ((h : ℝ) + 2 - (j : ℝ)) / ((h : ℝ) + 2) =
                Real.pi - Real.pi * (j : ℝ) / ((h : ℝ) + 2) := by
              field_simp [hM_pos.ne']
            rw [hjR, harg, Real.sin_pi_sub, Real.cos_pi_sub, neg_pow,
              Even.neg_one_pow (even_two_mul n), one_mul])
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i _ _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul n) _))
    linarith
  have hterm_le : ∀ j ∈ Finset.Icc 1 K,
      Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
          Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) ≤
        (Real.pi / ((h : ℝ) + 2)) ^ 2 *
          ((j : ℝ) ^ 2 * Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) * (j : ℝ) ^ 2)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let x : ℝ := Real.pi * (j : ℝ) / ((h : ℝ) + 2)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hxpi : x ≤ Real.pi / 2 := by
      dsimp [x]; rw [div_le_div_iff₀ hM_pos two_pos]
      have hjR : 2 * (j : ℝ) ≤ (h : ℝ) + 2 := by exact_mod_cast (by omega : 2 * j ≤ h + 2)
      nlinarith [Real.pi_pos]
    have hsin_sq : Real.sin x ^ 2 ≤ (Real.pi / ((h : ℝ) + 2)) ^ 2 * (j : ℝ) ^ 2 := by
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (hxpi.trans (by linarith [Real.pi_pos]))
      have h2 := pow_le_pow_left₀ hnn (Real.sin_le hx0) 2
      rw [show x ^ 2 = (Real.pi / ((h : ℝ) + 2)) ^ 2 * (j : ℝ) ^ 2 by dsimp [x]; ring] at h2
      exact h2
    obtain ⟨hcos_nn, hcos_exp⟩ := cos_le_exp_neg_sq hx0 hxpi
    have hcos_pow : Real.cos x ^ (2 * n) ≤
        Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) * (j : ℝ) ^ 2) := by
      calc
        Real.cos x ^ (2 * n) ≤ (Real.exp (-(2 / Real.pi ^ 2) * x ^ 2)) ^ (2 * n) :=
          pow_le_pow_left₀ hcos_nn hcos_exp (2 * n)
        _ = Real.exp ((2 * n : ℕ) * (-(2 / Real.pi ^ 2) * x ^ 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) * (j : ℝ) ^ 2) := by
            congr 1; dsimp [x]; push_cast; field_simp [Real.pi_pos.ne', hM_pos.ne']; ring
    calc
      Real.sin x ^ 2 * Real.cos x ^ (2 * n)
          ≤ ((Real.pi / ((h : ℝ) + 2)) ^ 2 * (j : ℝ) ^ 2) *
              Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) * (j : ℝ) ^ 2) :=
            mul_le_mul hsin_sq hcos_pow (pow_nonneg hcos_nn _) (by positivity)
      _ = (Real.pi / ((h : ℝ) + 2)) ^ 2 *
            ((j : ℝ) ^ 2 * Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) * (j : ℝ) ^ 2)) := by ring
  have hα : 1 ≤ 4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2 := by
    have hsq : ((h : ℝ) + 2) ^ 2 ≤ (n : ℝ) :=
      (pow_le_pow_left₀ hM_pos.le hh 2).trans_eq (Real.sq_sqrt hn_pos.le)
    rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]; linarith
  have hsum_exp :
      ∑ j ∈ Finset.Icc 1 K,
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n) ≤
        (Real.pi / ((h : ℝ) + 2)) ^ 2 * (12 * Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2)) := by
    calc
      ∑ j ∈ Finset.Icc 1 K,
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n)
          ≤ ∑ j ∈ Finset.Icc 1 K, (Real.pi / ((h : ℝ) + 2)) ^ 2 *
              ((j : ℝ) ^ 2 * Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) * (j : ℝ) ^ 2)) :=
            Finset.sum_le_sum hterm_le
      _ = (Real.pi / ((h : ℝ) + 2)) ^ 2 *
            ∑ j ∈ Finset.Icc 1 K,
              (j : ℝ) ^ 2 * Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) * (j : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.pi / ((h : ℝ) + 2)) ^ 2 *
            (12 * Real.exp (-(4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2))) :=
          mul_le_mul_of_nonneg_left (sum_nat_sq_exp_neg_mul_le hα K) (by positivity)
      _ = (Real.pi / ((h : ℝ) + 2)) ^ 2 *
            (12 * Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2)) := by congr 2; ring
  have hcat_lb :
      (4 : ℝ) ^ n / (Real.sqrt Real.pi * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1 / 2)) ≤
        (catalan n : ℝ) := by
    have hbinom := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose n
    have hcat_eq : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = ((2 * n).choose n : ℝ) := by
      have hc := succ_mul_catalan_eq_centralBinom n
      rw [Nat.centralBinom_eq_two_mul_choose] at hc; exact_mod_cast hc
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.sqrt_mul Real.pi_pos.le] at hbinom
    have hbinom' : (4 : ℝ) ^ n / (Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1 / 2)) <
        ((n : ℝ) + 1) * (catalan n : ℝ) := by
      rw [show ((n : ℝ) + 1) * (catalan n : ℝ) = ((2 * n).choose n : ℝ) by
        push_cast at hcat_eq ⊢; exact hcat_eq]
      exact hbinom
    have hdiv := (div_lt_iff₀' hn1_pos).mpr hbinom'
    rw [div_div] at hdiv
    have hmul_eq : Real.sqrt Real.pi * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1 / 2) =
        Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1 / 2) * ((n : ℝ) + 1) := by ring
    rw [hmul_eq]; exact hdiv.le
  have hsqrt_le : ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1 / 2) ≤
      (2 * Real.sqrt (3 / 2)) * (Real.sqrt (n : ℝ)) ^ 3 := by
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
    have hn12 : Real.sqrt ((n : ℝ) + 1 / 2) ≤ Real.sqrt (3 / 2) * Real.sqrt (n : ℝ) := by
      have hle : (n : ℝ) + 1 / 2 ≤ (3 / 2 : ℝ) * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
      calc
        Real.sqrt ((n : ℝ) + 1 / 2) ≤ Real.sqrt ((3 / 2 : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (3 / 2) * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
    have hnsq : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    calc
      ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1 / 2)
          ≤ (2 * (n : ℝ)) * (Real.sqrt (3 / 2) * Real.sqrt (n : ℝ)) :=
            mul_le_mul hn1 hn12 (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * Real.sqrt (3 / 2)) * ((Real.sqrt (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ)) := by
            nth_rw 1 [hnsq]; ring
      _ = (2 * Real.sqrt (3 / 2)) * (Real.sqrt (n : ℝ)) ^ 3 := by ring
  have hpi_const : 48 * (Real.pi ^ 2 * Real.sqrt Real.pi) * (2 * Real.sqrt (3 / 2)) ≤ 2100 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsqrt_pi : Real.sqrt Real.pi < 1.78 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hsqrt_32 : Real.sqrt (3 / 2) < 1.23 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by norm_num)
    have h1 : Real.pi ^ 2 * Real.sqrt Real.pi < 3.15 ^ 2 * 1.78 :=
      mul_lt_mul' hpi2.le hsqrt_pi (Real.sqrt_nonneg _) (by norm_num)
    have h2 : 48 * (Real.pi ^ 2 * Real.sqrt Real.pi) * (2 * Real.sqrt (3 / 2)) <
        48 * (3.15 ^ 2 * 1.78) * (2 * 1.23) := by gcongr
    have hnum : (48 : ℝ) * (3.15 ^ 2 * 1.78) * (2 * 1.23) ≤ 2100 := by norm_num
    exact (h2.trans_le hnum).le
  calc
    (4 : ℝ) ^ n * (2 / ((h : ℝ) + 2)) *
        (∑ j ∈ Finset.Icc 1 (h + 1),
          Real.sin (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ 2 *
            Real.cos (Real.pi * (j : ℝ) / ((h : ℝ) + 2)) ^ (2 * n)) / (catalan n : ℝ)
        ≤ (4 : ℝ) ^ n * (2 / ((h : ℝ) + 2)) *
            (2 * ((Real.pi / ((h : ℝ) + 2)) ^ 2 *
              (12 * Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2)))) /
            ((4 : ℝ) ^ n / (Real.sqrt Real.pi * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1 / 2))) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hcat_lb
          gcongr; exact hpair.trans (mul_le_mul_of_nonneg_left hsum_exp (by norm_num))
    _ = 48 * (Real.pi ^ 2 * Real.sqrt Real.pi) * (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1 / 2)) /
          ((h : ℝ) + 2) ^ 3 * Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) := by
          have h4n : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          field_simp [h4n, hM_pos.ne']; ring
    _ ≤ 48 * (Real.pi ^ 2 * Real.sqrt Real.pi) *
          ((2 * Real.sqrt (3 / 2)) * (Real.sqrt (n : ℝ)) ^ 3) /
          ((h : ℝ) + 2) ^ 3 * Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) := by gcongr
    _ = (48 * (Real.pi ^ 2 * Real.sqrt Real.pi) * (2 * Real.sqrt (3 / 2))) *
          (Real.sqrt (n : ℝ) / ((h : ℝ) + 2)) ^ 3 *
          Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) := by rw [div_pow]; ring
    _ ≤ 2100 * (Real.sqrt (n : ℝ) / ((h : ℝ) + 2)) ^ 3 *
          Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) := by gcongr

private lemma dyckMaxHeight_pos_of_one_le {p : DyckWord} (hp : 1 ≤ p.semilength) :
    1 ≤ dyckMaxHeight p := by
  have hlen : 1 < p.toList.length := by have := p.two_mul_semilength_eq_length; omega
  have h0 : p.toList[0]'(by omega) = DyckStep.U := by
    have hpre := p.count_D_le_count_U 1
    rw [List.take_one, List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)),
      Option.toList_some, List.head_eq_getElem_zero] at hpre
    cases hfst : p.toList[0]'(by omega)
    · rfl
    · simp only [hfst, List.count_cons_self, List.count_nil,
        List.count_cons_of_ne (by decide : DyckStep.D ≠ DyckStep.U)] at hpre; omega
  have h1 : dyckHeight p 1 = 1 := by
    rw [dyckHeight_def, List.take_one,
      List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)), Option.toList_some,
      List.head_eq_getElem_zero, h0]; simp
  exact h1 ▸ dyckMaxHeight_le_iff.mp le_rfl ⟨1, by omega⟩

private lemma dyckProb_maxHeight_le_zero_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ 0) = 0 := by
  classical
  have hemp : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
      dyckMaxHeight p.1 ≤ 0) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact dyckMaxHeight_pos_of_one_le (p.2.symm ▸ hn)
  rw [dyckProb_eq_card_filter_div, hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Uniform small-ball lower-tail vanishing ($\varepsilon$-$\delta$ form) for the maximum root
distance of a $2n$-step tree bridge on `regularTreeGraph D` ($D \ge 3$). -/
theorem treeBridgeHeight_lower_eps {D : ℕ} (hD : 3 ≤ D) :
    ∀ ε : ℝ, 0 < ε → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → ∀ n : ℕ, 1 ≤ n →
      treeBridgeProb D n (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n : ℝ))) ≤
        ε := by
  intro ε hε
  let C₀ : ℝ := 64 * (2100 : ℝ) ^ (1 / 3 : ℝ)
  have hC₀_pos : 0 < C₀ := by positivity
  let x₀ : ℝ := min (1 / 2 : ℝ) (ε / (C₀ + 1))
  have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (div_pos hε (by positivity))
  let a₀ : ℝ := x₀ / (4 * Real.sqrt 2)
  have ha₀_pos : 0 < a₀ := div_pos hx₀_pos (by positivity)
  refine ⟨a₀, ha₀_pos, fun a ha_pos ha_lt n hn ↦ ?_⟩
  let h : ℕ := ⌊a * Real.sqrt (2 * (n : ℝ))⌋₊
  rcases Nat.eq_zero_or_pos h with hh0 | hh1
  · have hzero : treeBridgeProb D n
        (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n : ℝ))) = 0 := by
      have hmono : treeBridgeProb D n
            (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n : ℝ))) ≤
          treeBridgeProb D n (fun w ↦ dyckMaxHeight (walkToDyckWord w).1 ≤ 0) :=
        treeBridgeProb_mono fun w hw ↦ by
          rw [← treeBridgeMaxDist_eq_dyckMaxHeight]
          have hfloor : treeBridgeMaxDist w ≤ h := Nat.le_floor hw; omega
      have hhold := treeBridgeProb_le_dyckProb_holder hD n (fun p ↦ dyckMaxHeight p.1 ≤ 0)
      rw [dyckProb_maxHeight_le_zero_eq_zero hn] at hhold
      simp only [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero] at hhold
      exact le_antisymm (hmono.trans hhold) (treeBridgeProb_nonneg D n _)
    rw [hzero]; exact hε.le
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let x : ℝ := 4 * Real.sqrt 2 * a
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_lt_x₀ : x < x₀ := by
      dsimp [x]
      have hmul := (lt_div_iff₀' (by positivity : 0 < 4 * Real.sqrt 2)).mp ha_lt
      linarith
    have hx_lt_half : x < 1 / 2 := hx_lt_x₀.trans_le (min_le_left _ _)
    have hx_lt_eps : x < ε / (C₀ + 1) := hx_lt_x₀.trans_le (min_le_right _ _)
    have hh2_le_x : ((h : ℝ) + 2) ≤ x * Real.sqrt (n : ℝ) := by
      have h3h : ((h : ℝ) + 2) ≤ 3 * (h : ℝ) := by
        have : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr hh1; linarith
      have hfloor_le : (h : ℝ) ≤ a * Real.sqrt (2 * (n : ℝ)) := Nat.floor_le (by positivity)
      have hsqrt2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
        Real.sqrt_mul (by norm_num) _
      dsimp [x]; nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (n : ℝ)]
    have hh_sqrt : ((h : ℝ) + 2) ≤ Real.sqrt (n : ℝ) := by
      calc
        ((h : ℝ) + 2) ≤ x * Real.sqrt (n : ℝ) := hh2_le_x
        _ ≤ 1 * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
        _ = Real.sqrt (n : ℝ) := one_mul _
    have hmono : treeBridgeProb D n
          (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n : ℝ))) ≤
        treeBridgeProb D n (fun w ↦ dyckMaxHeight (walkToDyckWord w).1 ≤ h) :=
      treeBridgeProb_mono fun w hw ↦ by
        rw [← treeBridgeMaxDist_eq_dyckMaxHeight]; exact Nat.le_floor hw
    have hhold := treeBridgeProb_le_dyckProb_holder hD n (fun p ↦ dyckMaxHeight p.1 ≤ h)
    have hdyck := dyckProb_maxHeight_le_bound hn hh_sqrt
    let u : ℝ := Real.sqrt (n : ℝ) / ((h : ℝ) + 2)
    have hu_ge : x⁻¹ ≤ u := by
      have hM_pos : (0 : ℝ) < (h : ℝ) + 2 := by positivity
      rw [inv_le_iff_one_le_mul₀ hx_pos]; dsimp [u]
      rw [div_mul_eq_mul_div, one_le_div hM_pos]; linarith
    have hu_pos : 0 < u := div_pos hsqrt_pos (by positivity)
    have hu_sq : u ^ 2 = (n : ℝ) / ((h : ℝ) + 2) ^ 2 := by
      dsimp [u]; rw [div_pow, Real.sq_sqrt hn_pos.le]
    have hdyck_u : dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h) ≤
        2100 * u ^ 3 * Real.exp (-4 * u ^ 2) := by
      calc
        dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h)
            ≤ 2100 * (Real.sqrt (n : ℝ) / ((h : ℝ) + 2)) ^ 3 *
                Real.exp (-4 * (n : ℝ) / ((h : ℝ) + 2) ^ 2) := hdyck
        _ = 2100 * u ^ 3 * Real.exp (-4 * u ^ 2) := by rw [hu_sq]; dsimp [u]; ring_nf
    have hu_exp_one : u ^ 3 * Real.exp (-4 * u ^ 2) ≤ u⁻¹ ^ 3 := by
      have hexp4 : u ^ 6 * Real.exp (-4 * u ^ 2) ≤ 1 := by
        have h4 : u ^ 2 + 1 ≤ Real.exp (u ^ 2) := Real.add_one_le_exp (u ^ 2)
        have h4p : (u ^ 2 + 1) ^ 3 ≤ Real.exp (3 * u ^ 2) := by
          calc
            (u ^ 2 + 1) ^ 3 ≤ (Real.exp (u ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
            _ = Real.exp (3 * u ^ 2) := by rw [← Real.exp_nat_mul, Nat.cast_ofNat]
        have h4q : (u ^ 2) ^ 3 ≤ Real.exp (3 * u ^ 2) :=
          (pow_le_pow_left₀ (sq_nonneg u) (by linarith) 3).trans h4p
        have hu6 : u ^ 6 ≤ Real.exp (3 * u ^ 2) := by
          calc
            u ^ 6 = (u ^ 2) ^ 3 := by ring
            _ ≤ Real.exp (3 * u ^ 2) := h4q
        have hmul : u ^ 6 * Real.exp (-4 * u ^ 2) ≤ Real.exp (3 * u ^ 2) * Real.exp (-4 * u ^ 2) :=
          mul_le_mul_of_nonneg_right hu6 (Real.exp_pos _).le
        rw [← Real.exp_add, show 3 * u ^ 2 + -4 * u ^ 2 = -u ^ 2 by ring] at hmul
        exact hmul.trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
      have hmul_u : u ^ 3 * Real.exp (-4 * u ^ 2) = (u ^ 6 * Real.exp (-4 * u ^ 2)) * u⁻¹ ^ 3 := by
        field_simp [hu_pos.ne']
      rw [hmul_u]; exact mul_le_of_le_one_left (by positivity) hexp4
    have hdyck_x : dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h) ≤ 2100 * x ^ 3 := by
      have hx3 : u⁻¹ ^ 3 ≤ x ^ 3 := by
        have hinv : u⁻¹ ≤ x := by
          rw [inv_le_iff_one_le_mul₀ hu_pos]
          have := mul_le_mul_of_nonneg_left hu_ge hx_pos.le
          rw [mul_inv_cancel₀ hx_pos.ne'] at this; exact this
        exact pow_le_pow_left₀ (by positivity) hinv 3
      calc
        dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h) ≤ 2100 * (u ^ 3 * Real.exp (-4 * u ^ 2)) :=
          hdyck_u.trans_eq (by ring)
        _ ≤ 2100 * u⁻¹ ^ 3 := mul_le_mul_of_nonneg_left hu_exp_one (by norm_num)
        _ ≤ 2100 * x ^ 3 := mul_le_mul_of_nonneg_left hx3 (by norm_num)
    have hrpow : (dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h)) ^ (1 / 3 : ℝ) ≤
        (2100 : ℝ) ^ (1 / 3 : ℝ) * x := by
      calc
        (dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h)) ^ (1 / 3 : ℝ)
            ≤ (2100 * x ^ 3) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (dyckProb_nonneg n _) hdyck_x (by norm_num)
        _ = (2100 : ℝ) ^ (1 / 3 : ℝ) * (x ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
        _ = (2100 : ℝ) ^ (1 / 3 : ℝ) * x := by
              rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx_pos.le]; norm_num
    have hfinal : 64 * (dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h)) ^ (1 / 3 : ℝ) ≤ ε := by
      calc
        64 * (dyckProb n (fun p ↦ dyckMaxHeight p.1 ≤ h)) ^ (1 / 3 : ℝ)
            ≤ 64 * ((2100 : ℝ) ^ (1 / 3 : ℝ) * x) :=
              mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ = C₀ * x := by dsimp [C₀]; ring
        _ ≤ (C₀ + 1) * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
        _ ≤ ε := by
              have := (lt_div_iff₀' (by positivity : 0 < C₀ + 1)).mp hx_lt_eps; linarith
    exact hmono.trans (hhold.trans hfinal)

/-- Uniform small-ball lower-tail vanishing ($\sup_{n \ge 1}$ limit form,
`\label{eq:treeheightlower}`):
$\lim_{a \downarrow 0} \sup_{n \ge 1} \mathsf{T}_n(H^{\mathbb{T}}_{2n} \le a \sqrt{2n}) = 0$. -/
theorem treeBridgeHeight_lower {D : ℕ} (hD : 3 ≤ D) :
    Tendsto (fun a : ℝ ↦ ⨆ n : {n : ℕ // 1 ≤ n},
        treeBridgeProb D n.1 (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n.1 : ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨a₀, ha₀_pos, ha₀⟩ := treeBridgeHeight_lower_eps hD (ε / 2) (half_pos hε)
  refine ⟨a₀, ha₀_pos, fun {a} ha_pos ha_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at ha_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos] at ha_dist
  have hnonneg : 0 ≤ ⨆ n : {n : ℕ // 1 ≤ n},
      treeBridgeProb D n.1 (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n.1 : ℝ))) := by
    have hbdd : BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
        treeBridgeProb D n.1
          (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n.1 : ℝ)))) :=
      ⟨1, Set.forall_mem_range.mpr fun n ↦ treeBridgeProb_le_one D n.1 _⟩
    exact (treeBridgeProb_nonneg D 1 _).trans (le_ciSup hbdd ⟨1, le_rfl⟩)
  have hle : ⨆ n : {n : ℕ // 1 ≤ n},
      treeBridgeProb D n.1 (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n.1 : ℝ))) ≤
      ε / 2 :=
    let : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
    ciSup_le fun n ↦ ha₀ a ha_pos ha_dist n.1 n.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

/-! ### 3. Measure-Space Compatibility, Tightness, and Lemma `lem:treeheight` -/

section Tightness

/-- Canonical equivalence between `WalkOfLength (regularTreeGraph D) (regularTreeRoot D)
(regularTreeRoot D) (2 * n)` and `TreeBridgeWalk D n`. -/
def walkOfLengthRegularTreeEquiv (D n : ℕ) :
    WalkOfLength (regularTreeGraph D) (regularTreeRoot D) (regularTreeRoot D) (2 * n) ≃
      TreeBridgeWalk D n where
  toFun w := TreeBridgeWalk.mk w.val w.length_val
  invFun w := WalkOfLength.mk w.val w.length_val
  left_inv _ := WalkOfLength.ext rfl
  right_inv _ := TreeBridgeWalk.ext rfl

/-- Under `walkOfLengthRegularTreeEquiv`, `bridgeMaxDist` coincides with `treeBridgeMaxDist`. -/
theorem bridgeMaxDist_eq_treeBridgeMaxDist {D n : ℕ}
    (w : WalkOfLength (regularTreeGraph D) (regularTreeRoot D) (regularTreeRoot D) (2 * n)) :
    bridgeMaxDist w = treeBridgeMaxDist (walkOfLengthRegularTreeEquiv D n w) := by
  apply le_antisymm
  · rw [bridgeMaxDist_le_iff]; intro j hj
    have h := treeBridgeMaxDist_le_iff.mp
      (le_rfl : treeBridgeMaxDist (walkOfLengthRegularTreeEquiv D n w) ≤ _)
      ⟨j, Nat.lt_succ_of_le hj⟩
    simpa [walkOfLengthRegularTreeEquiv, TreeBridgeWalk.val_mk] using h
  · rw [treeBridgeMaxDist_le_iff]; intro j
    have h := (bridgeMaxDist_le_iff w _).mp le_rfl j.1 (Nat.le_of_lt_succ j.2)
    simpa [walkOfLengthRegularTreeEquiv, TreeBridgeWalk.val_mk] using h

/-- For every `D ≥ 1`, `n : ℕ`, and event `E` on `WalkOfLength (regularTreeGraph D)
(regularTreeRoot D) (regularTreeRoot D) (2 * n)`, the normalized counting measure
`uniformWalkMeasure` evaluates on `E` to `treeBridgeProb D n`. -/
theorem uniformWalkMeasure_real_regularTree_eq_treeBridgeProb {D : ℕ} (_hD : 1 ≤ D) (n : ℕ)
    (E : Set (WalkOfLength (regularTreeGraph D) (regularTreeRoot D) (regularTreeRoot D) (2 * n))) :
    (uniformWalkMeasure (regularTreeGraph D) (regularTreeRoot D) (2 * n)).real E =
      treeBridgeProb D n (fun w ↦ (walkOfLengthRegularTreeEquiv D n).symm w ∈ E) := by
  classical
  let e := walkOfLengthRegularTreeEquiv D n
  have huniv :
      Measure.count
          (Set.univ : Set (WalkOfLength (regularTreeGraph D) (regularTreeRoot D)
            (regularTreeRoot D) (2 * n))) =
        (Fintype.card (TreeBridgeWalk D n) : ℝ≥0∞) := by
    rw [Measure.count_univ, ENat.card_congr e, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  let E_fin : Finset (TreeBridgeWalk D n) :=
    Finset.univ.filter fun w ↦ (walkOfLengthRegularTreeEquiv D n).symm w ∈ E
  have hE_eq : E = e.symm '' (E_fin : Set (TreeBridgeWalk D n)) := by
    ext w
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E_fin,
      e]
    exact ⟨fun hw ↦ ⟨e w, hw, e.symm_apply_apply w⟩, fun ⟨w', hw', hww'⟩ ↦ hww' ▸ hw'⟩
  have hE_fin : E.Finite := hE_eq ▸ E_fin.finite_toSet.image e.symm
  have hE_card : hE_fin.toFinset.card = E_fin.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [show (walkOfLengthRegularTreeEquiv D n).symm (e w) = w from e.symm_apply_apply w]
          exact hE_fin.mem_toFinset.mp hw⟩⟩
        invFun := fun ⟨w', hw'⟩ ↦ ⟨e.symm w',
          hE_fin.mem_toFinset.mpr (Finset.mem_filter.mp hw').2⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
  have hE_meas : Measure.count E = (E_fin.card : ℝ≥0∞) := by
    rw [Measure.count_apply_finite E hE_fin, hE_card]
  rw [uniformWalkMeasure_def, Measure.real_def, smul_apply, smul_eq_mul, huniv, hE_meas,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    treeBridgeProb_eq_card_filter_div, div_eq_inv_mul]

/-- Uniform tightness of `treeBridgeMaxDist` at scale $\sqrt{n}$ under `treeBridgeProb`: for every
$\varepsilon > 0$ there exist $0 < c < C$ such that for all $n \ge 1$,
$1 - \varepsilon \le \mathsf{T}_n(c \sqrt{n} \le H^{\mathbb{T}}_{2n} \le C \sqrt{n})$. -/
theorem treeBridgeMaxDist_tight {D : ℕ} (hD : 3 ≤ D) :
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - ε ≤ treeBridgeProb D n
        (fun w ↦ c * Real.sqrt (n : ℝ) ≤ (treeBridgeMaxDist w : ℝ) ∧
          (treeBridgeMaxDist w : ℝ) ≤ C * Real.sqrt (n : ℝ)) := by
  intro ε hε
  obtain ⟨a₀, ha₀_pos, ha₀⟩ := treeBridgeHeight_lower_eps hD (ε / 2) (half_pos hε)
  let a : ℝ := a₀ / 2
  have ha_pos : 0 < a := half_pos ha₀_pos
  have ha_lt : a < a₀ := half_lt_self ha₀_pos
  let c : ℝ := a * Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨c₁, C₁, hc₁_pos, hC₁_pos, hupper⟩ := exists_treeBridgeHeight_upper hD
  have hlim_up : Tendsto (fun A : ℝ ↦ C₁ * Real.exp (-c₁ * A ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun A : ℝ ↦ -c₁ * A ^ 2) atTop atBot := by
      rw [tendsto_atBot]; intro B; rw [eventually_atTop]
      refine ⟨Real.sqrt (max 1 (-B) / c₁), fun A hA ↦ ?_⟩
      have hAsq : max 1 (-B) / c₁ ≤ A ^ 2 := by
        calc
          max 1 (-B) / c₁ = (Real.sqrt (max 1 (-B) / c₁)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
          _ ≤ A ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
      have hcA : max 1 (-B) ≤ c₁ * A ^ 2 := (div_le_iff₀' hc₁_pos).mp hAsq
      linarith [le_max_right 1 (-B)]
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsq)
  rw [Metric.tendsto_atTop] at hlim_up
  obtain ⟨A₀, hA₀⟩ := hlim_up (ε / 2) (half_pos hε)
  let A : ℝ := max (max 1 A₀) ((c + 1) / Real.sqrt 2)
  have hA1 : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA_ge : A₀ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁_bound : C₁ * Real.exp (-c₁ * A ^ 2) < ε / 2 := by
    have hd := hA₀ A hA_ge
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hC₁_pos (Real.exp_pos _))] at hd
    exact hd
  let C : ℝ := A * Real.sqrt 2
  have hc_lt_C : c < C := by
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (c + 1) / Real.sqrt 2 ≤ A := le_max_right _ _
    have h2 : c + 1 ≤ C := (div_le_iff₀ hsqrt2).mp h1; linarith
  refine ⟨c, C, hc_pos, hc_lt_C, fun n hn ↦ ?_⟩
  have hsqrt2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hc_eq : c * Real.sqrt (n : ℝ) = a * Real.sqrt (2 * (n : ℝ)) := by
    dsimp [c]; rw [hsqrt2n]; ring
  have hC_eq : C * Real.sqrt (n : ℝ) = A * Real.sqrt (2 * (n : ℝ)) := by
    dsimp [C]; rw [hsqrt2n]; ring
  have hlow_bound :
      treeBridgeProb D n (fun w ↦ (treeBridgeMaxDist w : ℝ) < c * Real.sqrt (n : ℝ)) ≤ ε / 2 := by
    refine (treeBridgeProb_mono fun w hw ↦ ?_).trans (ha₀ a ha_pos ha_lt n hn); linarith [hc_eq]
  have hup_bound :
      treeBridgeProb D n (fun w ↦ C * Real.sqrt (n : ℝ) < (treeBridgeMaxDist w : ℝ)) ≤ ε / 2 := by
    refine (treeBridgeProb_mono fun w hw ↦ ?_).trans ((hupper n hn A hA1).trans hC₁_bound.le)
    linarith [hC_eq]
  classical
  let E_good : TreeBridgeWalk D n → Prop := fun w ↦
    c * Real.sqrt (n : ℝ) ≤ (treeBridgeMaxDist w : ℝ) ∧
      (treeBridgeMaxDist w : ℝ) ≤ C * Real.sqrt (n : ℝ)
  let E_low : TreeBridgeWalk D n → Prop := fun w ↦
    (treeBridgeMaxDist w : ℝ) < c * Real.sqrt (n : ℝ)
  let E_up : TreeBridgeWalk D n → Prop := fun w ↦
    C * Real.sqrt (n : ℝ) < (treeBridgeMaxDist w : ℝ)
  have hcard_sum :
      Fintype.card (TreeBridgeWalk D n) ≤
        (Finset.univ.filter E_good).card +
          ((Finset.univ.filter E_low).card + (Finset.univ.filter E_up).card) := by
    calc
      Fintype.card (TreeBridgeWalk D n) = (Finset.univ : Finset (TreeBridgeWalk D n)).card :=
        Finset.card_univ.symm
      _ ≤ (Finset.univ.filter E_good ∪
            (Finset.univ.filter E_low ∪ Finset.univ.filter E_up)).card := by
            refine Finset.card_le_card fun w _ ↦ ?_
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              E_good, E_low, E_up]
            by_cases h1 : (treeBridgeMaxDist w : ℝ) < c * Real.sqrt (n : ℝ)
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : C * Real.sqrt (n : ℝ) < (treeBridgeMaxDist w : ℝ)
              · exact Or.inr (Or.inr h2)
              · exact Or.inl ⟨not_lt.mp h1, not_lt.mp h2⟩
      _ ≤ (Finset.univ.filter E_good).card +
            (Finset.univ.filter E_low ∪ Finset.univ.filter E_up).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter E_good).card +
            ((Finset.univ.filter E_low).card + (Finset.univ.filter E_up).card) := by
          gcongr; exact Finset.card_union_le _ _
  have htot_pos : (0 : ℝ) < Fintype.card (TreeBridgeWalk D n) := by
    have : Nonempty (TreeBridgeWalk D n) := nonempty_treeBridgeWalk (by omega : 1 ≤ D) n
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hprob_sum : 1 ≤ treeBridgeProb D n E_good +
      (treeBridgeProb D n E_low + treeBridgeProb D n E_up) := by
    rw [treeBridgeProb_eq_card_filter_div, treeBridgeProb_eq_card_filter_div,
      treeBridgeProb_eq_card_filter_div, ← add_div, ← add_div, one_le_div htot_pos]
    exact_mod_cast hcard_sum
  change 1 - ε ≤ treeBridgeProb D n E_good
  linarith

/-- Tightness $H^{\mathbb{T}}_{2n} = \Theta_{\mathbb{P}}(\sqrt{n})$ on the `uniformWalkMeasure`
probability space of closed walks on `regularTreeGraph D` ($D \ge 3$). -/
theorem treeBridgeMaxDist_isThetaProb {D : ℕ} (hD : 3 ≤ D) :
    IsThetaProb atTop
      (fun n : ℕ ↦ uniformWalkMeasure (regularTreeGraph D) (regularTreeRoot D) (2 * (n + 1)))
      (fun _ w ↦ (bridgeMaxDist w : ℝ))
      (fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  intro ε hε
  obtain ⟨c, C, hc_pos, hc_lt_C, htight⟩ := treeBridgeMaxDist_tight hD ε hε
  refine ⟨c, C, hc_pos, hc_lt_C, eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  rw [uniformWalkMeasure_real_regularTree_eq_treeBridgeProb (by omega : 1 ≤ D) (n + 1)]
  have htight_n := htight (n + 1) (by omega)
  refine htight_n.trans_eq ?_
  congr 1; ext w
  have hw := bridgeMaxDist_eq_treeBridgeMaxDist ((walkOfLengthRegularTreeEquiv D (n + 1)).symm w)
  simp only [Equiv.apply_symm_apply] at hw
  simp only [Set.mem_ofPred_eq, hw]

/-- Lemma `lem:treeheight` of `arXiv:2609.35213`: for a $2n$-step simple random walk bridge on
the $D$-regular tree $\mathbb{T}_D$ ($D \ge 3$), the maximum root distance $H^{\mathbb{T}}_{2n}$
satisfies the sub-Gaussian upper tail (`\label{eq:treeheightupper}`), the uniform lower-tail
vanishing limit (`\label{eq:treeheightlower}`), and
$H^{\mathbb{T}}_{2n} = \Theta_{\mathbb{P}}(\sqrt{n})$. -/
theorem lemma_treeheight {D : ℕ} (hD : 3 ≤ D) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (A : ℝ), 1 ≤ A →
      treeBridgeProb D n (fun w ↦ A * Real.sqrt (2 * (n : ℝ)) ≤ (treeBridgeMaxDist w : ℝ)) ≤
        C * Real.exp (-c * A ^ 2)) ∧
    Tendsto (fun a : ℝ ↦ ⨆ n : {n : ℕ // 1 ≤ n},
        treeBridgeProb D n.1 (fun w ↦ (treeBridgeMaxDist w : ℝ) ≤ a * Real.sqrt (2 * (n.1 : ℝ))))
      (𝓝[>] 0) (𝓝 0) ∧
    IsThetaProb atTop
      (fun n : ℕ ↦ uniformWalkMeasure (regularTreeGraph D) (regularTreeRoot D) (2 * (n + 1)))
      (fun _ w ↦ (bridgeMaxDist w : ℝ))
      (fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
  ⟨exists_treeBridgeHeight_upper hD, treeBridgeHeight_lower hD, treeBridgeMaxDist_isThetaProb hD⟩

end Tightness

end LowerTail

end Papers.arxiv_2609_35213

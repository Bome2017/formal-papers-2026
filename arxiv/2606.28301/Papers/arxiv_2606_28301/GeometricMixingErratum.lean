module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.GeometricMixing

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erratum E4: Counterexample Without the Unit Bracket `m ≤ 1 ≤ M`

This module formalizes the Erratum E4 counterexample and universal negations showing that omitting
the unit bracket `m ≤ 1 ≤ M` in `ass:main_geometric_aoar_regular` (`main/main_results.tex:77-91`)
invalidates `thm:leaf mass probability`, `thm:main_aoar_sampler_guarantee`, and general-start
`cor:mixing time main`.

## Source correspondence

From `main/main_results.tex` (`arXiv:2606.28301v1`):
- `\label{ass:main_geometric_aoar_regular}` (`main/main_results.tex:77-91`, unbracketed version
  `isUnbracketedGeometricAOARRegular`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### Erratum E4: Counterexample Without the Unit Bracket `m ≤ 1 ≤ M` -/

section ErratumE4

private noncomputable def e4PiRef : LeafSeq 2 Bool → ℝ := fun _ ↦ 1 / 4

private noncomputable def e4Tau (eps : ℝ) : LeafSeq 2 Bool → ℝ :=
  fun y ↦ if y 0 = y 1 then eps else 0

private def e4Leaf (a b : Bool) : LeafSeq 2 Bool :=
  fun i ↦ if i.1 = 0 then a else b

private def e4State (a b : Option Bool) : MaskedState 2 Bool :=
  fun i ↦ if i.1 = 0 then a else b

private lemma e4State_eq (z : MaskedState 2 Bool) : z = e4State (z 0) (z 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma e4State_embedLeaf (a b : Bool) :
    e4State (some a) (some b) = embedLeaf (e4Leaf a b) := by
  ext i; fin_cases i <;> simp [e4State, e4Leaf, embedLeaf_apply]

private lemma e4State_root : e4State none none = rootState 2 Bool := by
  ext i; fin_cases i <;> simp [e4State, rootState_apply]

private lemma e4Tau_e4Leaf (eps : ℝ) (a b : Bool) :
    e4Tau eps (e4Leaf a b) = if a = b then eps else 0 := by
  simp [e4Tau, e4Leaf]

private lemma e4_sum_leaf (f : LeafSeq 2 Bool → ℝ) :
    ∑ y : LeafSeq 2 Bool, f y =
      f (e4Leaf true true) + f (e4Leaf true false) +
        f (e4Leaf false true) + f (e4Leaf false false) := by
  let g : Bool × Bool ≃ LeafSeq 2 Bool :=
    { toFun := fun p ↦ e4Leaf p.1 p.2
      invFun := fun y ↦ (y 0, y 1)
      left_inv := fun p ↦ by rcases p with ⟨_, _⟩; rfl
      right_inv := fun y ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv g (fun p ↦ f (g p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hg : ∀ a b : Bool, g (a, b) = e4Leaf a b := fun _ _ ↦ rfl
  simp only [Fintype.sum_bool, hg]
  ring

private lemma e4_sum_state (f : MaskedState 2 Bool → ℝ) :
    ∑ z : MaskedState 2 Bool, f z =
      ∑ a : Option Bool, ∑ b : Option Bool, f (e4State a b) := by
  let g : Option Bool × Option Bool ≃ MaskedState 2 Bool :=
    { toFun := fun p ↦ e4State p.1 p.2
      invFun := fun z ↦ (z 0, z 1)
      left_inv := fun p ↦ by rcases p with ⟨_, _⟩; rfl
      right_inv := fun z ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv g (fun p ↦ f (g p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

private lemma e4_sum_option (f : Option Bool → ℝ) :
    ∑ x : Option Bool, f x = f none + f (some true) + f (some false) := by
  rw [Fintype.sum_option, Fintype.sum_bool, add_assoc]

private lemma e4_isLeaf_iff (a b : Option Bool) :
    isLeaf (e4State a b) ↔ a.isSome ∧ b.isSome := by
  rw [isLeaf_def, Fin.forall_fin_two]; simp [e4State]

private lemma e4_depth (a b : Option Bool) :
    depth (e4State a b) = (if a.isSome then 1 else 0) + (if b.isSome then 1 else 0) := by
  have hR : revealedSet (e4State a b) =
      (if a.isSome then {(0 : Fin 2)} else (∅ : Finset (Fin 2))) ∪
        (if b.isSome then {(1 : Fin 2)} else (∅ : Finset (Fin 2))) := by
    cases a <;> cases b <;> ext i <;> fin_cases i <;> simp [mem_revealedSet_iff, e4State]
  have hdisj : Disjoint (if a.isSome then {(0 : Fin 2)} else (∅ : Finset (Fin 2)))
      (if b.isSome then {(1 : Fin 2)} else (∅ : Finset (Fin 2))) := by
    cases a <;> cases b <;> simp
  rw [depth_def, hR, Finset.card_union_of_disjoint hdisj]
  cases a <;> cases b <;> simp

private lemma e4_mem_compatCompletions_iff (a b : Option Bool) (c d : Bool) :
    e4Leaf c d ∈ compatCompletions (e4State a b) ↔
      (a = none ∨ a = some c) ∧ (b = none ∨ b = some d) := by
  rw [mem_compatCompletions_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · cases a with
      | none => exact Or.inl rfl
      | some v =>
        exact Or.inr (congrArg some (by simpa [e4State, e4Leaf] using (h 0 v rfl).symm))
    · cases b with
      | none => exact Or.inl rfl
      | some v =>
        exact Or.inr (congrArg some (by simpa [e4State, e4Leaf] using (h 1 v rfl).symm))
  · rintro ⟨ha, hb⟩ i v hiv
    fin_cases i
    · simp only [e4State, ↓reduceIte] at hiv
      rcases ha with rfl | rfl <;> simp_all [e4Leaf]
    · simp only [e4State, one_ne_zero, ↓reduceIte] at hiv
      rcases hb with rfl | rfl <;> simp_all [e4Leaf]

private lemma e4_refMass_eval (a b : Option Bool) :
    refMass e4PiRef (e4State a b) =
      match a, b with
      | none, none => 1
      | none, some _ => 1 / 2
      | some _, none => 1 / 2
      | some _, some _ => 1 / 4 := by
  classical
  have hs := Finset.sum_ite_mem Finset.univ (compatCompletions (e4State a b)) e4PiRef
  rw [Finset.univ_inter] at hs
  rw [refMass_def, ← hs, e4_sum_leaf]
  simp only [e4_mem_compatCompletions_iff, e4PiRef]
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp <;> norm_num

private lemma e4_tiltedMass_eval (eps : ℝ) (a b : Option Bool) :
    tiltedMass e4PiRef (e4Tau eps) (e4State a b) =
      match a, b with
      | none, none => eps / 2
      | none, some _ => eps / 4
      | some _, none => eps / 4
      | some x, some y => if x = y then eps / 4 else 0 := by
  classical
  have hs := Finset.sum_ite_mem Finset.univ (compatCompletions (e4State a b))
    (fun y ↦ e4PiRef y * e4Tau eps y)
  rw [Finset.univ_inter] at hs
  rw [tiltedMass_def, ← hs, e4_sum_leaf]
  simp only [e4_mem_compatCompletions_iff, e4PiRef, e4Tau_e4Leaf]
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp <;> ring

private lemma e4_normConst (eps : ℝ) : normConst e4PiRef (e4Tau eps) = eps / 2 := by
  rw [← tiltedMass_rootState, ← e4State_root, e4_tiltedMass_eval]

private lemma e4_mem_reachable (a b : Option Bool) : e4State a b ∈ reachableStates e4PiRef := by
  rw [mem_reachableStates_iff, e4_refMass_eval]
  cases a <;> cases b <;> norm_num

private lemma e4_idealValue_eval (eps : ℝ) (a b : Option Bool) :
    idealValue e4PiRef (e4Tau eps) (e4State a b) =
      match a, b with
      | some x, some y => if x = y then eps else 0
      | _, _ => eps / 2 := by
  have hr : 0 < refMass e4PiRef (e4State a b) := by
    rw [e4_refMass_eval]; cases a <;> cases b <;> norm_num
  rw [idealValue_eq_div hr.ne', e4_tiltedMass_eval, e4_refMass_eval]
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp <;> ring

private lemma e4_aoarAdj_iff (a b c d : Option Bool) :
    aoarAdj e4PiRef (e4State a b) (e4State c d) ↔
      (a = none ∧ c.isSome ∧ b = d) ∨ (b = none ∧ d.isSome ∧ a = c) ∨
      (c = none ∧ a.isSome ∧ b = d) ∨ (d = none ∧ b.isSome ∧ a = c) := by
  rw [aoarAdj_def]
  constructor
  · rintro ⟨_, _, ⟨j, hj, v, hcd⟩ | ⟨j, hj, v, hab⟩⟩
    · fin_cases j
      · have h0 : a = none := by simpa [mem_revealedSet_iff, e4State] using hj
        have hc : c = some v := by
          simpa [e4State, revealSite_apply_self] using congrFun hcd 0
        have hd : d = b := by
          simpa [e4State, revealSite_apply_of_ne _ (by decide : (1 : Fin 2) ≠ 0)] using
            congrFun hcd 1
        exact Or.inl ⟨h0, by simp [hc], hd.symm⟩
      · have h1 : b = none := by simpa [mem_revealedSet_iff, e4State] using hj
        have hc : c = a := by
          simpa [e4State, revealSite_apply_of_ne _ (by decide : (0 : Fin 2) ≠ 1)] using
            congrFun hcd 0
        have hd : d = some v := by
          simpa [e4State, revealSite_apply_self] using congrFun hcd 1
        exact Or.inr (Or.inl ⟨h1, by simp [hd], hc.symm⟩)
    · fin_cases j
      · have h0 : c = none := by simpa [mem_revealedSet_iff, e4State] using hj
        have ha : a = some v := by
          simpa [e4State, revealSite_apply_self] using congrFun hab 0
        have hb : b = d := by
          simpa [e4State, revealSite_apply_of_ne _ (by decide : (1 : Fin 2) ≠ 0)] using
            congrFun hab 1
        exact Or.inr (Or.inr (Or.inl ⟨h0, by simp [ha], hb⟩))
      · have h1 : d = none := by simpa [mem_revealedSet_iff, e4State] using hj
        have ha : a = c := by
          simpa [e4State, revealSite_apply_of_ne _ (by decide : (0 : Fin 2) ≠ 1)] using
            congrFun hab 0
        have hb : b = some v := by
          simpa [e4State, revealSite_apply_self] using congrFun hab 1
        exact Or.inr (Or.inr (Or.inr ⟨h1, by simp [hb], ha⟩))
  · rintro (⟨rfl, hc, rfl⟩ | ⟨rfl, hd, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, hb, rfl⟩)
    · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp hc
      refine ⟨e4_mem_reachable _ _, e4_mem_reachable _ _, Or.inl ⟨0, ?_, v, ?_⟩⟩
      · simp [mem_revealedSet_iff, e4State]
      · ext i; fin_cases i <;> simp [e4State, revealSite_def]
    · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp hd
      refine ⟨e4_mem_reachable _ _, e4_mem_reachable _ _, Or.inl ⟨1, ?_, v, ?_⟩⟩
      · simp [mem_revealedSet_iff, e4State]
      · ext i; fin_cases i <;> simp [e4State, revealSite_def]
    · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp ha
      refine ⟨e4_mem_reachable _ _, e4_mem_reachable _ _, Or.inr ⟨0, ?_, v, ?_⟩⟩
      · simp [mem_revealedSet_iff, e4State]
      · ext i; fin_cases i <;> simp [e4State, revealSite_def]
    · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp hb
      refine ⟨e4_mem_reachable _ _, e4_mem_reachable _ _, Or.inr ⟨1, ?_, v, ?_⟩⟩
      · simp [mem_revealedSet_iff, e4State]
      · ext i; fin_cases i <;> simp [e4State, revealSite_def]

private noncomputable def e4FwdWeightVal (eps : ℝ) (a b c d : Option Bool) : ℝ :=
  if a = none ∧ c.isSome ∧ b = d then
    if b = none then eps ^ 2 / 8 else if c = b then eps / 4 else 0
  else if b = none ∧ d.isSome ∧ a = c then
    if a = none then eps ^ 2 / 8 else if d = a then eps / 4 else 0
  else 0

private noncomputable def e4EdgeVal (eps : ℝ) (a b c d : Option Bool) : ℝ :=
  e4FwdWeightVal eps a b c d + e4FwdWeightVal eps c d a b

private lemma e4FwdWeightVal_eq_zero_of_le (eps : ℝ) {a b c d : Option Bool}
    (hle : depth (e4State c d) ≤ depth (e4State a b)) :
    e4FwdWeightVal eps a b c d = 0 := by
  have h1 : ¬ (a = none ∧ c.isSome ∧ b = d) := by
    rintro ⟨rfl, hc, rfl⟩
    rw [e4_depth, e4_depth] at hle
    cases c <;> simp_all
  have h2 : ¬ (b = none ∧ d.isSome ∧ a = c) := by
    rintro ⟨rfl, hd, rfl⟩
    rw [e4_depth, e4_depth] at hle
    cases d <;> simp_all
  simp only [e4FwdWeightVal, h1, h2, ↓reduceIte]

private lemma e4FwdWeightVal_eq_zero_of_not_adj (eps : ℝ) {a b c d : Option Bool}
    (hnadj : ¬ aoarAdj e4PiRef (e4State a b) (e4State c d)) :
    e4FwdWeightVal eps a b c d = 0 := by
  have h1 : ¬ (a = none ∧ c.isSome ∧ b = d) :=
    fun h ↦ hnadj ((e4_aoarAdj_iff _ _ _ _).mpr (Or.inl h))
  have h2 : ¬ (b = none ∧ d.isSome ∧ a = c) :=
    fun h ↦ hnadj ((e4_aoarAdj_iff _ _ _ _).mpr (Or.inr (Or.inl h)))
  simp only [e4FwdWeightVal, h1, h2, ↓reduceIte]

private lemma e4_bgEdgeWeight_of_lt {eps : ℝ} (heps : 0 ≤ eps) {a b c d : Option Bool}
    (hadj : aoarAdj e4PiRef (e4State a b) (e4State c d))
    (hlt : depth (e4State a b) < depth (e4State c d)) :
    let vHat := idealValue e4PiRef (e4Tau eps)
    let s : ℕ → ℝ := fun k ↦ sCoeff 2 k 1
    (bgEdgeWeight e4PiRef (e4Tau eps) vHat s 1 (e4State a b) (e4State c d) : ℝ) =
      e4FwdWeightVal eps a b c d ∧ e4FwdWeightVal eps c d a b = 0 := by
  intro vHat s
  have hpi : ∀ y, 0 ≤ e4PiRef y := fun _ ↦ by norm_num [e4PiRef]
  have htau : ∀ y, 0 ≤ e4Tau eps y := fun y ↦ by dsimp [e4Tau]; split_ifs <;> linarith
  have hs0 : s 0 = 1 := by dsimp [s]; rw [sCoeff_def]; norm_num
  have hs1 : s 1 = 1 := by dsimp [s]; rw [sCoeff_def]; norm_num
  have hf_lt : (a = none ∧ c.isSome ∧ b = d) ∨ (b = none ∧ d.isSome ∧ a = c) := by
    rw [e4_aoarAdj_iff] at hadj
    rcases hadj with h | h | ⟨rfl, ha, rfl⟩ | ⟨rfl, hb, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [e4_depth, e4_depth] at hlt; cases a <;> simp_all
    · rw [e4_depth, e4_depth] at hlt; cases b <;> simp_all
  refine ⟨?_, e4FwdWeightVal_eq_zero_of_le eps hlt.le⟩
  rw [bgEdgeWeight_def]
  simp only [hadj, hlt, ↓reduceIte]
  rcases hf_lt with ⟨rfl, hc, rfl⟩ | ⟨rfl, hd, rfl⟩
  · obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp hc
    rcases b with _ | y
    · have hval : s 0 * pluggedTiltedMass e4PiRef vHat (e4State (some x) none) *
          vHat (e4State none none) ^ (1 : ℝ) = eps ^ 2 / 8 := by
        dsimp only [vHat]
        rw [hs0, pluggedTiltedMass_idealValue hpi htau, e4_tiltedMass_eval, e4_idealValue_eval]
        simp only [Real.rpow_one]; ring
      have hnn : 0 ≤ s 0 * pluggedTiltedMass e4PiRef vHat (e4State (some x) none) *
          vHat (e4State none none) ^ (1 : ℝ) := hval.symm ▸ by positivity
      simp only [e4_isLeaf_iff, e4_depth, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
      rw [Real.coe_toNNReal _ hnn, hval]
      simp [e4FwdWeightVal]
    · have hval : s (2 - 1) * tiltedMass e4PiRef (e4Tau eps) (e4State (some x) (some y)) =
          if x = y then eps / 4 else 0 := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, hs1, e4_tiltedMass_eval]
        dsimp only; split_ifs <;> ring
      have hnn : 0 ≤ s (2 - 1) * tiltedMass e4PiRef (e4Tau eps) (e4State (some x) (some y)) := by
        rw [hval]; split_ifs <;> linarith
      simp only [e4_isLeaf_iff, Option.isSome_some, ↓reduceIte, and_self]
      rw [Real.coe_toNNReal _ hnn, hval]
      simp [e4FwdWeightVal]
  · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp hd
    rcases a with _ | x
    · have hval : s 0 * pluggedTiltedMass e4PiRef vHat (e4State none (some y)) *
          vHat (e4State none none) ^ (1 : ℝ) = eps ^ 2 / 8 := by
        dsimp only [vHat]
        rw [hs0, pluggedTiltedMass_idealValue hpi htau, e4_tiltedMass_eval, e4_idealValue_eval]
        simp only [Real.rpow_one]; ring
      have hnn : 0 ≤ s 0 * pluggedTiltedMass e4PiRef vHat (e4State none (some y)) *
          vHat (e4State none none) ^ (1 : ℝ) := hval.symm ▸ by positivity
      simp only [e4_isLeaf_iff, e4_depth, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
      rw [Real.coe_toNNReal _ hnn, hval]
      simp [e4FwdWeightVal]
    · have hval : s (2 - 1) * tiltedMass e4PiRef (e4Tau eps) (e4State (some x) (some y)) =
          if x = y then eps / 4 else 0 := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, hs1, e4_tiltedMass_eval]
        dsimp only; split_ifs <;> ring
      have hnn : 0 ≤ s (2 - 1) * tiltedMass e4PiRef (e4Tau eps) (e4State (some x) (some y)) := by
        rw [hval]; split_ifs <;> linarith
      simp only [e4_isLeaf_iff, Option.isSome_some, ↓reduceIte, and_self]
      rw [Real.coe_toNNReal _ hnn, hval]
      by_cases hxy : x = y
      · subst hxy; simp [e4FwdWeightVal]
      · simp [e4FwdWeightVal, hxy, Ne.symm hxy]

private lemma e4_bgEdgeWeight_eq {eps : ℝ} (heps : 0 ≤ eps) (a b c d : Option Bool) :
    let vHat := idealValue e4PiRef (e4Tau eps)
    let s : ℕ → ℝ := fun k ↦ sCoeff 2 k 1
    (bgEdgeWeight e4PiRef (e4Tau eps) vHat s 1 (e4State a b) (e4State c d) : ℝ) =
      e4EdgeVal eps a b c d := by
  intro vHat s
  rcases lt_trichotomy (depth (e4State a b)) (depth (e4State c d)) with hlt | heq | hgt
  · by_cases hadj : aoarAdj e4PiRef (e4State a b) (e4State c d)
    · obtain ⟨h1, h2⟩ := e4_bgEdgeWeight_of_lt heps hadj hlt
      rw [e4EdgeVal, h1, h2, add_zero]
    · rw [bgEdgeWeight_def]; simp [hadj, e4EdgeVal,
        e4FwdWeightVal_eq_zero_of_not_adj eps hadj, e4FwdWeightVal_eq_zero_of_le eps hlt.le]
  · have hnadj : ¬ aoarAdj e4PiRef (e4State a b) (e4State c d) := fun h ↦ by
      rcases aoarAdj_depth_cases h with h1 | h1 <;> omega
    rw [bgEdgeWeight_def]; simp [hnadj, e4EdgeVal,
      e4FwdWeightVal_eq_zero_of_le eps heq.ge, e4FwdWeightVal_eq_zero_of_le eps heq.le]
  · rw [congrArg NNReal.toReal
      ((isConductanceNetwork_bgEdgeWeight e4PiRef (e4Tau eps) vHat s 1).symm
        (e4State a b) (e4State c d)),
      e4EdgeVal, add_comm (e4FwdWeightVal eps a b c d)]
    by_cases hadj : aoarAdj e4PiRef (e4State c d) (e4State a b)
    · obtain ⟨h1, h2⟩ := e4_bgEdgeWeight_of_lt heps hadj hgt
      rw [h1, h2, add_zero]
    · rw [bgEdgeWeight_def]; simp [hadj,
        e4FwdWeightVal_eq_zero_of_not_adj eps hadj, e4FwdWeightVal_eq_zero_of_le eps hgt.le]

private noncomputable def e4DegVal (eps : ℝ) (a b : Option Bool) : ℝ :=
  match a, b with
  | none, none => eps ^ 2 / 2
  | none, some _ => eps ^ 2 / 8 + eps / 4
  | some _, none => eps ^ 2 / 8 + eps / 4
  | some x, some y => if x = y then eps / 2 else 0

private lemma e4_vertexConductance_eq {eps : ℝ} (heps : 0 ≤ eps) (a b : Option Bool) :
    ProbabilityTheory.vertexConductance
        (bgEdgeWeight e4PiRef (e4Tau eps) (idealValue e4PiRef (e4Tau eps))
          (fun k ↦ sCoeff 2 k 1) 1)
        (e4State a b) = e4DegVal eps a b := by
  rw [ProbabilityTheory.vertexConductance_def, e4_sum_state]
  simp_rw [e4_bgEdgeWeight_eq heps, e4_sum_option, e4EdgeVal, e4FwdWeightVal]
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp [e4DegVal] <;> ring

private lemma e4_totalConductance_eq {eps : ℝ} (heps : 0 ≤ eps) :
    ProbabilityTheory.totalConductance
        (bgEdgeWeight e4PiRef (e4Tau eps) (idealValue e4PiRef (e4Tau eps))
          (fun k ↦ sCoeff 2 k 1) 1) = eps ^ 2 + 2 * eps := by
  rw [ProbabilityTheory.totalConductance_def, e4_sum_state]
  simp_rw [e4_vertexConductance_eq heps, e4_sum_option, e4DegVal]
  simp; ring

private lemma e4_isUnbracketed_of_pos {eps : ℝ} (heps : 0 < eps) :
    isUnbracketedGeometricAOARRegular e4PiRef (e4Tau eps)
      (idealValue e4PiRef (e4Tau eps)) 1 (eps / 2) (eps / 2) := by
  have hpi : ∀ y, 0 < e4PiRef y := fun _ ↦ by norm_num [e4PiRef]
  refine (isUnbracketedGeometricAOARRegular_def _ _ _ _ _ _).mpr ⟨?_, by linarith, ?_⟩
  · refine (isKappaAccurate_def _ _ _ _).mpr ⟨le_rfl, fun z _ _ ↦ ?_,
      isTerminalAnchored_idealValue hpi⟩
    simp
  · intro z _ hnl
    rw [e4State_eq z] at hnl ⊢
    rw [e4_isLeaf_iff] at hnl
    rw [e4_idealValue_eval]
    rcases hz0 : z 0 with _ | x <;> rcases hz1 : z 1 with _ | y
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
    · exfalso; apply hnl; rw [hz0, hz1]; exact ⟨rfl, rfl⟩

/-- **Erratum E4 (`ass:main_geometric_aoar_regular`, `main/main_results.tex:77-91`)**:
concrete `n = 2`, `V = Bool`, `λ = 1`, `κ = 1`, `m = M = ε / 2` (`0 < ε`; in particular `< 1` for
`0 < ε ≤ 1`) witness satisfying the literal unbracketed main-text assumption
`isUnbracketedGeometricAOARRegular`, for which:
1. `μ_BG(Y) = 1 / (ε + 2) ≤ 1 / 2`, whereas `M^λ κ n = ε → 0`;
2. `γ(P_BG) ≤ ε / 4` (both `Kernel.spectralGap` and `Matrix.absSpectralGap`), whereas
   `(m / M)^{2λ} / (κ^4 n^2) = 1 / 4`;
3. from `z₀ = embedLeaf (fun _ ↦ true)`, `μ_BG(z₀) = 1 / (2 (ε + 2))` and at `T = 1` the
   leaf-conditioned distribution is `Dirac z₀`, giving `(1 / 2) * tvDist = 1 / 2`. -/
theorem main_geometric_aoar_regular_missing_unit_bracket_counterexample
    {eps : ℝ} (heps0 : 0 < eps) :
    let _ : MeasurableSpace (MaskedState 2 Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState 2 Bool) := ⟨fun _ ↦ trivial⟩
    let piRef : LeafSeq 2 Bool → ℝ := fun _ ↦ 1 / 4
    let tau : LeafSeq 2 Bool → ℝ := fun y ↦ if y 0 = y 1 then eps else 0
    let vHat := idealValue piRef tau
    let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff 2 k 1) 1
    let K_bg := ProbabilityTheory.conductanceKernel c_bg
    let P_bg := K_bg.stdLazyKernel
    let μ_bg := bgStationary piRef tau vHat (fun k ↦ sCoeff 2 k 1) 1
    let z₀ : MaskedState 2 Bool := embedLeaf (fun _ ↦ true)
    (∀ y, 0 ≤ piRef y) ∧ (∑ y : LeafSeq 2 Bool, piRef y = 1) ∧
      (∀ y, 0 ≤ tau y) ∧ 0 < normConst piRef tau ∧
      isUnbracketedGeometricAOARRegular piRef tau vHat 1 (eps / 2) (eps / 2) ∧
      μ_bg.real {z : MaskedState 2 Bool | isLeaf z} = 1 / (eps + 2) ∧
      μ_bg.real {z : MaskedState 2 Bool | isLeaf z} ≤ 1 / 2 ∧
      P_bg.spectralGap μ_bg ≤ eps / 4 ∧
      (conductanceSubMatrix c_bg (posSupportFinset piRef tau)).lazyChain.absSpectralGap ≤ eps / 4 ∧
      μ_bg.real {z₀} = 1 / (2 * (eps + 2)) ∧
      ((P_bg ^ 1) z₀)[|{z : MaskedState 2 Bool | isLeaf z}] = Measure.dirac z₀ ∧
      (1 / 2) * MeasureTheory.tvDist ((P_bg ^ 1) z₀)[|{z : MaskedState 2 Bool | isLeaf z}]
        (tiltedTargetLeafMeasure piRef tau) = 1 / 2 := by
  classical
  intro _ _ piRef tau vHat c_bg K_bg P_bg μ_bg z₀
  have hpi : ∀ y, 0 ≤ piRef y := fun _ ↦ by norm_num [piRef]
  have hpi_sum : ∑ y : LeafSeq 2 Bool, piRef y = 1 := by
    rw [e4_sum_leaf]; norm_num [piRef]
  have htau : ∀ y, 0 ≤ tau y := fun y ↦ by dsimp [tau]; split_ifs <;> linarith
  have hZ : 0 < normConst piRef tau := by
    change 0 < normConst e4PiRef (e4Tau eps); rw [e4_normConst]; linarith
  have hreg : isUnbracketedGeometricAOARRegular piRef tau vHat 1 (eps / 2) (eps / 2) :=
    e4_isUnbracketed_of_pos heps0
  have hacc := ((isUnbracketedGeometricAOARRegular_def _ _ _ _ _ _).mp hreg).1
  have hs_pos : ∀ k, k < 2 → 0 < sCoeff 2 k 1 := fun k hk ↦
    sCoeff_pos (n := 2) (k := k) (r := 1) (by omega)
  have hbg_st := bg_aoar_stationarity hpi htau (isKappaAccurate_nonneg hpi htau hacc) (by omega) hZ
    hs_pos 1 zero_le_one
  have _ : IsProbabilityMeasure μ_bg := hbg_st.2.2.2.1
  have htot : ProbabilityTheory.totalConductance c_bg = eps ^ 2 + 2 * eps :=
    e4_totalConductance_eq heps0.le
  have htot_pos : 0 < ProbabilityTheory.totalConductance c_bg := by rw [htot]; positivity
  have hvc : ∀ a b : Option Bool,
      ProbabilityTheory.vertexConductance c_bg (e4State a b) = e4DegVal eps a b :=
    e4_vertexConductance_eq heps0.le
  have hew : ∀ a b c d : Option Bool,
      (c_bg (e4State a b) (e4State c d) : ℝ) = e4EdgeVal eps a b c d :=
    e4_bgEdgeWeight_eq heps0.le
  have hμ_leaf : μ_bg.real {z : MaskedState 2 Bool | isLeaf z} = 1 / (eps + 2) := by
    dsimp only [μ_bg]
    rw [bgStationary_def, conductance_stationary_real_eq htot_pos, htot, Finset.sum_filter,
      e4_sum_state]
    simp_rw [Set.mem_ofPred_eq, e4_isLeaf_iff, hvc]
    have hnum : (∑ x : Option Bool, ∑ y : Option Bool,
        if x.isSome = true ∧ y.isSome = true then e4DegVal eps x y else 0) = eps := by
      simp [e4DegVal]
    rw [hnum]
    field_simp [heps0.ne', (show eps + 2 ≠ 0 by linarith)]
  have hμ_leaf_le : μ_bg.real {z : MaskedState 2 Bool | isLeaf z} ≤ 1 / 2 := by
    rw [hμ_leaf, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let a₁ := e4State (some true) none
  let a₂ := e4State none (some true)
  let a₃ := e4State (some true) (some true)
  let A : Set (MaskedState 2 Bool) := {a₁, a₂, a₃}
  have h12 : a₁ ≠ a₂ := fun h ↦ by simpa [a₁, a₂, e4State] using congrFun h 0
  have h13 : a₁ ≠ a₃ := fun h ↦ by simpa [a₁, a₃, e4State] using congrFun h 1
  have h23 : a₂ ≠ a₃ := fun h ↦ by simpa [a₂, a₃, e4State] using congrFun h 0
  have hfA : Finset.univ.filter (· ∈ A) = {a₁, a₂, a₃} := by
    ext z; simp [A]
  have hvolA : (∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_bg z) =
      eps ^ 2 / 4 + eps := by
    rw [hfA, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    dsimp only [a₁, a₂, a₃]
    rw [hvc, hvc, hvc]
    simp only [e4DegVal, ↓reduceIte]
    ring
  have hcutA : (∑ z ∈ Finset.univ.filter (· ∈ A),
      ∑ u ∈ Finset.univ.filter (· ∉ A), (c_bg z u : ℝ)) = eps ^ 2 / 4 := by
    rw [hfA, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp_rw [Finset.sum_filter, e4_sum_state]
    dsimp only [a₁, a₂, a₃]
    simp_rw [hew]
    have hmemA : ∀ x y : Option Bool,
        e4State x y ∉ A ↔ ¬ ((x = some true ∧ y = none) ∨ (x = none ∧ y = some true) ∨
          (x = some true ∧ y = some true)) := fun x y ↦ by
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine not_congr (or_congr ?_ (or_congr ?_ ?_))
      · constructor
        · intro h; exact ⟨by simpa [a₁, e4State] using congrFun h 0,
            by simpa [a₁, e4State] using congrFun h 1⟩
        · rintro ⟨rfl, rfl⟩; rfl
      · constructor
        · intro h; exact ⟨by simpa [a₂, e4State] using congrFun h 0,
            by simpa [a₂, e4State] using congrFun h 1⟩
        · rintro ⟨rfl, rfl⟩; rfl
      · constructor
        · intro h; exact ⟨by simpa [a₃, e4State] using congrFun h 0,
            by simpa [a₃, e4State] using congrFun h 1⟩
        · rintro ⟨rfl, rfl⟩; rfl
    simp_rw [hmemA, e4_sum_option, e4EdgeVal, e4FwdWeightVal]
    simp only [reduceCtorEq, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      Option.some.injEq, and_true, and_false, ↓reduceIte,
      not_true_eq_false, not_false_eq_true, or_self, or_true, or_false]
    ring
  have hμA_eq : μ_bg.real A = (eps ^ 2 / 4 + eps) / (eps ^ 2 + 2 * eps) := by
    dsimp only [μ_bg]
    rw [bgStationary_def, conductance_stationary_real_eq htot_pos A, hvolA, htot]
  have hμA_pos : 0 < μ_bg.real A := by rw [hμA_eq]; positivity
  have hμA_half : μ_bg.real A ≤ 1 / 2 := by
    rw [hμA_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg eps]
  have hne : {B : Set (MaskedState 2 Bool) | 0 < μ_bg.real B ∧ μ_bg.real B ≤ 1 / 2}.Nonempty :=
    ⟨A, hμA_pos, hμA_half⟩
  have hK_bot_le : K_bg.bottleneckRatio μ_bg ≤ eps / 4 := by
    have hle := ProbabilityTheory.Kernel.bottleneckRatio_le_conductanceRatio K_bg μ_bg hμA_pos
      hμA_half
    have hcr : K_bg.conductanceRatio μ_bg A = (eps ^ 2 / 4) / (eps ^ 2 / 4 + eps) := by
      dsimp only [μ_bg]
      rw [bgStationary_def, conductance_conductanceRatio_eq htot_pos A, hcutA, hvolA]
    rw [hcr] at hle
    have h4 : (eps ^ 2 / 4) / (eps ^ 2 / 4 + eps) ≤ eps / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg eps]
    exact hle.trans h4
  have hP_bot_le : P_bg.bottleneckRatio μ_bg ≤ eps / 8 := by
    dsimp only [P_bg]
    rw [ProbabilityTheory.Kernel.bottleneckRatio_stdLazyKernel K_bg μ_bg hne]
    linarith
  have hrev_bg : K_bg.IsReversible μ_bg := by
    have h0 := ProbabilityTheory.isReversible_conductanceKernel
      (isConductanceNetwork_bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff 2 k 1) 1)
    rw [ProbabilityTheory.Kernel.isReversible_iff_singleton] at h0 ⊢
    exact fun u v ↦ by
      simp only [μ_bg, bgStationary_def, smul_apply, smul_eq_mul, mul_assoc]
      exact congrArg (_ * ·) (h0 u v)
  have hP_gap_le : P_bg.spectralGap μ_bg ≤ eps / 4 :=
    (hrev_bg.stdLazyKernel.spectralGap_le_two_mul_bottleneckRatio).trans (by linarith)
  have hP_abs_le :
      (conductanceSubMatrix c_bg (posSupportFinset piRef tau)).lazyChain.absSpectralGap ≤
        eps / 4 := by
    have hout : ∀ z ∉ posSupportFinset piRef tau, ∀ u, c_bg z u = 0 := fun z hz u ↦
      bgEdgeWeight_eq_zero_of_notMem_posSupport hpi htau hacc _ 1 (by simpa using hz) u
    have hdeg : ∀ z ∈ posSupportFinset piRef tau, 0 < ProbabilityTheory.vertexConductance c_bg z :=
      fun z hz ↦ bgWeightedDegree_pos_of_mem_posSupport hpi htau hacc hs_pos 1 (by omega)
        (by simpa using hz)
    have hS_ne : (posSupportFinset piRef tau).Nonempty :=
      ⟨rootState 2 Bool, mem_posSupportFinset_iff.mpr (rootState_mem_posSupport hpi htau hZ)⟩
    have heq := spectralGap_stdLazyKernel_eq_absSpectralGap_conductanceSubMatrix
      (isConductanceNetwork_bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff 2 k 1) 1)
      hout hdeg hS_ne
    rw [← bgStationary_def] at heq
    exact heq ▸ hP_gap_le
  have hz₀_eq : z₀ = e4State (some true) (some true) := by
    ext i; fin_cases i <;> simp [z₀, e4State, embedLeaf_apply]
  have hz₀_mass : μ_bg.real {z₀} = 1 / (2 * (eps + 2)) := by
    dsimp only [μ_bg]
    rw [bgStationary_def, conductance_stationary_real_singleton htot_pos z₀, htot, hz₀_eq, hvc]
    simp only [e4DegVal, ↓reduceIte]
    field_simp [heps0.ne', (show eps + 2 ≠ 0 by linarith)]
  have hcond_dirac : ((P_bg ^ 1) z₀)[|{z : MaskedState 2 Bool | isLeaf z}] = Measure.dirac z₀ := by
    let Y : Set (MaskedState 2 Bool) := {z : MaskedState 2 Bool | isLeaf z}
    have hY_meas : MeasurableSet Y := MeasurableSet.of_discrete
    have hdeg_z₀ : 0 < ProbabilityTheory.vertexConductance c_bg z₀ := by
      rw [hz₀_eq, hvc]; simp [e4DegVal]; linarith
    have hz₀_leaf : isLeaf z₀ := isLeaf_embedLeaf _
    have hK_leaf0 : ∀ u ∈ Y, K_bg z₀ {u} = 0 := fun u hu ↦ by
      have hnadj : ¬ aoarAdj piRef z₀ u := fun h ↦ by
        rcases aoarAdj_depth_cases h with hd | hd <;>
          [exact absurd (depth_embedLeaf (fun _ : Fin 2 ↦ true) ▸ hd ▸ depth_le u) (by omega);
           exact absurd (depth_eq_iff_isLeaf.mpr hu ▸ depth_embedLeaf (fun _ : Fin 2 ↦ true) ▸ hd)
             (by omega)]
      dsimp only [K_bg]
      rw [ProbabilityTheory.conductanceKernel_apply_singleton_of_pos hdeg_z₀ u]
      simp [c_bg, bgEdgeWeight_def, hnadj]
    have hKY0 : (K_bg z₀) Y = 0 := by
      have hbi : (⋃ u ∈ Finset.univ.filter (· ∈ Y), ({u} : Set (MaskedState 2 Bool))) = Y := by
        ext w; simp
      rw [← hbi, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _)]
      exact Finset.sum_eq_zero fun u hu ↦ hK_leaf0 u (Finset.mem_filter.mp hu).2
    have hPY : ((P_bg ^ 1) z₀) Y = (1 / 2 : ℝ≥0∞) := by
      rw [pow_one]; dsimp only [P_bg]
      rw [ProbabilityTheory.Kernel.stdLazyKernel_apply_set, Measure.dirac_apply_of_mem hz₀_leaf,
        hKY0]
      simp
    have hPY_sub : ∀ z : MaskedState 2 Bool,
        ((P_bg ^ 1) z₀) (Y ∩ {z}) = (1 / 2 : ℝ≥0∞) * Measure.dirac z₀ {z} := fun z ↦ by
      rw [pow_one]; dsimp only [P_bg]
      rw [ProbabilityTheory.Kernel.stdLazyKernel_apply_set]
      have hK_sub : (K_bg z₀) (Y ∩ {z}) = 0 := by
        by_cases hz : z ∈ Y
        · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hz), hK_leaf0 z hz]
        · rw [Set.inter_singleton_eq_empty.mpr hz, measure_empty]
      have hdir_sub : Measure.dirac z₀ (Y ∩ {z}) = Measure.dirac z₀ {z} := by
        by_cases hzz : z = z₀
        · subst hzz
          rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hz₀_leaf)]
        · rw [Measure.dirac_apply' _ ((hY_meas.inter (measurableSet_singleton z))),
            Measure.dirac_apply' _ (measurableSet_singleton z)]
          have h1 : z₀ ∉ Y ∩ {z} := fun hm ↦ hzz (Set.mem_singleton_iff.mp hm.2).symm
          have h2 : z₀ ∉ ({z} : Set (MaskedState 2 Bool)) := fun hm ↦ hzz hm.symm
          simp [h1, h2]
      rw [hK_sub, hdir_sub]; simp
    apply Measure.ext_iff_singleton.mpr; intro z
    rw [ProbabilityTheory.cond_apply hY_meas, hPY, hPY_sub z, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have _ : IsProbabilityMeasure (tiltedTargetLeafMeasure piRef tau) :=
    isProbabilityMeasure_tiltedTargetLeafMeasure hpi htau hZ
  have htv_eq :
      (1 / 2) * MeasureTheory.tvDist ((P_bg ^ 1) z₀)[|{z : MaskedState 2 Bool | isLeaf z}]
        (tiltedTargetLeafMeasure piRef tau) = 1 / 2 := by
    rw [hcond_dirac, MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, e4_sum_state]
    simp_rw [e4_sum_option]
    have hdir_real : ∀ a b : Option Bool, (Measure.dirac z₀).real {e4State a b} =
        if a = some true ∧ b = some true then 1 else 0 := fun a b ↦ by
      have heq : e4State a b = z₀ ↔ a = some true ∧ b = some true := by
        rw [hz₀_eq]
        exact ⟨fun h ↦ ⟨by simpa [e4State] using congrFun h 0,
            by simpa [e4State] using congrFun h 1⟩,
          fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
      by_cases h : a = some true ∧ b = some true
      · rcases h with ⟨rfl, rfl⟩
        simp [Measure.real_def, hz₀_eq]
      · rw [ite_eq_right h, Measure.real_def,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (fun hm ↦ h (heq.mp (Set.mem_singleton_iff.mp hm).symm)),
          ENNReal.toReal_zero]
    have htil_leaf : ∀ x y : Bool,
        (tiltedTargetLeafMeasure piRef tau).real {e4State (some x) (some y)} =
          if x = y then 1 / 2 else 0 := fun x y ↦ by
      rw [e4State_embedLeaf, tiltedTargetLeafMeasure_real_embedLeaf hpi htau, tiltedTarget_def]
      simp only [hZ.ne', ↓reduceIte]
      change (e4PiRef (e4Leaf x y) * e4Tau eps (e4Leaf x y)) /
        normConst e4PiRef (e4Tau eps) = _
      rw [e4_normConst, e4PiRef, e4Tau_e4Leaf]
      by_cases hxy : x = y <;> simp [hxy]; field_simp [heps0.ne']; ring
    have htil_nl : ∀ a b : Option Bool, ¬ (a.isSome ∧ b.isSome) →
        (tiltedTargetLeafMeasure piRef tau).real {e4State a b} = 0 := fun a b hnl ↦
      tiltedTargetLeafMeasure_real_singleton_of_not_isLeaf piRef tau
        (mt (e4_isLeaf_iff a b).mp hnl)
    simp only [hdir_real, htil_leaf]
    rw [htil_nl none none (by simp), htil_nl none (some true) (by simp),
      htil_nl none (some false) (by simp), htil_nl (some true) none (by simp),
      htil_nl (some false) none (by simp)]
    norm_num
  exact ⟨hpi, hpi_sum, htau, hZ, hreg, hμ_leaf, hμ_leaf_le, hP_gap_le, hP_abs_le, hz₀_mass,
    hcond_dirac, htv_eq⟩

/-- Universal negation of `thm:leaf mass probability` when `ass:main_geometric_aoar_regular` omits
the unit bracket `m ≤ 1 ≤ M`. -/
theorem not_leaf_mass_probability_without_unit_bracket :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (V : Type) [Fintype V] [DecidableEq V]
        [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
        (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (kappa m M lam : ℝ),
        (∀ y, 0 ≤ piRef y) → (∑ y : LeafSeq n V, piRef y = 1) →
        (∀ y, 0 ≤ tau y) → 0 < normConst piRef tau →
        isUnbracketedGeometricAOARRegular piRef tau vHat kappa m M → 0 ≤ lam →
        1 / (C * M ^ lam * kappa * (n : ℝ)) ≤
          (bgStationary piRef tau vHat (fun k ↦ sCoeff n k 1) lam).real
            {z : MaskedState n V | isLeaf z} := by
  rintro ⟨C, hC, hforall⟩
  let _ : MeasurableSpace (MaskedState 2 Bool) := ⊤
  let _ : MeasurableSingletonClass (MaskedState 2 Bool) := ⟨fun _ ↦ trivial⟩
  let eps : ℝ := min 1 (1 / C)
  have heps0 : 0 < eps := lt_min zero_lt_one (one_div_pos.mpr hC)
  have hCeps : C * eps ≤ 1 := by
    calc C * eps ≤ C * (1 / C) := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / C)) hC.le
      _ = 1 := mul_one_div_cancel hC.ne'
  obtain ⟨hpi, hpi_sum, htau, hZ, hreg, _, hμ_le, _, _, _, _, _⟩ :=
    main_geometric_aoar_regular_missing_unit_bracket_counterexample heps0
  have hbd := hforall 2 (by omega) Bool (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0)
    (idealValue (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0))
    1 (eps / 2) (eps / 2) 1 hpi hpi_sum htau hZ hreg zero_le_one
  rw [Real.rpow_one, mul_one] at hbd
  have hbd' : 1 / (C * eps) ≤ 1 / 2 := by
    calc 1 / (C * eps) = 1 / (C * (eps / 2) * 2) := by ring
      _ ≤ (bgStationary (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0)
          (idealValue (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0))
          (fun k ↦ sCoeff 2 k 1) 1).real {z : MaskedState 2 Bool | isLeaf z} := hbd
      _ ≤ 1 / 2 := hμ_le
  have h1_le : (1 : ℝ) ≤ 1 / (C * eps) := (one_le_div (mul_pos hC heps0)).mpr hCeps
  linarith

/-- Universal negation of `thm:main_aoar_sampler_guarantee` when `ass:main_geometric_aoar_regular`
omits the unit bracket `m ≤ 1 ≤ M`. -/
theorem not_main_aoar_sampler_guarantee_without_unit_bracket :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ (V : Type) [Fintype V] [DecidableEq V]
        [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
        (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (kappa m M lam : ℝ),
        (∀ y, 0 ≤ piRef y) → (∑ y : LeafSeq n V, piRef y = 1) →
        (∀ y, 0 ≤ tau y) → 0 < normConst piRef tau →
        isUnbracketedGeometricAOARRegular piRef tau vHat kappa m M → 0 ≤ lam →
        let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam
        let P_bg := (ProbabilityTheory.conductanceKernel c_bg).stdLazyKernel
        let μ_bg := bgStationary piRef tau vHat (fun k ↦ sCoeff n k 1) lam
        c * (m / M) ^ (2 * lam) / (kappa ^ 4 * (n : ℝ) ^ 2) ≤ P_bg.spectralGap μ_bg := by
  rintro ⟨c, hc, hforall⟩
  let _ : MeasurableSpace (MaskedState 2 Bool) := ⊤
  let _ : MeasurableSingletonClass (MaskedState 2 Bool) := ⟨fun _ ↦ trivial⟩
  let eps : ℝ := min 1 (c / 2)
  have heps0 : 0 < eps := lt_min zero_lt_one (half_pos hc)
  have heps_c : eps ≤ c / 2 := min_le_right 1 (c / 2)
  obtain ⟨hpi, hpi_sum, htau, hZ, hreg, _, _, hgap_le, _, _, _, _⟩ :=
    main_geometric_aoar_regular_missing_unit_bracket_counterexample heps0
  have hbd := hforall 2 (by omega) Bool (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0)
    (idealValue (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0))
    1 (eps / 2) (eps / 2) 1 hpi hpi_sum htau hZ hreg zero_le_one
  rw [div_self (half_pos heps0).ne', Real.one_rpow, mul_one] at hbd
  norm_num at hbd
  linarith

/-- Universal negation of general-start `cor:mixing time main` when
`ass:main_geometric_aoar_regular` omits the unit bracket `m ≤ 1 ≤ M`. -/
theorem not_mixing_time_without_unit_bracket :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (V : Type) [Fintype V] [DecidableEq V]
        [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
        (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (kappa m M lam : ℝ),
        (∀ y, 0 ≤ piRef y) → (∑ y : LeafSeq n V, piRef y = 1) →
        (∀ y, 0 ≤ tau y) → 0 < normConst piRef tau →
        isUnbracketedGeometricAOARRegular piRef tau vHat kappa m M → 0 ≤ lam →
        let c_bg := bgEdgeWeight piRef tau vHat (fun k ↦ sCoeff n k 1) lam
        let P_bg := (ProbabilityTheory.conductanceKernel c_bg).stdLazyKernel
        let μ_bg := bgStationary piRef tau vHat (fun k ↦ sCoeff n k 1) lam
        ∀ (z₀ : MaskedState n V) (δ : ℝ), 0 < μ_bg.real {z₀} → 0 < δ → ∀ T : ℕ,
          C * (M / m) ^ (2 * lam) * kappa ^ 4 * (n : ℝ) ^ 2 *
              Real.log (M ^ lam * kappa * (n : ℝ) / (δ * μ_bg.real {z₀})) ≤ (T : ℝ) →
            (1 / 2) * MeasureTheory.tvDist
              ((P_bg ^ T) z₀)[|{z : MaskedState n V | isLeaf z}]
              (tiltedTargetLeafMeasure piRef tau) ≤ δ := by
  rintro ⟨C, hC, hforall⟩
  let _ : MeasurableSpace (MaskedState 2 Bool) := ⊤
  let _ : MeasurableSingletonClass (MaskedState 2 Bool) := ⟨fun _ ↦ trivial⟩
  let eps : ℝ := 1 / 32
  have heps0 : 0 < eps := by norm_num [eps]
  obtain ⟨hpi, hpi_sum, htau, hZ, hreg, _, _, _, _, hz₀_mass, _, htv_eq⟩ :=
    main_geometric_aoar_regular_missing_unit_bracket_counterexample heps0
  let z₀ : MaskedState 2 Bool := embedLeaf (fun _ ↦ true)
  have hz₀_pos : 0 < (bgStationary (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0)
      (idealValue (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0))
      (fun k ↦ sCoeff 2 k 1) 1).real {z₀} := by rw [hz₀_mass]; norm_num [eps]
  have harg : (eps / 2) ^ (1 : ℝ) * 1 * (2 : ℝ) /
      ((1 / 4 : ℝ) * (1 / (2 * (eps + 2)))) = 65 / 128 := by norm_num [eps]
  have hlog_neg : Real.log (65 / 128) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hT_le :
      C * ((eps / 2) / (eps / 2)) ^ (2 * (1 : ℝ)) * (1 : ℝ) ^ 4 * (2 : ℝ) ^ 2 *
          Real.log ((eps / 2) ^ (1 : ℝ) * 1 * (2 : ℝ) /
            ((1 / 4 : ℝ) * (bgStationary (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0)
              (idealValue (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0))
              (fun k ↦ sCoeff 2 k 1) 1).real {z₀})) ≤ (1 : ℕ) := by
    rw [hz₀_mass, harg, div_self (half_pos heps0).ne', Real.one_rpow, mul_one]
    have hmul : C * 1 ^ 4 * (2 : ℝ) ^ 2 * Real.log (65 / 128) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_neg
    norm_num at hmul ⊢
    linarith
  have hres := hforall 2 (by omega) Bool (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0)
    (idealValue (fun _ ↦ 1 / 4) (fun y ↦ if y 0 = y 1 then eps else 0))
    1 (eps / 2) (eps / 2) 1 hpi hpi_sum htau hZ hreg zero_le_one z₀ (1 / 4) hz₀_pos
    (by norm_num) 1 hT_le
  rw [htv_eq] at hres
  linarith

end ErratumE4

end Papers.arxiv_2606_28301

end

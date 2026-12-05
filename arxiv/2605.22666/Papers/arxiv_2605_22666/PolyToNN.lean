module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.arxiv_2605_22666.Defs

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Exact Neural Representation of Polynomials and Polynomial-to-Network Realization

This module formalizes Section 4 of Balázs Szegedy, *"Holographic functions and neural networks"*,
`arXiv:2605.22666v1`. Using `NeuralNetwork.clipIcc` ($\chi$) and `NeuralNetwork.clipSq` ($\psi$),
we construct Szegedy's four-neuron multiplication gadget, iterated monomial networks, parallel
bounded-degree polynomial realizations, first-layer clipped affine precomposition, and the
implication from the $(K, \varepsilon)$-polynomial property to the $(K', \varepsilon)$-bounded
neural-network property.

## Main declarations

* `NeuralNetwork.NeuralDAG.addMulModule`, `NeuralNetwork.NeuralDAG.IsAcyclic.addMulModule`,
  `NeuralNetwork.NeuralDAG.IsAcyclic.evalReal_addMulModule`: four-neuron multiplication extension.
* `NeuralNetwork.CoordProdVert`, `NeuralNetwork.coordProdDAG`, `NeuralNetwork.monomialDAG`,
  `NeuralNetwork.evalReal_monomialDAG`: iterated multiplication networks for monomials.
* `NeuralNetwork.highDegMonomials`, `NeuralNetwork.PolyVert`, `NeuralNetwork.polyDAG`,
  `NeuralNetwork.universalPolyBound`,
  `NeuralNetwork.exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial`,
  `NeuralNetwork.exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial_witness_mul`: exact neural
  realization of $y \mapsto \chi(Q(y))$ on $[0, 1]^d$ and degree-`2` non-vacuity witness.
* `NeuralNetwork.NeuralDAG.compFirstLayer`,
  `NeuralNetwork.NeuralDAG.IsAcyclic.evalReal_compFirstLayer`,
  `NeuralNetwork.NeuralDAG.HasComplexityLe.compFirstLayer`: first-layer `clipIcc` precomposition.
* `BooleanFunction.rescaleMvPoly`, `BooleanFunction.totalDegree_rescaleMvPoly_le`,
  `BooleanFunction.mvPolyL1Norm_rescaleMvPoly_le`, `BooleanFunction.eval_rescaleMvPoly`: bounds on
  $Q(y) = p(2Ky - K)$.
* `BooleanFunction.exists_hasBoundedNNProperty_of_hasPolynomialProperty`,
  `BooleanFunction.exists_hasBoundedNNProperty_of_hasPolynomialProperty_Ioo`,
  `BooleanFunction.exists_hasBoundedNNProperty_witness_and`: polynomial-to-network implication and
  non-vacuity witness.

## Source correspondence

* `holoarxiv.tex` (`arXiv:2605.22666v1`), Section 4 (lines 400–551):
  - Lemma `\label{lem:universal}` (lines 404–479):
    `NeuralNetwork.exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial`.
  - Proposition `\label{prop:poly-nn}` (lines 481–550) and Theorem `\label{thm:main}`(b) (line 218):
    `BooleanFunction.exists_hasBoundedNNProperty_of_hasPolynomialProperty`,
    `BooleanFunction.exists_hasBoundedNNProperty_of_hasPolynomialProperty_Ioo`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace NeuralNetwork

/-! ### 1. Four-Neuron Multiplication Gadget and `NeuralDAG.addMulModule` -/

section MulModule

private lemma mul_mem_Icc_zero_one {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

private lemma prod_mem_Icc_zero_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i ∈ s, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_Icc_zero_one (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

private def mulModPreds {U : Type*} (u₁ u₂ : U) (emb3 : Fin 4 ↪ U) (k : Fin 4) : Finset U := by
  classical
  exact if k = 0 then {u₁, u₂}
    else if k = 1 then {u₁}
    else if k = 2 then {u₂}
    else ({0, 1, 2} : Finset (Fin 4)).map emb3

private def mulModWeight {U : Type*} (u₁ u₂ : U) (emb3 : Fin 4 ↪ U) (k : Fin 4) (w : U) : ℝ := by
  classical
  exact if k = 0 then (if w = u₁ then (1 / 2 : ℝ) else 0) + (if w = u₂ then (1 / 2 : ℝ) else 0)
    else if k = 1 then (if w = u₁ then 1 else 0)
    else if k = 2 then (if w = u₂ then 1 else 0)
    else if w = emb3 0 then 2
    else if w = emb3 1 then -(1 / 2 : ℝ)
    else if w = emb3 2 then -(1 / 2 : ℝ)
    else 0

private def mulModAct (k : Fin 4) : ℝ → ℝ := if k = 3 then clipIcc else clipSq

private lemma mulModAct_mem_Icc (k : Fin 4) (t : ℝ) : mulModAct k t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [mulModAct]; split_ifs
  · exact clipIcc_mem_Icc t
  · exact clipSq_mem_Icc t

private lemma lipschitzWith_mulModAct (k : Fin 4) : LipschitzWith 2 (mulModAct k) := by
  dsimp only [mulModAct]; split_ifs
  · exact lipschitzWith_clipIcc.weaken (by norm_num)
  · exact lipschitzWith_clipSq

private lemma mem_mulModPreds_of_ne_three {U : Type*} {u₁ u₂ w : U} {emb3 : Fin 4 ↪ U}
    {k : Fin 4} (hk : k ≠ 3) (hw : w ∈ mulModPreds u₁ u₂ emb3 k) : w = u₁ ∨ w = u₂ := by
  classical
  dsimp only [mulModPreds] at hw
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simpa using hw
  · have h10 : (1 : Fin 4) ≠ 0 := by decide
    left; simpa [h10] using hw
  · have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    right; simpa [h20, h21] using hw
  · exact absurd rfl hk

private lemma mem_mulModPreds_three {U : Type*} {u₁ u₂ w : U} {emb3 : Fin 4 ↪ U}
    (hw : w ∈ mulModPreds u₁ u₂ emb3 3) : ∃ j : Fin 4, j ≠ 3 ∧ emb3 j = w := by
  classical
  dsimp only [mulModPreds] at hw
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  simp only [h30, h31, h32, ↓reduceIte, Finset.mem_map] at hw
  rcases hw with ⟨j, hj, rfl⟩
  exact ⟨j, fun h ↦ absurd (h ▸ hj) (by decide), rfl⟩

private lemma sum_half_pair {U : Type*} [DecidableEq U] (u₁ u₂ : U) (z : U → ℝ) :
    ∑ w ∈ ({u₁, u₂} : Finset U),
        ((if w = u₁ then (1 / 2 : ℝ) else 0) + (if w = u₂ then (1 / 2 : ℝ) else 0)) * z w =
      (z u₁ + z u₂) / 2 := by
  have h1 : u₁ ∈ ({u₁, u₂} : Finset U) := Finset.mem_insert_self u₁ {u₂}
  have h2 : u₂ ∈ ({u₁, u₂} : Finset U) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', h1, h2,
    ite_true]
  ring

private lemma sum_mulModWeight_zero {U : Type*} (u₁ u₂ : U) (emb3 : Fin 4 ↪ U) (z : U → ℝ) :
    ∑ w ∈ mulModPreds u₁ u₂ emb3 0, mulModWeight u₁ u₂ emb3 0 w * z w = (z u₁ + z u₂) / 2 := by
  classical
  dsimp only [mulModPreds, mulModWeight]; simp only [↓reduceIte]
  convert sum_half_pair u₁ u₂ z

private lemma sum_mulModWeight_one {U : Type*} (u₁ u₂ : U) (emb3 : Fin 4 ↪ U) (z : U → ℝ) :
    ∑ w ∈ mulModPreds u₁ u₂ emb3 1, mulModWeight u₁ u₂ emb3 1 w * z w = z u₁ := by
  classical dsimp only [mulModPreds, mulModWeight]; simp [show (1 : Fin 4) ≠ 0 by decide]

private lemma sum_mulModWeight_two {U : Type*} (u₁ u₂ : U) (emb3 : Fin 4 ↪ U) (z : U → ℝ) :
    ∑ w ∈ mulModPreds u₁ u₂ emb3 2, mulModWeight u₁ u₂ emb3 2 w * z w = z u₂ := by
  classical
  dsimp only [mulModPreds, mulModWeight]
  simp [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]

private lemma sum_mulModWeight_three {U : Type*} (u₁ u₂ : U) (emb3 : Fin 4 ↪ U) (z : U → ℝ) :
    ∑ w ∈ mulModPreds u₁ u₂ emb3 3, mulModWeight u₁ u₂ emb3 3 w * z w =
      2 * z (emb3 0) - (1 / 2 : ℝ) * z (emb3 1) - (1 / 2 : ℝ) * z (emb3 2) := by
  classical
  dsimp only [mulModPreds, mulModWeight]
  simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, Finset.sum_map, emb3.injective.eq_iff]
  rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton]
  norm_num; ring

private lemma sum_abs_mulModWeight_le {U : Type*} (u₁ u₂ : U) (emb3 : Fin 4 ↪ U) (k : Fin 4) :
    ∑ w ∈ mulModPreds u₁ u₂ emb3 k, |mulModWeight u₁ u₂ emb3 k w| ≤ 3 := by
  classical
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · have hnn : ∀ w : U, 0 ≤ mulModWeight u₁ u₂ emb3 0 w := fun w ↦ by
      dsimp only [mulModWeight]; simp only [↓reduceIte]; positivity
    have heq : ∑ w ∈ mulModPreds u₁ u₂ emb3 0, |mulModWeight u₁ u₂ emb3 0 w| =
        ∑ w ∈ mulModPreds u₁ u₂ emb3 0, mulModWeight u₁ u₂ emb3 0 w * 1 :=
      Finset.sum_congr rfl fun w _ ↦ by rw [abs_of_nonneg (hnn w), mul_one]
    rw [heq, sum_mulModWeight_zero]; norm_num
  · dsimp only [mulModPreds, mulModWeight]
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]; rw [Finset.sum_singleton]; norm_num
  · dsimp only [mulModPreds, mulModWeight]
    simp only [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    rw [Finset.sum_singleton]; norm_num
  · dsimp only [mulModPreds, mulModWeight]
    simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, Finset.sum_map, emb3.injective.eq_iff]
    rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton]
    norm_num

private lemma polarization_clipIcc_eq_mul {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    clipIcc (2 * clipSq ((a + b) / 2) - (1 / 2 : ℝ) * clipSq a - (1 / 2 : ℝ) * clipSq b) =
      a * b := by
  have hab : (a + b) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  rw [clipSq_of_mem_Icc hab, clipSq_of_mem_Icc ha, clipSq_of_mem_Icc hb]
  have hpol : 2 * ((a + b) / 2) ^ 2 - (1 / 2 : ℝ) * a ^ 2 - (1 / 2 : ℝ) * b ^ 2 = a * b := by ring
  rw [hpol, clipIcc_of_mem_Icc (mul_mem_Icc_zero_one ha hb)]

private lemma evalVertex_mulMod {d : ℕ} {W : Type*} [Finite W] {net : NeuralDAG d W}
    (hacyc : net.IsAcyclic) (emb : Fin 4 ↪ W) (u₁ u₂ : Fin d ⊕ W) (x : Fin d → ℝ)
    (hpreds : ∀ k, net.preds (emb k) =
      mulModPreds u₁ u₂ (emb.trans ⟨Sum.inr, Sum.inr_injective⟩) k)
    (hbias : ∀ k, net.bias (emb k) = 0)
    (hweight : ∀ k w, net.weight (emb k) w =
      mulModWeight u₁ u₂ (emb.trans ⟨Sum.inr, Sum.inr_injective⟩) k w)
    (hact : ∀ k, net.act (emb k) = mulModAct k)
    (hu₁ : net.evalVertex x u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : net.evalVertex x u₂ ∈ Set.Icc (0 : ℝ) 1) :
    net.evalVertex x (Sum.inr (emb 3)) = net.evalVertex x u₁ * net.evalVertex x u₂ := by
  let emb3 : Fin 4 ↪ Fin d ⊕ W := emb.trans ⟨Sum.inr, Sum.inr_injective⟩
  have hv0 : net.evalVertex x (emb3 0) =
      clipSq ((net.evalVertex x u₁ + net.evalVertex x u₂) / 2) := by
    change net.evalVertex x (Sum.inr (emb 0)) = _
    rw [hacyc.evalVertex_inr, hact, hbias, zero_add, hpreds]
    simp_rw [hweight]; rw [sum_mulModWeight_zero]; rfl
  have hv1 : net.evalVertex x (emb3 1) = clipSq (net.evalVertex x u₁) := by
    change net.evalVertex x (Sum.inr (emb 1)) = _
    rw [hacyc.evalVertex_inr, hact, hbias, zero_add, hpreds]
    simp_rw [hweight]; rw [sum_mulModWeight_one]; rfl
  have hv2 : net.evalVertex x (emb3 2) = clipSq (net.evalVertex x u₂) := by
    change net.evalVertex x (Sum.inr (emb 2)) = _
    rw [hacyc.evalVertex_inr, hact, hbias, zero_add, hpreds]
    simp_rw [hweight]; rw [sum_mulModWeight_two]; rfl
  rw [hacyc.evalVertex_inr, hact, hbias, zero_add, hpreds]
  simp_rw [hweight]; rw [sum_mulModWeight_three, hv0, hv1, hv2]
  exact polarization_clipIcc_eq_mul hu₁ hu₂

private def liftOldEmb (d : ℕ) (V : Type*) : (Fin d ⊕ V) ↪ (Fin d ⊕ (V ⊕ Fin 4)) where
  toFun := Sum.map id Sum.inl
  inj' := Function.Injective.sumMap Function.injective_id Sum.inl_injective

private def liftNewEmb (d : ℕ) (V : Type*) : Fin 4 ↪ (Fin d ⊕ (V ⊕ Fin 4)) where
  toFun k := Sum.inr (Sum.inr k)
  inj' _ _ h := Sum.inr_injective (Sum.inr_injective h)

/-- Extend a `NeuralDAG d V` by four vertices `Fin 4` implementing Szegedy's multiplication module
on two existing vertices `u₁ u₂ : Fin d ⊕ V`, setting the fourth added vertex `Sum.inr 3` as the
new output vertex. -/
def NeuralDAG.addMulModule {d : ℕ} {V : Type*} (net : NeuralDAG d V)
    (u₁ u₂ : Fin d ⊕ V) : NeuralDAG d (V ⊕ Fin 4) where
  preds
    | Sum.inl v => (net.preds v).map (liftOldEmb d V)
    | Sum.inr k => mulModPreds (liftOldEmb d V u₁) (liftOldEmb d V u₂) (liftNewEmb d V) k
  bias
    | Sum.inl v => net.bias v
    | Sum.inr _ => 0
  weight
    | Sum.inl v, Sum.inl i => net.weight v (Sum.inl i)
    | Sum.inl v, Sum.inr (Sum.inl u) => net.weight v (Sum.inr u)
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr k, w => mulModWeight (liftOldEmb d V u₁) (liftOldEmb d V u₂) (liftNewEmb d V) k w
  act
    | Sum.inl v => net.act v
    | Sum.inr k => mulModAct k
  output := Sum.inr 3

section AddMulModuleAPI

variable {d : ℕ} {V : Type*}

@[simp, grind =] lemma NeuralDAG.addMulModule_output (net : NeuralDAG d V) (u₁ u₂ : Fin d ⊕ V) :
    (net.addMulModule u₁ u₂).output = Sum.inr 3 := by rw [NeuralDAG.addMulModule]

@[simp, grind =] lemma NeuralDAG.addMulModule_bias_inl (net : NeuralDAG d V) (u₁ u₂ : Fin d ⊕ V)
    (v : V) : (net.addMulModule u₁ u₂).bias (Sum.inl v) = net.bias v := by
  rw [NeuralDAG.addMulModule]

@[simp, grind =] lemma NeuralDAG.addMulModule_bias_inr (net : NeuralDAG d V) (u₁ u₂ : Fin d ⊕ V)
    (k : Fin 4) : (net.addMulModule u₁ u₂).bias (Sum.inr k) = 0 := by rw [NeuralDAG.addMulModule]

@[simp, grind =] lemma NeuralDAG.addMulModule_act_inl (net : NeuralDAG d V) (u₁ u₂ : Fin d ⊕ V)
    (v : V) : (net.addMulModule u₁ u₂).act (Sum.inl v) = net.act v := by
  rw [NeuralDAG.addMulModule]

private def mulModStage : V ⊕ Fin 4 → ℕ
  | Sum.inl _ => 0
  | Sum.inr k => if k = 3 then 2 else 1

private lemma stage_eq_zero_of_liftOld {a : V ⊕ Fin 4} {u : Fin d ⊕ V}
    (h : Sum.inr a = liftOldEmb d V u) : mulModStage a = 0 := by
  cases u with | inl _ => cases h | inr _ => injection h with ha; subst ha; rfl

private lemma nonInputEdge_addMulModule_stage {net : NeuralDAG d V} {u₁ u₂ : Fin d ⊕ V}
    {a b : V ⊕ Fin 4} (hab : (net.addMulModule u₁ u₂).NonInputEdge a b) :
    (∃ u v : V, a = Sum.inl u ∧ b = Sum.inl v ∧ net.NonInputEdge u v) ∨
      mulModStage a < mulModStage b := by
  rw [NeuralDAG.nonInputEdge_iff] at hab
  cases b with
  | inl v =>
    left
    change Sum.inr a ∈ (net.preds v).map (liftOldEmb d V) at hab
    rw [Finset.mem_map] at hab
    rcases hab with ⟨w, hw, hw_eq⟩
    cases w with
    | inl _ => cases hw_eq
    | inr u =>
      dsimp only [liftOldEmb] at hw_eq; injection hw_eq with hw_eq'; cases hw_eq'
      exact ⟨u, v, rfl, rfl, (NeuralDAG.nonInputEdge_iff net u v).mpr hw⟩
  | inr k =>
    right
    change Sum.inr a ∈ mulModPreds (liftOldEmb d V u₁) (liftOldEmb d V u₂) (liftNewEmb d V) k at hab
    by_cases hk3 : k = 3
    · subst hk3; obtain ⟨j, hj3, hj_eq⟩ := mem_mulModPreds_three hab
      dsimp only [liftNewEmb] at hj_eq; injection hj_eq with ha_eq; subst ha_eq
      simp [mulModStage, hj3]
    · have ha0 : mulModStage a = 0 := by
        rcases mem_mulModPreds_of_ne_three hk3 hab with h | h <;> exact stage_eq_zero_of_liftOld h
      rw [ha0]; simp [mulModStage, hk3]

private lemma stage_le_of_transGen_addMulModule {net : NeuralDAG d V} {u₁ u₂ : Fin d ⊕ V}
    {a b : V ⊕ Fin 4} (h : Relation.TransGen (net.addMulModule u₁ u₂).NonInputEdge a b) :
    mulModStage a ≤ mulModStage b := by
  induction h with
  | single hstep =>
    rcases nonInputEdge_addMulModule_stage hstep with ⟨_, _, rfl, rfl, -⟩ | hlt
    exacts [le_rfl, hlt.le]
  | tail _ hstep ih =>
    rcases nonInputEdge_addMulModule_stage hstep with ⟨_, _, h1, rfl, -⟩ | hlt
    exacts [(by rw [h1] at ih; exact ih), ih.trans hlt.le]

private lemma transGen_addMulModule_inl {net : NeuralDAG d V} {u₁ u₂ : Fin d ⊕ V}
    {a : V ⊕ Fin 4} {v : V}
    (h : Relation.TransGen (net.addMulModule u₁ u₂).NonInputEdge a (Sum.inl v)) :
    ∃ u : V, a = Sum.inl u ∧ Relation.TransGen net.NonInputEdge u v := by
  generalize hb : (Sum.inl v : V ⊕ Fin 4) = b at h
  induction h generalizing v with
  | single hstep =>
    subst hb
    rcases nonInputEdge_addMulModule_stage hstep with ⟨u, v', rfl, hv', huv⟩ | hlt
    · injection hv' with hv'; subst hv'; exact ⟨u, rfl, Relation.TransGen.single huv⟩
    · simp [mulModStage] at hlt
  | @tail c b' _ hstep ih =>
    subst hb
    rcases nonInputEdge_addMulModule_stage hstep with ⟨w, v', hc, hv', hwv⟩ | hlt
    · injection hv' with hv'; subst hv'
      obtain ⟨u, rfl, huw⟩ := ih hc.symm; exact ⟨u, rfl, huw.tail hwv⟩
    · simp [mulModStage] at hlt

/-- Adding a four-neuron multiplication module preserves `NeuralDAG.IsAcyclic`. -/
theorem NeuralDAG.IsAcyclic.addMulModule {net : NeuralDAG d V} (h : net.IsAcyclic)
    (u₁ u₂ : Fin d ⊕ V) : (net.addMulModule u₁ u₂).IsAcyclic := by
  rw [NeuralDAG.isAcyclic_iff_nonInput]; intro x hx
  cases x with
  | inl v =>
    obtain ⟨u, hu_eq, huv⟩ := transGen_addMulModule_inl hx
    injection hu_eq with hu_eq'; subst hu_eq'
    exact NeuralDAG.isAcyclic_iff_nonInput.mp h v huv
  | inr k =>
    obtain ⟨z, hxz, hzx⟩ := Relation.TransGen.tail'_iff.mp hx
    have hlt : mulModStage z < mulModStage (Sum.inr k : V ⊕ Fin 4) := by
      rcases nonInputEdge_addMulModule_stage hzx with ⟨_, _, _, h_eq, -⟩ | hlt
      exacts [(by cases h_eq), hlt]
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxz with rfl | htrans
    exacts [lt_irrefl _ hlt, not_le_of_gt hlt (stage_le_of_transGen_addMulModule htrans)]

/-- Evaluating `net.addMulModule u₁ u₂` on any original vertex `u : Fin d ⊕ V` agrees with
`net.evalVertex`. -/
theorem NeuralDAG.IsAcyclic.evalVertex_addMulModule_old [Finite V] {net : NeuralDAG d V}
    (h : net.IsAcyclic) (u₁ u₂ : Fin d ⊕ V) (x : Fin d → ℝ) (u : Fin d ⊕ V) :
    (net.addMulModule u₁ u₂).evalVertex x (Sum.map id Sum.inl u) = net.evalVertex x u := by
  have hacyc' : (net.addMulModule u₁ u₂).IsAcyclic := h.addMulModule u₁ u₂
  refine h.wellFounded.induction
    (C := fun u ↦ (net.addMulModule u₁ u₂).evalVertex x (Sum.map id Sum.inl u) =
      net.evalVertex x u) u fun a ih ↦ ?_
  cases a with
  | inl _ => simp
  | inr v =>
    change (net.addMulModule u₁ u₂).evalVertex x (Sum.inr (Sum.inl v)) =
      net.evalVertex x (Sum.inr v)
    rw [hacyc'.evalVertex_inr x (Sum.inl v), h.evalVertex_inr x v,
      NeuralDAG.addMulModule_act_inl, NeuralDAG.addMulModule_bias_inl]
    congr 2
    change ∑ u' ∈ (net.preds v).map (liftOldEmb d V),
      (net.addMulModule u₁ u₂).weight (Sum.inl v) u' *
        (net.addMulModule u₁ u₂).evalVertex x u' = _
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hw : (net.addMulModule u₁ u₂).weight (Sum.inl v) (liftOldEmb d V b) = net.weight v b := by
      cases b <;> rfl
    exact congrArg₂ (· * ·) hw (ih b hb)

/-- Every added vertex in `net.addMulModule u₁ u₂` has activation values in `[0, 1]`. -/
lemma NeuralDAG.addMulModule_act_mem_Icc_inr (net : NeuralDAG d V) (u₁ u₂ : Fin d ⊕ V)
    (k : Fin 4) (t : ℝ) : (net.addMulModule u₁ u₂).act (Sum.inr k) t ∈ Set.Icc (0 : ℝ) 1 :=
  mulModAct_mem_Icc k t

/-- Every added vertex in `net.addMulModule u₁ u₂` has incoming affine $\ell^1$-norm at most `3`. -/
lemma NeuralDAG.addMulModule_weight_l1_le_inr (net : NeuralDAG d V) (u₁ u₂ : Fin d ⊕ V)
    (k : Fin 4) :
    |(net.addMulModule u₁ u₂).bias (Sum.inr k)| +
      ∑ w ∈ (net.addMulModule u₁ u₂).preds (Sum.inr k),
        |(net.addMulModule u₁ u₂).weight (Sum.inr k) w| ≤ 3 := by
  rw [NeuralDAG.addMulModule_bias_inr, abs_zero, zero_add]
  exact sum_abs_mulModWeight_le _ _ _ k

/-- Every added vertex in `net.addMulModule u₁ u₂` has `2`-Lipschitz activation. -/
lemma NeuralDAG.lipschitzWith_addMulModule_act_inr (net : NeuralDAG d V) (u₁ u₂ : Fin d ⊕ V)
    (k : Fin 4) : LipschitzWith 2 ((net.addMulModule u₁ u₂).act (Sum.inr k)) :=
  lipschitzWith_mulModAct k

/-- When `net` is acyclic on a finite vertex type and `net.evalVertex x u₁`,
`net.evalVertex x u₂` both lie in `[0, 1]`, the output of `net.addMulModule u₁ u₂` equals their
exact product `net.evalVertex x u₁ * net.evalVertex x u₂`. -/
theorem NeuralDAG.IsAcyclic.evalReal_addMulModule [Finite V] {net : NeuralDAG d V}
    (h : net.IsAcyclic) {u₁ u₂ : Fin d ⊕ V} {x : Fin d → ℝ}
    (hu₁ : net.evalVertex x u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : net.evalVertex x u₂ ∈ Set.Icc (0 : ℝ) 1) :
    (net.addMulModule u₁ u₂).evalReal x = net.evalVertex x u₁ * net.evalVertex x u₂ := by
  have hold₁ : (net.addMulModule u₁ u₂).evalVertex x (liftOldEmb d V u₁) = net.evalVertex x u₁ :=
    h.evalVertex_addMulModule_old u₁ u₂ x u₁
  have hold₂ : (net.addMulModule u₁ u₂).evalVertex x (liftOldEmb d V u₂) = net.evalVertex x u₂ :=
    h.evalVertex_addMulModule_old u₁ u₂ x u₂
  rw [NeuralDAG.evalReal_def, NeuralDAG.addMulModule_output, ← hold₁, ← hold₂]
  exact evalVertex_mulMod (h.addMulModule u₁ u₂) ⟨Sum.inr, Sum.inr_injective⟩
    (liftOldEmb d V u₁) (liftOldEmb d V u₂) x
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (hold₁.symm ▸ hu₁) (hold₂.symm ▸ hu₂)

end AddMulModuleAPI

end MulModule

/-! ### 2. Coordinate-Product Networks and Exact Monomial Networks -/

section MonomialDAG

private def mulPairDAG {d : ℕ} (i₁ i₂ : Fin d) : NeuralDAG d (Fin 4) where
  preds k := mulModPreds (Sum.inl i₁) (Sum.inl i₂) ⟨Sum.inr, Sum.inr_injective⟩ k
  bias _ := 0
  weight k w := mulModWeight (Sum.inl i₁) (Sum.inl i₂) ⟨Sum.inr, Sum.inr_injective⟩ k w
  act := mulModAct
  output := 3

private lemma nonInputEdge_mulPairDAG {d : ℕ} {i₁ i₂ : Fin d} {a b : Fin 4}
    (hab : (mulPairDAG i₁ i₂).NonInputEdge a b) : a ≠ 3 ∧ b = 3 := by
  rw [NeuralDAG.nonInputEdge_iff] at hab
  change Sum.inr a ∈ mulModPreds (Sum.inl i₁) (Sum.inl i₂) ⟨Sum.inr, Sum.inr_injective⟩ b at hab
  by_cases hb3 : b = 3
  · subst hb3
    obtain ⟨j, hj3, hj_eq⟩ := mem_mulModPreds_three hab
    injection hj_eq with hja; subst hja; exact ⟨hj3, rfl⟩
  · rcases mem_mulModPreds_of_ne_three hb3 hab with h | h <;> cases h

private lemma isAcyclic_mulPairDAG {d : ℕ} (i₁ i₂ : Fin d) : (mulPairDAG i₁ i₂).IsAcyclic := by
  rw [NeuralDAG.isAcyclic_iff_nonInput]; intro k hk
  obtain ⟨z, hkz, hzk⟩ := Relation.TransGen.tail'_iff.mp hk
  obtain ⟨hz3, rfl⟩ := nonInputEdge_mulPairDAG hzk
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hkz with rfl | htrans
  · exact hz3 rfl
  · obtain ⟨w, h3w, -⟩ := Relation.TransGen.head'_iff.mp htrans
    exact (nonInputEdge_mulPairDAG h3w).1 rfl

private lemma evalReal_mulPairDAG {d : ℕ} (i₁ i₂ : Fin d) {y : Fin d → ℝ}
    (hy₁ : y i₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y i₂ ∈ Set.Icc (0 : ℝ) 1) :
    (mulPairDAG i₁ i₂).evalReal y = y i₁ * y i₂ := by
  rw [NeuralDAG.evalReal_def]
  exact evalVertex_mulMod (isAcyclic_mulPairDAG i₁ i₂) (Function.Embedding.refl (Fin 4))
    (Sum.inl i₁) (Sum.inl i₂) y (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hy₁ hy₂

/-- Non-input vertex type `CoordProdVert r` of an `(r + 1)`-fold iterated four-neuron
multiplication chain (`4 * (r + 1)` vertices). -/
@[expose] def CoordProdVert : ℕ → Type
  | 0 => Fin 4
  | r + 1 => CoordProdVert r ⊕ Fin 4

/-- `Fintype` instance on `CoordProdVert r`. -/
instance instFintypeCoordProdVert : (r : ℕ) → Fintype (CoordProdVert r)
  | 0 => inferInstanceAs (Fintype (Fin 4))
  | r + 1 => @instFintypeSum (CoordProdVert r) (Fin 4) (instFintypeCoordProdVert r) inferInstance

@[simp]
lemma card_coordProdVert (r : ℕ) : Fintype.card (CoordProdVert r) = 4 * (r + 1) := by
  induction r with
  | zero => exact Fintype.card_fin 4
  | succ r ih =>
    change @Fintype.card (CoordProdVert r ⊕ Fin 4)
      (@instFintypeSum (CoordProdVert r) (Fin 4) (instFintypeCoordProdVert r) inferInstance) =
      4 * (r + 1 + 1)
    rw [Fintype.card_sum, ih, Fintype.card_fin]; omega

/-- Acyclic `NeuralDAG` of `4 * (r + 1)` vertices computing the product
`∏ k : Fin (r + 2), y (idx k)` of `r + 2` coordinates on `[0, 1]^d`. -/
def coordProdDAG {d : ℕ} : (r : ℕ) → (Fin (r + 2) → Fin d) → NeuralDAG d (CoordProdVert r)
  | 0, idx => mulPairDAG (idx 0) (idx 1)
  | r + 1, idx =>
      let prev := coordProdDAG r (idx ∘ Fin.castSucc)
      prev.addMulModule (Sum.inr prev.output) (Sum.inl (idx (Fin.last (r + 2))))

/-- `coordProdDAG r idx` is acyclic. -/
theorem isAcyclic_coordProdDAG {d : ℕ} (r : ℕ) (idx : Fin (r + 2) → Fin d) :
    (coordProdDAG r idx).IsAcyclic := by
  induction r with
  | zero => dsimp only [CoordProdVert, coordProdDAG]; exact isAcyclic_mulPairDAG (idx 0) (idx 1)
  | succ r ih => dsimp only [CoordProdVert, coordProdDAG]; exact (ih _).addMulModule _ _

private lemma coordProdDAG_act_mem_Icc {d : ℕ} (r : ℕ) (idx : Fin (r + 2) → Fin d)
    (v : CoordProdVert r) (t : ℝ) : (coordProdDAG r idx).act v t ∈ Set.Icc (0 : ℝ) 1 := by
  induction r with
  | zero => dsimp only [CoordProdVert, coordProdDAG] at v ⊢; exact mulModAct_mem_Icc v t
  | succ r ih =>
    dsimp only [CoordProdVert, coordProdDAG] at v ⊢
    cases v with
    | inl v₀ => rw [NeuralDAG.addMulModule_act_inl]; exact ih (idx ∘ Fin.castSucc) v₀
    | inr k => exact NeuralDAG.addMulModule_act_mem_Icc_inr _ _ _ k t

private lemma coordProdDAG_weight_l1_le {d : ℕ} (r : ℕ) (idx : Fin (r + 2) → Fin d)
    (v : CoordProdVert r) :
    |(coordProdDAG r idx).bias v| +
      ∑ w ∈ (coordProdDAG r idx).preds v, |(coordProdDAG r idx).weight v w| ≤ 3 := by
  induction r with
  | zero =>
    dsimp only [CoordProdVert, coordProdDAG, mulPairDAG] at v ⊢
    rw [abs_zero, zero_add]; exact sum_abs_mulModWeight_le _ _ _ v
  | succ r ih =>
    dsimp only [CoordProdVert, coordProdDAG] at v ⊢
    cases v with
    | inl v₀ =>
      let prev := coordProdDAG r (idx ∘ Fin.castSucc)
      change |prev.bias v₀| +
        ∑ w ∈ (prev.preds v₀).map (liftOldEmb d (CoordProdVert r)),
          |(prev.addMulModule (Sum.inr prev.output)
            (Sum.inl (idx (Fin.last (r + 2))))).weight (Sum.inl v₀) w| ≤ 3
      rw [Finset.sum_map]
      have hsum : ∑ x ∈ prev.preds v₀,
          |(prev.addMulModule (Sum.inr prev.output) (Sum.inl (idx (Fin.last (r + 2))))).weight
            (Sum.inl v₀) (liftOldEmb d (CoordProdVert r) x)| =
          ∑ x ∈ prev.preds v₀, |prev.weight v₀ x| :=
        Finset.sum_congr rfl fun x _ ↦ by cases x <;> rfl
      rw [hsum]; exact ih (idx ∘ Fin.castSucc) v₀
    | inr k => exact NeuralDAG.addMulModule_weight_l1_le_inr _ _ _ k

private lemma lipschitzWith_coordProdDAG_act {d : ℕ} (r : ℕ) (idx : Fin (r + 2) → Fin d)
    (v : CoordProdVert r) : LipschitzWith 2 ((coordProdDAG r idx).act v) := by
  induction r with
  | zero => dsimp only [CoordProdVert, coordProdDAG] at v ⊢; exact lipschitzWith_mulModAct v
  | succ r ih =>
    dsimp only [CoordProdVert, coordProdDAG] at v ⊢
    cases v with
    | inl v₀ => rw [NeuralDAG.addMulModule_act_inl]; exact ih (idx ∘ Fin.castSucc) v₀
    | inr k => exact NeuralDAG.lipschitzWith_addMulModule_act_inr _ _ _ k

/-- On `[0, 1]^d`, `coordProdDAG r idx` evaluates to `∏ k : Fin (r + 2), y (idx k)`. -/
theorem evalReal_coordProdDAG {d : ℕ} (r : ℕ) (idx : Fin (r + 2) → Fin d)
    {y : Fin d → ℝ} (hy : ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1) :
    (coordProdDAG r idx).evalReal y = ∏ k : Fin (r + 2), y (idx k) := by
  induction r with
  | zero =>
    dsimp only [CoordProdVert, coordProdDAG]
    rw [Fin.prod_univ_two]
    exact evalReal_mulPairDAG (idx 0) (idx 1) (hy _) (hy _)
  | succ r ih =>
    let prev := coordProdDAG r (idx ∘ Fin.castSucc)
    have hprev_acyc : prev.IsAcyclic := isAcyclic_coordProdDAG r (idx ∘ Fin.castSucc)
    have hprev_eval : prev.evalReal y = ∏ k : Fin (r + 2), y (idx (Fin.castSucc k)) :=
      ih (idx ∘ Fin.castSucc)
    have hprev_mem : prev.evalVertex y (Sum.inr prev.output) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← NeuralDAG.evalReal_def, hprev_eval]
      exact prod_mem_Icc_zero_one Finset.univ fun _ _ ↦ hy _
    have hlast_mem : prev.evalVertex y (Sum.inl (idx (Fin.last (r + 2)))) ∈ Set.Icc (0 : ℝ) 1 := by
      simpa using hy (idx (Fin.last (r + 2)))
    dsimp only [CoordProdVert, coordProdDAG]
    change (prev.addMulModule (Sum.inr prev.output)
      (Sum.inl (idx (Fin.last (r + 2))))).evalReal y = _
    rw [hprev_acyc.evalReal_addMulModule hprev_mem hlast_mem,
      ← NeuralDAG.evalReal_def, hprev_eval, NeuralDAG.evalVertex_inl]
    exact (Fin.prod_univ_castSucc (n := r + 2) (fun k ↦ y (idx k))).symm

private def monomialList {d : ℕ} (α : Fin d →₀ ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (α i) i

private lemma length_monomialList {d : ℕ} (α : Fin d →₀ ℕ) :
    (monomialList α).length = α.sum fun _ k ↦ k := by
  rw [monomialList, List.length_flatMap, Finsupp.sum_fintype α _ (fun _ ↦ rfl), Fin.sum_univ_def]
  simp

private lemma prod_map_flatMap {α β M : Type*} [CommMonoid M] (l : List α)
    (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).prod = (l.map fun a ↦ ((g a).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

private lemma prod_map_monomialList {d : ℕ} (α : Fin d →₀ ℕ) (y : Fin d → ℝ) :
    ((monomialList α).map y).prod = ∏ i : Fin d, (y i) ^ (α i) := by
  rw [monomialList, prod_map_flatMap, Fin.prod_univ_def]
  congr 1
  exact List.map_congr_left fun i _ ↦ by rw [List.map_replicate, List.prod_replicate]

private lemma prod_fin_getElem {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (∏ k : Fin l.length, f l[k.1]) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have hstep : (∏ k : Fin (a :: l).length, f (a :: l)[k.1]) =
        ∏ k : Fin (l.length + 1), f (a :: l)[k.1] := rfl
    rw [hstep, Fin.prod_univ_succ, ← ih]; rfl

/-- Acyclic `NeuralDAG` of `4 * (deg α - 1)` vertices computing the monomial
`∏ i : Fin d, (y i) ^ (α i)` on `[0, 1]^d` for any multi-index `α : Fin d →₀ ℕ` of total degree at
least `2`. -/
def monomialDAG {d : ℕ} (α : Fin d →₀ ℕ) (hα : 2 ≤ α.sum fun _ k ↦ k) :
    NeuralDAG d (CoordProdVert ((α.sum fun _ k ↦ k) - 2)) :=
  coordProdDAG ((α.sum fun _ k ↦ k) - 2) fun k ↦
    (monomialList α)[k.1]'(by rw [length_monomialList]; omega)

/-- `monomialDAG α hα` is acyclic. -/
theorem isAcyclic_monomialDAG {d : ℕ} (α : Fin d →₀ ℕ) (hα : 2 ≤ α.sum fun _ k ↦ k) :
    (monomialDAG α hα).IsAcyclic := isAcyclic_coordProdDAG _ _

/-- On `[0, 1]^d`, `monomialDAG α hα` evaluates exactly to `∏ i : Fin d, (y i) ^ (α i)`. -/
theorem evalReal_monomialDAG {d : ℕ} (α : Fin d →₀ ℕ) (hα : 2 ≤ α.sum fun _ k ↦ k)
    {y : Fin d → ℝ} (hy : ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1) :
    (monomialDAG α hα).evalReal y = ∏ i : Fin d, (y i) ^ (α i) := by
  rw [monomialDAG, evalReal_coordProdDAG _ _ hy]
  have hlen : (α.sum fun _ k ↦ k) - 2 + 2 = (monomialList α).length := by
    rw [length_monomialList]; omega
  have hprod : (∏ k : Fin ((α.sum fun _ k ↦ k) - 2 + 2),
      y ((monomialList α)[k.1]'(by rw [length_monomialList]; omega))) =
      ∏ k : Fin (monomialList α).length, y (monomialList α)[k.1] :=
    Fintype.prod_equiv (finCongr hlen) _ _ (fun _ ↦ rfl)
  rw [hprod, prod_fin_getElem, prod_map_monomialList]

end MonomialDAG

/-! ### 3. Exact Neural Realization of Bounded Multivariate Polynomials -/

section UniversalPoly

private lemma apply_le_finsupp_sum {d : ℕ} (α : Fin d →₀ ℕ) (i : Fin d) :
    α i ≤ α.sum fun _ k ↦ k := by
  rw [Finsupp.sum]
  by_cases hi : i ∈ α.support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private def tupleToMonomial (d D : ℕ) : (Fin d → Fin (D + 1)) ↪ (Fin d →₀ ℕ) where
  toFun f := Finsupp.equivFunOnFinite.symm fun i ↦ (f i).1
  inj' _ _ h := funext fun i ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

/-- The finset of all multi-indices `α : Fin d →₀ ℕ` of total degree in `[2, D]`. -/
def highDegMonomials (d D : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Finset.univ : Finset (Fin d → Fin (D + 1))).map (tupleToMonomial d D)).filter
    fun α ↦ 2 ≤ (α.sum fun _ k ↦ k) ∧ (α.sum fun _ k ↦ k) ≤ D

@[simp, grind =]
lemma mem_highDegMonomials {d D : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ highDegMonomials d D ↔
      2 ≤ (α.sum fun _ k ↦ k) ∧ (α.sum fun _ k ↦ k) ≤ D := by
  simp only [highDegMonomials, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun ⟨h2, hD⟩ ↦ ⟨⟨fun i ↦ ⟨α i, ?_⟩, ?_⟩, h2, hD⟩⟩
  · exact Nat.lt_succ_of_le ((apply_le_finsupp_sum α i).trans hD)
  · ext i; rfl

private lemma eq_zero_of_finsupp_sum_eq_zero {d : ℕ} {α : Fin d →₀ ℕ}
    (h : (α.sum fun _ k ↦ k) = 0) : α = 0 :=
  Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero ((apply_le_finsupp_sum α i).trans h.le)

private lemma exists_single_one_of_finsupp_sum_eq_one {d : ℕ} {α : Fin d →₀ ℕ}
    (h : (α.sum fun _ k ↦ k) = 1) : ∃ i : Fin d, α = Finsupp.single i 1 := by
  have hne : α ≠ 0 := fun h0 ↦ by subst h0; simp at h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hai_pos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hai : α i = 1 := le_antisymm ((apply_le_finsupp_sum α i).trans h.le) hai_pos
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hai]
  · have hsingle : (Finsupp.single i 1 : Fin d →₀ ℕ) j = 0 := by simp [Ne.symm hji]
    rw [hsingle]
    by_contra hj0
    have hpair : ({i, j} : Finset (Fin d)) ⊆ α.support := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · exact (Finset.mem_singleton.mp hx') ▸ Finsupp.mem_support_iff.mpr hj0
    have hsum2 : 2 ≤ α.sum fun _ k ↦ k := by
      rw [Finsupp.sum]
      calc 2 ≤ α i + α j := add_le_add hai_pos (Nat.pos_of_ne_zero hj0)
        _ = ∑ x ∈ ({i, j} : Finset (Fin d)), α x := (Finset.sum_pair (Ne.symm hji)).symm
        _ ≤ ∑ x ∈ α.support, α x := Finset.sum_le_sum_of_subset hpair
    omega

private def singleOneEmb (d : ℕ) : Fin d ↪ (Fin d →₀ ℕ) :=
  ⟨fun i ↦ Finsupp.single i 1, Finsupp.single_left_injective one_ne_zero⟩

/-- Non-input vertex type of `polyDAG d D Q`, consisting of one `CoordProdVert` fiber for each
multi-index in `highDegMonomials d D` together with one output vertex `Unit`. -/
abbrev PolyVert (d D : ℕ) : Type :=
  (Σ α : {α // α ∈ highDegMonomials d D}, CoordProdVert ((α.1.sum fun _ k ↦ k) - 2)) ⊕ Unit

private def polyFiberEmb (d D : ℕ) (α : {α // α ∈ highDegMonomials d D}) :
    (Fin d ⊕ CoordProdVert ((α.1.sum fun _ k ↦ k) - 2)) ↪ (Fin d ⊕ PolyVert d D) where
  toFun
    | Sum.inl i => Sum.inl i
    | Sum.inr v => Sum.inr (Sum.inl ⟨α, v⟩)
  inj' a b h := by
    cases a with
    | inl i => cases b with | inl j => injection h with hij; rw [hij] | inr _ => cases h
    | inr u =>
      cases b with
      | inl _ => cases h
      | inr v =>
        injection h with h1; injection h1 with h2
        rw [eq_of_heq (Sigma.mk.inj h2).2]

private def polyOutMonomialEmb (d D : ℕ) :
    {α // α ∈ highDegMonomials d D} ↪ (Fin d ⊕ PolyVert d D) where
  toFun α := Sum.inr (Sum.inl ⟨α, (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).output⟩)
  inj' _ _ h := by injection h with h1; injection h1 with h2; exact (Sigma.mk.inj h2).1

private lemma disjoint_polyOutPreds (d D : ℕ) :
    Disjoint
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin d ⊕ PolyVert d D))
      (Finset.univ.map (polyOutMonomialEmb d D)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2; rw [Finset.mem_map] at hw1 hw2
  rcases hw1 with ⟨_, -, rfl⟩; rcases hw2 with ⟨_, -, hα⟩; cases hα

private def polyOutPreds (d D : ℕ) : Finset (Fin d ⊕ PolyVert d D) :=
  (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
    (Finset.univ.map (polyOutMonomialEmb d D)) (disjoint_polyOutPreds d D)

/-- Parallel `NeuralDAG` realizing $y \mapsto \chi(Q(y))$ on $[0, 1]^d$ by running an independent
`monomialDAG` fiber for every multi-index in `highDegMonomials d D` and combining constant, linear,
and higher-degree monomial terms at one `clipIcc` output vertex `Sum.inr ()`. -/
def polyDAG (d D : ℕ) (Q : MvPolynomial (Fin d) ℝ) : NeuralDAG d (PolyVert d D) where
  preds
    | Sum.inl ⟨α, v⟩ =>
        ((monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).preds v).map (polyFiberEmb d D α)
    | Sum.inr () => polyOutPreds d D
  bias
    | Sum.inl ⟨α, v⟩ => (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).bias v
    | Sum.inr () => Q.coeff 0
  weight
    | Sum.inl ⟨α, v⟩, Sum.inl i =>
        (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).weight v (Sum.inl i)
    | Sum.inl ⟨α, v⟩, Sum.inr (Sum.inl ⟨β, u⟩) => by
        classical
        exact if h : β = α then
          (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).weight v (Sum.inr (h ▸ u))
        else 0
    | Sum.inl _, Sum.inr (Sum.inr ()) => 0
    | Sum.inr (), Sum.inl i => Q.coeff (Finsupp.single i 1)
    | Sum.inr (), Sum.inr (Sum.inl ⟨α, _⟩) => Q.coeff α.1
    | Sum.inr (), Sum.inr (Sum.inr ()) => 0
  act
    | Sum.inl ⟨α, v⟩ => (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).act v
    | Sum.inr () => clipIcc
  output := Sum.inr ()

@[simp, grind =]
lemma polyDAG_output (d D : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    (polyDAG d D Q).output = Sum.inr () := by rw [polyDAG]

private lemma polyDAG_weight_inl_fiber {d D : ℕ} (Q : MvPolynomial (Fin d) ℝ)
    (α : {α // α ∈ highDegMonomials d D})
    (v : CoordProdVert ((α.1.sum fun _ k ↦ k) - 2))
    (b : Fin d ⊕ CoordProdVert ((α.1.sum fun _ k ↦ k) - 2)) :
    (polyDAG d D Q).weight (Sum.inl ⟨α, v⟩) (polyFiberEmb d D α b) =
      (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).weight v b := by
  cases b with
  | inl _ => rfl
  | inr u =>
    classical
    change (if h : α = α then
      (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).weight v (Sum.inr (h ▸ u)) else 0) = _
    simp

private lemma not_nonInputEdge_polyDAG_inr {d D : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (z : PolyVert d D) : ¬ (polyDAG d D Q).NonInputEdge (Sum.inr ()) z := by
  rw [NeuralDAG.nonInputEdge_iff]
  cases z with
  | inl p =>
    rcases p with ⟨α, v⟩
    change Sum.inr (Sum.inr ()) ∈
      ((monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).preds v).map (polyFiberEmb d D α) → False
    rw [Finset.mem_map]; rintro ⟨w, -, hw⟩; cases w <;> cases hw
  | inr u =>
    cases u
    change Sum.inr (Sum.inr ()) ∈ polyOutPreds d D → False
    rw [polyOutPreds, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
    rintro (⟨_, -, hi⟩ | ⟨_, -, hα⟩) <;> [cases hi; cases hα]

private lemma nonInputEdge_polyDAG_inl {d D : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    {x : PolyVert d D} {α : {α // α ∈ highDegMonomials d D}}
    {v : CoordProdVert ((α.1.sum fun _ k ↦ k) - 2)}
    (h : (polyDAG d D Q).NonInputEdge x (Sum.inl ⟨α, v⟩)) :
    ∃ u, x = Sum.inl ⟨α, u⟩ ∧
      (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).NonInputEdge u v := by
  rw [NeuralDAG.nonInputEdge_iff] at h
  change Sum.inr x ∈
    ((monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).preds v).map (polyFiberEmb d D α) at h
  rw [Finset.mem_map] at h
  rcases h with ⟨w, hw, hw_eq⟩
  cases w with
  | inl _ => cases hw_eq
  | inr u =>
    dsimp only [polyFiberEmb] at hw_eq
    injection hw_eq with hx_eq
    exact ⟨u, hx_eq.symm, (NeuralDAG.nonInputEdge_iff _ u v).mpr hw⟩

private lemma transGen_polyDAG_inl {d D : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    {x : PolyVert d D} {α : {α // α ∈ highDegMonomials d D}}
    {v : CoordProdVert ((α.1.sum fun _ k ↦ k) - 2)}
    (h : Relation.TransGen (polyDAG d D Q).NonInputEdge x (Sum.inl ⟨α, v⟩)) :
    ∃ u, x = Sum.inl ⟨α, u⟩ ∧
      Relation.TransGen (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).NonInputEdge u v := by
  generalize hb : (Sum.inl ⟨α, v⟩ : PolyVert d D) = b at h
  induction h generalizing v with
  | single hstep =>
    subst hb; obtain ⟨u, rfl, huv⟩ := nonInputEdge_polyDAG_inl hstep
    exact ⟨u, rfl, Relation.TransGen.single huv⟩
  | @tail c b' _ hstep ih =>
    subst hb; obtain ⟨w, rfl, hwv⟩ := nonInputEdge_polyDAG_inl hstep
    obtain ⟨u, rfl, huw⟩ := ih rfl
    exact ⟨u, rfl, huw.tail hwv⟩

/-- `polyDAG d D Q` is acyclic for every polynomial `Q`. -/
theorem isAcyclic_polyDAG (d D : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    (polyDAG d D Q).IsAcyclic := by
  rw [NeuralDAG.isAcyclic_iff_nonInput]
  intro z hz
  cases z with
  | inl p =>
    rcases p with ⟨α, v⟩
    obtain ⟨u, hu_eq, huv⟩ := transGen_polyDAG_inl hz
    injection hu_eq with hu_eq'
    have hu_snd : v = u := eq_of_heq (Sigma.mk.inj hu_eq').2
    subst hu_snd
    exact NeuralDAG.isAcyclic_iff_nonInput.mp
      (isAcyclic_monomialDAG α.1 (mem_highDegMonomials.mp α.2).1) v huv
  | inr u =>
    cases u
    obtain ⟨w, h1, -⟩ := Relation.TransGen.head'_iff.mp hz
    exact not_nonInputEdge_polyDAG_inr w h1

private lemma evalVertex_polyDAG_fiber (d D : ℕ) (Q : MvPolynomial (Fin d) ℝ)
    (α : {α // α ∈ highDegMonomials d D}) (y : Fin d → ℝ)
    (z : Fin d ⊕ CoordProdVert ((α.1.sum fun _ k ↦ k) - 2)) :
    (polyDAG d D Q).evalVertex y (polyFiberEmb d D α z) =
      (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).evalVertex y z := by
  let mNet := monomialDAG α.1 (mem_highDegMonomials.mp α.2).1
  have hmAcyc : mNet.IsAcyclic := isAcyclic_monomialDAG α.1 (mem_highDegMonomials.mp α.2).1
  have hpAcyc : (polyDAG d D Q).IsAcyclic := isAcyclic_polyDAG d D Q
  refine hmAcyc.wellFounded.induction
    (C := fun z ↦ (polyDAG d D Q).evalVertex y (polyFiberEmb d D α z) = mNet.evalVertex y z)
    z fun a ih ↦ ?_
  cases a with
  | inl _ => rfl
  | inr v =>
    change (polyDAG d D Q).evalVertex y (Sum.inr (Sum.inl ⟨α, v⟩)) = mNet.evalVertex y (Sum.inr v)
    rw [hpAcyc.evalVertex_inr y (Sum.inl ⟨α, v⟩), hmAcyc.evalVertex_inr y v]
    change mNet.act v (mNet.bias v +
        ∑ u ∈ (mNet.preds v).map (polyFiberEmb d D α),
          (polyDAG d D Q).weight (Sum.inl ⟨α, v⟩) u * (polyDAG d D Q).evalVertex y u) = _
    congr 2; rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun b hb ↦
      congrArg₂ (· * ·) (polyDAG_weight_inl_fiber Q α v b) (ih b hb)

private def allMonomialCover (d D : ℕ) : Finset (Fin d →₀ ℕ) :=
  ({0} : Finset (Fin d →₀ ℕ)) ∪ ((Finset.univ.map (singleOneEmb d)) ∪ highDegMonomials d D)

private lemma support_subset_allMonomialCover {d D : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (hdeg : Q.totalDegree ≤ D) : Q.support ⊆ allMonomialCover d D := by
  intro α hα
  have hleD : (α.sum fun _ k ↦ k) ≤ D := (MvPolynomial.le_totalDegree hα).trans hdeg
  rw [allMonomialCover, Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_map,
    mem_highDegMonomials]
  rcases hdeg_val : (α.sum fun _ k ↦ k) with _ | _ | r
  · left; exact eq_zero_of_finsupp_sum_eq_zero hdeg_val
  · right; left
    obtain ⟨i, rfl⟩ := exists_single_one_of_finsupp_sum_eq_one hdeg_val
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · right; right; omega

private lemma sum_allMonomialCover {d D : ℕ} (f : (Fin d →₀ ℕ) → ℝ) :
    ∑ α ∈ allMonomialCover d D, f α =
      f 0 + (∑ i : Fin d, f (Finsupp.single i 1)) + ∑ α ∈ highDegMonomials d D, f α := by
  have hdisj12 : Disjoint (Finset.univ.map (singleOneEmb d)) (highDegMonomials d D) := by
    rw [Finset.disjoint_left]
    intro α h1 h2; rw [Finset.mem_map] at h1
    rcases h1 with ⟨i, -, rfl⟩
    have hdeg1 : ((singleOneEmb d i).sum fun _ k ↦ k) = 1 := Finsupp.sum_single_index rfl
    have hdeg2 : 2 ≤ ((singleOneEmb d i).sum fun _ k ↦ k) := (mem_highDegMonomials.mp h2).1
    omega
  have h0_notMem : (0 : Fin d →₀ ℕ) ∉
      (Finset.univ.map (singleOneEmb d)) ∪ highDegMonomials d D := by
    rw [Finset.mem_union, Finset.mem_map, mem_highDegMonomials]
    rintro (⟨i, -, hi⟩ | ⟨h2, -⟩)
    · have h1 : (singleOneEmb d i : Fin d →₀ ℕ) i = 0 := by rw [hi]; rfl
      change (Finsupp.single i 1 : Fin d →₀ ℕ) i = 0 at h1; simp at h1
    · simp at h2
  rw [allMonomialCover, Finset.sum_union (Finset.disjoint_singleton_left.mpr h0_notMem),
    Finset.sum_singleton, Finset.sum_union hdisj12, Finset.sum_map, add_assoc]
  rfl

/-- Explicit complexity bound `max (1 + 4 * (D - 1) * (highDegMonomials d D).card) (max ⌈C⌉₊ 3)`
for exact neural realization of degree-`D`, $\ell^1$-norm-`C` polynomials in `d` variables. -/
def universalPolyBound (d D : ℕ) (C : ℝ) : ℕ :=
  max (1 + 4 * (D - 1) * (highDegMonomials d D).card) (max (Nat.ceil C) 3)

lemma universalPolyBound_def (d D : ℕ) (C : ℝ) :
    universalPolyBound d D C =
      max (1 + 4 * (D - 1) * (highDegMonomials d D).card) (max (Nat.ceil C) 3) := by
  rw [universalPolyBound]

private lemma card_polyVert_le (d D : ℕ) :
    Fintype.card (PolyVert d D) ≤ 1 + 4 * (D - 1) * (highDegMonomials d D).card := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  have hsum : (∑ α : {α // α ∈ highDegMonomials d D},
      Fintype.card (CoordProdVert ((α.1.sum fun _ k ↦ k) - 2))) ≤
      4 * (D - 1) * (highDegMonomials d D).card := by
    calc (∑ α : {α // α ∈ highDegMonomials d D},
          Fintype.card (CoordProdVert ((α.1.sum fun _ k ↦ k) - 2)))
        ≤ ∑ _α : {α // α ∈ highDegMonomials d D}, 4 * (D - 1) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [card_coordProdVert]
          have ⟨h2, hD⟩ := mem_highDegMonomials.mp α.2
          omega
      _ = 4 * (D - 1) * (highDegMonomials d D).card := by simp [mul_comm]
  omega

/-- Whenever `1 ≤ C`, `Q.totalDegree ≤ D`, and `mvPolyL1Norm Q ≤ C`, `polyDAG d D Q` has
complexity at most `universalPolyBound d D C`. -/
theorem hasComplexityLe_polyDAG {d D : ℕ} {C : ℝ} (hC : 1 ≤ C)
    {Q : MvPolynomial (Fin d) ℝ} (hdeg : Q.totalDegree ≤ D)
    (hl1 : BooleanFunction.mvPolyL1Norm Q ≤ C) :
    (polyDAG d D Q).HasComplexityLe (universalPolyBound d D C) := by
  rw [NeuralDAG.hasComplexityLe_def]
  have hR_card : 1 + 4 * (D - 1) * (highDegMonomials d D).card ≤ universalPolyBound d D C := by
    rw [universalPolyBound_def]; exact le_max_left _ _
  have hR_ceil : Nat.ceil C ≤ universalPolyBound d D C := by
    rw [universalPolyBound_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hR_3 : 3 ≤ universalPolyBound d D C := by
    rw [universalPolyBound_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hC_le_R : C ≤ (universalPolyBound d D C : ℝ) :=
    (Nat.le_ceil C).trans (Nat.cast_le.mpr hR_ceil)
  have h1_le_R : (1 : NNReal) ≤ (universalPolyBound d D C : NNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_natCast]; exact hC.trans hC_le_R
  have h2_le_R : (2 : NNReal) ≤ (universalPolyBound d D C : NNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_ofNat, NNReal.coe_natCast]
    exact (by norm_num : (2 : ℝ) ≤ 3).trans (Nat.cast_le.mpr hR_3)
  refine ⟨isAcyclic_polyDAG d D Q, (card_polyVert_le d D).trans hR_card, ?_, ?_, ?_⟩
  · intro z t
    cases z with
    | inl p => exact coordProdDAG_act_mem_Icc _ _ p.2 t
    | inr u => cases u; exact clipIcc_mem_Icc t
  · intro z
    cases z with
    | inl p =>
      rcases p with ⟨α, v⟩
      let mNet := monomialDAG α.1 (mem_highDegMonomials.mp α.2).1
      change |mNet.bias v| +
        ∑ u ∈ (mNet.preds v).map (polyFiberEmb d D α),
          |(polyDAG d D Q).weight (Sum.inl ⟨α, v⟩) u| ≤ _
      rw [Finset.sum_map]
      have hsum : ∑ x ∈ mNet.preds v,
          |(polyDAG d D Q).weight (Sum.inl ⟨α, v⟩) (polyFiberEmb d D α x)| =
          ∑ x ∈ mNet.preds v, |mNet.weight v x| :=
        Finset.sum_congr rfl fun x _ ↦ by rw [polyDAG_weight_inl_fiber]
      rw [hsum]
      exact (coordProdDAG_weight_l1_le _ _ v).trans
        ((by norm_num : (3 : ℝ) ≤ (3 : ℕ)).trans (Nat.cast_le.mpr hR_3))
    | inr u =>
      cases u
      change |Q.coeff 0| + ∑ w ∈ polyOutPreds d D, |(polyDAG d D Q).weight (Sum.inr ()) w| ≤ _
      rw [polyOutPreds, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
      change |Q.coeff 0| + ((∑ i : Fin d, |Q.coeff (Finsupp.single i 1)|) +
        ∑ α : {α // α ∈ highDegMonomials d D}, |Q.coeff α.1|) ≤ _
      have hsub : ∑ α : {α // α ∈ highDegMonomials d D}, |Q.coeff α.1| =
          ∑ α ∈ highDegMonomials d D, |Q.coeff α| := by
        simpa using (Finset.sum_coe_sort (highDegMonomials d D) (fun α ↦ |Q.coeff α|))
      rw [hsub, ← add_assoc, ← sum_allMonomialCover (fun α ↦ |Q.coeff α|)]
      have hl1_eq : BooleanFunction.mvPolyL1Norm Q =
          ∑ α ∈ allMonomialCover d D, |Q.coeff α| := by
        rw [BooleanFunction.mvPolyL1Norm_def]
        refine Finset.sum_subset (support_subset_allMonomialCover hdeg) fun α _ hnot ↦ ?_
        rw [MvPolynomial.notMem_support_iff.mp hnot, abs_zero]
      rw [← hl1_eq]; exact hl1.trans hC_le_R
  · intro z
    cases z with
    | inl p => exact (lipschitzWith_coordProdDAG_act _ _ p.2).weaken h2_le_R
    | inr u => cases u; exact lipschitzWith_clipIcc.weaken h1_le_R

/-- On `[0, 1]^d`, `polyDAG d D Q` evaluates to `clipIcc (MvPolynomial.eval y Q)` whenever
`Q.totalDegree ≤ D`. -/
theorem evalReal_polyDAG {d D : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hdeg : Q.totalDegree ≤ D)
    {y : Fin d → ℝ} (hy : ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1) :
    (polyDAG d D Q).evalReal y = clipIcc (MvPolynomial.eval y Q) := by
  have hpAcyc : (polyDAG d D Q).IsAcyclic := isAcyclic_polyDAG d D Q
  rw [NeuralDAG.evalReal_def, polyDAG_output, hpAcyc.evalVertex_inr y (Sum.inr ())]
  change clipIcc (Q.coeff 0 +
    ∑ w ∈ polyOutPreds d D,
      (polyDAG d D Q).weight (Sum.inr ()) w * (polyDAG d D Q).evalVertex y w) = _
  congr 1
  rw [polyOutPreds, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  have hlin : (∑ i : Fin d,
      (polyDAG d D Q).weight (Sum.inr ())
          ((⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ PolyVert d D) i) *
        (polyDAG d D Q).evalVertex y
          ((⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ PolyVert d D) i)) =
      ∑ i : Fin d, Q.coeff (Finsupp.single i 1) * y i := rfl
  have hhigh : (∑ α : {α // α ∈ highDegMonomials d D},
      (polyDAG d D Q).weight (Sum.inr ()) (polyOutMonomialEmb d D α) *
        (polyDAG d D Q).evalVertex y (polyOutMonomialEmb d D α)) =
      ∑ α ∈ highDegMonomials d D, Q.coeff α * ∏ i : Fin d, (y i) ^ (α i) := by
    rw [Finset.sum_congr rfl fun α _ ↦ congrArg₂ (· * ·)
        (show (polyDAG d D Q).weight (Sum.inr ()) (polyOutMonomialEmb d D α) = Q.coeff α.1 from rfl)
        (show (polyDAG d D Q).evalVertex y (polyOutMonomialEmb d D α) =
            ∏ i : Fin d, (y i) ^ (α.1 i) by
          change (polyDAG d D Q).evalVertex y (polyFiberEmb d D α
            (Sum.inr (monomialDAG α.1 (mem_highDegMonomials.mp α.2).1).output)) = _
          rw [evalVertex_polyDAG_fiber, ← NeuralDAG.evalReal_def, evalReal_monomialDAG _ _ hy])]
    simpa using (Finset.sum_coe_sort (highDegMonomials d D)
      (fun α ↦ Q.coeff α * ∏ i : Fin d, (y i) ^ (α i)))
  rw [hlin, hhigh, ← add_assoc]
  let term : (Fin d →₀ ℕ) → ℝ := fun α ↦ Q.coeff α * ∏ i : Fin d, (y i) ^ (α i)
  have h0 : Q.coeff 0 = term 0 := by simp [term]
  have h1 : (∑ i : Fin d, Q.coeff (Finsupp.single i 1) * y i) =
      ∑ i : Fin d, term (Finsupp.single i 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [term]; congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      have hsingle : (Finsupp.single i 1 : Fin d →₀ ℕ) j = 0 := by simp [Ne.symm hji]
      rw [hsingle, pow_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have heval_Q : MvPolynomial.eval y Q = ∑ α ∈ Q.support, term α := by
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [term]; congr 1
    exact Finsupp.prod_fintype α (fun i k ↦ (y i) ^ k) (fun _ ↦ pow_zero _)
  rw [h0, h1, ← sum_allMonomialCover term, heval_Q]
  exact (Finset.sum_subset (support_subset_allMonomialCover hdeg) fun α _ hnot ↦ by
    dsimp only [term]
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]).symm

/-- Exact neural representation of clipped bounded polynomials on `[0, 1]^d`: for every `d, D : ℕ`
and `1 ≤ C`, there exists `R : ℕ` such that every polynomial `Q` in `d` variables of total degree
at most `D` and coefficient $\ell^1$-norm at most `C` is realized on `[0, 1]^d` as
`y ↦ clipIcc (MvPolynomial.eval y Q)` by a bounded Lipschitz `NeuralDAG` of complexity at most
`R`. -/
theorem exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial
    (d D : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ R : ℕ, ∀ Q : MvPolynomial (Fin d) ℝ,
      Q.totalDegree ≤ D → BooleanFunction.mvPolyL1Norm Q ≤ C →
      ∃ (V : Type) (_ : Fintype V) (net : NeuralDAG d V),
        net.HasComplexityLe R ∧
          ∀ y : Fin d → ℝ, (∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1) →
            net.evalReal y = clipIcc (MvPolynomial.eval y Q) :=
  ⟨universalPolyBound d D C, fun Q hdeg hl1 ↦
    ⟨PolyVert d D, inferInstance, polyDAG d D Q,
      hasComplexityLe_polyDAG hC hdeg hl1, fun _ hy ↦ evalReal_polyDAG hdeg hy⟩⟩

/-- Concrete non-vacuity witness instantiating `exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial`
on the degree-`2` bilinear monomial `X 0 * X 1 : MvPolynomial (Fin 2) ℝ`. -/
theorem exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial_witness_mul :
    ∃ (R : ℕ) (V : Type) (_ : Fintype V) (net : NeuralDAG 2 V),
      net.HasComplexityLe R ∧
        (∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (0 : ℝ) 1) →
          net.evalReal y = y 0 * y 1) ∧
        net.evalReal ![1 / 2, 1 / 3] = 1 / 6 := by
  obtain ⟨R, hR⟩ := exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial 2 2 (le_refl (1 : ℝ))
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hdeg : Q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hl1 : BooleanFunction.mvPolyL1Norm Q ≤ 1 :=
    (BooleanFunction.mvPolyL1Norm_mul_le _ _).trans (by simp)
  obtain ⟨V, hfin, net, hcomp, heval⟩ := hR Q hdeg hl1
  have hprod : ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (0 : ℝ) 1) →
      net.evalReal y = y 0 * y 1 := fun y hy ↦ by
    rw [heval y hy]
    simpa [Q] using clipIcc_of_mem_Icc (mul_mem_Icc_zero_one (hy 0) (hy 1))
  refine ⟨R, V, hfin, net, hcomp, hprod, ?_⟩
  have hvec : ∀ i : Fin 2, (![(1 / 2 : ℝ), 1 / 3] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> { simp [Set.mem_Icc]; norm_num }
  rw [hprod _ hvec]; norm_num

end UniversalPoly

/-! ### 4. First-Layer Clipped Affine Precomposition (`compFirstLayer`) -/

section CompFirstLayer

variable {n m : ℕ} {V : Type*}

/-- Compose an `m`-input `NeuralDAG m V` with a first layer of `m` `clipIcc` units carrying weights
`wFirst : Fin m → Fin n → ℝ` and biases `bFirst : Fin m → ℝ`, yielding an `n`-input
`NeuralDAG n (Fin m ⊕ V)`. -/
def NeuralDAG.compFirstLayer (net : NeuralDAG m V) (wFirst : Fin m → Fin n → ℝ)
    (bFirst : Fin m → ℝ) : NeuralDAG n (Fin m ⊕ V) where
  preds
    | Sum.inl _ => Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    | Sum.inr v => (net.preds v).map ⟨Sum.inr, Sum.inr_injective⟩
  bias
    | Sum.inl i => bFirst i
    | Sum.inr v => net.bias v
  weight
    | Sum.inl i, Sum.inl j => wFirst i j
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr v, Sum.inr z => net.weight v z
  act
    | Sum.inl _ => clipIcc
    | Sum.inr v => net.act v
  output := Sum.inr net.output

@[simp, grind =] lemma NeuralDAG.compFirstLayer_output (net : NeuralDAG m V)
    (wFirst : Fin m → Fin n → ℝ) (bFirst : Fin m → ℝ) :
    (net.compFirstLayer wFirst bFirst).output = Sum.inr net.output := by
  rw [NeuralDAG.compFirstLayer]

private lemma nonInputEdge_compFirstLayer_iff (net : NeuralDAG m V) (wFirst : Fin m → Fin n → ℝ)
    (bFirst : Fin m → ℝ) (z₁ z₂ : Fin m ⊕ V) :
    (net.compFirstLayer wFirst bFirst).NonInputEdge z₁ z₂ ↔ net.Edge z₁ z₂ := by
  rw [NeuralDAG.nonInputEdge_iff]
  cases z₂ with
  | inl _ =>
    rw [NeuralDAG.edge_inl_iff]
    change Sum.inr z₁ ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
      Finset (Fin n ⊕ (Fin m ⊕ V))) ↔ False
    rw [Finset.mem_map]; exact ⟨fun ⟨_, _, hj⟩ ↦ (by cases hj), False.elim⟩
  | inr v =>
    rw [NeuralDAG.edge_inr_iff]
    change Sum.inr z₁ ∈ (net.preds v).map ⟨Sum.inr, Sum.inr_injective⟩ ↔ z₁ ∈ net.preds v; simp

@[simp] lemma NeuralDAG.isAcyclic_compFirstLayer (net : NeuralDAG m V)
    (wFirst : Fin m → Fin n → ℝ) (bFirst : Fin m → ℝ) :
    (net.compFirstLayer wFirst bFirst).IsAcyclic ↔ net.IsAcyclic := by
  have hrel : (net.compFirstLayer wFirst bFirst).NonInputEdge = net.Edge :=
    funext fun z₁ ↦ funext fun z₂ ↦
      propext (nonInputEdge_compFirstLayer_iff net wFirst bFirst z₁ z₂)
  rw [NeuralDAG.isAcyclic_iff_nonInput, NeuralDAG.isAcyclic_def, hrel]

/-- Precomposing an acyclic `NeuralDAG` with a first layer preserves acyclicity. -/
theorem NeuralDAG.IsAcyclic.compFirstLayer {net : NeuralDAG m V} (h : net.IsAcyclic)
    (wFirst : Fin m → Fin n → ℝ) (bFirst : Fin m → ℝ) :
    (net.compFirstLayer wFirst bFirst).IsAcyclic :=
  (net.isAcyclic_compFirstLayer wFirst bFirst).mpr h

/-- On an acyclic finite `NeuralDAG`, `net.compFirstLayer wFirst bFirst` evaluates to `net.evalReal`
applied to the vector of `clipIcc` first-layer affine activations. -/
theorem NeuralDAG.IsAcyclic.evalReal_compFirstLayer [Finite V] {net : NeuralDAG m V}
    (h : net.IsAcyclic) (wFirst : Fin m → Fin n → ℝ) (bFirst : Fin m → ℝ) (x : Fin n → ℝ) :
    (net.compFirstLayer wFirst bFirst).evalReal x =
      net.evalReal (fun i ↦ clipIcc (bFirst i + ∑ j : Fin n, wFirst i j * x j)) := by
  let cNet := net.compFirstLayer wFirst bFirst
  let y : Fin m → ℝ := fun i ↦ clipIcc (bFirst i + ∑ j : Fin n, wFirst i j * x j)
  have hcAcyc : cNet.IsAcyclic := h.compFirstLayer wFirst bFirst
  have hvert : ∀ z : Fin m ⊕ V, cNet.evalVertex x (Sum.inr z) = net.evalVertex y z := fun z ↦
    h.wellFounded.induction (C := fun z ↦ cNet.evalVertex x (Sum.inr z) = net.evalVertex y z) z
      fun a ih ↦ by
        cases a with
        | inl i =>
          rw [hcAcyc.evalVertex_inr x (Sum.inl i), net.evalVertex_inl y i]
          change clipIcc (bFirst i + ∑ u ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
            Finset (Fin n ⊕ (Fin m ⊕ V))), cNet.weight (Sum.inl i) u * cNet.evalVertex x u) = y i
          rw [Finset.sum_map]; rfl
        | inr v =>
          rw [hcAcyc.evalVertex_inr x (Sum.inr v), h.evalVertex_inr y v]
          change net.act v (net.bias v + ∑ u ∈ (net.preds v).map ⟨Sum.inr, Sum.inr_injective⟩,
            cNet.weight (Sum.inr v) u * cNet.evalVertex x u) = _
          congr 2; rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun b hb ↦ congrArg₂ (· * ·) rfl (ih b hb)
  rw [NeuralDAG.evalReal_def, NeuralDAG.compFirstLayer_output, NeuralDAG.evalReal_def]
  exact hvert (Sum.inr net.output)

/-- If `net` has complexity at most `R` and every first-layer unit has incoming affine
$\ell^1$-norm at most `1`, then `net.compFirstLayer wFirst bFirst` has complexity at most
`m + R`. -/
theorem NeuralDAG.HasComplexityLe.compFirstLayer [Fintype V] {net : NeuralDAG m V} {R : ℕ}
    (h : net.HasComplexityLe R) {wFirst : Fin m → Fin n → ℝ} {bFirst : Fin m → ℝ}
    (hw : ∀ i : Fin m, |bFirst i| + ∑ j : Fin n, |wFirst i j| ≤ 1) :
    (net.compFirstLayer wFirst bFirst).HasComplexityLe (m + R) := by
  have hpos : 1 ≤ R := h.pos
  rw [NeuralDAG.hasComplexityLe_def] at h ⊢
  rcases h with ⟨hacyc, hcard, hrange, hweight, hlip⟩
  have h1_le : (1 : ℝ) ≤ ((m + R : ℕ) : ℝ) := by exact_mod_cast hpos.trans (Nat.le_add_left R m)
  have hR_le : (R : ℝ) ≤ ((m + R : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left R m
  have h1_nn : (1 : NNReal) ≤ ((m + R : ℕ) : NNReal) := by
    exact_mod_cast hpos.trans (Nat.le_add_left R m)
  have hR_nn : (R : NNReal) ≤ ((m + R : ℕ) : NNReal) := by exact_mod_cast Nat.le_add_left R m
  refine ⟨hacyc.compFirstLayer wFirst bFirst,
    (Fintype.card_sum.trans (by rw [Fintype.card_fin])).le.trans (Nat.add_le_add_left hcard m),
    fun z t ↦ by cases z with | inl _ => exact clipIcc_mem_Icc t | inr v => exact hrange v t,
    fun z ↦ ?_, fun z ↦ by
      cases z with
      | inl _ => exact lipschitzWith_clipIcc.weaken h1_nn
      | inr v => exact (hlip v).weaken hR_nn⟩
  cases z with
  | inl i =>
    change |bFirst i| + ∑ u ∈ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
      Finset (Fin n ⊕ (Fin m ⊕ V))), |(net.compFirstLayer wFirst bFirst).weight (Sum.inl i) u| ≤ _
    rw [Finset.sum_map]; exact (hw i).trans h1_le
  | inr v =>
    change |net.bias v| + ∑ u ∈ (net.preds v).map ⟨Sum.inr, Sum.inr_injective⟩,
      |(net.compFirstLayer wFirst bFirst).weight (Sum.inr v) u| ≤ _
    rw [Finset.sum_map]; exact (hweight v).trans hR_le

end CompFirstLayer

end NeuralNetwork

namespace BooleanFunction

/-! ### 5. Rescaled Polynomial Bounds and Polynomial-to-Network Realization -/

section RescaleMvPoly

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hg_nonneg : 0 ≤ g a := (hf a ha_mem).trans (hfg a ha_mem)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul_of_nonneg_right (hfg a ha_mem) hprod_nonneg).trans
      (mul_le_mul_of_nonneg_left ih' hg_nonneg)

/-- Rescaled multivariate polynomial `Q(y₁, ..., yₘ) = p(2Ky₁ - K, ..., 2Kyₘ - K)` shifting a
polynomial `p` on `[-K, K]^m` to `[0, 1]^m`. -/
def rescaleMvPoly {m : ℕ} (K : ℕ) (p : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.bind₁
    (fun i : Fin m ↦ MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i - MvPolynomial.C (K : ℝ)) p

lemma rescaleMvPoly_def {m : ℕ} (K : ℕ) (p : MvPolynomial (Fin m) ℝ) :
    rescaleMvPoly K p =
      MvPolynomial.bind₁
        (fun i : Fin m ↦
          MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i - MvPolynomial.C (K : ℝ)) p := by
  rw [rescaleMvPoly]

private lemma totalDegree_affineShift_le {m : ℕ} (K : ℕ) (i : Fin m) :
    (MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i -
      MvPolynomial.C (K : ℝ) : MvPolynomial (Fin m) ℝ).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← map_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, Nat.max_zero]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private lemma mvPolyL1Norm_affineShift_le {m : ℕ} (K : ℕ) (i : Fin m) :
    mvPolyL1Norm (MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i -
      MvPolynomial.C (K : ℝ) : MvPolynomial (Fin m) ℝ) ≤ 3 * (K : ℝ) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h2K : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
  calc mvPolyL1Norm (MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i - MvPolynomial.C (K : ℝ))
      ≤ mvPolyL1Norm (MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i : MvPolynomial (Fin m) ℝ) +
          mvPolyL1Norm (MvPolynomial.C (K : ℝ) : MvPolynomial (Fin m) ℝ) :=
        mvPolyL1Norm_sub_le _ _
    _ ≤ mvPolyL1Norm (MvPolynomial.C (2 * (K : ℝ)) : MvPolynomial (Fin m) ℝ) *
          mvPolyL1Norm (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) +
          mvPolyL1Norm (MvPolynomial.C (K : ℝ) : MvPolynomial (Fin m) ℝ) := by
        gcongr; exact mvPolyL1Norm_mul_le _ _
    _ = |2 * (K : ℝ)| * 1 + |(K : ℝ)| := by
        rw [mvPolyL1Norm_C, mvPolyL1Norm_X, mvPolyL1Norm_C]
    _ = 3 * (K : ℝ) := by rw [abs_of_nonneg h2K, abs_of_nonneg hK]; ring

/-- Affine coordinate rescaling preserves any upper bound `D` on total degree. -/
theorem totalDegree_rescaleMvPoly_le {m K D : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hdeg : p.totalDegree ≤ D) :
    (rescaleMvPoly K p).totalDegree ≤ D := by
  let g : Fin m → MvPolynomial (Fin m) ℝ :=
    fun i ↦ MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i - MvPolynomial.C (K : ℝ)
  rw [rescaleMvPoly_def]
  conv_lhs => rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.bind₁_monomial]
  calc (MvPolynomial.C (p.coeff d) * ∏ i ∈ d.support, g i ^ d i).totalDegree
      ≤ (MvPolynomial.C (p.coeff d)).totalDegree +
          (∏ i ∈ d.support, g i ^ d i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ d.support, (g i ^ d i).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) 0
    _ ≤ ∑ i ∈ d.support, d i * (g i).totalDegree := by
        rw [zero_add]; exact Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ d.support, d i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (d i) (totalDegree_affineShift_le K i)
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ D := (MvPolynomial.le_totalDegree hd).trans hdeg

/-- For `1 ≤ K`, `p.totalDegree ≤ K`, and `mvPolyL1Norm p ≤ K`, the rescaled polynomial
`rescaleMvPoly K p` has coefficient $\ell^1$-norm at most `K * (3 * K) ^ K`. -/
theorem mvPolyL1Norm_rescaleMvPoly_le {m K : ℕ} (hK : 1 ≤ K) {p : MvPolynomial (Fin m) ℝ}
    (hdeg : p.totalDegree ≤ K) (hl1 : mvPolyL1Norm p ≤ (K : ℝ)) :
    mvPolyL1Norm (rescaleMvPoly K p) ≤ (K : ℝ) * (3 * (K : ℝ)) ^ K := by
  let g : Fin m → MvPolynomial (Fin m) ℝ :=
    fun i ↦ MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i - MvPolynomial.C (K : ℝ)
  have h3K_one : (1 : ℝ) ≤ 3 * (K : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    linarith
  rw [rescaleMvPoly_def]
  conv_lhs => rw [p.as_sum, map_sum]
  calc mvPolyL1Norm (∑ d ∈ p.support, MvPolynomial.bind₁ g (MvPolynomial.monomial d (p.coeff d)))
      ≤ ∑ d ∈ p.support,
          mvPolyL1Norm (MvPolynomial.bind₁ g (MvPolynomial.monomial d (p.coeff d))) :=
        mvPolyL1Norm_sum_le _ _
    _ ≤ ∑ d ∈ p.support, |p.coeff d| * (3 * (K : ℝ)) ^ K := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [MvPolynomial.bind₁_monomial]
        have hdK : ∑ i ∈ d.support, d i ≤ K := (MvPolynomial.le_totalDegree hd).trans hdeg
        have hprod1 : (∏ i ∈ d.support, mvPolyL1Norm (g i ^ d i)) ≤
            ∏ i ∈ d.support, mvPolyL1Norm (g i) ^ d i :=
          finset_prod_le_prod_of_nonneg d.support (fun i _ ↦ mvPolyL1Norm_nonneg _)
            fun i _ ↦ mvPolyL1Norm_pow_le _ _
        have hprod2 : (∏ i ∈ d.support, mvPolyL1Norm (g i) ^ d i) ≤
            ∏ i ∈ d.support, (3 * (K : ℝ)) ^ d i :=
          finset_prod_le_prod_of_nonneg d.support
            (fun i _ ↦ pow_nonneg (mvPolyL1Norm_nonneg _) _)
            fun i _ ↦ pow_le_pow_left₀ (mvPolyL1Norm_nonneg _)
              (mvPolyL1Norm_affineShift_le K i) _
        calc mvPolyL1Norm (MvPolynomial.C (p.coeff d) * ∏ i ∈ d.support, g i ^ d i)
            ≤ mvPolyL1Norm (MvPolynomial.C (p.coeff d) : MvPolynomial (Fin m) ℝ) *
                mvPolyL1Norm (∏ i ∈ d.support, g i ^ d i) := mvPolyL1Norm_mul_le _ _
          _ ≤ |p.coeff d| * ∏ i ∈ d.support, mvPolyL1Norm (g i ^ d i) := by
              rw [mvPolyL1Norm_C]
              exact mul_le_mul_of_nonneg_left (mvPolyL1Norm_prod_le _ _) (abs_nonneg _)
          _ ≤ |p.coeff d| * ∏ i ∈ d.support, mvPolyL1Norm (g i) ^ d i :=
              mul_le_mul_of_nonneg_left hprod1 (abs_nonneg _)
          _ ≤ |p.coeff d| * ∏ i ∈ d.support, (3 * (K : ℝ)) ^ d i :=
              mul_le_mul_of_nonneg_left hprod2 (abs_nonneg _)
          _ = |p.coeff d| * (3 * (K : ℝ)) ^ (∑ i ∈ d.support, d i) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ |p.coeff d| * (3 * (K : ℝ)) ^ K :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3K_one hdK) (abs_nonneg _)
    _ = mvPolyL1Norm p * (3 * (K : ℝ)) ^ K := by rw [← Finset.sum_mul, ← mvPolyL1Norm_def]
    _ ≤ (K : ℝ) * (3 * (K : ℝ)) ^ K := by gcongr

/-- Evaluating `rescaleMvPoly K p` at `(L i + K) / (2 * K)` recovers `MvPolynomial.eval L p`
whenever `1 ≤ K`. -/
theorem eval_rescaleMvPoly {m K : ℕ} (hK : 1 ≤ K) (p : MvPolynomial (Fin m) ℝ)
    (L : Fin m → ℝ) :
    MvPolynomial.eval (fun i ↦ (L i + (K : ℝ)) / (2 * (K : ℝ))) (rescaleMvPoly K p) =
      MvPolynomial.eval L p := by
  have h2K_ne : (2 * (K : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    positivity
  rw [rescaleMvPoly_def]
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) _ (MvPolynomial.bind₁ _ p) =
    MvPolynomial.eval₂Hom (RingHom.id ℝ) L p
  rw [MvPolynomial.eval₂Hom_bind₁]
  suffices hfun : (fun i : Fin m ↦
      MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun j ↦ (L j + (K : ℝ)) / (2 * (K : ℝ)))
        (MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i - MvPolynomial.C (K : ℝ))) = L by
    rw [hfun]
  funext i
  change MvPolynomial.eval (fun j ↦ (L j + (K : ℝ)) / (2 * (K : ℝ)))
    (MvPolynomial.C (2 * (K : ℝ)) * MvPolynomial.X i - MvPolynomial.C (K : ℝ)) = L i
  simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  field_simp [h2K_ne]; ring

end RescaleMvPoly

section PolyToNN

/-- Polynomial structure implies bounded neural-network representation: for every `K : ℕ`, there
exists `K' : ℕ` (depending only on `K`) such that every fuzzy Boolean function `f` satisfying
`HasPolynomialProperty K ε f` satisfies `HasBoundedNNProperty K' ε f`. -/
theorem exists_hasBoundedNNProperty_of_hasPolynomialProperty (K : ℕ) :
    ∃ K' : ℕ, ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε : ℝ},
      IsFuzzyBoolean f → HasPolynomialProperty K ε f → HasBoundedNNProperty K' ε f := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · exact ⟨0, fun _ hpoly ↦ (not_hasPolynomialProperty_zero _ _ hpoly).elim⟩
  · have hK1 : 1 ≤ K := hK_pos
    let C : ℝ := (K : ℝ) * (3 * (K : ℝ)) ^ K
    have hC1 : 1 ≤ C := by
      have hKr : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
      have hpow : (1 : ℝ) ≤ (3 * (K : ℝ)) ^ K := one_le_pow₀ (by linarith)
      dsimp only [C]; nlinarith
    let K' : ℕ := (Finset.Icc 1 K).sup fun m ↦ m + NeuralNetwork.universalPolyBound m K C
    refine ⟨K', fun {n} {f} {ε} hf hpoly ↦ ?_⟩
    rw [hasPolynomialProperty_def] at hpoly
    obtain ⟨m, ⟨hm1, hmK⟩, w, p, hw, hdeg, hl1, happ⟩ := hpoly
    let Q := rescaleMvPoly K p
    have hQ_deg : Q.totalDegree ≤ K := totalDegree_rescaleMvPoly_le hdeg
    have hQ_l1 : mvPolyL1Norm Q ≤ C := mvPolyL1Norm_rescaleMvPoly_le hK1 hdeg hl1
    let auxNet := NeuralNetwork.polyDAG m K Q
    have haux_comp : auxNet.HasComplexityLe (NeuralNetwork.universalPolyBound m K C) :=
      NeuralNetwork.hasComplexityLe_polyDAG hC1 hQ_deg hQ_l1
    let wFirst : Fin m → Fin n → ℝ := fun i j ↦ w i j / (2 * (K : ℝ))
    let bFirst : Fin m → ℝ := fun _ ↦ (1 / 2 : ℝ)
    have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
      have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      positivity
    have hwFirst : ∀ i : Fin m, |bFirst i| + ∑ j : Fin n, |wFirst i j| ≤ 1 := fun i ↦ by
      dsimp only [bFirst, wFirst]
      have habs : ∑ j : Fin n, |w i j / (2 * (K : ℝ))| =
          (∑ j : Fin n, |w i j|) / (2 * (K : ℝ)) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_div, abs_of_pos h2K_pos]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), habs]
      have hdiv : (∑ j : Fin n, |w i j|) / (2 * (K : ℝ)) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ h2K_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hw i]
      linarith
    let fullNet := auxNet.compFirstLayer wFirst bFirst
    have hfull_m : fullNet.HasComplexityLe (m + NeuralNetwork.universalPolyBound m K C) :=
      haux_comp.compFirstLayer hwFirst
    have hm_le_K' : m + NeuralNetwork.universalPolyBound m K C ≤ K' :=
      Finset.le_sup (f := fun m ↦ m + NeuralNetwork.universalPolyBound m K C)
        (Finset.mem_Icc.mpr ⟨hm1, hmK⟩)
    rw [hasBoundedNNProperty_def]
    refine ⟨Fin m ⊕ NeuralNetwork.PolyVert m K, inferInstance, fullNet,
      hfull_m.mono hm_le_K', fun x ↦ ?_⟩
    have hY_eq : ∀ i : Fin m,
        bFirst i + ∑ j : Fin n, wFirst i j * boolToReal (x j) =
          (coordLinearForm (w i) x + (K : ℝ)) / (2 * (K : ℝ)) := fun i ↦ by
      dsimp only [bFirst, wFirst]
      rw [coordLinearForm_def]
      have hsum_div : (∑ j : Fin n, w i j / (2 * (K : ℝ)) * boolToReal (x j)) =
          (∑ j : Fin n, w i j * boolToReal (x j)) / (2 * (K : ℝ)) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_div]; field_simp [h2K_pos.ne']; ring
    have hY_mem : ∀ i : Fin m,
        (coordLinearForm (w i) x + (K : ℝ)) / (2 * (K : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      have hL_abs : |coordLinearForm (w i) x| ≤ (K : ℝ) :=
        (abs_coordLinearForm_le_sum_abs (w i) x).trans (hw i)
      obtain ⟨hL_low, hL_high⟩ := abs_le.mp hL_abs
      exact ⟨div_nonneg (by linarith) h2K_pos.le, (div_le_one h2K_pos).mpr (by linarith)⟩
    have heval_full : fullNet.eval x =
        NeuralNetwork.clipIcc (MvPolynomial.eval (fun i ↦ coordLinearForm (w i) x) p) := by
      rw [NeuralNetwork.NeuralDAG.eval_def]
      change (auxNet.compFirstLayer wFirst bFirst).evalReal (fun i ↦ boolToReal (x i)) = _
      rw [haux_comp.1.evalReal_compFirstLayer]
      have hclipY : (fun i : Fin m ↦
          NeuralNetwork.clipIcc (bFirst i + ∑ j : Fin n, wFirst i j * boolToReal (x j))) =
          fun i : Fin m ↦ (coordLinearForm (w i) x + (K : ℝ)) / (2 * (K : ℝ)) := by
        funext i; rw [hY_eq i, NeuralNetwork.clipIcc_of_mem_Icc (hY_mem i)]
      rw [hclipY, NeuralNetwork.evalReal_polyDAG hQ_deg hY_mem, eval_rescaleMvPoly hK1 p]
    rw [heval_full]
    have hfx_mem : f x ∈ Set.Icc (0 : ℝ) 1 := ⟨hf.nonneg x, hf.le_one x⟩
    exact (NeuralNetwork.abs_sub_clipIcc_le hfx_mem _).trans (happ x)

/-- Specialization of `exists_hasBoundedNNProperty_of_hasPolynomialProperty` to accuracy
parameters `ε ∈ (0, 1)`. -/
theorem exists_hasBoundedNNProperty_of_hasPolynomialProperty_Ioo (K : ℕ) :
    ∃ K' : ℕ, ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) 1 → IsFuzzyBoolean f →
        HasPolynomialProperty K ε f → HasBoundedNNProperty K' ε f := by
  obtain ⟨K', hK'⟩ := exists_hasBoundedNNProperty_of_hasPolynomialProperty K
  exact ⟨K', fun _ hf hpoly ↦ hK' hf hpoly⟩

/-- Concrete non-vacuity witness instantiating
`exists_hasBoundedNNProperty_of_hasPolynomialProperty` on the two-bit conjunction
`f x = boolToReal (x 0) * boolToReal (x 1)` with `K = 2` and `ε = 1 / 4`. -/
theorem exists_hasBoundedNNProperty_witness_and :
    ∃ K' : ℕ, HasBoundedNNProperty K' (1 / 4 : ℝ)
      (fun x : Fin 2 → Bool ↦ boolToReal (x 0) * boolToReal (x 1)) := by
  obtain ⟨K', hK'⟩ := exists_hasBoundedNNProperty_of_hasPolynomialProperty 2
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ boolToReal (x 0) * boolToReal (x 1)
  have hf : IsFuzzyBoolean f := (isFuzzyBoolean_iff f).mpr fun x ↦
    ⟨mul_nonneg (boolToReal_nonneg _) (boolToReal_nonneg _), by
      nlinarith [boolToReal_nonneg (x 0), boolToReal_le_one (x 0),
        boolToReal_nonneg (x 1), boolToReal_le_one (x 1)]⟩
  have hpoly : HasPolynomialProperty 2 (1 / 4 : ℝ) f := by
    rw [hasPolynomialProperty_def]
    let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
    refine ⟨2, ⟨by omega, le_rfl⟩, w, p, fun i ↦ ?_,
      (MvPolynomial.totalDegree_mul _ _).trans (by simp),
      (mvPolyL1Norm_mul_le _ _).trans (by simp), fun x ↦ ?_⟩
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> { rw [Fin.sum_univ_two]; norm_num [w] }
    · have hw0 : coordLinearForm (w 0) x = boolToReal (x 0) := by
        rw [coordLinearForm_def, Fin.sum_univ_two]; simp [w]
      have hw1 : coordLinearForm (w 1) x = boolToReal (x 1) := by
        rw [coordLinearForm_def, Fin.sum_univ_two]; simp [w]
      simp [p, f, hw0, hw1]
  exact ⟨K', hK' hf hpoly⟩

end PolyToNN

end BooleanFunction

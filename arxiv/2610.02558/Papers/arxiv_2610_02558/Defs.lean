module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Diadie Ba, "Bias-Corrected
   Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete
   Bivariate Case: Theory and an Application to Motor Insurance", arXiv:2610.02558,
   https://arxiv.org/abs/2610.02558. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.Control.TeamControl.EmpiricalFiber
public import Mathlib.Logic.Equiv.Fin.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Univariate Reduction, Bivariate Entropies, and Plug-In Estimators

This module formalizes Section 2 of Amadou Diadié Bâ (*Bias-Corrected
Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete Bivariate
Case: Theory and an Application to Motor Insurance*, `arXiv:2610.02558`):

1. **Univariate reduction bijections (§2.1)**: canonical `0`-based index equivalence
   `finProdFinEquiv : Fin r × Fin s ≃ Fin (r * s)` and `1`-based equivalence `deltaOneBased`
   matching `\eqref{eq:delta}` and `\eqref{eq:inverse}`, together with PMF and random-variable
   reduction identities (`\eqref{eq:inverse}`, `\eqref{eq:forward}`).
2. **Bivariate entropy measures and equivalences (§2.2–§2.3, Definition 1)**: `marginalFst`,
   `marginalSnd`, `jointEntropy`, `condEntropy`, and `bivarMutualInfo`, bridging directly to
   `InformationTheory.{pmfShannonEntropyReal, condEntropyReal, mutualInfo}` and proving
   `\eqref{eq:HXY=HZ}`, `\eqref{eq:cond}`, and `\eqref{eq:mi}`.
3. **Empirical distributions and plug-in estimators (§2.4)**: `empiricalJointPMFFromUniv`,
   `plugInJointEntropy`, `plugInCondEntropy`, and `plugInMutualInfo` (`\eqref{eq:empdist}`–
   `\eqref{eq:plugmi}`), with univariate reduction equalities for plug-in estimators.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_02558

section ReductionBijections

/-- Canonical equivalence between the `1`-based index range `{1, ..., n}` and `Fin n`. -/
@[expose] def finOneEquiv (n : ℕ) : {i : ℕ // 1 ≤ i ∧ i ≤ n} ≃ Fin n where
  toFun x := ⟨x.1 - 1, by obtain ⟨i, h1, hn⟩ := x; change i - 1 < n; omega⟩
  invFun i := ⟨i.1 + 1, by have hi := i.isLt; omega⟩
  left_inv x := by obtain ⟨i, h1, hn⟩ := x; ext; change (i - 1) + 1 = i; omega
  right_inv i := by ext; rfl

/-- Forward evaluation of `finOneEquiv`. -/
@[simp] lemma finOneEquiv_apply (n : ℕ) (x : {i : ℕ // 1 ≤ i ∧ i ≤ n}) :
    (finOneEquiv n x : ℕ) = x.1 - 1 := rfl

/-- Inverse evaluation of `finOneEquiv`. -/
@[simp] lemma finOneEquiv_symm_apply (n : ℕ) (i : Fin n) :
    ((finOneEquiv n).symm i).1 = i.1 + 1 := rfl

/-- The `1`-based bivariate-to-univariate reduction bijection `\delta : I × J → K`
(`\eqref{eq:delta}`) induced by `finProdFinEquiv : Fin r × Fin s ≃ Fin (r * s)`. -/
@[expose] def deltaOneBased (r s : ℕ) :
    {i : ℕ // 1 ≤ i ∧ i ≤ r} × {j : ℕ // 1 ≤ j ∧ j ≤ s} ≃ {k : ℕ // 1 ≤ k ∧ k ≤ r * s} :=
  (Equiv.prodCongr (finOneEquiv r) (finOneEquiv s)).trans
    (finProdFinEquiv.trans (finOneEquiv (r * s)).symm)

/-- Definitional unfolding of `deltaOneBased`. -/
lemma deltaOneBased_def (r s : ℕ) :
    deltaOneBased r s = (Equiv.prodCongr (finOneEquiv r) (finOneEquiv s)).trans
      (finProdFinEquiv.trans (finOneEquiv (r * s)).symm) := rfl

/-- Forward formula `\delta(i, j) = s * (i - 1) + j` (`\eqref{eq:delta}`). -/
@[simp] lemma deltaOneBased_apply {r s : ℕ}
    (i : {i : ℕ // 1 ≤ i ∧ i ≤ r}) (j : {j : ℕ // 1 ≤ j ∧ j ≤ s}) :
    (deltaOneBased r s (i, j)).1 = s * (i.1 - 1) + j.1 := by
  have hj : 1 ≤ j.1 := j.2.1
  rw [deltaOneBased_def, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply]
  change ((finOneEquiv (r * s)).symm (finProdFinEquiv (finOneEquiv r i, finOneEquiv s j))).1 =
    s * (i.1 - 1) + j.1
  rw [finOneEquiv_symm_apply]
  change ((finOneEquiv s j).1 + s * (finOneEquiv r i).1) + 1 = s * (i.1 - 1) + j.1
  rw [finOneEquiv_apply, finOneEquiv_apply]
  omega

/-- First coordinate of the inverse `\delta^{-1}(k)` (`\eqref{eq:inverse}`):
`1 + (k - 1) / s`. -/
@[simp] lemma deltaOneBased_symm_fst {r s : ℕ} (k : {k : ℕ // 1 ≤ k ∧ k ≤ r * s}) :
    ((deltaOneBased r s).symm k).1.1 = 1 + (k.1 - 1) / s := by
  rw [deltaOneBased_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  change ((finOneEquiv r).symm (finProdFinEquiv.symm (finOneEquiv (r * s) k)).1).1 =
    1 + (k.1 - 1) / s
  rw [finOneEquiv_symm_apply]
  change (finOneEquiv (r * s) k).1 / s + 1 = 1 + (k.1 - 1) / s
  rw [finOneEquiv_apply]
  omega

/-- Second coordinate of the inverse `\delta^{-1}(k)` (`\eqref{eq:inverse}`):
`k - s * ((k - 1) / s)`. -/
@[simp] lemma deltaOneBased_symm_snd {r s : ℕ} (k : {k : ℕ // 1 ≤ k ∧ k ≤ r * s}) :
    ((deltaOneBased r s).symm k).2.1 = k.1 - s * ((k.1 - 1) / s) := by
  have hk : 1 ≤ k.1 := k.2.1
  have hmod : s * ((k.1 - 1) / s) + (k.1 - 1) % s = k.1 - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod' (k.1 - 1) s
  rw [deltaOneBased_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  change ((finOneEquiv s).symm (finProdFinEquiv.symm (finOneEquiv (r * s) k)).2).1 =
    k.1 - s * ((k.1 - 1) / s)
  rw [finOneEquiv_symm_apply]
  change (finOneEquiv (r * s) k).1 % s + 1 = k.1 - s * ((k.1 - 1) / s)
  rw [finOneEquiv_apply]
  omega

end ReductionBijections

noncomputable section BivariateMeasuresAndReduction

/-- Univariate pushforward `PMF` associated to a bivariate joint `PMF` along `e : α × β ≃ γ`. -/
@[expose] def jointToUnivPMF {α β γ : Type*} (e : α × β ≃ γ) (p : PMF (α × β)) : PMF γ :=
  p.map e

/-- Definitional unfolding of `jointToUnivPMF`. -/
lemma jointToUnivPMF_def {α β γ : Type*} (e : α × β ≃ γ) (p : PMF (α × β)) :
    jointToUnivPMF e p = p.map e := rfl

/-- Bivariate `PMF` recovered from a univariate `PMF` along `e : α × β ≃ γ`. -/
@[expose] def univToJointPMF {α β γ : Type*} (e : α × β ≃ γ) (pZ : PMF γ) : PMF (α × β) :=
  pZ.map e.symm

/-- Definitional unfolding of `univToJointPMF`. -/
lemma univToJointPMF_def {α β γ : Type*} (e : α × β ≃ γ) (pZ : PMF γ) :
    univToJointPMF e pZ = pZ.map e.symm := rfl

/-- Pointwise evaluation of `jointToUnivPMF` (`\eqref{eq:inverse}` at the `PMF` level). -/
@[simp] lemma jointToUnivPMF_apply {α β γ : Type*} (e : α × β ≃ γ) (p : PMF (α × β))
    (k : γ) : jointToUnivPMF e p k = p (e.symm k) := by
  rw [jointToUnivPMF_def, PMF.map_apply, tsum_eq_single (e.symm k)]
  · simp
  · intro z hz
    have hne : k ≠ e z := fun h ↦ hz (e.symm_apply_eq.mpr h).symm
    simp [hne]

/-- Pointwise evaluation of `univToJointPMF` (`\eqref{eq:forward}` at the `PMF` level). -/
@[simp] lemma univToJointPMF_apply {α β γ : Type*} (e : α × β ≃ γ) (pZ : PMF γ)
    (z : α × β) : univToJointPMF e pZ z = pZ (e z) := by
  rw [univToJointPMF_def, PMF.map_apply, tsum_eq_single (e z)]
  · simp
  · intro k hk
    have hne : z ≠ e.symm k := fun h ↦ hk (e.eq_symm_apply.mp h).symm
    simp [hne]

/-- `univToJointPMF e` is left inverse to `jointToUnivPMF e`. -/
@[simp] lemma univToJointPMF_jointToUnivPMF {α β γ : Type*} (e : α × β ≃ γ)
    (p : PMF (α × β)) : univToJointPMF e (jointToUnivPMF e p) = p := by
  ext z; simp

/-- `jointToUnivPMF e` is right inverse to `univToJointPMF e`. -/
@[simp] lemma jointToUnivPMF_univToJointPMF {α β γ : Type*} (e : α × β ≃ γ)
    (pZ : PMF γ) : jointToUnivPMF e (univToJointPMF e pZ) = pZ := by
  ext k; simp

/-- Inverse reduction relation `\eqref{eq:inverse}` for bivariate and univariate random variables:
`P.real {ω | Z ω = k} = P.real {ω | X ω = (e.symm k).1 ∧ Y ω = (e.symm k).2}` when
`Z = fun ω ↦ e (X ω, Y ω)`. -/
theorem probReal_univ_eq_probReal_pair {Ω α β γ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e : α × β ≃ γ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hZ : ∀ ω, Z ω = e (X ω, Y ω)) (k : γ) :
    P.real {ω | Z ω = k} = P.real {ω | X ω = (e.symm k).1 ∧ Y ω = (e.symm k).2} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hZ ω, ← e.eq_symm_apply, Prod.ext_iff]

/-- Forward reduction relation `\eqref{eq:forward}` for bivariate and univariate random variables:
`P.real {ω | X ω = i ∧ Y ω = j} = P.real {ω | Z ω = e (i, j)}` when
`Z = fun ω ↦ e (X ω, Y ω)`. -/
theorem probReal_pair_eq_probReal_univ {Ω α β γ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e : α × β ≃ γ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hZ : ∀ ω, Z ω = e (X ω, Y ω)) (i : α) (j : β) :
    P.real {ω | X ω = i ∧ Y ω = j} = P.real {ω | Z ω = e (i, j)} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hZ ω, e.apply_eq_iff_eq, Prod.ext_iff]

/-- Explicit `1`-based inverse reduction formula `\eqref{eq:inverse}` on `{1..r} × {1..s}`. -/
theorem probReal_univOneBased_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {r s : ℕ} (X : Ω → {i : ℕ // 1 ≤ i ∧ i ≤ r}) (Y : Ω → {j : ℕ // 1 ≤ j ∧ j ≤ s})
    (Z : Ω → {k : ℕ // 1 ≤ k ∧ k ≤ r * s}) (hZ : ∀ ω, Z ω = deltaOneBased r s (X ω, Y ω))
    (k : {k : ℕ // 1 ≤ k ∧ k ≤ r * s}) :
    P.real {ω | Z ω = k} = P.real {ω |
      (X ω).1 = 1 + (k.1 - 1) / s ∧ (Y ω).1 = k.1 - s * ((k.1 - 1) / s)} := by
  rw [probReal_univ_eq_probReal_pair P (deltaOneBased r s) X Y Z hZ k]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Subtype.ext_iff, deltaOneBased_symm_fst, deltaOneBased_symm_snd]

/-- Explicit `1`-based forward reduction formula `\eqref{eq:forward}` on `{1..r} × {1..s}`. -/
theorem probReal_pairOneBased_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {r s : ℕ} (X : Ω → {i : ℕ // 1 ≤ i ∧ i ≤ r}) (Y : Ω → {j : ℕ // 1 ≤ j ∧ j ≤ s})
    (Z : Ω → {k : ℕ // 1 ≤ k ∧ k ≤ r * s}) (hZ : ∀ ω, Z ω = deltaOneBased r s (X ω, Y ω))
    (i : {i : ℕ // 1 ≤ i ∧ i ≤ r}) (j : {j : ℕ // 1 ≤ j ∧ j ≤ s}) :
    P.real {ω | X ω = i ∧ Y ω = j} =
      P.real {ω | (Z ω).1 = s * (i.1 - 1) + j.1} := by
  rw [probReal_pair_eq_probReal_univ P (deltaOneBased r s) X Y Z hZ i j]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Subtype.ext_iff, deltaOneBased_apply]

/-- First marginal `PMF` `p_X` of a bivariate joint `PMF` `p`. -/
@[expose] def marginalFst {α β : Type*} (p : PMF (α × β)) : PMF α :=
  p.map Prod.fst

/-- Definitional unfolding of `marginalFst`. -/
lemma marginalFst_def {α β : Type*} (p : PMF (α × β)) :
    marginalFst p = p.map Prod.fst := rfl

/-- Second marginal `PMF` `p_Y` of a bivariate joint `PMF` `p`. -/
@[expose] def marginalSnd {α β : Type*} (p : PMF (α × β)) : PMF β :=
  p.map Prod.snd

/-- Definitional unfolding of `marginalSnd`. -/
lemma marginalSnd_def {α β : Type*} (p : PMF (α × β)) :
    marginalSnd p = p.map Prod.snd := rfl

/-- Marginal row-sum evaluation for `marginalFst`. -/
@[simp] lemma marginalFst_apply {α β : Type*} [Fintype β] (p : PMF (α × β)) (i : α) :
    marginalFst p i = ∑ j : β, p (i, j) :=
  PMF.map_fst_apply_fintype p i

/-- Real-valued marginal row-sum evaluation for `marginalFst`. -/
lemma toReal_marginalFst_apply {α β : Type*} [Fintype β] (p : PMF (α × β)) (i : α) :
    (marginalFst p i).toReal = ∑ j : β, (p (i, j)).toReal := by
  rw [marginalFst_apply, ENNReal.toReal_sum (fun j _ ↦ p.apply_ne_top (i, j))]

/-- Marginal column-sum evaluation for `marginalSnd`. -/
@[simp] lemma marginalSnd_apply {α β : Type*} [Fintype α] (p : PMF (α × β)) (j : β) :
    marginalSnd p j = ∑ i : α, p (i, j) :=
  PMF.map_snd_apply_fintype p j

/-- Real-valued marginal column-sum evaluation for `marginalSnd`. -/
lemma toReal_marginalSnd_apply {α β : Type*} [Fintype α] (p : PMF (α × β)) (j : β) :
    (marginalSnd p j).toReal = ∑ i : α, (p (i, j)).toReal := by
  rw [marginalSnd_apply, ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top (i, j))]

/-- Univariate-reduction row-sum formula `p_{X,i} = \sum_j p_{Z,\delta(i,j)}` (§2.2). -/
lemma toReal_marginalFst_eq_sum_jointToUniv {α β γ : Type*} [Fintype β]
    (e : α × β ≃ γ) (p : PMF (α × β)) (i : α) :
    (marginalFst p i).toReal = ∑ j : β, (jointToUnivPMF e p (e (i, j))).toReal := by
  simp only [toReal_marginalFst_apply, jointToUnivPMF_apply, Equiv.symm_apply_apply]

/-- Univariate-reduction column-sum formula `p_{Y,j} = \sum_i p_{Z,\delta(i,j)}` (§2.2). -/
lemma toReal_marginalSnd_eq_sum_jointToUniv {α β γ : Type*} [Fintype α]
    (e : α × β ≃ γ) (p : PMF (α × β)) (j : β) :
    (marginalSnd p j).toReal = ∑ i : α, (jointToUnivPMF e p (e (i, j))).toReal := by
  simp only [toReal_marginalSnd_apply, jointToUnivPMF_apply, Equiv.symm_apply_apply]

/-- **Joint entropy** `H(p_{(X,Y)}) = - \sum_{i,j} p_{i,j} \log p_{i,j}` (Definition 1(a)). -/
@[expose] def jointEntropy {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ :=
  pmfShannonEntropyReal p

/-- Definitional unfolding of `jointEntropy` to `InformationTheory.pmfShannonEntropyReal`. -/
lemma jointEntropy_def {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    jointEntropy p = pmfShannonEntropyReal p := rfl

/-- Explicit sum representation of `jointEntropy` matching Definition 1(a). -/
lemma jointEntropy_eq_neg_sum {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    jointEntropy p = - ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (p (i, j)).toReal := by
  rw [jointEntropy_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.negMulLog]

/-- Bridge from `jointEntropy` to measure-level `shannonEntropyReal`. -/
lemma jointEntropy_eq_shannonEntropyReal {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    jointEntropy p = shannonEntropyReal p.toMeasure := by
  rw [jointEntropy_def, shannonEntropyReal_toMeasure]

/-- Nonnegativity of `jointEntropy`. -/
lemma jointEntropy_nonneg {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ jointEntropy p :=
  pmfShannonEntropyReal_nonneg p

/-- **Conditional entropy** `H(p_{Y|X}) = - \sum_{i,j} p_{i,j} \log(p_{i,j} / p_{X,i})`
(Definition 1(b)). -/
@[expose] def condEntropy {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ :=
  - ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log ((p (i, j)).toReal / (marginalFst p i).toReal)

/-- Definitional unfolding of `condEntropy`. -/
lemma condEntropy_def {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    condEntropy p =
      - ∑ i : α, ∑ j : β,
          (p (i, j)).toReal * Real.log ((p (i, j)).toReal / (marginalFst p i).toReal) := rfl

private lemma toReal_marginalFst_pos_of_pos {α β : Type*} [Finite β] (p : PMF (α × β))
    {i : α} {j : β} (hp_pos : 0 < (p (i, j)).toReal) : 0 < (marginalFst p i).toReal := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [toReal_marginalFst_apply]
  exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (f := fun j' ↦ (p (i, j')).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j))

private lemma toReal_marginalSnd_pos_of_pos {α β : Type*} [Finite α] (p : PMF (α × β))
    {i : α} {j : β} (hp_pos : 0 < (p (i, j)).toReal) : 0 < (marginalSnd p j).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [toReal_marginalSnd_apply]
  exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (f := fun i' ↦ (p (i', j)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i))

/-- Bridge from `condEntropy` (`H(Y | X)`) to `InformationTheory.condEntropyReal` on the swapped
measure `p.toMeasure.map Prod.swap`. -/
lemma condEntropy_eq_condEntropyReal_swap {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    condEntropy p = condEntropyReal (p.toMeasure.map Prod.swap) := by
  rw [condEntropy_def, condEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap_meas : (p.toMeasure.map Prod.swap).real {(j, i)} = (p (i, j)).toReal := by
    rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' ({(j, i)} : Set (β × α)) = {(i, j)} by ext ⟨a, b⟩; simp [and_comm],
      p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hsnd_meas : (p.toMeasure.map Prod.swap).snd.real {i} = (marginalFst p i).toReal := by
    rw [Measure.snd_map_swap, Measure.fst, Measure.real,
      Measure.map_apply measurable_fst (measurableSet_singleton i)]
    have hpre : Prod.fst ⁻¹' ({i} : Set α) = ⋃ j' : β, ({(i, j')} : Set (α × β)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, measure_iUnion (fun j₁ j₂ hne ↦ by simp [Prod.ext_iff, hne])
        (fun _ ↦ measurableSet_singleton _),
      tsum_fintype, ENNReal.toReal_sum (fun j' _ ↦
        measure_ne_top p.toMeasure {(i, j')}), toReal_marginalFst_apply]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rw [hswap_meas, hsnd_meas]
  by_cases hp0 : (p (i, j)).toReal = 0
  · simp [hp0]
  · have hp_pos : 0 < (p (i, j)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hfst_pos : 0 < (marginalFst p i).toReal := toReal_marginalFst_pos_of_pos p hp_pos
    rw [Real.log_div hp0 hfst_pos.ne', Real.log_div hfst_pos.ne' hp0]
    ring

/-- Bridge from `condEntropy` (`H(Y | X)`) to `InformationTheory.condEntropyRVReal`. -/
lemma condEntropy_eq_condEntropyRVReal {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    condEntropy p = condEntropyRVReal Prod.snd Prod.fst p.toMeasure := by
  rw [condEntropy_eq_condEntropyReal_swap, condEntropyRVReal_def]
  rfl

/-- Chain rule identity `H(p_{Y|X}) = H(p_{(X,Y)}) - H(p_X)` (§2.2–§2.3, `\eqref{eq:cond}`). -/
theorem condEntropy_eq_jointEntropy_sub_marginalFst {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) :
    condEntropy p = jointEntropy p - pmfShannonEntropyReal (marginalFst p) := by
  rw [condEntropy_def, jointEntropy_eq_neg_sum, pmfShannonEntropyReal_def]
  have hfst_sum : (∑ i : α, Real.negMulLog (marginalFst p i).toReal) =
      - ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (marginalFst p i).toReal := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.negMulLog, toReal_marginalFst_apply, neg_mul, Finset.sum_mul]
  have hneg_rhs :
      (- ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (p (i, j)).toReal) -
        (- ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (marginalFst p i).toReal) =
      - ∑ i : α, ∑ j : β, ((p (i, j)).toReal * Real.log (p (i, j)).toReal -
          (p (i, j)).toReal * Real.log (marginalFst p i).toReal) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hfst_sum, hneg_rhs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp0 : (p (i, j)).toReal = 0
  · simp [hp0]
  · have hp_pos : 0 < (p (i, j)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hfst_pos : 0 < (marginalFst p i).toReal := toReal_marginalFst_pos_of_pos p hp_pos
    rw [Real.log_div hp0 hfst_pos.ne']
    ring

/-- Nonnegativity of `condEntropy`. -/
theorem condEntropy_nonneg {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ condEntropy p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [condEntropy_eq_condEntropyReal_swap]
  exact condEntropyReal_nonneg _

/-- **Mutual information**
`I(p_{X:Y}) = \sum_{i,j} p_{i,j} \log(p_{i,j} / (p_{X,i} p_{Y,j}))` (Definition 1(c)). -/
@[expose] def bivarMutualInfo {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ :=
  ∑ i : α, ∑ j : β,
    (p (i, j)).toReal * Real.log ((p (i, j)).toReal /
      ((marginalFst p i).toReal * (marginalSnd p j).toReal))

/-- Definitional unfolding of `bivarMutualInfo`. -/
lemma bivarMutualInfo_def {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    bivarMutualInfo p = ∑ i : α, ∑ j : β,
      (p (i, j)).toReal * Real.log ((p (i, j)).toReal /
        ((marginalFst p i).toReal * (marginalSnd p j).toReal)) := rfl

/-- Decomposition `I(p_{X:Y}) = H(p_X) + H(p_Y) - H(p_{(X,Y)})` (§2.2–§2.3, `\eqref{eq:mi}`). -/
theorem bivarMutualInfo_eq_add_sub_jointEntropy {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) :
    bivarMutualInfo p =
      pmfShannonEntropyReal (marginalFst p) + pmfShannonEntropyReal (marginalSnd p) -
        jointEntropy p := by
  rw [bivarMutualInfo_def, jointEntropy_eq_neg_sum, sub_neg_eq_add, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def]
  have hfst : (∑ i : α, Real.negMulLog (marginalFst p i).toReal) =
      - ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (marginalFst p i).toReal := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.negMulLog, toReal_marginalFst_apply, neg_mul, Finset.sum_mul]
  have hsnd : (∑ j : β, Real.negMulLog (marginalSnd p j).toReal) =
      - ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (marginalSnd p j).toReal := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.negMulLog, toReal_marginalSnd_apply, neg_mul, Finset.sum_mul]
  rw [hfst, hsnd]
  have hcomb :
      (- ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (marginalFst p i).toReal) +
        (- ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (marginalSnd p j).toReal) +
        ∑ i : α, ∑ j : β, (p (i, j)).toReal * Real.log (p (i, j)).toReal =
      ∑ i : α, ∑ j : β, ((p (i, j)).toReal * Real.log (p (i, j)).toReal -
        (p (i, j)).toReal * Real.log (marginalFst p i).toReal -
        (p (i, j)).toReal * Real.log (marginalSnd p j).toReal) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hcomb]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp0 : (p (i, j)).toReal = 0
  · simp [hp0]
  · have hp_pos : 0 < (p (i, j)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hfst_pos : 0 < (marginalFst p i).toReal := toReal_marginalFst_pos_of_pos p hp_pos
    have hsnd_pos : 0 < (marginalSnd p j).toReal := toReal_marginalSnd_pos_of_pos p hp_pos
    rw [Real.log_div hp0 (mul_ne_zero hfst_pos.ne' hsnd_pos.ne'),
      Real.log_mul hfst_pos.ne' hsnd_pos.ne']
    ring

/-- Mutual information in terms of marginal and conditional entropy:
`I(p_{X:Y}) = H(p_Y) - H(p_{Y|X})`. -/
theorem bivarMutualInfo_eq_marginalSnd_sub_condEntropy {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) :
    bivarMutualInfo p = pmfShannonEntropyReal (marginalSnd p) - condEntropy p := by
  rw [bivarMutualInfo_eq_add_sub_jointEntropy, condEntropy_eq_jointEntropy_sub_marginalFst]
  ring

/-- Bridge from `bivarMutualInfo` to `(InformationTheory.mutualInfo p.toMeasure).toReal`. -/
lemma bivarMutualInfo_eq_toReal_mutualInfo {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    bivarMutualInfo p = (mutualInfo p.toMeasure).toReal := by
  have hfst : p.toMeasure.fst = (marginalFst p).toMeasure :=
    PMF.toMeasure_map (p := p) Prod.fst measurable_fst
  have hsnd : p.toMeasure.snd = (marginalSnd p).toMeasure :=
    PMF.toMeasure_map (p := p) Prod.snd measurable_snd
  rw [bivarMutualInfo_eq_add_sub_jointEntropy, jointEntropy_def, toReal_mutualInfo_eq p.toMeasure,
    hfst, hsnd, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure]

/-- Nonnegativity of `bivarMutualInfo`. -/
theorem bivarMutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ bivarMutualInfo p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [bivarMutualInfo_eq_toReal_mutualInfo]
  exact ENNReal.toReal_nonneg

/-- `bivarMutualInfo p = 0 ↔ p = (marginalFst p).prod (marginalSnd p)`. -/
theorem bivarMutualInfo_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    bivarMutualInfo p = 0 ↔ p = (marginalFst p).prod (marginalSnd p) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hfst : p.toMeasure.fst = (marginalFst p).toMeasure :=
    PMF.toMeasure_map (p := p) Prod.fst measurable_fst
  have hsnd : p.toMeasure.snd = (marginalSnd p).toMeasure :=
    PMF.toMeasure_map (p := p) Prod.snd measurable_snd
  have hprod : ((marginalFst p).prod (marginalSnd p)).toMeasure =
      (marginalFst p).toMeasure.prod (marginalSnd p).toMeasure := by
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [bivarMutualInfo_eq_toReal_mutualInfo, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfo_ne_top_of_fintype p.toMeasure), mutualInfo_eq_zero_iff,
    hfst, hsnd, ← hprod, PMF.toMeasure_inj]

/-- Joint entropy coincidence under univariate reduction (`\eqref{eq:HXY=HZ}`):
`H(p_{(X,Y)}) = H(p_Z)`. -/
theorem jointEntropy_eq_shannon_jointToUnivPMF {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (p : PMF (α × β)) :
    jointEntropy p = pmfShannonEntropyReal (jointToUnivPMF e p) :=
  (pmfShannonEntropyReal_map_of_injective p e.injective).symm

/-- Conditional entropy reduction formula (`\eqref{eq:cond}`):
`H(p_{Y|X}) = H(p_Z) - H(p_X)`. -/
theorem condEntropy_eq_shannon_jointToUnivPMF_sub {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (e : α × β ≃ γ) (p : PMF (α × β)) :
    condEntropy p =
      pmfShannonEntropyReal (jointToUnivPMF e p) - pmfShannonEntropyReal (marginalFst p) := by
  rw [condEntropy_eq_jointEntropy_sub_marginalFst, jointEntropy_eq_shannon_jointToUnivPMF e p]

/-- Mutual information reduction formula (`\eqref{eq:mi}`):
`I(p_{X:Y}) = H(p_X) + H(p_Y) - H(p_Z)`. -/
theorem bivarMutualInfo_eq_add_sub_shannon_jointToUnivPMF {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (e : α × β ≃ γ) (p : PMF (α × β)) :
    bivarMutualInfo p =
      pmfShannonEntropyReal (marginalFst p) + pmfShannonEntropyReal (marginalSnd p) -
        pmfShannonEntropyReal (jointToUnivPMF e p) := by
  rw [bivarMutualInfo_eq_add_sub_jointEntropy, jointEntropy_eq_shannon_jointToUnivPMF e p]

end BivariateMeasuresAndReduction

noncomputable section EmpiricalEstimators

/-- Empirical joint `PMF` recovered from a univariate reduced sample `z : Fin n → γ` along
`e : α × β ≃ γ` (`\eqref{eq:empdist}`). -/
@[expose] def empiricalJointPMFFromUniv {α β γ : Type*} [Fintype γ] [DecidableEq γ]
    (e : α × β ≃ γ) {n : ℕ} [NeZero n] (z : Fin n → γ) : PMF (α × β) :=
  univToJointPMF e (empiricalPMF z)

/-- Definitional unfolding of `empiricalJointPMFFromUniv`. -/
lemma empiricalJointPMFFromUniv_def {α β γ : Type*} [Fintype γ] [DecidableEq γ]
    (e : α × β ≃ γ) {n : ℕ} [NeZero n] (z : Fin n → γ) :
    empiricalJointPMFFromUniv e z = univToJointPMF e (empiricalPMF z) := rfl

/-- Explicit empirical cell frequency formula (`\eqref{eq:empdist}`):
`(empiricalJointPMFFromUniv e z (i, j)).toReal = (1 / n) * ∑ ℓ, if z ℓ = e (i, j) then 1 else 0`.
-/
@[simp] lemma toReal_empiricalJointPMFFromUniv_apply {α β γ : Type*} [Fintype γ] [DecidableEq γ]
    (e : α × β ≃ γ) {n : ℕ} [NeZero n] (z : Fin n → γ) (i : α) (j : β) :
    (empiricalJointPMFFromUniv e z (i, j)).toReal =
      ((1 : ℝ) / n) * ∑ ℓ : Fin n, if z ℓ = e (i, j) then (1 : ℝ) else 0 := by
  rw [empiricalJointPMFFromUniv_def, univToJointPMF_apply, toReal_empiricalPMF_apply,
    empiricalDist_apply, empiricalCount_def, Finset.card_filter, Nat.cast_sum]
  simp [div_eq_inv_mul]

/-- Equivalence between `empiricalJointPMFFromUniv e z` and the direct bivariate empirical `PMF`
of `fun ℓ ↦ e.symm (z ℓ)`. -/
lemma empiricalJointPMFFromUniv_eq_empiricalPMF {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α × β ≃ γ) {n : ℕ} [NeZero n] (z : Fin n → γ) :
    empiricalJointPMFFromUniv e z = empiricalPMF (fun ℓ ↦ e.symm (z ℓ)) := by
  ext ⟨i, j⟩
  rw [empiricalJointPMFFromUniv_def, univToJointPMF_apply, empiricalPMF_apply,
    empiricalPMF_apply, empiricalDist_apply, empiricalDist_apply]
  congr 2
  simp only [empiricalCount_def, e.symm_apply_eq]

/-- Pushing forward a bivariate empirical `PMF` along `e : α × β ≃ γ` yields the univariate
empirical `PMF` of `fun ℓ ↦ e (xy ℓ)`. -/
lemma jointToUnivPMF_empiricalPMF {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α × β ≃ γ) {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    jointToUnivPMF e (empiricalPMF xy) = empiricalPMF (fun ℓ ↦ e (xy ℓ)) := by
  ext k
  rw [jointToUnivPMF_apply, empiricalPMF_apply, empiricalPMF_apply, empiricalDist_apply,
    empiricalDist_apply]
  congr 2
  simp only [empiricalCount_def, ← e.eq_symm_apply]

/-- First marginal of a bivariate empirical `PMF` equals the empirical `PMF` of the first
coordinates (`\eqref{eq:marg_emp}`). -/
@[simp] lemma marginalFst_empiricalPMF {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    marginalFst (empiricalPMF xy) = empiricalPMF (fun ℓ ↦ (xy ℓ).1) := by
  ext i
  refine (ENNReal.toReal_eq_toReal_iff' ((marginalFst (empiricalPMF xy)).apply_ne_top i)
    ((empiricalPMF (fun ℓ ↦ (xy ℓ).1)).apply_ne_top i)).1 ?_
  rw [toReal_marginalFst_apply, toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def,
    Finset.card_filter, Nat.cast_sum]
  simp_rw [toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def, Finset.card_filter,
    Nat.cast_sum, ← Finset.sum_div]
  rw [← Nat.cast_sum, Finset.sum_comm]
  congr 1
  norm_cast
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases h1 : (xy ℓ).1 = i
  · rw [Finset.sum_eq_single (xy ℓ).2]
    · simp [Prod.ext_iff, h1]
    · intro j _ hj; simp [Prod.ext_iff, hj.symm]
    · intro h; exact absurd (Finset.mem_univ (xy ℓ).2) h
  · simp [Prod.ext_iff, h1]

/-- Second marginal of a bivariate empirical `PMF` equals the empirical `PMF` of the second
coordinates (`\eqref{eq:marg_emp}`). -/
@[simp] lemma marginalSnd_empiricalPMF {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    marginalSnd (empiricalPMF xy) = empiricalPMF (fun ℓ ↦ (xy ℓ).2) := by
  ext j
  refine (ENNReal.toReal_eq_toReal_iff' ((marginalSnd (empiricalPMF xy)).apply_ne_top j)
    ((empiricalPMF (fun ℓ ↦ (xy ℓ).2)).apply_ne_top j)).1 ?_
  rw [toReal_marginalSnd_apply, toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def,
    Finset.card_filter, Nat.cast_sum]
  simp_rw [toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def, Finset.card_filter,
    Nat.cast_sum, ← Finset.sum_div]
  rw [← Nat.cast_sum, Finset.sum_comm]
  congr 1
  norm_cast
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases h2 : (xy ℓ).2 = j
  · rw [Finset.sum_eq_single (xy ℓ).1]
    · simp [Prod.ext_iff, h2]
    · intro i _ hi; simp [Prod.ext_iff, hi.symm]
    · intro h; exact absurd (Finset.mem_univ (xy ℓ).1) h
  · simp [Prod.ext_iff, h2]

/-- Plug-in estimator of the joint entropy (`\eqref{eq:plugjoint}`). -/
@[expose] def plugInJointEntropy {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  jointEntropy (empiricalPMF xy)

/-- Definitional unfolding of `plugInJointEntropy`. -/
lemma plugInJointEntropy_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    plugInJointEntropy xy = jointEntropy (empiricalPMF xy) := rfl

/-- Reduction identity for `plugInJointEntropy` from a univariate sample `z : Fin n → γ`. -/
lemma plugInJointEntropy_comp_symm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α × β ≃ γ) {n : ℕ} [NeZero n] (z : Fin n → γ) :
    plugInJointEntropy (fun ℓ ↦ e.symm (z ℓ)) = pmfShannonEntropyReal (empiricalPMF z) := by
  rw [plugInJointEntropy_def, jointEntropy_eq_shannon_jointToUnivPMF e,
    ← empiricalJointPMFFromUniv_eq_empiricalPMF e z, empiricalJointPMFFromUniv_def,
    jointToUnivPMF_univToJointPMF]

/-- Plug-in estimator of the conditional entropy `H(p_{Y|X})` (`\eqref{eq:plugcond}`). -/
@[expose] def plugInCondEntropy {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  condEntropy (empiricalPMF xy)

/-- Definitional unfolding of `plugInCondEntropy`. -/
lemma plugInCondEntropy_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    plugInCondEntropy xy = condEntropy (empiricalPMF xy) := rfl

/-- Empirical chain-rule identity `H(\hat p_{Y|X}) = H(\hat p_{(X,Y)}) - H(\hat p_X)`. -/
lemma plugInCondEntropy_eq_sub {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    plugInCondEntropy xy =
      pmfShannonEntropyReal (empiricalPMF xy) -
        pmfShannonEntropyReal (empiricalPMF (fun ℓ ↦ (xy ℓ).1)) := by
  rw [plugInCondEntropy_def, condEntropy_eq_jointEntropy_sub_marginalFst, jointEntropy_def,
    marginalFst_empiricalPMF]

/-- Plug-in estimator of the mutual information `I(p_{X:Y})` (`\eqref{eq:plugmi}`). -/
@[expose] def plugInMutualInfo {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  bivarMutualInfo (empiricalPMF xy)

/-- Definitional unfolding of `plugInMutualInfo`. -/
lemma plugInMutualInfo_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    plugInMutualInfo xy = bivarMutualInfo (empiricalPMF xy) := rfl

/-- Empirical mutual-information decomposition
`I(\hat p_{X:Y}) = H(\hat p_X) + H(\hat p_Y) - H(\hat p_{(X,Y)})`. -/
lemma plugInMutualInfo_eq_add_sub {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    plugInMutualInfo xy =
      pmfShannonEntropyReal (empiricalPMF (fun ℓ ↦ (xy ℓ).1)) +
        pmfShannonEntropyReal (empiricalPMF (fun ℓ ↦ (xy ℓ).2)) -
        pmfShannonEntropyReal (empiricalPMF xy) := by
  rw [plugInMutualInfo_def, bivarMutualInfo_eq_add_sub_jointEntropy, jointEntropy_def,
    marginalFst_empiricalPMF, marginalSnd_empiricalPMF]

/-- Bridge from `plugInMutualInfo` to
`(InformationTheory.mutualInfo (empiricalPMF xy).toMeasure).toReal`. -/
lemma plugInMutualInfo_eq_toReal_mutualInfo {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    plugInMutualInfo xy = (mutualInfo (empiricalPMF xy).toMeasure).toReal :=
  bivarMutualInfo_eq_toReal_mutualInfo (empiricalPMF xy)

/-- Nonnegativity of `plugInMutualInfo`. -/
lemma plugInMutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    0 ≤ plugInMutualInfo xy :=
  bivarMutualInfo_nonneg (empiricalPMF xy)

end EmpiricalEstimators

end Papers.arxiv_2610_02558

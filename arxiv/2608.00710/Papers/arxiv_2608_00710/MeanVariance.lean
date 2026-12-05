module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dudley Stark, "Poisson approximations of
   the number of fixed points in random multiset permutations", arXiv:2608.00710,
   https://arxiv.org/abs/2608.00710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2608_00710.MultisetPerm

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Action
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Mean, Variance, and Moment Asymptotics of Multiset Fixed Points

Formalization of Section 2 of Dudley Stark, *Poisson approximations of the number of fixed points
in random multiset permutations* (`arXiv:2608.00710`), developing the uniform measure on
`MultisetPerm a`, fixed-point indicators, exact mean and variance formulas, maximal block bounds,
and asymptotic variance equivalences.

## Main declarations

- **Group action and uniform measure**:
  - `Papers.arxiv_2608_00710.instSMulPermMultisetPosMultisetPerm`,
    `Papers.arxiv_2608_00710.instMulActionPermMultisetPosMultisetPerm`,
    `Papers.arxiv_2608_00710.instIsPretransitivePermMultisetPosMultisetPerm`,
    `Papers.arxiv_2608_00710.fixedInd`,
    `Papers.arxiv_2608_00710.fixedPointCount_eq_sum_fixedInd`,
    `Papers.arxiv_2608_00710.fixedPointCount_eq_nested_sum_fixedInd`,
    `Papers.arxiv_2608_00710.card_filter_eval_eq_multinomial`,
    `Papers.arxiv_2608_00710.card_filter_eval_pair_same_eq_multinomial`,
    `Papers.arxiv_2608_00710.card_filter_eval_pair_ne_eq_multinomial`,
    `Papers.arxiv_2608_00710.multisetUniformMeasure`,
    `Papers.arxiv_2608_00710.map_smul_uniformOn_perm`,
    `Papers.arxiv_2608_00710.map_smul_multisetUniformMeasure`.
- **First moment and sharp bounds**:
  - `Papers.arxiv_2608_00710.multisetUniformMeasure_real_fixedInd_eq_one`,
    `Papers.arxiv_2608_00710.integral_fixedInd`,
    `Papers.arxiv_2608_00710.multisetFixedMean`,
    `Papers.arxiv_2608_00710.integral_fixedPointCount`,
    `Papers.arxiv_2608_00710.one_le_multisetFixedMean`,
    `Papers.arxiv_2608_00710.multisetFixedMean_eq_one_iff`,
    `Papers.arxiv_2608_00710.multisetFixedMean_le_sum`,
    `Papers.arxiv_2608_00710.multisetFixedMean_eq_sum_iff`,
    `Papers.arxiv_2608_00710.sqrtExampleDim`,
    `Papers.arxiv_2608_00710.sqrtExampleSeq`,
    `Papers.arxiv_2608_00710.isBigO_multisetFixedMean_sqrtExampleSeq_sub`,
    `Papers.arxiv_2608_00710.tendsto_multisetFixedMean_sqrtExampleSeq`.
- **Second moment, covariances, and variance**:
  - `Papers.arxiv_2608_00710.integral_fixedInd_mul_same_block`,
    `Papers.arxiv_2608_00710.integral_fixedInd_mul_ne_block`,
    `Papers.arxiv_2608_00710.covariance_fixedInd_same_block`,
    `Papers.arxiv_2608_00710.covariance_fixedInd_ne_block`,
    `Papers.arxiv_2608_00710.sum_variance_fixedInd`,
    `Papers.arxiv_2608_00710.sum_covariance_fixedInd_same_block`,
    `Papers.arxiv_2608_00710.sum_covariance_fixedInd_ne_block`,
    `Papers.arxiv_2608_00710.multisetFixedVar`,
    `Papers.arxiv_2608_00710.variance_fixedPointCount`,
    `Papers.arxiv_2608_00710.variance_fixedPointCount_eq_zero_of_sum_le_one`.
- **Maximal block bound and asymptotic equivalence**:
  - `Papers.arxiv_2608_00710.multisetMaxBlock`,
    `Papers.arxiv_2608_00710.multisetMaxBlock_le_sqrt_sum_mul_mean`,
    `Papers.arxiv_2608_00710.abs_multisetFixedVar_sub_mean_le`,
    `Papers.arxiv_2608_00710.multisetMaxBlock_isLittleO_of_mean_isLittleO`,
    `Papers.arxiv_2608_00710.variance_fixedPointCount_isEquivalent_mean`,
    `Papers.arxiv_2608_00710.multisetMaxBlock_isBigO_sqrt_of_mean_isBigO`.

## Source correspondence

- `multiset_fixed-f2.tex` (`arXiv:2608.00710`): Section 2
  (`lines 318–497`), including `\label{expvar}`, and the
  `sqrtExampleSeq` construction (`lines 360–363`).

## Formalization Notes

None in this module (Section 2 asymptotic examples on `lines 499–512` are treated in
`Papers.arxiv_2608_00710.MeanVarianceExamples`).
-/

@[expose] public section

namespace Papers.arxiv_2608_00710

open MeasureTheory ProbabilityTheory
open scoped Asymptotics BigOperators Finset Nat

section MeasurableAndAction

/-- Left action `(σ • w) p = w (σ⁻¹ p)` of `Equiv.Perm (MultisetPos a)` on `MultisetPerm a`. -/
instance instSMulPermMultisetPosMultisetPerm {k : ℕ} (a : Fin k → ℕ) :
    SMul (Equiv.Perm (MultisetPos a)) (MultisetPerm a) where
  smul σ w :=
    ⟨fun p ↦ w (σ⁻¹ p), fun i ↦ by
      rw [← w.card_filter i]
      exact Finset.card_bij (fun p _ ↦ σ⁻¹ p) (fun _ hp ↦ by simpa using hp)
        (fun _ _ _ _ h ↦ σ⁻¹.injective h) (fun q hq ↦ ⟨σ q, by simpa using hq, by simp⟩)⟩

/-- Evaluation of `(σ • w) p` equals `w (σ⁻¹ p)`. -/
@[simp] theorem MultisetPerm.smul_apply {k : ℕ} {a : Fin k → ℕ} (σ : Equiv.Perm (MultisetPos a))
    (w : MultisetPerm a) (p : MultisetPos a) : (σ • w) p = w (σ⁻¹ p) := rfl

/-- Group action of `Equiv.Perm (MultisetPos a)` on `MultisetPerm a`. -/
instance instMulActionPermMultisetPosMultisetPerm {k : ℕ} (a : Fin k → ℕ) :
    MulAction (Equiv.Perm (MultisetPos a)) (MultisetPerm a) where
  one_smul _ := by ext p; simp
  mul_smul _ _ _ := by ext p; simp [mul_inv_rev]

/-- The action of `Equiv.Perm (MultisetPos a)` on `MultisetPerm a` is transitive. -/
instance instIsPretransitivePermMultisetPosMultisetPerm {k : ℕ} (a : Fin k → ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (MultisetPos a)) (MultisetPerm a) where
  exists_smul_eq w₁ w₂ := by
    classical
    let fib (w : MultisetPerm a) :
        MultisetPos a ≃ (i : Fin k) × {p : MultisetPos a // w p = i} :=
      { toFun := fun p ↦ ⟨w p, ⟨p, rfl⟩⟩
        invFun := fun x ↦ x.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, hp⟩⟩ ↦ by subst hp; rfl }
    let blockEquiv : ∀ i : Fin k, {p : MultisetPos a // w₁ p = i} ≃
        {p : MultisetPos a // w₂ p = i} := fun i ↦ Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, w₁.card_filter i, w₂.card_filter i])
    let σ : Equiv.Perm (MultisetPos a) :=
      ((fib w₁).trans (Equiv.sigmaCongrRight blockEquiv)).trans (fib w₂).symm
    refine ⟨σ, MultisetPerm.ext fun p ↦ ?_⟩
    simpa [σ, fib, Equiv.sigmaCongrRight] using ((blockEquiv (w₂ p)).symm ⟨p, rfl⟩).2

end MeasurableAndAction

section FixedIndicators

/-- Indicator `I_{i,j}` of a fixed point at `p : MultisetPos a`: `1` if `w p = p.1`, else `0`. -/
def fixedInd {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) (w : MultisetPerm a) : ℕ :=
  if w p = p.1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2608_00710.fixedInd`. -/
theorem fixedInd_def {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) (w : MultisetPerm a) :
    fixedInd a p w = if w p = p.1 then 1 else 0 := rfl

/-- `fixedInd a p w = 1` iff `w p = p.1`. -/
@[simp, grind =] theorem fixedInd_eq_one_iff {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a)
    (w : MultisetPerm a) : fixedInd a p w = 1 ↔ w p = p.1 := by
  rw [fixedInd_def]; split_ifs with h <;> simp [h]

/-- `fixedInd a p w = 0` iff `w p ≠ p.1`. -/
@[simp, grind =] theorem fixedInd_eq_zero_iff {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a)
    (w : MultisetPerm a) : fixedInd a p w = 0 ↔ w p ≠ p.1 := by
  rw [fixedInd_def]; split_ifs with h <;> simp [h]

/-- Every indicator `fixedInd a p w` is either `0` or `1`. -/
theorem fixedInd_eq_zero_or_one {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) (w : MultisetPerm a) :
    fixedInd a p w = 0 ∨ fixedInd a p w = 1 := by
  rw [fixedInd_def]; split_ifs <;> simp

/-- As a real number, `(fixedInd a p w : ℝ) ^ 2 = fixedInd a p w`. -/
@[simp] theorem fixedInd_cast_sq {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) (w : MultisetPerm a) :
    (fixedInd a p w : ℝ) ^ 2 = (fixedInd a p w : ℝ) := by
  rcases fixedInd_eq_zero_or_one a p w with h | h <;> simp [h]

/-- Product of two real-cast indicators equals `1` iff both positions are fixed, else `0`. -/
theorem fixedInd_cast_mul_eq_ite {k : ℕ} (a : Fin k → ℕ) (p q : MultisetPos a)
    (w : MultisetPerm a) :
    (fixedInd a p w : ℝ) * (fixedInd a q w : ℝ) = if w p = p.1 ∧ w q = q.1 then 1 else 0 := by
  simp only [fixedInd_def]; split_ifs <;> simp_all

/-- Fixed-point count `w.fixedPointCount` equals `∑ p : MultisetPos a, fixedInd a p w`. -/
theorem fixedPointCount_eq_sum_fixedInd {k : ℕ} {a : Fin k → ℕ} (w : MultisetPerm a) :
    w.fixedPointCount = ∑ p : MultisetPos a, fixedInd a p w := by
  rw [MultisetPerm.fixedPointCount_eq_card_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun p _ ↦ (fixedInd_def a p w).symm

/-- Nested double-sum decomposition $W = \sum_i \sum_j I_{i,j}$. -/
theorem fixedPointCount_eq_nested_sum_fixedInd {k : ℕ} {a : Fin k → ℕ} (w : MultisetPerm a) :
    w.fixedPointCount = ∑ i : Fin k, ∑ j : Fin (a i), fixedInd a ⟨i, j⟩ w := by
  rw [fixedPointCount_eq_sum_fixedInd, Fintype.sum_equiv (multisetPosEquivSigma a) _
      (fun x : (i : Fin k) × Fin (a i) ↦ fixedInd a ⟨x.1, x.2⟩ w) (fun _ ↦ by simp),
    Fintype.sum_sigma]

end FixedIndicators

section FiberCardinalitiesAndMultinomials

private lemma sum_update_sub_one {k : ℕ} (a : Fin k → ℕ) (i : Fin k) (hi : 0 < a i) :
    ∑ j : Fin k, Function.update a i (a i - 1) j + 1 = ∑ j : Fin k, a j := by
  have ha := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
  have hb := Finset.add_sum_erase Finset.univ (Function.update a i (a i - 1)) (Finset.mem_univ i)
  rw [Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _,
    Function.update_self] at hb; omega

private noncomputable def removeOnePosEquiv {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a)
    (i : Fin k) (hi : 0 < a i) :
    {q : MultisetPos a // q ≠ p} ≃ MultisetPos (Function.update a i (a i - 1)) :=
  Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_multisetPos, card_multisetPos]
    have := sum_update_sub_one a i hi
    have : 0 < ∑ j : Fin k, a j :=
      lt_of_lt_of_le hi (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    omega

private lemma card_filter_ne_eq_card_erase {α : Type*} [Fintype α] [DecidableEq α]
    (p : α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : {x : α // x ≠ p} ↦ P x.1)).card =
      ((Finset.univ.filter P).erase p).card := by
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  · intro y hy; obtain ⟨hne, hyP⟩ := Finset.mem_erase.mp hy
    exact ⟨⟨y, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyP).2⟩, rfl⟩

private noncomputable def multisetPermRemoveOneEquiv {k : ℕ} (a : Fin k → ℕ)
    (p : MultisetPos a) (i : Fin k) (hi : 0 < a i) :
    {w : MultisetPerm a // w p = i} ≃ MultisetPerm (Function.update a i (a i - 1)) :=
  let e := removeOnePosEquiv a p i hi
  { toFun := fun w ↦ ⟨fun r ↦ w.1 (e.symm r).1, fun j ↦ by
      have himg : (Finset.univ.filter (fun r ↦ w.1 (e.symm r).1 = j)).card =
          (Finset.univ.filter (fun q : {q : MultisetPos a // q ≠ p} ↦ w.1 q.1 = j)).card :=
        Finset.card_bij (fun r _ ↦ e.symm r) (fun _ hr ↦ by simpa using hr)
          (fun _ _ _ _ h ↦ e.symm.injective h)
          (fun q hq ↦ ⟨e q, by simpa using hq, e.symm_apply_apply q⟩)
      rw [himg, card_filter_ne_eq_card_erase p (fun x ↦ w.1 x = j)]
      by_cases hj : j = i
      · subst hj; rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, w.2⟩),
          w.1.card_filter]; simp
      · rw [Finset.erase_eq_of_notMem fun hm ↦ hj ((Finset.mem_filter.mp hm).2.symm.trans w.2),
          w.1.card_filter, Function.update_of_ne hj]⟩
    invFun := fun w' ↦ ⟨⟨fun q ↦ if hq : q = p then i else w' (e ⟨q, hq⟩), fun j ↦ by
      let g : MultisetPos a → Fin k := fun q ↦ if hq : q = p then i else w' (e ⟨q, hq⟩)
      have hg_ne : ∀ (q : {q : MultisetPos a // q ≠ p}), g q.1 = w' (e q) := fun q ↦ by
        dsimp [g]; rw [dite_eq_right q.2]
      change (Finset.univ.filter (fun q ↦ g q = j)).card = a j
      have himg : ((Finset.univ.filter (fun q ↦ g q = j)).erase p).card =
          (Finset.univ.filter (fun r ↦ w' r = j)).card := by
        rw [← card_filter_ne_eq_card_erase p (fun x ↦ g x = j)]
        exact Finset.card_bij (fun q _ ↦ e q)
          (fun q hq ↦ by simpa [hg_ne q] using hq)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun r hr ↦ ⟨e.symm r, by
            simpa [hg_ne (e.symm r), e.apply_symm_apply] using hr,
            e.apply_symm_apply r⟩)
      by_cases hj : j = i
      · subst hj; have hp : p ∈ Finset.univ.filter (fun q ↦ g q = j) := by simp [g]
        rw [← Finset.card_erase_add_one hp, himg, w'.card_filter j, Function.update_self]; omega
      · have hp : p ∉ Finset.univ.filter (fun q ↦ g q = j) := by simp [g, Ne.symm hj]
        rw [← Finset.erase_eq_of_notMem hp, himg, w'.card_filter j, Function.update_of_ne hj]⟩,
      by simp⟩
    left_inv := fun w ↦ Subtype.ext (MultisetPerm.ext fun q ↦ by
      change (if hq : q = p then i else w.1 (e.symm (e ⟨q, hq⟩)).1) = w.1 q
      split_ifs with hq
      · subst hq; exact w.2.symm
      · simp)
    right_inv := fun w' ↦ MultisetPerm.ext fun r ↦ by
      change (if hq : (e.symm r).1 = p then i else w' (e ⟨(e.symm r).1, hq⟩)) = w' r
      rw [dite_eq_right (e.symm r).2]; simp }

private lemma multisetPermRemoveOneEquiv_apply {k : ℕ} (a : Fin k → ℕ)
    (p : MultisetPos a) (i : Fin k) (hi : 0 < a i)
    (w : {w : MultisetPerm a // w p = i}) (q : {q : MultisetPos a // q ≠ p}) :
    multisetPermRemoveOneEquiv a p i hi w (removeOnePosEquiv a p i hi q) = w.1 q.1 := by
  change w.1 ((removeOnePosEquiv a p i hi).symm (removeOnePosEquiv a p i hi q)).1 = w.1 q.1; simp

/-- Fiber cardinality for one fixed position (`0 < a i`):
`(filter (w p = i)).card = Nat.multinomial Finset.univ (Function.update a i (a i - 1))`. -/
theorem card_filter_eval_eq_multinomial {k : ℕ} (a : Fin k → ℕ)
    (p : MultisetPos a) {i : Fin k} (hi : 0 < a i) :
    (Finset.univ.filter (fun w : MultisetPerm a ↦ w p = i)).card =
      Nat.multinomial Finset.univ (Function.update a i (a i - 1)) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (multisetPermRemoveOneEquiv a p i hi),
    card_multisetPerm]

private lemma card_filter_pair_eq_card_filter_update {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hpq : p ≠ q) {i₁ i₂ : Fin k} (hi₁ : 0 < a i₁) :
    (Finset.univ.filter (fun w : MultisetPerm a ↦ w p = i₁ ∧ w q = i₂)).card =
      (Finset.univ.filter (fun w' : MultisetPerm (Function.update a i₁ (a i₁ - 1)) ↦
        w' (removeOnePosEquiv a p i₁ hi₁ ⟨q, hpq.symm⟩) = i₂)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let e1 := multisetPermRemoveOneEquiv a p i₁ hi₁
  exact Fintype.card_congr
    { toFun := fun w ↦ ⟨e1 ⟨w.1, w.2.1⟩, by
        simpa [e1, multisetPermRemoveOneEquiv_apply] using w.2.2⟩
      invFun := fun w' ↦ ⟨(e1.symm w'.1).1, (e1.symm w'.1).2, by
        have heq := multisetPermRemoveOneEquiv_apply a p i₁ hi₁ (e1.symm w'.1) ⟨q, hpq.symm⟩
        simp only [e1, Equiv.apply_symm_apply] at heq; exact heq.symm.trans w'.2⟩
      left_inv := fun w ↦ Subtype.ext (by dsimp; exact congrArg Subtype.val (e1.symm_apply_apply _))
      right_inv := fun w' ↦ Subtype.ext (e1.apply_symm_apply w'.1) }

/-- Fiber cardinality for two distinct positions taking the same letter `i` (`2 ≤ a i`). -/
theorem card_filter_eval_pair_same_eq_multinomial {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hpq : p ≠ q) {i : Fin k} (hi : 2 ≤ a i) :
    (Finset.univ.filter (fun w : MultisetPerm a ↦ w p = i ∧ w q = i)).card =
      Nat.multinomial Finset.univ (Function.update a i (a i - 2)) := by
  let a' := Function.update a i (a i - 1)
  rw [card_filter_pair_eq_card_filter_update a hpq (by omega),
    card_filter_eval_eq_multinomial a' (removeOnePosEquiv a p i (by omega) ⟨q, hpq.symm⟩)
      (by simp [a']; omega)]
  exact Nat.multinomial_congr fun j _ ↦ by by_cases hj : j = i <;> simp [a', hj]; omega

/-- Fiber cardinality for two distinct positions taking distinct letters `i₁ ≠ i₂`. -/
theorem card_filter_eval_pair_ne_eq_multinomial {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hpq : p ≠ q) {i₁ i₂ : Fin k} (h12 : i₁ ≠ i₂)
    (hi₁ : 1 ≤ a i₁) (hi₂ : 1 ≤ a i₂) :
    (Finset.univ.filter (fun w : MultisetPerm a ↦ w p = i₁ ∧ w q = i₂)).card =
      Nat.multinomial Finset.univ
        (Function.update (Function.update a i₁ (a i₁ - 1)) i₂ (a i₂ - 1)) := by
  let a' := Function.update a i₁ (a i₁ - 1)
  rw [card_filter_pair_eq_card_filter_update a hpq hi₁,
    card_filter_eval_eq_multinomial a' (removeOnePosEquiv a p i₁ hi₁ ⟨q, hpq.symm⟩)
      (by simp [a', h12.symm]; omega)]
  exact Nat.multinomial_congr fun j _ ↦ by simp [a', h12.symm]

/-- Exact `ℕ`-identity: $a_i \binom{n}{a} = n \binom{n - 1}{a_1,\dots,a_i - 1,\dots,a_k}$. -/
theorem mul_multinomial_eq_sum_mul_update_sub_one {k : ℕ} (a : Fin k → ℕ)
    {i : Fin k} (hi : 0 < a i) :
    a i * Nat.multinomial Finset.univ a =
      (∑ j : Fin k, a j) * Nat.multinomial Finset.univ (Function.update a i (a i - 1)) := by
  let b := Function.update a i (a i - 1)
  have hsum_b : (∑ j : Fin k, b j) + 1 = ∑ j : Fin k, a j := sum_update_sub_one a i hi
  have hprod_erase : (∏ j ∈ Finset.univ.erase i, (b j)!) =
      ∏ j ∈ Finset.univ.erase i, (a j)! :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [show b j = a j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  have hprod_a : (∏ j : Fin k, (a j)!) = a i * ∏ j : Fin k, (b j)! := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (a j)!) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (b j)!) (Finset.mem_univ i),
      hprod_erase, show b i = a i - 1 from Function.update_self i (a i - 1) a,
      ← Nat.mul_factorial_pred hi.ne', mul_assoc]
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (b j))
  calc (∏ j : Fin k, (b j)!) * (a i * Nat.multinomial Finset.univ a)
      = (∏ j : Fin k, (a j)!) * Nat.multinomial Finset.univ a := by rw [hprod_a]; ring
    _ = (∑ j : Fin k, a j)! := Nat.multinomial_spec Finset.univ a
    _ = (∑ j : Fin k, a j) * (∑ j : Fin k, b j)! := by rw [← hsum_b, Nat.factorial_succ, hsum_b]
    _ = (∏ j : Fin k, (b j)!) * ((∑ j : Fin k, a j) * Nat.multinomial Finset.univ b) := by
        rw [← mul_left_comm, Nat.multinomial_spec Finset.univ b]

private lemma mul_multinomial_two_step {k : ℕ} (a : Fin k → ℕ) (i₁ i₂ : Fin k)
    (hi₁ : 0 < a i₁) (hi₂ : 0 < Function.update a i₁ (a i₁ - 1) i₂) :
    a i₁ * Function.update a i₁ (a i₁ - 1) i₂ * Nat.multinomial Finset.univ a =
      (∑ j : Fin k, a j) * ((∑ j : Fin k, a j) - 1) *
        Nat.multinomial Finset.univ
          (Function.update (Function.update a i₁ (a i₁ - 1)) i₂
            (Function.update a i₁ (a i₁ - 1) i₂ - 1)) := by
  let a₁ := Function.update a i₁ (a i₁ - 1)
  have hsum1 : ∑ j : Fin k, a₁ j = (∑ j : Fin k, a j) - 1 := by
    have h := sum_update_sub_one a i₁ hi₁
    dsimp [a₁]
    omega
  have s1 := mul_multinomial_eq_sum_mul_update_sub_one a hi₁
  have s2 := mul_multinomial_eq_sum_mul_update_sub_one a₁ hi₂
  rw [hsum1] at s2
  calc a i₁ * a₁ i₂ * Nat.multinomial Finset.univ a
      = a₁ i₂ * (a i₁ * Nat.multinomial Finset.univ a) := by ring
    _ = (∑ j, a j) * (a₁ i₂ * Nat.multinomial Finset.univ a₁) := by rw [s1]; ring
    _ = _ := by rw [s2]; ring

private lemma multinomial_div_of_mul_eq {k : ℕ} {a b : Fin k → ℕ} {m d : ℕ}
    (hd : d ≠ 0) (hmul : m * Nat.multinomial Finset.univ a = d * Nat.multinomial Finset.univ b) :
    (Nat.multinomial Finset.univ b : ℝ) / (Nat.multinomial Finset.univ a : ℝ) =
      (m : ℝ) / (d : ℝ) := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ a).ne')
    (Nat.cast_ne_zero.mpr hd), mul_comm _ (d : ℝ)]
  exact_mod_cast hmul.symm

/-- Exact real multinomial ratio formula from equation `(Iijexp)`:
$\binom{n-1}{a_1,\dots,a_i-1,\dots,a_k} / \binom{n}{a_1,\dots,a_k} = a_i / n$. -/
theorem multinomial_update_sub_one_div_multinomial {k : ℕ} (a : Fin k → ℕ)
    {i : Fin k} (hi : 0 < a i) :
    (Nat.multinomial Finset.univ (Function.update a i (a i - 1)) : ℝ) /
        (Nat.multinomial Finset.univ a : ℝ) = (a i : ℝ) / (∑ j : Fin k, a j : ℝ) := by
  have hsum_pos : 0 < ∑ j : Fin k, a j :=
    lt_of_lt_of_le hi (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  simpa [Nat.cast_sum] using multinomial_div_of_mul_eq hsum_pos.ne'
    (mul_multinomial_eq_sum_mul_update_sub_one a hi)

/-- Exact `ℕ`-identity for decrementing one multiplicity by `2` when `2 ≤ a i`. -/
theorem mul_multinomial_eq_sum_mul_update_sub_two {k : ℕ} (a : Fin k → ℕ)
    {i : Fin k} (hi : 2 ≤ a i) :
    a i * (a i - 1) * Nat.multinomial Finset.univ a =
      (∑ j : Fin k, a j) * ((∑ j : Fin k, a j) - 1) *
        Nat.multinomial Finset.univ (Function.update a i (a i - 2)) := by
  have h := mul_multinomial_two_step a i i (by omega) (by simp; omega)
  rw [Function.update_self] at h
  exact h.trans (congrArg _ (Nat.multinomial_congr fun j _ ↦ by
    by_cases hj : j = i <;> simp [hj]; omega))

/-- Real multinomial ratio formula for decrementing `a i` by `2` when `2 ≤ a i`. -/
theorem multinomial_update_sub_two_div_multinomial {k : ℕ} (a : Fin k → ℕ)
    {i : Fin k} (hi : 2 ≤ a i) :
    (Nat.multinomial Finset.univ (Function.update a i (a i - 2)) : ℝ) /
        (Nat.multinomial Finset.univ a : ℝ) =
      (a i : ℝ) * ((a i : ℝ) - 1) / ((∑ j : Fin k, a j : ℝ) * ((∑ j : Fin k, a j : ℝ) - 1)) := by
  have hsum_ge : 2 ≤ ∑ j : Fin k, a j :=
    le_trans hi (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hdiv := multinomial_div_of_mul_eq (mul_ne_zero (by omega) (by omega))
    (mul_multinomial_eq_sum_mul_update_sub_two a hi)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a i),
    Nat.cast_sub (by omega : 1 ≤ ∑ j, a j), Nat.cast_one, Nat.cast_sum] at hdiv; exact hdiv

/-- Exact `ℕ`-identity for decrementing two distinct multiplicities `a i₁` and `a i₂` by `1`. -/
theorem mul_multinomial_eq_sum_mul_update_pair {k : ℕ} (a : Fin k → ℕ)
    {i₁ i₂ : Fin k} (h12 : i₁ ≠ i₂) (hi₁ : 1 ≤ a i₁) (hi₂ : 1 ≤ a i₂) :
    a i₁ * a i₂ * Nat.multinomial Finset.univ a =
      (∑ j : Fin k, a j) * ((∑ j : Fin k, a j) - 1) *
        Nat.multinomial Finset.univ
          (Function.update (Function.update a i₁ (a i₁ - 1)) i₂ (a i₂ - 1)) := by
  simpa [Function.update_of_ne h12.symm] using
    mul_multinomial_two_step a i₁ i₂ (Nat.lt_of_lt_of_le zero_lt_one hi₁)
      (by simpa [Function.update_of_ne h12.symm] using Nat.lt_of_lt_of_le zero_lt_one hi₂)

/-- Real multinomial ratio formula for decrementing `a i₁`, `a i₂` by `1` (`1 ≤ a i₁, a i₂`). -/
theorem multinomial_update_pair_div_multinomial {k : ℕ} (a : Fin k → ℕ)
    {i₁ i₂ : Fin k} (h12 : i₁ ≠ i₂) (hi₁ : 1 ≤ a i₁) (hi₂ : 1 ≤ a i₂) :
    (Nat.multinomial Finset.univ
        (Function.update (Function.update a i₁ (a i₁ - 1)) i₂ (a i₂ - 1)) : ℝ) /
        (Nat.multinomial Finset.univ a : ℝ) =
      (a i₁ : ℝ) * (a i₂ : ℝ) / ((∑ j : Fin k, a j : ℝ) * ((∑ j : Fin k, a j : ℝ) - 1)) := by
  have hsum_ge : 2 ≤ ∑ j : Fin k, a j := by
    have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₁)
    have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩); omega
  have hdiv := multinomial_div_of_mul_eq (mul_ne_zero (by omega) (by omega))
    (mul_multinomial_eq_sum_mul_update_pair a h12 hi₁ hi₂)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ∑ j, a j), Nat.cast_one,
    Nat.cast_sum] at hdiv; exact hdiv

end FiberCardinalitiesAndMultinomials

section UniformMeasureAndFirstMoment

/-- The uniform probability measure on `MultisetPerm a`, defined as `uniformOn Set.univ`. -/
noncomputable def multisetUniformMeasure {k : ℕ} (a : Fin k → ℕ) : Measure (MultisetPerm a) :=
  uniformOn Set.univ

/-- Definitional unfolding of `Papers.arxiv_2608_00710.multisetUniformMeasure`. -/
theorem multisetUniformMeasure_def {k : ℕ} (a : Fin k → ℕ) :
    multisetUniformMeasure a = uniformOn Set.univ := rfl

/-- `multisetUniformMeasure a` is a probability measure for every multiplicity tuple `a`. -/
instance instIsProbabilityMeasureMultisetUniformMeasure {k : ℕ} (a : Fin k → ℕ) :
    IsProbabilityMeasure (multisetUniformMeasure a) := by
  rw [multisetUniformMeasure_def]; infer_instance

/-- Pushing forward the uniform measure on `Equiv.Perm (MultisetPos a)` along `σ ↦ σ • w₀`
yields `multisetUniformMeasure a`. -/
theorem map_smul_uniformOn_perm {k : ℕ} (a : Fin k → ℕ)
    [MeasurableSpace (Equiv.Perm (MultisetPos a))]
    [MeasurableSingletonClass (Equiv.Perm (MultisetPos a))] (w₀ : MultisetPerm a) :
    (uniformOn (Set.univ : Set (Equiv.Perm (MultisetPos a)))).map (fun σ ↦ σ • w₀) =
      multisetUniformMeasure a :=
  TauCeti.Probability.map_smul_uniformOn_univ w₀

/-- `multisetUniformMeasure a` is invariant under the action of `Equiv.Perm (MultisetPos a)`. -/
theorem map_smul_multisetUniformMeasure {k : ℕ} (a : Fin k → ℕ)
    (σ : Equiv.Perm (MultisetPos a)) :
    (multisetUniformMeasure a).map (fun w ↦ σ • w) = multisetUniformMeasure a :=
  (MulAction.toPerm σ).map_uniformOn_univ

private lemma memLp_of_multisetPerm {k : ℕ} (a : Fin k → ℕ) (f : MultisetPerm a → ℝ) :
    MemLp f 2 (multisetUniformMeasure a) := MemLp.of_discrete

private lemma integrable_of_multisetPerm {k : ℕ} (a : Fin k → ℕ) (f : MultisetPerm a → ℝ) :
    Integrable f (multisetUniformMeasure a) :=
  (memLp_of_multisetPerm a f).integrable one_le_two

private lemma multisetUniformMeasure_real_filter {k : ℕ} (a : Fin k → ℕ)
    (P : MultisetPerm a → Prop) [DecidablePred P] :
    (multisetUniformMeasure a).real {w | P w} =
      ((Finset.univ.filter P).card : ℝ) / (Nat.multinomial Finset.univ a : ℝ) := by
  rw [multisetUniformMeasure_def, show ({w : MultisetPerm a | P w} : Set (MultisetPerm a)) =
      (Finset.univ.filter P : Finset (MultisetPerm a)) from by ext; simp,
    Finset.uniformOn_univ_real_finset, card_multisetPerm]

/-- Probability that position `p : MultisetPos a` contains letter `i : Fin k` under
`multisetUniformMeasure a` equals `a i / ∑ j, a j`. -/
theorem multisetUniformMeasure_real_eval_eq {k : ℕ} (a : Fin k → ℕ)
    (p : MultisetPos a) (i : Fin k) :
    (multisetUniformMeasure a).real {w : MultisetPerm a | w p = i} =
      (a i : ℝ) / (∑ j : Fin k, a j : ℝ) := by
  rw [multisetUniformMeasure_real_filter]
  by_cases hi : a i = 0
  · have hfilt : Finset.univ.filter (fun w : MultisetPerm a ↦ w p = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w _ hwp
      have hcard := w.card_filter i
      have hpos : 0 < (Finset.univ.filter (fun q : MultisetPos a ↦ w q = i)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩⟩
      omega
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, hi, Nat.cast_zero, zero_div]
  · have hpos : 0 < a i := Nat.pos_of_ne_zero hi
    rw [card_filter_eval_eq_multinomial a p hpos, multinomial_update_sub_one_div_multinomial a hpos]

/-- Equation `(Iijexp)` (probability form): $\mathbb{P}(I_p = 1) = a_{p_1} / n$. -/
theorem multisetUniformMeasure_real_fixedInd_eq_one {k : ℕ} (a : Fin k → ℕ)
    (p : MultisetPos a) :
    (multisetUniformMeasure a).real {w : MultisetPerm a | fixedInd a p w = 1} =
      (a p.1 : ℝ) / (∑ j : Fin k, a j : ℝ) := by
  rw [show {w : MultisetPerm a | fixedInd a p w = 1} = {w : MultisetPerm a | w p = p.1} by
    ext; simp, multisetUniformMeasure_real_eval_eq]

/-- Equation `(Iijexp)` (expectation form): $\mathbb{E} I_p = a_{p_1} / n$. -/
theorem integral_fixedInd {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) :
    ∫ w : MultisetPerm a, (fixedInd a p w : ℝ) ∂(multisetUniformMeasure a) =
      (a p.1 : ℝ) / (∑ j : Fin k, a j : ℝ) := by
  have hfn : (fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ)) =
      Set.indicator {w : MultisetPerm a | w p = p.1} (fun _ ↦ (1 : ℝ)) := by
    ext w; rw [fixedInd_def]; by_cases h : w p = p.1 <;> simp [h]
  rw [hfn, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul,
    mul_one, multisetUniformMeasure_real_eval_eq]

/-- Variance of the indicator `fixedInd a p` under `multisetUniformMeasure a`. -/
theorem variance_fixedInd {k : ℕ} (a : Fin k → ℕ) (p : MultisetPos a) :
    Var[fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ); multisetUniformMeasure a] =
      ((a p.1 : ℝ) / (∑ j : Fin k, a j : ℝ)) * (1 - (a p.1 : ℝ) / (∑ j : Fin k, a j : ℝ)) := by
  rw [variance_eq_sub (memLp_of_multisetPerm a _), show (fun w : MultisetPerm a ↦
      (fixedInd a p w : ℝ)) ^ 2 = fun w ↦ (fixedInd a p w : ℝ) from by ext; simp [fixedInd_cast_sq],
    integral_fixedInd]; ring

/-- Expected number of fixed points $\lambda = \sum_{i=1}^k a_i^2 / \sum_{j=1}^k a_j$. -/
noncomputable def multisetFixedMean {k : ℕ} (a : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k, (a i : ℝ) ^ 2 / (∑ j : Fin k, a j : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2608_00710.multisetFixedMean`. -/
theorem multisetFixedMean_def {k : ℕ} (a : Fin k → ℕ) :
    multisetFixedMean a = ∑ i : Fin k, (a i : ℝ) ^ 2 / (∑ j : Fin k, a j : ℝ) := rfl

/-- `multisetFixedMean a` is nonnegative. -/
theorem multisetFixedMean_nonneg {k : ℕ} (a : Fin k → ℕ) : 0 ≤ multisetFixedMean a := by
  rw [multisetFixedMean_def]; exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- When `∑ j, a j = 0`, `multisetFixedMean a = 0`. -/
theorem multisetFixedMean_eq_zero_of_sum_eq_zero {k : ℕ} {a : Fin k → ℕ}
    (ha : ∑ j : Fin k, a j = 0) : multisetFixedMean a = 0 := by
  rw [multisetFixedMean_def]; have h0 : ∀ i : Fin k, a i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
    (ha ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)); simp [h0]

/-- Lemma `\ref{exp}`: expected fixed-point count equals `multisetFixedMean a`. -/
theorem integral_fixedPointCount {k : ℕ} (a : Fin k → ℕ) :
    ∫ w : MultisetPerm a, (w.fixedPointCount : ℝ) ∂(multisetUniformMeasure a) =
      multisetFixedMean a := by
  rw [show (fun w : MultisetPerm a ↦ (w.fixedPointCount : ℝ)) =
      fun w ↦ ∑ i : Fin k, ∑ j : Fin (a i), (fixedInd a ⟨i, j⟩ w : ℝ) from
      funext fun w ↦ by rw [fixedPointCount_eq_nested_sum_fixedInd]; push_cast; rfl,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_of_multisetPerm a _), multisetFixedMean_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ integrable_of_multisetPerm a _)]
  simp only [fun j : Fin (a i) ↦ by simpa using integral_fixedInd a ⟨i, j⟩,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Lower bound $\lambda \ge 1$ whenever $n = \sum_{j} a_j > 0$. -/
theorem one_le_multisetFixedMean {k : ℕ} {a : Fin k → ℕ} (ha : 0 < ∑ j : Fin k, a j) :
    1 ≤ multisetFixedMean a := by
  rw [multisetFixedMean_def, ← Finset.sum_div, one_le_div (by exact_mod_cast ha : (0 : ℝ) < _)]
  exact Finset.sum_le_sum fun i _ ↦ by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (a i)

/-- Characterization of equality $\lambda = 1$ for $n > 0$: $\lambda = 1$ iff
$\forall i,\, a_i \le 1$. -/
theorem multisetFixedMean_eq_one_iff {k : ℕ} {a : Fin k → ℕ} (ha : 0 < ∑ j : Fin k, a j) :
    multisetFixedMean a = 1 ↔ ∀ i : Fin k, a i ≤ 1 := by
  rw [multisetFixedMean_def, ← Finset.sum_div,
    div_eq_one_iff_eq (by exact_mod_cast ha.ne' : (∑ j : Fin k, (a j : ℝ)) ≠ 0)]
  rw [show ((∑ i : Fin k, (a i : ℝ) ^ 2) = ∑ j : Fin k, (a j : ℝ)) ↔
      ∑ i : Fin k, a i ^ 2 = ∑ j : Fin k, a j by norm_cast, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun i _ ↦ Nat.le_self_pow (by decide : 2 ≠ 0) (a i)]
  refine ⟨fun h i ↦ by have := h i (Finset.mem_univ i); nlinarith, fun h i _ ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h i) with h0 | h1 <;> simp [*]

/-- Under positive multiplicities $\forall i,\, 0 < a_i$ and $n > 0$, $\lambda = 1$ iff
$\forall i,\, a_i = 1$. -/
theorem multisetFixedMean_eq_one_iff_of_pos {k : ℕ} {a : Fin k → ℕ}
    (ha : 0 < ∑ j : Fin k, a j) (hpos : ∀ i : Fin k, 0 < a i) :
    multisetFixedMean a = 1 ↔ ∀ i : Fin k, a i = 1 :=
  (multisetFixedMean_eq_one_iff ha).trans
    ⟨fun h i ↦ le_antisymm (h i) (hpos i), fun h i ↦ (h i).le⟩

/-- Upper bound $\lambda \le n$ whenever $n = \sum_j a_j > 0$. -/
theorem multisetFixedMean_le_sum {k : ℕ} {a : Fin k → ℕ} (ha : 0 < ∑ j : Fin k, a j) :
    multisetFixedMean a ≤ (∑ j : Fin k, a j : ℝ) := by
  rw [multisetFixedMean_def, ← Finset.sum_div, div_le_iff₀ (by exact_mod_cast ha : (0 : ℝ) < _)]
  exact (Finset.sum_le_sum fun i _ ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (a j)) (Finset.mem_univ i))
      (Nat.cast_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm

/-- Characterization of equality $\lambda = n$ for $n > 0$: a single block carries all $n$
elements. -/
theorem multisetFixedMean_eq_sum_iff {k : ℕ} {a : Fin k → ℕ} (ha : 0 < ∑ j : Fin k, a j) :
    multisetFixedMean a = (∑ j : Fin k, a j : ℝ) ↔
      ∃ i₀ : Fin k, a i₀ = ∑ j : Fin k, a j ∧ ∀ j ≠ i₀, a j = 0 := by
  have hn_pos : (0 : ℝ) < (∑ j : Fin k, a j : ℝ) := by exact_mod_cast ha
  constructor
  · intro heq
    rw [multisetFixedMean_def, ← Finset.sum_div, div_eq_iff hn_pos.ne',
      Finset.sum_mul _ _ (∑ j : Fin k, (a j : ℝ))] at heq
    have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ by
      rw [sq]; exact Nat.mul_le_mul_left (a i)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))).mp
      (by exact_mod_cast heq : ∑ i : Fin k, a i ^ 2 = ∑ i : Fin k, a i * ∑ j : Fin k, a j)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, a i₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; simp [hnone] at ha
    have hi₀_eq : a i₀ = ∑ j : Fin k, a j := by
      have ht := hall i₀ (Finset.mem_univ i₀); rw [sq] at ht
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi₀) ht
    refine ⟨i₀, hi₀_eq, fun j hj ↦ ?_⟩
    by_contra hj0
    have ht := hall j (Finset.mem_univ j); rw [sq] at ht
    have hj_eq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj0) ht
    have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
    have hsub := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩); omega
  · rintro ⟨i₀, hi₀, hzero⟩
    rw [multisetFixedMean_def, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hzero j hj])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    have hpos_i0 : (0 : ℝ) < a i₀ := by exact_mod_cast (hi₀ ▸ ha)
    rw [(by exact_mod_cast hi₀.symm : ∑ j : Fin k, (a j : ℝ) = (a i₀ : ℝ)), sq,
      mul_div_cancel_right₀ _ hpos_i0.ne']

/-- Under positive multiplicities $\forall i,\, 0 < a_i$ and $n > 0$, $\lambda = n$ iff $k = 1$. -/
theorem multisetFixedMean_eq_sum_iff_of_pos {k : ℕ} {a : Fin k → ℕ}
    (ha : 0 < ∑ j : Fin k, a j) (hpos : ∀ i : Fin k, 0 < a i) :
    multisetFixedMean a = (∑ j : Fin k, a j : ℝ) ↔ k = 1 := by
  rw [multisetFixedMean_eq_sum_iff ha]
  refine ⟨?_, fun hk ↦ by subst hk; exact ⟨0, by simp, fun j hj ↦ absurd (Fin.eq_zero j) hj⟩⟩
  rintro ⟨i₀, _, hzero⟩
  have hsub : Subsingleton (Fin k) := ⟨fun x y ↦ by
    by_cases hx : x = i₀ <;> by_cases hy : y = i₀
    · exact hx.trans hy.symm
    · exact absurd (hzero y hy) (hpos y).ne'
    · exact absurd (hzero x hx) (hpos x).ne'
    · exact absurd (hzero x hx) (hpos x).ne'⟩
  have hle1 : k ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hne0 : k ≠ 0 := fun hk ↦ by subst hk; exact absurd i₀.pos (Nat.not_lt_zero _)
  omega

private lemma sum_ite_zero_fin_succ (m v : ℕ) :
    (∑ i : Fin (m + 1), if i.1 = 0 then v else 1) = v + m := by rw [Fin.sum_univ_succ]; simp

private lemma sum_sq_ite_zero_fin_succ (m v : ℕ) :
    (∑ i : Fin (m + 1), ((if i.1 = 0 then v else 1 : ℕ) : ℝ) ^ 2) = (v : ℝ) ^ 2 + (m : ℝ) := by
  rw [Fin.sum_univ_succ]; simp

/-- Number of distinct blocks in the Section 2 `c > 1` example: `n - ⌈√((c - 1)n)⌉₊ + 1`. -/
noncomputable def sqrtExampleDim (c : ℝ) (n : ℕ) : ℕ :=
  n - Nat.ceil (Real.sqrt ((c - 1) * n)) + 1

/-- Definitional unfolding of `Papers.arxiv_2608_00710.sqrtExampleDim`. -/
theorem sqrtExampleDim_def (c : ℝ) (n : ℕ) :
    sqrtExampleDim c n = n - Nat.ceil (Real.sqrt ((c - 1) * n)) + 1 := rfl

/-- Multiplicity sequence for $c > 1$: $a_0 = \lceil \sqrt{(c - 1)n} \rceil$, others $1$. -/
noncomputable def sqrtExampleSeq (c : ℝ) (n : ℕ) : Fin (sqrtExampleDim c n) → ℕ :=
  fun i ↦ if i.1 = 0 then Nat.ceil (Real.sqrt ((c - 1) * n)) else 1

/-- Definitional unfolding of `Papers.arxiv_2608_00710.sqrtExampleSeq`. -/
theorem sqrtExampleSeq_def (c : ℝ) (n : ℕ) (i : Fin (sqrtExampleDim c n)) :
    sqrtExampleSeq c n i = if i.1 = 0 then Nat.ceil (Real.sqrt ((c - 1) * n)) else 1 := rfl

private lemma sqrtExample_bounds {c : ℝ} (hc : 1 < c) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      1 ≤ Nat.ceil (Real.sqrt ((c - 1) * n)) ∧ Nat.ceil (Real.sqrt ((c - 1) * n)) ≤ n := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  let N : ℕ := Nat.ceil (max 1 (c - 1))
  have hNc : c - 1 ≤ (N : ℝ) := le_trans (le_max_right 1 (c - 1)) (Nat.le_ceil _)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  refine ⟨Nat.one_le_ceil_iff.mpr (Real.sqrt_pos.mpr (mul_pos hc1 hn_pos)), ?_⟩
  rw [Nat.ceil_le]; apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
  have hnR : c - 1 ≤ (n : ℝ) := le_trans hNc (by exact_mod_cast le_trans (le_max_left _ _) hn)
  nlinarith

/-- Eventually, every multiplicity in `sqrtExampleSeq c n` is strictly positive. -/
theorem sqrtExampleSeq_pos {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n in Filter.atTop, ∀ i : Fin (sqrtExampleDim c n), 0 < sqrtExampleSeq c n i := by
  filter_upwards [sqrtExample_bounds hc] with n ⟨h1, _⟩ i; rw [sqrtExampleSeq_def]
  split_ifs <;> omega

/-- Eventually, `∑ i, sqrtExampleSeq c n i = n`. -/
theorem sum_sqrtExampleSeq {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n in Filter.atTop, ∑ i : Fin (sqrtExampleDim c n), sqrtExampleSeq c n i = n := by
  filter_upwards [sqrtExample_bounds hc] with n ⟨_, hle⟩
  change (∑ i : Fin (n - Nat.ceil (Real.sqrt ((c - 1) * n)) + 1),
    if i.1 = 0 then Nat.ceil (Real.sqrt ((c - 1) * n)) else 1) = n
  rw [sum_ite_zero_fin_succ]; omega

/-- Quantitative rate for fixed $c > 1$: $\lambda(a^{(n)}) - c = O(n^{-1/2})$ as $n \to \infty$. -/
theorem isBigO_multisetFixedMean_sqrtExampleSeq_sub {c : ℝ} (hc : 1 < c) :
    (fun n : ℕ ↦ multisetFixedMean (sqrtExampleSeq c n) - c) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let r : ℕ → ℝ := fun n ↦ Real.sqrt ((c - 1) * n)
  let m : ℕ → ℕ := fun n ↦ Nat.ceil (r n)
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  refine Asymptotics.isBigO_iff.mpr ⟨2 * Real.sqrt (c - 1) + 2, ?_⟩
  filter_upwards [sqrtExample_bounds hc, sum_sqrtExampleSeq hc,
    Filter.eventually_ge_atTop 1] with n ⟨_, hmn⟩ hsum hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hr0 : 0 ≤ r n := Real.sqrt_nonneg _
  have hr_le : r n ≤ (m n : ℝ) := Nat.le_ceil _
  have hm_lt : (m n : ℝ) < r n + 1 := Nat.ceil_lt_add_one hr0
  have hmean : multisetFixedMean (sqrtExampleSeq c n) = ((m n : ℝ) ^ 2 + (n - m n : ℕ)) / n := by
    rw [multisetFixedMean_def, ← Finset.sum_div, show ∑ j : Fin (sqrtExampleDim c n),
      (sqrtExampleSeq c n j : ℝ) = n from by exact_mod_cast hsum]
    congr 1; exact sum_sq_ite_zero_fin_succ (n - m n) (m n)
  have hr_sq : (r n) ^ 2 = (c - 1) * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hdiff : multisetFixedMean (sqrtExampleSeq c n) - c =
      (((m n : ℝ) ^ 2 - (r n) ^ 2) - (m n : ℝ)) / (n : ℝ) := by
    rw [hmean, Nat.cast_sub hmn, hr_sq]; dsimp only [m, r]; field_simp; ring
  have hnum_abs : |((m n : ℝ) ^ 2 - (r n) ^ 2) - (m n : ℝ)| ≤ 2 * r n + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hr_eq : r n = Real.sqrt (c - 1) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    simp only [r, Real.sqrt_mul hc1.le, Real.sqrt_eq_rpow]
  have hsqrt_ge : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hpow_div : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one]
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), div_le_iff₀ hn_pos]
  calc |((m n : ℝ) ^ 2 - (r n) ^ 2) - (m n : ℝ)|
      ≤ 2 * Real.sqrt (c - 1) * (n : ℝ) ^ (1 / 2 : ℝ) + 1 := by linarith [hnum_abs, hr_eq]
    _ ≤ (2 * Real.sqrt (c - 1) + 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
    _ = (2 * Real.sqrt (c - 1) + 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := by
        rw [← hpow_div]; field_simp

/-- For fixed $c > 1$, `multisetFixedMean (sqrtExampleSeq c n)` converges to $c$. -/
theorem tendsto_multisetFixedMean_sqrtExampleSeq {c : ℝ} (hc : 1 < c) :
    Filter.Tendsto (fun n : ℕ ↦ multisetFixedMean (sqrtExampleSeq c n)) Filter.atTop (nhds c) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
    (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
  simpa using ((isBigO_multisetFixedMean_sqrtExampleSeq_sub hc).trans_tendsto h0).add_const c

end UniformMeasureAndFirstMoment

section SecondMomentAndVariance

private lemma card_ge_two_of_fst_eq_ne {k : ℕ} {a : Fin k → ℕ}
    {p q : MultisetPos a} (hpq : p ≠ q) (hfst : p.1 = q.1) : 2 ≤ a p.1 := by
  have hne : hfst ▸ p.2 ≠ q.2 := fun h ↦ hpq (MultisetPos.ext hfst h)
  exact hfst ▸ ((Finset.card_pair hne) ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

private lemma integral_mul_fixedInd_eq_real {k : ℕ} (a : Fin k → ℕ) (p q : MultisetPos a) :
    (∫ w : MultisetPerm a, (fixedInd a p w : ℝ) * (fixedInd a q w : ℝ)
        ∂(multisetUniformMeasure a)) =
      (multisetUniformMeasure a).real
        {w : MultisetPerm a | fixedInd a p w = 1 ∧ fixedInd a q w = 1} := by
  have hfn : (fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ) * (fixedInd a q w : ℝ)) =
      Set.indicator {w : MultisetPerm a | fixedInd a p w = 1 ∧ fixedInd a q w = 1} (fun _ ↦ 1) :=
    funext fun w ↦ by
      rw [fixedInd_cast_mul_eq_ite]; simp [Set.indicator_apply, fixedInd_eq_one_iff]
  rw [hfn, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]

/-- Same-block joint probability ($p_1 = q_1 = i$, $p \ne q$): $a_i(a_i - 1)/(n(n - 1))$. -/
theorem multisetUniformMeasure_real_fixedInd_pair_same_block {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hpq : p ≠ q) (hfst : p.1 = q.1) :
    (multisetUniformMeasure a).real
        {w : MultisetPerm a | fixedInd a p w = 1 ∧ fixedInd a q w = 1} =
      (a p.1 : ℝ) * ((a p.1 : ℝ) - 1) /
        ((∑ j : Fin k, a j : ℝ) * ((∑ j : Fin k, a j : ℝ) - 1)) := by
  have ha2 := card_ge_two_of_fst_eq_ne hpq hfst
  have hset : {w : MultisetPerm a | fixedInd a p w = 1 ∧ fixedInd a q w = 1} =
      {w : MultisetPerm a | w p = p.1 ∧ w q = p.1} := by ext w; simp [hfst]
  rw [hset, multisetUniformMeasure_real_filter, card_filter_eval_pair_same_eq_multinomial a hpq ha2,
    multinomial_update_sub_two_div_multinomial a ha2]

/-- Same-block joint expectation ($p_1 = q_1 = i$, $p \ne q$): $a_i(a_i - 1)/(n(n - 1))$. -/
theorem integral_fixedInd_mul_same_block {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hpq : p ≠ q) (hfst : p.1 = q.1) :
    ∫ w : MultisetPerm a, (fixedInd a p w : ℝ) * (fixedInd a q w : ℝ)
        ∂(multisetUniformMeasure a) =
      (a p.1 : ℝ) * ((a p.1 : ℝ) - 1) /
        ((∑ j : Fin k, a j : ℝ) * ((∑ j : Fin k, a j : ℝ) - 1)) :=
  (integral_mul_fixedInd_eq_real a p q).trans
    (multisetUniformMeasure_real_fixedInd_pair_same_block a hpq hfst)

/-- Distinct-block joint probability ($p_1 \ne q_1$): $a_{p_1} a_{q_1}/(n(n - 1))$. -/
theorem multisetUniformMeasure_real_fixedInd_pair_ne_block {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hfst : p.1 ≠ q.1) :
    (multisetUniformMeasure a).real
        {w : MultisetPerm a | fixedInd a p w = 1 ∧ fixedInd a q w = 1} =
      (a p.1 : ℝ) * (a q.1 : ℝ) /
        ((∑ j : Fin k, a j : ℝ) * ((∑ j : Fin k, a j : ℝ) - 1)) := by
  have hpq : p ≠ q := fun h ↦ hfst (congrArg MultisetPos.fst h)
  have hset : {w : MultisetPerm a | fixedInd a p w = 1 ∧ fixedInd a q w = 1} =
      {w : MultisetPerm a | w p = p.1 ∧ w q = q.1} := by ext w; simp
  rw [hset, multisetUniformMeasure_real_filter,
    card_filter_eval_pair_ne_eq_multinomial a hpq hfst p.2.pos q.2.pos,
    multinomial_update_pair_div_multinomial a hfst p.2.pos q.2.pos]

/-- Distinct-block joint expectation ($p_1 \ne q_1$): $a_{p_1} a_{q_1}/(n(n - 1))$. -/
theorem integral_fixedInd_mul_ne_block {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hfst : p.1 ≠ q.1) :
    ∫ w : MultisetPerm a, (fixedInd a p w : ℝ) * (fixedInd a q w : ℝ)
        ∂(multisetUniformMeasure a) =
      (a p.1 : ℝ) * (a q.1 : ℝ) /
        ((∑ j : Fin k, a j : ℝ) * ((∑ j : Fin k, a j : ℝ) - 1)) :=
  (integral_mul_fixedInd_eq_real a p q).trans
    (multisetUniformMeasure_real_fixedInd_pair_ne_block a hfst)

private lemma cov_fixedInd_eq_sub {k : ℕ} (a : Fin k → ℕ) (p q : MultisetPos a) :
    cov[fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ),
        fun w : MultisetPerm a ↦ (fixedInd a q w : ℝ); multisetUniformMeasure a] =
      (∫ w, (fixedInd a p w : ℝ) * (fixedInd a q w : ℝ) ∂(multisetUniformMeasure a)) -
        ((a p.1 : ℝ) / (∑ j : Fin k, a j : ℝ)) * ((a q.1 : ℝ) / (∑ j : Fin k, a j : ℝ)) := by
  rw [covariance_eq_sub (memLp_of_multisetPerm a _) (memLp_of_multisetPerm a _), Pi.mul_def]
  change (∫ w, _ ∂_) - (∫ w, _ ∂_) * (∫ w, _ ∂_) = _
  rw [integral_fixedInd, integral_fixedInd]

/-- Same-block covariance ($p_1 = q_1$, $p \ne q$):
$\mathrm{Cov}(I_p, I_q) = -\frac{a_{p_1}}{n(n-1)}(1 - \frac{a_{p_1}}{n})$. -/
theorem covariance_fixedInd_same_block {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hpq : p ≠ q) (hfst : p.1 = q.1) :
    cov[fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ),
        fun w : MultisetPerm a ↦ (fixedInd a q w : ℝ); multisetUniformMeasure a] =
      -((a p.1 : ℝ) / ((∑ j : Fin k, a j : ℝ) * ((∑ j : Fin k, a j : ℝ) - 1))) *
        (1 - (a p.1 : ℝ) / (∑ j : Fin k, a j : ℝ)) := by
  rw [cov_fixedInd_eq_sub, integral_fixedInd_mul_same_block a hpq hfst, ← hfst]
  have ha2 := card_ge_two_of_fst_eq_ne hpq hfst
  have hgt : 1 < ∑ j : Fin k, a j := lt_of_lt_of_le (by omega)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1))
  have hn0 : (∑ j : Fin k, (a j : ℝ)) ≠ 0 := by exact_mod_cast (by omega : ∑ j, a j ≠ 0)
  have hn1 : (∑ j : Fin k, (a j : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
  field_simp; ring

/-- Distinct-block covariance ($p_1 \ne q_1$):
$\mathrm{Cov}(I_p, I_q) = \frac{a_{p_1} a_{q_1}}{n^2(n - 1)}$. -/
theorem covariance_fixedInd_ne_block {k : ℕ} (a : Fin k → ℕ)
    {p q : MultisetPos a} (hfst : p.1 ≠ q.1) :
    cov[fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ),
        fun w : MultisetPerm a ↦ (fixedInd a q w : ℝ); multisetUniformMeasure a] =
      (a p.1 : ℝ) * (a q.1 : ℝ) /
        ((∑ j : Fin k, a j : ℝ) ^ 2 * ((∑ j : Fin k, a j : ℝ) - 1)) := by
  rw [cov_fixedInd_eq_sub, integral_fixedInd_mul_ne_block a hfst]
  have hp1 : 1 ≤ a p.1 := p.2.pos; have hq1 : 1 ≤ a q.1 := q.2.pos
  have hgt : 1 < ∑ j : Fin k, a j := by
    have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ p.1)
    have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hfst.symm, Finset.mem_univ q.1⟩); omega
  have hn0 : (∑ j : Fin k, (a j : ℝ)) ≠ 0 := by exact_mod_cast (by omega : ∑ j, a j ≠ 0)
  have hn1 : (∑ j : Fin k, (a j : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
  field_simp; ring

private lemma sum_erase_eq_two_mul_sum_Ioi (k : ℕ) (h : Fin k → Fin k → ℝ)
    (hsym : ∀ x y, h x y = h y x) :
    (∑ x : Fin k, ∑ y ∈ Finset.univ.erase x, h x y) =
      2 * ∑ x : Fin k, ∑ y ∈ Finset.Ioi x, h x y := by
  have hsplit : ∀ x : Fin k, ∑ y ∈ Finset.univ.erase x, h x y =
      ∑ y ∈ Finset.Ioi x, h x y + ∑ y ∈ Finset.Iio x, h x y := fun x ↦ by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2))]
    congr 1; ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Ioi, Finset.mem_Iio, ne_comm]; exact ne_iff_lt_or_gt
  have hIio : (∑ x : Fin k, ∑ y ∈ Finset.Iio x, h x y) =
      ∑ x : Fin k, ∑ y ∈ Finset.Ioi x, h x y :=
    calc _ = ∑ x : Fin k, ∑ y : Fin k, if y < x then h x y else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp
      _ = ∑ y : Fin k, ∑ x : Fin k, if y < x then h y x else 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by rw [hsym]
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp
  simp_rw [hsplit, Finset.sum_add_distrib, hIio]; ring

/-- Equation `(covterms0)`:
$\sum_{p} \mathrm{Var}(I_p) = \sum_i \frac{a_i^2}{n}(1 - \frac{a_i}{n})$. -/
theorem sum_variance_fixedInd {k : ℕ} (a : Fin k → ℕ) :
    (∑ p : MultisetPos a,
        Var[fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ); multisetUniformMeasure a]) =
      ∑ i : Fin k,
        ((a i : ℝ) ^ 2 / (∑ r : Fin k, a r : ℝ)) * (1 - (a i : ℝ) / (∑ r : Fin k, a r : ℝ)) := by
  rw [Fintype.sum_equiv (multisetPosEquivSigma a) _
    (fun x : (i : Fin k) × Fin (a i) ↦
      Var[fun w ↦ (fixedInd a ⟨x.1, x.2⟩ w : ℝ); multisetUniformMeasure a]) (fun _ ↦ by simp),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [variance_fixedInd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Equation `(covterms1)`: sum of intra-block off-diagonal covariances equals
$-\sum_{i=1}^k \frac{a_i^2(a_i - 1)}{n(n - 1)} (1 - \frac{a_i}{n})$. -/
theorem sum_covariance_fixedInd_same_block {k : ℕ} (a : Fin k → ℕ) :
    (∑ i : Fin k, ∑ j₁ : Fin (a i), ∑ j₂ ∈ Finset.univ.erase j₁,
        cov[fun w : MultisetPerm a ↦ (fixedInd a ⟨i, j₁⟩ w : ℝ),
            fun w : MultisetPerm a ↦ (fixedInd a ⟨i, j₂⟩ w : ℝ); multisetUniformMeasure a]) =
      -∑ i : Fin k,
        ((a i : ℝ) ^ 2 * ((a i : ℝ) - 1) /
            ((∑ r : Fin k, a r : ℝ) * ((∑ r : Fin k, a r : ℝ) - 1))) *
          (1 - (a i : ℝ) / (∑ r : Fin k, a r : ℝ)) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ j₁ : Fin (a i), (∑ j₂ ∈ Finset.univ.erase j₁,
      cov[fun w : MultisetPerm a ↦ (fixedInd a ⟨i, j₁⟩ w : ℝ),
          fun w : MultisetPerm a ↦ (fixedInd a ⟨i, j₂⟩ w : ℝ); multisetUniformMeasure a]) =
      ((a i : ℝ) - 1) * (-((a i : ℝ) / ((∑ r : Fin k, a r : ℝ) *
          ((∑ r : Fin k, a r : ℝ) - 1))) * (1 - (a i : ℝ) / (∑ r : Fin k, a r : ℝ))) := fun j₁ ↦ by
    have hcov : ∑ j₂ ∈ Finset.univ.erase j₁,
        cov[fun w : MultisetPerm a ↦ (fixedInd a ⟨i, j₁⟩ w : ℝ),
            fun w : MultisetPerm a ↦ (fixedInd a ⟨i, j₂⟩ w : ℝ); multisetUniformMeasure a] =
        ∑ _j₂ ∈ Finset.univ.erase j₁,
          (-((a i : ℝ) / ((∑ r : Fin k, a r : ℝ) * ((∑ r : Fin k, a r : ℝ) - 1))) *
            (1 - (a i : ℝ) / (∑ r : Fin k, a r : ℝ))) := Finset.sum_congr rfl fun j₂ hj₂ ↦
      covariance_fixedInd_same_block a
        (fun h ↦ (Finset.ne_of_mem_erase hj₂).symm (by cases h; rfl)) rfl
    rw [hcov, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub j₁.pos, Nat.cast_one]
  rw [Finset.sum_congr rfl fun j₁ _ ↦ hinner j₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Equation `(covterms2)`: sum of inter-block covariances equals
$\frac{2}{n^2 (n - 1)} \sum_{i < j} a_i^2 a_j^2$. -/
theorem sum_covariance_fixedInd_ne_block {k : ℕ} (a : Fin k → ℕ) :
    (∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin (a i₁), ∑ j₂ : Fin (a i₂),
          cov[fun w : MultisetPerm a ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
              fun w : MultisetPerm a ↦ (fixedInd a ⟨i₂, j₂⟩ w : ℝ); multisetUniformMeasure a]) =
      (2 / ((∑ r : Fin k, a r : ℝ) ^ 2 * ((∑ r : Fin k, a r : ℝ) - 1))) *
        ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
  have hinner : ∀ i₁ : Fin k, ∀ i₂ ∈ Finset.univ.erase i₁,
      (∑ j₁ : Fin (a i₁), ∑ j₂ : Fin (a i₂),
          cov[fun w : MultisetPerm a ↦ (fixedInd a ⟨i₁, j₁⟩ w : ℝ),
              fun w : MultisetPerm a ↦ (fixedInd a ⟨i₂, j₂⟩ w : ℝ); multisetUniformMeasure a]) =
        (a i₁ : ℝ) ^ 2 * (a i₂ : ℝ) ^ 2 /
          ((∑ r : Fin k, a r : ℝ) ^ 2 * ((∑ r : Fin k, a r : ℝ) - 1)) := fun i₁ i₂ hi₂ ↦ by
    simp only [fun j₁ j₂ ↦ covariance_fixedInd_ne_block a (p := ⟨i₁, j₁⟩) (q := ⟨i₂, j₂⟩)
      (Finset.ne_of_mem_erase hi₂).symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl (hinner i₁),
    sum_erase_eq_two_mul_sum_Ioi k (fun i₁ i₂ ↦ (a i₁ : ℝ) ^ 2 * (a i₂ : ℝ) ^ 2 /
      ((∑ r : Fin k, a r : ℝ) ^ 2 * ((∑ r : Fin k, a r : ℝ) - 1))) fun _ _ ↦ by ring]
  simp only [← Finset.sum_div]; ring

/-- Exact variance expression $\sigma^2$ of Lemma `\ref{var}`:
$\sum_i \frac{a_i^2}{n}(1 - \frac{a_i}{n})(1 - \frac{a_i - 1}{n - 1}) +
\frac{2}{n^2(n - 1)} \sum_{i < j} a_i^2 a_j^2$. -/
noncomputable def multisetFixedVar {k : ℕ} (a : Fin k → ℕ) : ℝ :=
  let n : ℝ := ∑ i : Fin k, (a i : ℝ)
  ∑ i : Fin k, ((a i : ℝ) ^ 2 / n) * (1 - (a i : ℝ) / n) * (1 - ((a i : ℝ) - 1) / (n - 1)) +
    (2 / (n ^ 2 * (n - 1))) * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2608_00710.multisetFixedVar`. -/
theorem multisetFixedVar_def {k : ℕ} (a : Fin k → ℕ) :
    multisetFixedVar a =
      let n : ℝ := ∑ i : Fin k, (a i : ℝ)
      ∑ i : Fin k, ((a i : ℝ) ^ 2 / n) * (1 - (a i : ℝ) / n) * (1 - ((a i : ℝ) - 1) / (n - 1)) +
        (2 / (n ^ 2 * (n - 1))) *
          ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := rfl

/-- Single-denominator formula for `multisetFixedVar a` when `1 < ∑ i, a i`. -/
theorem multisetFixedVar_eq_div {k : ℕ} {a : Fin k → ℕ} (ha : 1 < ∑ i : Fin k, a i) :
    multisetFixedVar a =
      let n : ℝ := ∑ i : Fin k, (a i : ℝ)
      (∑ i : Fin k, (a i : ℝ) ^ 2 * (n - (a i : ℝ)) ^ 2 +
          2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2) /
        (n ^ 2 * (n - 1)) := by
  have hn0 : (∑ i : Fin k, (a i : ℝ)) ≠ 0 := by exact_mod_cast (by omega : ∑ i, a i ≠ 0)
  have hn1 : (∑ i : Fin k, (a i : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
  rw [multisetFixedVar_def]; dsimp only
  simp_rw [fun i : Fin k ↦ show ((a i : ℝ) ^ 2 / (∑ j : Fin k, (a j : ℝ))) *
      (1 - (a i : ℝ) / (∑ j : Fin k, (a j : ℝ))) *
      (1 - ((a i : ℝ) - 1) / ((∑ j : Fin k, (a j : ℝ)) - 1)) =
      ((a i : ℝ) ^ 2 * ((∑ j : Fin k, (a j : ℝ)) - (a i : ℝ)) ^ 2) /
        ((∑ j : Fin k, (a j : ℝ)) ^ 2 * ((∑ j : Fin k, (a j : ℝ)) - 1)) by field_simp; ring,
    ← Finset.sum_div]; ring

/-- When `∑ i, a i ≤ 1`, `multisetFixedVar a = 0`. -/
theorem multisetFixedVar_eq_zero_of_sum_le_one {k : ℕ} {a : Fin k → ℕ} (ha : ∑ i : Fin k, a i ≤ 1) :
    multisetFixedVar a = 0 := by
  rw [multisetFixedVar_def]; dsimp only
  have hle : ∀ i : Fin k, a i ≤ 1 := fun i ↦
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) ha
  have h1 : ∀ i : Fin k, ((a i : ℝ) ^ 2 / (∑ j : Fin k, (a j : ℝ))) *
      (1 - (a i : ℝ) / (∑ j : Fin k, (a j : ℝ))) *
      (1 - ((a i : ℝ) - 1) / ((∑ j : Fin k, (a j : ℝ)) - 1)) = 0 := fun i ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle i) with hi0 | hi1
    · simp [hi0]
    · have hs : ∑ j : Fin k, a j = 1 := le_antisymm ha
        (hi1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      simp [hi1, (by exact_mod_cast hs : ∑ j : Fin k, (a j : ℝ) = 1)]
  have h2 : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 = 0 := fun i j hj ↦ by
    have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    have hle_j := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨(Finset.mem_Ioi.mp hj).ne.symm, Finset.mem_univ j⟩)
    rcases Nat.eq_zero_or_pos (a i) with hi0 | hi_pos
    · simp [hi0]
    · have hj0 : a j = 0 := by omega
      simp [hj0]
  rw [Finset.sum_eq_zero fun i _ ↦ h1 i, zero_add,
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero (h2 i), mul_zero]

/-- `multisetFixedVar a` is always nonnegative. -/
theorem multisetFixedVar_nonneg {k : ℕ} (a : Fin k → ℕ) : 0 ≤ multisetFixedVar a := by
  by_cases ha : ∑ i : Fin k, a i ≤ 1
  · rw [multisetFixedVar_eq_zero_of_sum_le_one ha]
  · have ha1 : 1 < ∑ i : Fin k, a i := Nat.lt_of_not_le ha
    rw [multisetFixedVar_eq_div ha1]; dsimp only
    have h1 : (1 : ℝ) < ∑ i : Fin k, (a i : ℝ) := by exact_mod_cast ha1
    exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg two_pos.le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))) (by positivity)

/-- When $n = \sum_i a_i \le 1$, `MultisetPerm a` is a subsingleton so $\mathrm{Var}(W) = 0$. -/
theorem variance_fixedPointCount_eq_zero_of_sum_le_one {k : ℕ} {a : Fin k → ℕ}
    (ha : ∑ i : Fin k, a i ≤ 1) :
    Var[fun w : MultisetPerm a ↦ (w.fixedPointCount : ℝ); multisetUniformMeasure a] = 0 := by
  have hfac1 : (∑ i : Fin k, a i)! = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h0 | h1 <;> simp [*]
  have hdvd : Nat.multinomial Finset.univ a ∣ (∑ i : Fin k, a i)! :=
    ⟨∏ i : Fin k, (a i)!, by rw [mul_comm, Nat.multinomial_spec]⟩
  rw [hfac1] at hdvd
  have hsub : Subsingleton (MultisetPerm a) := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [card_multisetPerm]; exact Nat.le_of_dvd zero_lt_one hdvd)
  rw [show (fun w : MultisetPerm a ↦ (w.fixedPointCount : ℝ)) =
      fun _ ↦ ((MultisetPerm.original a).fixedPointCount : ℝ) from
      funext fun w ↦ by rw [Subsingleton.elim w (MultisetPerm.original a)],
    variance_eq_sub (memLp_of_multisetPerm a _)]; simp [integral_const]

/-- Lemma `\ref{var}`: the variance of `w.fixedPointCount` under `multisetUniformMeasure a`
equals `multisetFixedVar a` (for all `a : Fin k → ℕ`, including `∑ a ≤ 1`). -/
theorem variance_fixedPointCount {k : ℕ} (a : Fin k → ℕ) :
    Var[fun w : MultisetPerm a ↦ (w.fixedPointCount : ℝ); multisetUniformMeasure a] =
      multisetFixedVar a := by
  by_cases ha : ∑ i : Fin k, a i ≤ 1
  · rw [variance_fixedPointCount_eq_zero_of_sum_le_one ha,
      multisetFixedVar_eq_zero_of_sum_le_one ha]
  have ha1 : 1 < ∑ i : Fin k, a i := Nat.lt_of_not_le ha
  have hn0 : (∑ i : Fin k, (a i : ℝ)) ≠ 0 := by exact_mod_cast (by omega : ∑ i, a i ≠ 0)
  have hn1 : (∑ i : Fin k, (a i : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha1.ne')
  rw [show (fun w : MultisetPerm a ↦ (w.fixedPointCount : ℝ)) =
      ∑ p : MultisetPos a, fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ) from
      funext fun w ↦ by rw [Finset.sum_apply, fixedPointCount_eq_sum_fixedInd]; push_cast; rfl,
    variance_sum (fun p ↦ memLp_of_multisetPerm a _)]
  let C : MultisetPos a → MultisetPos a → ℝ := fun p q ↦
    cov[fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ),
        fun w : MultisetPerm a ↦ (fixedInd a q w : ℝ); multisetUniformMeasure a]
  have he1 : ∀ f : MultisetPos a → ℝ,
      ∑ p : MultisetPos a, f p = ∑ i : Fin k, ∑ j : Fin (a i), f ⟨i, j⟩ := fun f ↦ by
    rw [Fintype.sum_equiv (multisetPosEquivSigma a) _ (fun x ↦ f ⟨x.1, x.2⟩) (fun _ ↦ by simp),
      Fintype.sum_sigma]
  have hdiag : (∑ i : Fin k, ∑ j : Fin (a i), C ⟨i, j⟩ ⟨i, j⟩) = ∑ p : MultisetPos a,
      Var[fun w : MultisetPerm a ↦ (fixedInd a p w : ℝ); multisetUniformMeasure a] := by
    rw [he1]; simp_rw [C, covariance_self (memLp_of_multisetPerm a _).aemeasurable]
  have hsig : (∑ p : MultisetPos a, ∑ q : MultisetPos a, C p q) =
      (∑ i : Fin k, ∑ j : Fin (a i), C ⟨i, j⟩ ⟨i, j⟩) +
        (∑ i : Fin k, ∑ j₁ : Fin (a i), ∑ j₂ ∈ Finset.univ.erase j₁, C ⟨i, j₁⟩ ⟨i, j₂⟩) +
        ∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin (a i₁), ∑ j₂ : Fin (a i₂), C ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ := by
    rw [he1]; simp_rw [fun i₁ j₁ ↦ he1 (C ⟨i₁, j₁⟩)]
    rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm]
    have hsplit : ∀ i₁ : Fin k,
        (∑ i₂ : Fin k, ∑ j₁ : Fin (a i₁), ∑ j₂ : Fin (a i₂), C ⟨i₁, j₁⟩ ⟨i₂, j₂⟩) =
          (∑ j₁ : Fin (a i₁), C ⟨i₁, j₁⟩ ⟨i₁, j₁⟩) +
            (∑ j₁ : Fin (a i₁), ∑ j₂ ∈ Finset.univ.erase j₁, C ⟨i₁, j₁⟩ ⟨i₁, j₂⟩) +
            ∑ i₂ ∈ Finset.univ.erase i₁,
              ∑ j₁ : Fin (a i₁), ∑ j₂ : Fin (a i₂), C ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ := fun i₁ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]; congr 1
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j₁ _ ↦
        (Finset.add_sum_erase Finset.univ (fun j₂ ↦ C ⟨i₁, j₁⟩ ⟨i₁, j₂⟩)
          (Finset.mem_univ j₁)).symm
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hsig, hdiag, sum_variance_fixedInd, sum_covariance_fixedInd_same_block,
    sum_covariance_fixedInd_ne_block, multisetFixedVar_def]
  dsimp only; congr 1; rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp

end SecondMomentAndVariance

section MaxBlock

/-- Maximum block multiplicity $\theta = \max_{i} a_i$ (`0` if `k = 0`). -/
def multisetMaxBlock {k : ℕ} (a : Fin k → ℕ) : ℕ := Finset.univ.sup a

/-- Definitional unfolding of `Papers.arxiv_2608_00710.multisetMaxBlock`. -/
theorem multisetMaxBlock_def {k : ℕ} (a : Fin k → ℕ) :
    multisetMaxBlock a = Finset.univ.sup a := rfl

/-- Every block multiplicity $a_i$ is at most `multisetMaxBlock a`. -/
theorem le_multisetMaxBlock {k : ℕ} (a : Fin k → ℕ) (i : Fin k) : a i ≤ multisetMaxBlock a :=
  Finset.le_sup (Finset.mem_univ i)

/-- `multisetMaxBlock a ≤ m` iff every `a i ≤ m`. -/
theorem multisetMaxBlock_le {k : ℕ} {a : Fin k → ℕ} {m : ℕ} :
    multisetMaxBlock a ≤ m ↔ ∀ i : Fin k, a i ≤ m := by
  rw [multisetMaxBlock_def, Finset.sup_le_iff]; simp

/-- `multisetMaxBlock a` is at most the total sum `∑ i, a i`. -/
theorem multisetMaxBlock_le_sum {k : ℕ} (a : Fin k → ℕ) :
    multisetMaxBlock a ≤ ∑ i : Fin k, a i :=
  multisetMaxBlock_le.mpr fun i ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Sum of squares bound $\sum_i a_i^2 \le \theta \sum_i a_i$. -/
theorem sum_sq_le_multisetMaxBlock_mul_sum {k : ℕ} (a : Fin k → ℕ) :
    ∑ i : Fin k, a i ^ 2 ≤ multisetMaxBlock a * ∑ i : Fin k, a i := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
    rw [sq]; exact Nat.mul_le_mul_right _ (le_multisetMaxBlock a i)

end MaxBlock

section MaxBlockAndAsymptotics

/-- Equation `(thetabound)`: $\theta \le \sqrt{n \lambda}$ unconditionally. -/
theorem multisetMaxBlock_le_sqrt_sum_mul_mean {k : ℕ} (a : Fin k → ℕ) :
    (multisetMaxBlock a : ℝ) ≤ Real.sqrt ((∑ i : Fin k, a i : ℝ) * multisetFixedMean a) := by
  apply Real.le_sqrt_of_sq_le
  rcases Nat.eq_zero_or_pos (∑ i : Fin k, a i) with h0 | hpos
  · simp [Nat.eq_zero_of_le_zero (h0 ▸ multisetMaxBlock_le_sum a),
      multisetFixedMean_eq_zero_of_sum_eq_zero h0]
  · rw [multisetFixedMean_def, ← Finset.sum_div, mul_div_cancel₀ _ (by exact_mod_cast hpos.ne')]
    exact_mod_cast (by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [multisetMaxBlock_def]
      · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk)
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty a
        rw [show multisetMaxBlock a = a i₀ from by simpa [multisetMaxBlock_def] using hi₀]
        exact Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀) : multisetMaxBlock a ^ 2 ≤ ∑ j : Fin k, a j ^ 2)

private lemma var_term_diff_bound (n θ : ℝ) (m : ℕ) (hn1 : 0 < n - 1)
    (hm_le : (m : ℝ) ≤ n) (hm_θ : (m : ℝ) ≤ θ) :
    0 ≤ ((m : ℝ) ^ 2 / n) -
        ((m : ℝ) ^ 2 / n) * (1 - (m : ℝ) / n) * (1 - ((m : ℝ) - 1) / (n - 1)) ∧
      ((m : ℝ) ^ 2 / n) -
        ((m : ℝ) ^ 2 / n) * (1 - (m : ℝ) / n) * (1 - ((m : ℝ) - 1) / (n - 1)) ≤
        2 * (θ / n) * ((m : ℝ) ^ 2 / n) := by
  have hn : 0 < n := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hp2 : 0 ≤ 1 - ((m : ℝ) - 1) / (n - 1) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hn1.le)
    have hprod : (1 - (m : ℝ) / n) * (1 - ((m : ℝ) - 1) / (n - 1)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) (by positivity)) hp2).trans
        ((one_mul _).trans_le (sub_le_self (1 : ℝ) (div_nonneg (by linarith) hn1.le)))
    have hsub : ((m : ℝ) - 1) / (n - 1) ≤ (m : ℝ) / n := by
      rw [div_le_div_iff₀ hn1 hn]; nlinarith
    have hd : 1 - (1 - (m : ℝ) / n) * (1 - ((m : ℝ) - 1) / (n - 1)) ≤ 2 * (θ / n) := by
      have hxy : 0 ≤ ((m : ℝ) / n) * (((m : ℝ) - 1) / (n - 1)) := by positivity
      have h1 := div_le_div_of_nonneg_right hm_θ hn.le
      nlinarith [show 1 - (1 - (m : ℝ) / n) * (1 - ((m : ℝ) - 1) / (n - 1)) =
        (m : ℝ) / n + ((m : ℝ) - 1) / (n - 1) - ((m : ℝ) / n) * (((m : ℝ) - 1) / (n - 1)) by
        ring]
    rw [show (m : ℝ) ^ 2 / n -
        ((m : ℝ) ^ 2 / n) * (1 - (m : ℝ) / n) * (1 - ((m : ℝ) - 1) / (n - 1)) =
        ((m : ℝ) ^ 2 / n) * (1 - (1 - (m : ℝ) / n) * (1 - ((m : ℝ) - 1) / (n - 1))) by ring]
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hprod),
      (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)⟩

/-- Quantitative bound for $n > 1$: $|\sigma^2 - \lambda| \le 2 (\theta / n) \lambda$. -/
theorem abs_multisetFixedVar_sub_mean_le {k : ℕ} {a : Fin k → ℕ} (ha : 1 < ∑ i : Fin k, a i) :
    |multisetFixedVar a - multisetFixedMean a| ≤
      2 * ((multisetMaxBlock a : ℝ) / (∑ i : Fin k, a i : ℝ)) * multisetFixedMean a := by
  let n : ℝ := ∑ i : Fin k, (a i : ℝ); let θ : ℝ := (multisetMaxBlock a : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_of_lt ha
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hθ_nn : 0 ≤ θ := Nat.cast_nonneg _
  let S₁ : ℝ := ∑ i : Fin k,
    ((a i : ℝ) ^ 2 / n) * (1 - (a i : ℝ) / n) * (1 - ((a i : ℝ) - 1) / (n - 1))
  let S₂ : ℝ := (2 / (n ^ 2 * (n - 1))) *
    ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2
  have hterm : ∀ i : Fin k,
      0 ≤ ((a i : ℝ) ^ 2 / n) -
          ((a i : ℝ) ^ 2 / n) * (1 - (a i : ℝ) / n) * (1 - ((a i : ℝ) - 1) / (n - 1)) ∧
        ((a i : ℝ) ^ 2 / n) -
          ((a i : ℝ) ^ 2 / n) * (1 - (a i : ℝ) / n) * (1 - ((a i : ℝ) - 1) / (n - 1)) ≤
          2 * (θ / n) * ((a i : ℝ) ^ 2 / n) := fun i ↦ var_term_diff_bound n θ (a i) hn1_pos
    (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (a j)) (Finset.mem_univ i))
    (show (a i : ℝ) ≤ θ from by dsimp [θ]; exact_mod_cast le_multisetMaxBlock a i)
  have h1_nonneg : 0 ≤ multisetFixedMean a - S₁ := by
    rw [multisetFixedMean_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ ↦ (hterm i).1
  have h1_le : multisetFixedMean a - S₁ ≤ 2 * (θ / n) * multisetFixedMean a := by
    rw [multisetFixedMean_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hterm i).2
  have h2_nonneg : 0 ≤ S₂ := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hnm : n * multisetFixedMean a = ∑ i : Fin k, (a i : ℝ) ^ 2 := by
    rw [multisetFixedMean_def, ← Finset.sum_div, mul_div_cancel₀ _ hn_pos.ne']
  have hsum_sq_sq : 2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 ≤
      (n * multisetFixedMean a) ^ 2 := by
    have h4 : 0 ≤ ∑ i : Fin k, (a i : ℝ) ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hdiag : (∑ i : Fin k, (a i : ℝ) ^ 2) ^ 2 = ∑ i : Fin k, (a i : ℝ) ^ 4 +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2 := by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring
    rw [sum_erase_eq_two_mul_sum_Ioi k (fun i j ↦ (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2)
      fun _ _ ↦ by ring, ← hnm] at hdiag; linarith
  have hlam_le_θ : multisetFixedMean a ≤ θ := by
    rw [← mul_le_mul_iff_right₀ hn_pos, hnm]
    dsimp [n, θ]; rw [mul_comm]; exact_mod_cast sum_sq_le_multisetMaxBlock_mul_sum a
  have h2_le : S₂ ≤ 2 * (θ / n) * multisetFixedMean a := by
    calc S₂ = (2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (a i : ℝ) ^ 2 * (a j : ℝ) ^ 2) /
          (n ^ 2 * (n - 1)) := by dsimp [S₂]; ring
      _ ≤ (n * multisetFixedMean a) ^ 2 / (n ^ 2 * (n - 1)) :=
          div_le_div_of_nonneg_right hsum_sq_sq (by positivity)
      _ = multisetFixedMean a ^ 2 / (n - 1) := by field_simp
      _ ≤ (θ * multisetFixedMean a) / (n - 1) := div_le_div_of_nonneg_right
          (by rw [sq]; exact mul_le_mul_of_nonneg_right hlam_le_θ (multisetFixedMean_nonneg a))
          hn1_pos.le
      _ ≤ 2 * (θ / n) * multisetFixedMean a := by
          rw [show 2 * (θ / n) * multisetFixedMean a = (2 * (θ * multisetFixedMean a)) / n by ring,
            div_le_div_iff₀ hn1_pos hn_pos]
          nlinarith [mul_nonneg hθ_nn (multisetFixedMean_nonneg a)]
  have hvar : multisetFixedVar a = S₁ + S₂ := rfl
  rw [hvar, abs_le]; constructor <;> linarith

/-- From $\lambda = o(n)$ and $(\ref{thetabound})$ it follows that $\theta = o(n)$. -/
theorem multisetMaxBlock_isLittleO_of_mean_isLittleO {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hlam : (fun n ↦ multisetFixedMean (a n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n ↦ (multisetMaxBlock (a n) : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff] at hlam ⊢; intro c hc
  filter_upwards [hsum, Filter.eventually_ge_atTop 1, hlam (sq_pos_of_pos hc)] with n hsn hn1 hln
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hθ_le := multisetMaxBlock_le_sqrt_sum_mul_mean (a n)
  rw [show (∑ i : Fin (k n), (a n i : ℝ)) = (n : ℝ) from by exact_mod_cast hsn] at hθ_le
  rw [Real.norm_of_nonneg (multisetFixedMean_nonneg _), Real.norm_of_nonneg hn_pos.le] at hln
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hn_pos.le]
  calc (multisetMaxBlock (a n) : ℝ) ≤ Real.sqrt ((n : ℝ) * multisetFixedMean (a n)) := hθ_le
    _ ≤ Real.sqrt ((n : ℝ) * (c ^ 2 * (n : ℝ))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hln hn_pos.le)
    _ = c * (n : ℝ) := by rw [show (n : ℝ) * (c ^ 2 * (n : ℝ)) = (c * (n : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hc.le hn_pos.le)]

/-- Lemma `\ref{simlam}`: under $(\ref{assump})$, if $\lambda = o(n)$ then
$\sigma^2 \sim \lambda$. -/
theorem variance_fixedPointCount_isEquivalent_mean {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hlam : (fun n ↦ multisetFixedMean (a n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n ↦ Var[fun w : MultisetPerm (a n) ↦ (w.fixedPointCount : ℝ);
        multisetUniformMeasure (a n)]) ~[Filter.atTop] (fun n ↦ multisetFixedMean (a n)) := by
  have hθ := multisetMaxBlock_isLittleO_of_mean_isLittleO hsum hlam
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]; intro c hc
  rw [Asymptotics.isLittleO_iff] at hθ
  filter_upwards [hsum, Filter.eventually_ge_atTop 2, hθ (half_pos hc)] with n hsn hn2 hθn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hn_pos.le] at hθn
  have hbound := abs_multisetFixedVar_sub_mean_le (by omega : 1 < ∑ i : Fin (k n), a n i)
  rw [show (∑ i : Fin (k n), (a n i : ℝ)) = (n : ℝ) from by exact_mod_cast hsn] at hbound
  rw [Pi.sub_apply, variance_fixedPointCount, Real.norm_eq_abs,
    Real.norm_of_nonneg (multisetFixedMean_nonneg _)]
  exact hbound.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hn_pos).mpr hθn) two_pos.le) (multisetFixedMean_nonneg _)).trans_eq (by ring))

/-- Section 2 remark (lines 490–494): if $\lambda = O(1)$, then $\theta = O(n^{1/2})$. -/
theorem multisetMaxBlock_isBigO_sqrt_of_mean_isBigO {k : ℕ → ℕ} {a : ∀ n, Fin (k n) → ℕ}
    (hsum : ∀ᶠ n in Filter.atTop, ∑ i : Fin (k n), a n i = n)
    (hlam : (fun n ↦ multisetFixedMean (a n)) =O[Filter.atTop] (1 : ℕ → ℝ)) :
    (fun n ↦ (multisetMaxBlock (a n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := hlam.exists_pos; rw [Asymptotics.isBigOWith_iff] at hC
  refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt C, ?_⟩
  filter_upwards [hsum, hC, Filter.eventually_ge_atTop 1] with n hsn hln hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hθ_le := multisetMaxBlock_le_sqrt_sum_mul_mean (a n)
  rw [show (∑ i : Fin (k n), (a n i : ℝ)) = (n : ℝ) from by exact_mod_cast hsn] at hθ_le
  rw [Pi.one_apply, Real.norm_of_nonneg (multisetFixedMean_nonneg _), norm_one, mul_one] at hln
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), ← Real.sqrt_eq_rpow]
  exact hθ_le.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hln hn_pos.le)).trans_eq
    (by rw [mul_comm (n : ℝ) C, Real.sqrt_mul hCpos.le]))

end MaxBlockAndAsymptotics

end Papers.arxiv_2608_00710

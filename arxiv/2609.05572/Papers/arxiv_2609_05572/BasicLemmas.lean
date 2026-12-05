module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05572.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Foundational Lemmas for Sigmoid Belief Networks and Probability Sharing

This module proves the foundational positivity, inner-product, enumeration, and union-bound
lemmas for `Papers.arxiv_2609_05572.Defs`, supporting the formalization of Gleb Smirnov's paper
*Deep belief networks are exact* (`arXiv:2609.05572v1`):

- Spin inner-product identities and bounds (`spinDot_self`, `spinDot_le_sub_two_of_ne`) and
  enumeration injectivity/surjectivity (`xZero_ne_xTarget`, `xTarget_injective`,
  `exists_xTarget_of_ne_xZero`).
- Positivity, normalization, and union bounds for Bernoulli factors and product Bernoulli
  distributions (`bernoulliFactor_pos`, `bernoulliFactor_nonneg`, `bernoulliFactor_le_one`,
  `sum_bernoulliFactor`, `bernoulliVecWeight_pos`, `bernoulliVecWeight_nonneg`,
  `sum_bernoulliVecWeight`, `isProbDist_bernoulliVecWeight`, `bernoulliVec_pos`,
  `sigmoid_neg_le_exp_neg`, `bernoulliVec_ne_prob_le`).
- Width characterization and strict positivity of layer and visible-layer distributions of a
  sigmoid belief network (`SigmoidBeliefNetwork.maxWidth_le_iff`,
  `SigmoidBeliefNetwork.stepKernel_pos`, `SigmoidBeliefNetwork.layerDistFromTop_pos`,
  `SigmoidBeliefNetwork.visibleDist_pos`).

## Main declarations

- `Papers.arxiv_2609_05572.spinDot_self`, `Papers.arxiv_2609_05572.spinDot_le_sub_two_of_ne`:
  inner product identities on `{-1, 1}^d`.
- `Papers.arxiv_2609_05572.bernoulliVec_ne_prob_le`: union bound on the mismatch probability of a
  product Bernoulli vector whose coordinate logits align with a target configuration.
- `Papers.arxiv_2609_05572.SigmoidBeliefNetwork.visibleDist_pos`: strict positivity of the
  visible distribution of any finite-parameter sigmoid belief network.

## Verification and axioms

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Source file: `main.tex` (`arXiv:2609.05572v1`):
- Section 1 (, lines 110–172): `SigmoidBeliefNetwork.maxWidth_le_iff`,
  `SigmoidBeliefNetwork.stepKernel_pos`, `SigmoidBeliefNetwork.layerDistFromTop_pos`,
  `SigmoidBeliefNetwork.visibleDist_pos`.
- Section 2 (, lines 201–458): `spinDot_self`, `spinDot_le_sub_two_of_ne`,
  `xZero_ne_xTarget`, `xTarget_injective`, `exists_xTarget_of_ne_xZero`,
  `sigmoid_neg_le_exp_neg`, `bernoulliVec_ne_prob_le`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_05572

/-! ### Spin inner products and binary configuration enumeration -/

section BinaryConfigs

/-- Self inner product of a spin configuration in $\{-1, 1\}^d$ equals $d$. -/
@[simp]
lemma spinDot_self {d : ℕ} (x : Fin d → Bool) :
    spinDot x x = d := by
  rw [spinDot_def]
  simp only [spinVec_apply, ProbabilityTheory.spinVal_mul_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Distinct binary configurations in $\{-1, 1\}^d$ have inner product at most $d - 2$. -/
lemma spinDot_le_sub_two_of_ne {d : ℕ} {x y : Fin d → Bool} (hxy : x ≠ y) :
    spinDot x y ≤ (d : ℝ) - 2 := by
  have hex : ∃ j : Fin d, x j ≠ y j := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : ∀ j : Fin d, spinVec x j * spinVec y j ≤ 1 := by
    intro j
    cases hx : x j <;> cases hy : y j <;> simp [hx, hy]
  have hj₀_val : spinVec x j₀ * spinVec y j₀ = -1 := by
    cases hx : x j₀ <;> cases hy : y j₀ <;> simp_all
  have hsum : ∑ j : Fin d, spinVec x j * spinVec y j ≤
      (∑ j ∈ Finset.univ.erase j₀, (1 : ℝ)) + (-1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), add_comm, hj₀_val]
    gcongr with j _
    exact hterm j
  have herase : ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    cases d with
    | zero => exact Fin.elim0 j₀
    | succ m => simp
  linarith [spinDot_def x y]

/-- The base configuration $x_0$ differs from every target configuration $x_{i+1}$. -/
lemma xZero_ne_xTarget (n : ℕ) (i : Fin (2 ^ n - 1)) :
    xZero n ≠ xTarget n i := by
  intro h
  have hinj := (enumConfig n).injective h
  have hval := congrArg Fin.val hinj
  simp at hval

/-- Distinct indices in $\mathrm{Fin}(2^n - 1)$ index distinct target configurations. -/
lemma xTarget_injective (n : ℕ) :
    Function.Injective (xTarget n) := by
  intro i j h
  have hinj := (enumConfig n).injective h
  have hval := congrArg Fin.val hinj
  exact Fin.ext (by simp at hval; omega)

/-- Any configuration other than $x_0$ equals `xTarget n i` for a unique $i$. -/
lemma exists_xTarget_of_ne_xZero {n : ℕ} {x : Fin n → Bool} (hx : x ≠ xZero n) :
    ∃ i : Fin (2 ^ n - 1), xTarget n i = x := by
  let k := (enumConfig n).symm x
  have hk0 : k.1 ≠ 0 := by
    intro h0
    have hk_eq : k = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext h0
    exact hx (((enumConfig n).apply_symm_apply x).symm.trans (congrArg (enumConfig n) hk_eq))
  have hlt : k.1 - 1 < 2 ^ n - 1 := by
    have hklt : k.1 < 2 ^ n := k.2
    omega
  refine ⟨⟨k.1 - 1, hlt⟩, ?_⟩
  have hfin : (⟨k.1 - 1 + 1, by
      have hklt : k.1 < 2 ^ n := k.2
      omega⟩ : Fin (2 ^ n)) = k :=
    Fin.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0))
  exact (congrArg (enumConfig n) hfin).trans ((enumConfig n).apply_symm_apply x)

end BinaryConfigs

/-! ### Bernoulli factors, product weights, and union bounds -/

section BernoulliAndUnionBounds

/-- `bernoulliFactor` is strictly positive for every finite logit `u`. -/
lemma bernoulliFactor_pos (u : ℝ) (b : Bool) : 0 < bernoulliFactor u b := by
  cases b with
  | true => exact Real.sigmoid_pos u
  | false => exact sub_pos.mpr (Real.sigmoid_lt_one u)

/-- `bernoulliFactor` is nonnegative. -/
lemma bernoulliFactor_nonneg (u : ℝ) (b : Bool) : 0 ≤ bernoulliFactor u b :=
  (bernoulliFactor_pos u b).le

/-- `bernoulliFactor` is at most $1$. -/
lemma bernoulliFactor_le_one (u : ℝ) (b : Bool) : bernoulliFactor u b ≤ 1 := by
  cases b with
  | true => exact Real.sigmoid_le_one u
  | false =>
    rw [bernoulliFactor_false]
    linarith [Real.sigmoid_nonneg u]

/-- Sum of `bernoulliFactor` over `Bool` equals $1$. -/
lemma sum_bernoulliFactor (u : ℝ) : ∑ b : Bool, bernoulliFactor u b = 1 := by
  simp

/-- `bernoulliVecWeight` is strictly positive for every finite logit vector `u`. -/
lemma bernoulliVecWeight_pos {m : ℕ} (u : Fin m → ℝ) (v : Fin m → Bool) :
    0 < bernoulliVecWeight u v :=
  Finset.prod_pos fun j _ ↦ bernoulliFactor_pos (u j) (v j)

/-- `bernoulliVecWeight` is nonnegative. -/
lemma bernoulliVecWeight_nonneg {m : ℕ} (u : Fin m → ℝ) (v : Fin m → Bool) :
    0 ≤ bernoulliVecWeight u v :=
  (bernoulliVecWeight_pos u v).le

/-- Sum of `bernoulliVecWeight u v` over all `v : Fin m → Bool` equals $1$. -/
lemma sum_bernoulliVecWeight {m : ℕ} (u : Fin m → ℝ) :
    ∑ v : Fin m → Bool, bernoulliVecWeight u v = 1 := by
  simp_rw [bernoulliVecWeight_def]
  rw [← Fintype.prod_sum]
  simp

/-- `bernoulliVecWeight u` defines a valid finite probability distribution. -/
lemma isProbDist_bernoulliVecWeight {m : ℕ} (u : Fin m → ℝ) :
    ProbabilityTheory.IsProbDist (bernoulliVecWeight u) :=
  ⟨bernoulliVecWeight_nonneg u, sum_bernoulliVecWeight u⟩

/-- Every configuration has strictly positive probability under `bernoulliVec`. -/
lemma bernoulliVec_pos {m : ℕ} (u : Fin m → ℝ) (v : Fin m → Bool) :
    0 < bernoulliVec u v := by
  rw [bernoulliVec_apply]
  exact ENNReal.ofReal_pos.mpr (bernoulliVecWeight_pos u v)

/-- Exponential upper bound $\sigma(-w) = (1 + e^w)^{-1} \le e^{-w}$. -/
lemma sigmoid_neg_le_exp_neg (w : ℝ) :
    Real.sigmoid (-w) ≤ Real.exp (-w) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos w) (by linarith)

private lemma bernoulliFactor_eq_sigmoid_spinVal (u : ℝ) (b : Bool) :
    bernoulliFactor u b = Real.sigmoid (ProbabilityTheory.spinVal b * u) := by
  cases b <;> simp [Real.sigmoid_neg]

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j ≤ 1) :
    1 - ∏ j ∈ s, a j ≤ ∑ j ∈ s, (1 - a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj)
    have hprod_le_aux : ∀ (t : Finset ι), (∀ j ∈ t, 0 ≤ a j) → (∀ j ∈ t, a j ≤ 1) →
        ∏ j ∈ t, a j ≤ 1 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert y t hy iht =>
        intro ht0' ht1'
        rw [Finset.prod_insert hy]
        have hy1 : a y ≤ 1 := ht1' y (Finset.mem_insert_self y t)
        have ht0 : 0 ≤ ∏ j ∈ t, a j :=
          Finset.prod_nonneg fun j hj ↦ ht0' j (Finset.mem_insert_of_mem hj)
        have ht1 : ∏ j ∈ t, a j ≤ 1 :=
          iht (fun j hj ↦ ht0' j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ ht1' j (Finset.mem_insert_of_mem hj))
        nlinarith
    have hprod_le : ∏ j ∈ s, a j ≤ 1 := hprod_le_aux s hs0 hs1
    have hih := ih hs0 hs1
    nlinarith

/-- Union bound on the probability that `bernoulliVec u` differs from `y`, when every coordinate
logit satisfies $1 - \sigma(y_j u_j) \le \varepsilon$. -/
lemma bernoulliVec_ne_prob_le {d : ℕ} (u : Fin d → ℝ) (y : Fin d → Bool) {ε : ℝ}
    (hcoord : ∀ j : Fin d, 1 - Real.sigmoid (spinVec y j * u j) ≤ ε) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin d → Bool ↦ v ≠ y), (bernoulliVec u v).toReal ≤
      (d : ℝ) * ε := by
  have hsum_all : ∑ v : Fin d → Bool, (bernoulliVec u v).toReal = 1 :=
    PMF.sum_toReal_eq_one (bernoulliVec u)
  have herase :
      ∑ v ∈ Finset.univ.filter (fun v : Fin d → Bool ↦ v ≠ y), (bernoulliVec u v).toReal =
        1 - (bernoulliVec u y).toReal := by
    have hfilter : Finset.univ.filter (fun v : Fin d → Bool ↦ v ≠ y) = Finset.univ.erase y := by
      ext v
      simp
    rw [hfilter]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)] at hsum_all
    linarith
  rw [herase, toReal_bernoulliVec_apply, bernoulliVecWeight_def]
  have hprod : 1 - ∏ j : Fin d, bernoulliFactor (u j) (y j) ≤
      ∑ j : Fin d, (1 - bernoulliFactor (u j) (y j)) :=
    one_sub_prod_le_sum Finset.univ (fun j ↦ bernoulliFactor (u j) (y j))
      (fun j _ ↦ bernoulliFactor_nonneg (u j) (y j))
      (fun j _ ↦ bernoulliFactor_le_one (u j) (y j))
  have hcoord' : ∀ j : Fin d, 1 - bernoulliFactor (u j) (y j) ≤ ε := by
    intro j
    rw [bernoulliFactor_eq_sigmoid_spinVal]
    exact hcoord j
  calc 1 - ∏ j : Fin d, bernoulliFactor (u j) (y j)
      ≤ ∑ j : Fin d, (1 - bernoulliFactor (u j) (y j)) := hprod
    _ ≤ ∑ _j : Fin d, ε := Finset.sum_le_sum fun j _ ↦ hcoord' j
    _ = (d : ℝ) * ε := by simp

end BernoulliAndUnionBounds

/-! ### Sigmoid belief network width and positivity -/

namespace SigmoidBeliefNetwork

/-- `net.maxWidth ≤ w` holds if and only if every layer dimension `net.dims k ≤ w`. -/
lemma maxWidth_le_iff {n : ℕ} (net : SigmoidBeliefNetwork n) (w : ℕ) :
    net.maxWidth ≤ w ↔ ∀ k : Fin (net.numSteps + 1), net.dims k ≤ w := by
  rw [maxWidth_def]
  simp

/-- Every configuration has strictly positive transition probability under `stepKernel`. -/
lemma stepKernel_pos {n : ℕ} (net : SigmoidBeliefNetwork n) (k : Fin net.numSteps)
    (v : Fin (net.dims k.succ) → Bool) (u : Fin (net.dims k.castSucc) → Bool) :
    0 < net.stepKernel k v u :=
  bernoulliVec_pos _ _

/-- Every configuration at layer `N - m` has strictly positive probability under
`layerDistFromTop`. -/
lemma layerDistFromTop_pos {n : ℕ} (net : SigmoidBeliefNetwork n) :
    ∀ (m : ℕ) (hm : m ≤ net.numSteps) (v : Fin (net.dims (net.layerIdxFromTop m hm)) → Bool),
      0 < net.layerDistFromTop m hm v
  | 0, hm, v => by
    rw [layerDistFromTop_zero, PMF.map_apply,
      tsum_eq_sum fun z hz ↦ absurd (Finset.mem_univ z) hz]
    let hidx : net.layerIdxFromTop 0 (Nat.zero_le _) = Fin.last net.numSteps :=
      Fin.ext (Nat.sub_zero net.numSteps)
    let u : Fin (net.dims (Fin.last net.numSteps)) → Bool :=
      fun j ↦ v (Fin.cast (congrArg net.dims hidx.symm) j)
    have hvu : v = fun j ↦ u (Fin.cast (congrArg net.dims hidx) j) := by
      ext j
      simp [u]
    refine lt_of_lt_of_le (bernoulliVec_pos net.topBias u) ?_
    simpa [hvu] using Finset.single_le_sum (f := fun w ↦
      if v = fun j ↦ w (Fin.cast (congrArg net.dims hidx) j)
      then bernoulliVec net.topBias w else 0) (fun _ _ ↦ bot_le) (Finset.mem_univ u)
  | m + 1, hm, v => by
    rw [layerDistFromTop_succ, PMF.map_apply,
      tsum_eq_sum fun z hz ↦ absurd (Finset.mem_univ z) hz]
    let k : Fin net.numSteps := ⟨net.numSteps - (m + 1), by omega⟩
    have hsucc : k.succ = net.layerIdxFromTop m (Nat.le_of_succ_le hm) := by
      rw [layerIdxFromTop_def]
      exact Fin.ext (by dsimp [k]; omega)
    have hcast : k.castSucc = net.layerIdxFromTop (m + 1) hm := by
      rw [layerIdxFromTop_def]
      exact Fin.ext (by dsimp [k])
    let w : Fin (net.dims k.castSucc) → Bool :=
      fun j ↦ v (Fin.cast (congrArg net.dims hcast) j)
    have hvw : v = fun j ↦ w (Fin.cast (congrArg net.dims hcast.symm) j) := by
      ext j
      simp [w]
    let u₀ : Fin (net.dims (net.layerIdxFromTop m (Nat.le_of_succ_le hm))) → Bool :=
      fun _ ↦ false
    have hbind_pos :
        0 < ((net.layerDistFromTop m (Nat.le_of_succ_le hm)).bind
          (fun u ↦ net.stepKernel k (fun j ↦ u (Fin.cast (congrArg net.dims hsucc) j)))) w := by
      rw [PMF.bind_apply]
      have hterm :
          0 < net.layerDistFromTop m (Nat.le_of_succ_le hm) u₀ *
            net.stepKernel k (fun j ↦ u₀ (Fin.cast (congrArg net.dims hsucc) j)) w :=
        ENNReal.mul_pos
          (layerDistFromTop_pos net m (Nat.le_of_succ_le hm) u₀).ne'
          (net.stepKernel_pos k _ w).ne'
      exact lt_of_lt_of_le hterm (le_tsum (fun u ↦
        net.layerDistFromTop m (Nat.le_of_succ_le hm) u *
          net.stepKernel k (fun j ↦ u (Fin.cast (congrArg net.dims hsucc) j)) w) u₀)
    refine lt_of_lt_of_le hbind_pos ?_
    dsimp only [k]
    convert Finset.single_le_sum (f := fun z ↦
      if v = fun j ↦ z (Fin.cast (congrArg net.dims hcast.symm) j)
      then ((net.layerDistFromTop m (Nat.le_of_succ_le hm)).bind
        (fun u ↦ net.stepKernel ⟨net.numSteps - (m + 1), _⟩
          (fun j ↦ u (Fin.cast (congrArg net.dims hsucc) j)))) z
      else 0) (fun _ _ ↦ bot_le) (Finset.mem_univ w) using 1
    · simp [hvw]
    · exact Finset.sum_congr rfl fun _ _ ↦ by congr 1

/-- Every visible-layer configuration has strictly positive probability under any finite-parameter
sigmoid belief network. -/
lemma visibleDist_pos {n : ℕ} (net : SigmoidBeliefNetwork n) (x : Fin n → Bool) :
    0 < net.visibleDist x := by
  rw [visibleDist_def, PMF.map_apply,
    tsum_eq_sum fun z hz ↦ absurd (Finset.mem_univ z) hz]
  have hzero : net.layerIdxFromTop net.numSteps (le_refl _) = 0 :=
    Fin.ext (Nat.sub_self net.numSteps)
  let v : Fin (net.dims (net.layerIdxFromTop net.numSteps (le_refl _))) → Bool :=
    fun j ↦ x (Fin.cast (congrArg net.dims hzero |>.trans net.dims_zero) j)
  have hxv :
      x = fun j ↦ v (Fin.cast (net.dims_zero.symm.trans (congrArg net.dims hzero.symm)) j) := by
    ext j
    simp [v]
  refine lt_of_lt_of_le (net.layerDistFromTop_pos net.numSteps (le_refl _) v) ?_
  simpa [hxv] using Finset.single_le_sum (f := fun w ↦
    if x = fun j ↦ w (Fin.cast (net.dims_zero.symm.trans (congrArg net.dims hzero.symm)) j)
    then net.layerDistFromTop net.numSteps (le_refl _) w else 0)
    (fun _ _ ↦ bot_le) (Finset.mem_univ v)

end SigmoidBeliefNetwork

end Papers.arxiv_2609_05572

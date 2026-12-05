module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.BiasedFriedgut
public import Papers.arxiv_2604_22742.CubeShapley
public import Papers.arxiv_2604_22742.RichTwoToOne
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ordered Boolean PCSPs: Hardness via Cube Influence Preservation (Section 5.1 & Appendix C)

This module formalizes Appendix C (`appendix/s.ordered.tex`) and the hardness half of Section 5.1
(`monotonicity/s.ordered.tex`) of arXiv:2604.22742:

* `junta_coordinate_influential_in_interval` (**Claim 5.1** / **Appendix C `claim:a2`**)
* `ordered_hardness_from_cube_influence_preservation` (**Theorem 5.3**): absence of sharp
  thresholds for an ordered minion implies the random 2-to-1 hardness condition
-/

public section

open scoped BigOperators
open MeasureTheory Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Appendix C (`claim:a2`): Junta Coordinate Remains Influential Across `(L, R)` -/

/-- Dual Boolean function `f_dual(x) = !f(!x)`, preserving monotonicity and swapping `p ↔ 1 - p`. -/
private def dualBoolFun {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  !f (fun i => !x i)

private theorem dualBoolFun_monotone {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    Monotone (dualBoolFun f) := by
  intro x y hxy
  have hrev : (fun i => !y i) ≤ (fun i => !x i) := fun i => by
    have := hxy i; cases hx : x i <;> cases hy : y i <;> simp_all
  have hfle := hf hrev
  simp only [dualBoolFun]
  cases h1 : f (fun i => !x i) <;> cases h2 : f (fun i => !y i) <;> simp_all

private theorem bernoulliAverage_dualBoolFun {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    bernoulliAverage (1 - p) (boolReal (dualBoolFun f)) = 1 - bernoulliAverage p (boolReal f) := by
  let neg : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x i => !x i, fun x i => !x i, fun x => by ext i; simp, fun x => by ext i; simp⟩
  have hbw (x : Fin n → Bool) : bernoulliWeight (1 - p) (neg x) = bernoulliWeight p x := by
    simp only [bernoulliWeight, neg]
    exact Finset.prod_congr rfl fun i _ => by cases hxi : x i <;> simp [hxi]
  have hval (x : Fin n → Bool) : boolReal (dualBoolFun f) (neg x) = 1 - boolReal f x := by
    simp only [dualBoolFun, neg, boolReal_eq_bitVal]
    cases hfx : f x <;> simp [hfx, bitVal]
  simp only [bernoulliAverage]
  rw [← neg.sum_comp]
  simp_rw [hbw, hval, mul_sub, mul_one, Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n → Bool, bernoulliWeight p x = 1 := by
    simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
  rw [h1]

private theorem biasedInfluence_dualBoolFun {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool)
    (i : Fin n) :
    biasedInfluence (1 - p) (boolReal (dualBoolFun f)) i = biasedInfluence p (boolReal f) i := by
  rw [biasedInfluence_eq_update, biasedInfluence_eq_update]
  let neg : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x j => !x j, fun x j => !x j, fun x => by ext j; simp, fun x => by ext j; simp⟩
  have hbw (x : Fin n → Bool) : bernoulliWeight (1 - p) (neg x) = bernoulliWeight p x := by
    simp only [bernoulliWeight, neg]
    exact Finset.prod_congr rfl fun j _ => by cases hxj : x j <;> simp [hxj]
  simp only [bernoulliAverage]
  rw [← neg.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hbw x]
  congr 1
  have hu1 : (fun j => !(Function.update (neg x) i true j)) = Function.update x i false := by
    ext j; by_cases hj : j = i <;> simp [hj, neg]
  have hu0 : (fun j => !(Function.update (neg x) i false j)) = Function.update x i true := by
    ext j; by_cases hj : j = i <;> simp [hj, neg]
  simp only [dualBoolFun, hu1, hu0, boolReal_eq_bitVal]
  cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> norm_num [bitVal]

private theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ∑ b ∈ s.biUnion t, w b ≤ ∑ a ∈ s, ∑ b ∈ t a, w b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, w b := Finset.sum_nonneg fun b _ => hw b
    linarith

/-- One-sided case `q ≥ p` of **Claim 5.1** / **Appendix C `claim:a2`**
(`appendix/s.ordered.tex:7-53`). -/
private theorem junta_coordinate_influential_ge {n M : ℕ} {ε p q L R : ℝ}
    (hε0 : 0 < ε) (hL_ge : ε / 2 ≤ L) (hLp : L ≤ p) (hpq : p ≤ q) (hqR : q ≤ R)
    (hR_le : R ≤ 1 - ε / 2) {f h : (Fin n → Bool) → Bool}
    (hf : Monotone f) (hEL : ε ≤ bernoulliAverage L (boolReal f))
    (hER : bernoulliAverage R (boolReal f) ≤ 1 - ε)
    {J : Finset (Fin n)} (hJ_card : J.card ≤ M) (hM_pos : 0 < M)
    (hh_junta : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → h x = h y)
    (hclose : bernoulliAverage p (fun x => if f x ≠ h x then (1 : ℝ) else 0) ≤ ε ^ 2 / 4) :
    ∃ j ∈ J, (M : ℝ)⁻¹ * (ε / 2) ^ (M + 1) ≤ biasedInfluence q (boolReal f) j := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hp1 : p < 1 := by linarith
  have hε_le1 : ε ≤ 1 := by linarith
  have hmono_avg : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 →
      ∀ g : (Fin n → Bool) → Bool, Monotone g →
        bernoulliAverage r₁ (boolReal g) ≤ bernoulliAverage r₂ (boolReal g) := by
    intro r₁ r₂ hr1 h12 hr2 g hg
    by_cases hconst : ∃ x y, g x ≠ g y
    · exact (strictMonoOn_bernoulliAverage_bitVal_of_monotone hg hconst).monotoneOn
        ⟨hr1, h12.trans hr2⟩ ⟨hr1.trans h12, hr2⟩ h12
    · push Not at hconst
      have heq (x : Fin n → Bool) : boolReal g x = boolReal g (fun _ => false) := by
        rw [boolReal_eq_bitVal, boolReal_eq_bitVal, hconst x (fun _ => false)]
      simp only [bernoulliAverage]
      simp_rw [heq, ← Finset.sum_mul]
      have hs1 : ∑ x : Fin n → Bool, bernoulliWeight r₁ x = 1 := by
        simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => r₁)
      have hs2 : ∑ x : Fin n → Bool, bernoulliWeight r₂ x = 1 := by
        simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => r₂)
      rw [hs1, hs2]
  -- Define `fJ(x) = f(x ∪ J)` (`x` with all coordinates in `J` set to `true`).
  let setJ (x : Fin n → Bool) : Fin n → Bool := fun i => if i ∈ J then true else x i
  have hfJ_mono : Monotone (fun x => f (setJ x)) := fun x y hxy =>
    hf (fun i => by simp only [setJ]; split_ifs <;> [exact le_rfl; exact hxy i])
  -- Step 1: `Pr_{x ~ μ_p}[f(x ∪ J) = 0] ≤ ε / 2`.
  have hfJ_prob_p : bernoulliAverage p (fun x => if f (setJ x) = false then (1 : ℝ) else 0) ≤
      ε / 2 := by
    -- Independence of `f(setJ x)` (depends on `Jᶜ`) and `h(x)` (depends on `J`) under `μ_p`.
    have hindep :
        bernoulliAverage p (fun x =>
          (if f (setJ x) = false then (1 : ℝ) else 0) * (if h x = true then (1 : ℝ) else 0)) =
        bernoulliAverage p (fun x => if f (setJ x) = false then (1 : ℝ) else 0) *
          bernoulliAverage p (fun x => if h x = true then (1 : ℝ) else 0) := by
      -- Factor `Fin n → Bool ≃ (J → Bool) × (Jᶜ → Bool)`.
      let e : (Fin n → Bool) ≃ (J → Bool) × ((Jᶜ : Finset (Fin n)) → Bool) :=
        { toFun := fun x => (fun i => x i.1, fun i => x i.1)
          invFun := fun z i => if hi : i ∈ J then z.1 ⟨i, hi⟩ else z.2 ⟨i, Finset.mem_compl.2 hi⟩
          left_inv := fun x => funext fun i => by by_cases hi : i ∈ J <;> simp [hi]
          right_inv := fun ⟨u, v⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
            (funext fun ⟨i, hi⟩ => by simp [Finset.mem_compl.1 hi]) }
      let wJ (u : J → Bool) : ℝ := ∏ i : J, if u i = true then p else 1 - p
      let wJc (v : (Jᶜ : Finset (Fin n)) → Bool) : ℝ :=
        ∏ i : (Jᶜ : Finset (Fin n)), if v i = true then p else 1 - p
      have hbw (z : (J → Bool) × ((Jᶜ : Finset (Fin n)) → Bool)) :
          bernoulliWeight p (e.symm z) = wJ z.1 * wJc z.2 := by
        simp only [bernoulliWeight, wJ, wJc]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
        congr 1
        · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.1 hi).2⟩ : J))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)
            (fun i hi => by simp [e, (Finset.mem_filter.1 hi).2])
        · refine Finset.prod_bij
            (fun i hi => (⟨i, Finset.mem_compl.2 (Finset.mem_filter.1 hi).2⟩ :
              (Jᶜ : Finset (Fin n))))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_compl.1 hi⟩,
              rfl⟩)
            (fun i hi => by simp [e, (Finset.mem_filter.1 hi).2])
      have hsumJ : ∑ u : J → Bool, wJ u = 1 := by
        simpa [prodWeight_eq_prod, wJ] using sum_prodWeight (ι := J) (fun _ => p)
      have hsumJc : ∑ v : (Jᶜ : Finset (Fin n)) → Bool, wJc v = 1 := by
        simpa [prodWeight_eq_prod, wJc] using sum_prodWeight (ι :=
          (Jᶜ : Finset (Fin n))) (fun _ => p)
      let A : ((Jᶜ : Finset (Fin n)) → Bool) → ℝ := fun v =>
        if f (setJ (e.symm (fun _ => false, v))) = false then 1 else 0
      let B : (J → Bool) → ℝ := fun u =>
        if h (e.symm (u, fun _ => false)) = true then 1 else 0
      have hA_eq (u : J → Bool) (v : (Jᶜ : Finset (Fin n)) → Bool) :
          (if f (setJ (e.symm (u, v))) = false then (1 : ℝ) else 0) = A v := by
        have hset : setJ (e.symm (u, v)) = setJ (e.symm (fun _ => false, v)) := funext fun i => by
          by_cases hi : i ∈ J <;> simp [setJ, e, hi]
        simp [A, hset]
      have hB_eq (u : J → Bool) (v : (Jᶜ : Finset (Fin n)) → Bool) :
          (if h (e.symm (u, v)) = true then (1 : ℝ) else 0) = B u := by
        have hheq : h (e.symm (u, v)) = h (e.symm (u, fun _ => false)) :=
          hh_junta _ _ fun i hi => by simp [e, hi]
        simp [B, hheq]
      have h1 : bernoulliAverage p (fun x =>
            (if f (setJ x) = false then (1 : ℝ) else 0) * (if h x = true then (1 : ℝ) else 0)) =
          (∑ v, wJc v * A v) * (∑ u, wJ u * B u) := by
        simp only [bernoulliAverage]
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        simp_rw [hbw, hA_eq, hB_eq]
        rw [Finset.sum_mul]
        calc ∑ u, ∑ v, wJ u * wJc v * (A v * B u)
            = ∑ v, ∑ u, wJ u * wJc v * (A v * B u) := Finset.sum_comm
          _ = ∑ v, (wJc v * A v) * ∑ u, wJ u * B u := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      have h2 : bernoulliAverage p (fun x => if f (setJ x) = false then (1 : ℝ) else 0) =
          ∑ v, wJc v * A v := by
        simp only [bernoulliAverage]
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        simp_rw [hbw, hA_eq]
        rw [Finset.sum_comm]
        calc ∑ v, ∑ u, wJ u * wJc v * A v
            = ∑ v, (∑ u, wJ u) * (wJc v * A v) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
          _ = ∑ v, wJc v * A v := by simp_rw [hsumJ, one_mul]
      have h3 : bernoulliAverage p (fun x => if h x = true then (1 : ℝ) else 0) =
          ∑ u, wJ u * B u := by
        simp only [bernoulliAverage]
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        simp_rw [hbw, hB_eq]
        calc ∑ u, ∑ v, wJ u * wJc v * B u
            = ∑ u, (∑ v, wJc v) * (wJ u * B u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ u, wJ u * B u := by simp_rw [hsumJc, one_mul]
      rw [h1, h2, h3]
    have hle_close :
        bernoulliAverage p (fun x =>
          (if f (setJ x) = false then (1 : ℝ) else 0) * (if h x = true then (1 : ℝ) else 0)) ≤
        ε ^ 2 / 4 := by
      refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
        (bernoulliWeight_nonneg hp0.le hp1.le x)).trans hclose
      by_cases h1 : f (setJ x) = false
      · by_cases h2 : h x = true
        · have hfx : f x = false := by
            have hle : f x ≤ f (setJ x) := hf (fun i => by simp only [setJ]; split_ifs <;> simp)
            rw [h1] at hle; exact Bool.eq_false_of_le_false hle
          simp [h1, h2, hfx]
        · have h0 : (if f (setJ x) = false then (1 : ℝ) else 0) *
              (if h x = true then 1 else 0) = 0 := by simp [h2]
          rw [h0]; split_ifs <;> norm_num
      · have h0 : (if f (setJ x) = false then (1 : ℝ) else 0) *
            (if h x = true then 1 else 0) = 0 := by simp [h1]
        rw [h0]; split_ifs <;> norm_num
    have hEh_ge : ε / 2 ≤ bernoulliAverage p (fun x => if h x = true then (1 : ℝ) else 0) := by
      have hEp : ε ≤ bernoulliAverage p (boolReal f) :=
        hEL.trans (hmono_avg (by linarith) hLp hp1.le f hf)
      have hdiff : bernoulliAverage p (boolReal f) -
          bernoulliAverage p (fun x => if h x = true then (1 : ℝ) else 0) ≤ ε ^ 2 / 4 := by
        refine (le_trans ?_ hclose)
        simp only [bernoulliAverage, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
          (bernoulliWeight_nonneg hp0.le hp1.le x)
        simp only [boolReal_eq_bitVal, bitVal]
        cases f x <;> cases h x <;> norm_num
      nlinarith
    rw [hindep] at hle_close
    have hnn : 0 ≤ bernoulliAverage p (fun x => if f (setJ x) = false then (1 : ℝ) else 0) := by
      simp only [bernoulliAverage]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
        (by split_ifs <;> norm_num)
    nlinarith
  -- Step 2: Under `μ_q` (`q ≥ p`), `Pr[f(x ∪ J) = 0] ≤ ε / 2` and `Pr[f(x) = 0] ≥ ε`,
  -- so `F := {x | f(x) = 0 ∧ f(x ∪ J) = 1}` has `μ_q(F) ≥ ε / 2`.
  have hfJ_prob_q : bernoulliAverage q (fun x => if f (setJ x) = false then (1 : ℝ) else 0) ≤
      ε / 2 := by
    have hrew (r : ℝ) :
        bernoulliAverage r (fun x => if f (setJ x) = false then (1 : ℝ) else 0) =
          1 - bernoulliAverage r (boolReal (fun x => f (setJ x))) := by
      simp only [bernoulliAverage]
      have h1 : ∑ x : Fin n → Bool, bernoulliWeight r x = 1 := by
        simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => r)
      conv_rhs => rw [← h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [boolReal_eq_bitVal, bitVal]
      rcases Bool.eq_false_or_eq_true (f (setJ x)) with h | h <;> simp [h]
    rw [hrew q]; rw [hrew p] at hfJ_prob_p
    have hmono := hmono_avg hp0.le hpq hq1.le _ hfJ_mono
    linarith
  let F : Finset (Fin n → Bool) := Finset.univ.filter fun x => f x = false ∧ f (setJ x) = true
  have hF_mass : ε / 2 ≤ ∑ x ∈ F, bernoulliWeight q x := by
    have hEq_le : bernoulliAverage q (boolReal f) ≤ 1 - ε :=
      (hmono_avg hq0.le hqR (by linarith) f hf).trans hER
    have hf0_ge : ε ≤ bernoulliAverage q (fun x => if f x = false then (1 : ℝ) else 0) := by
      have h1 : ∑ x : Fin n → Bool, bernoulliWeight q x = 1 := by
        simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => q)
      have heq : bernoulliAverage q (fun x => if f x = false then (1 : ℝ) else 0) =
          1 - bernoulliAverage q (boolReal f) := by
        simp only [bernoulliAverage]
        conv_rhs => rw [← h1]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by
          simp only [boolReal_eq_bitVal, bitVal]
          rcases Bool.eq_false_or_eq_true (f x) with h | h <;> simp [h]
      linarith
    have hunion : bernoulliAverage q (fun x => if f x = false then (1 : ℝ) else 0) ≤
        (∑ x ∈ F, bernoulliWeight q x) +
          bernoulliAverage q (fun x => if f (setJ x) = false then (1 : ℝ) else 0) := by
      have hFsum : ∑ x ∈ F, bernoulliWeight q x =
          ∑ x : Fin n → Bool, bernoulliWeight q x *
            (if f x = false ∧ f (setJ x) = true then (1 : ℝ) else 0) := by
        simp only [F, Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hFsum]; simp only [bernoulliAverage, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hq0.le hq1.le x)
      cases f x <;> cases f (setJ x) <;> simp
    linarith
  -- Step 3: Double counting from `F` to `S_j = {y | f(y) = 0 ∧ f(y[j := 1]) = 1}` (`j ∈ J`).
  -- Every `x ∈ F` has a witness `(j, y)` with `j ∈ J`, `x ≤ y ≤ setJ x`, `y j = false`, `y ∈ S_j`.
  let S_j (j : Fin n) : Finset (Fin n → Bool) :=
    Finset.univ.filter fun y => f y = false ∧ f (Function.update y j true) = true
  have hInf_ge_Sj (j : Fin n) :
      ∑ y ∈ S_j j, bernoulliWeight q y ≤ biasedInfluence q (boolReal f) j := by
    rw [biasedInfluence_eq_update]
    calc ∑ y ∈ S_j j, bernoulliWeight q y
        = ∑ y ∈ S_j j, bernoulliWeight q y *
            (boolReal f (Function.update y j true) -
              boolReal f (Function.update y j false)) ^ 2 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have ⟨hy0, hy1⟩ := (Finset.mem_filter.1 hy).2
          have hyj : y j = false := by
            by_contra h; have h1 : y j = true := Bool.eq_true_of_not_eq_false h
            have heq : Function.update y j true = y := by
              ext r; by_cases hr : r = j <;> simp [hr, h1]
            rw [heq, hy0] at hy1; exact Bool.false_ne_true hy1
          have hu0 : Function.update y j false = y := by
            ext r; by_cases hr : r = j <;> simp [hr, hyj]
          simp only [boolReal_eq_bitVal, hu0, hy0, hy1, bitVal]; norm_num
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun y =>
            mul_nonneg (bernoulliWeight_nonneg hq0.le hq1.le y) (sq_nonneg _)
  -- Every `x ∈ F` has `j ∈ J` and `y ∈ S_j j` agreeing with `x` outside `J` with `x ≤ y`.
  have hwit (x : Fin n → Bool) (hx : x ∈ F) :
      ∃ j ∈ J, ∃ y ∈ S_j j, (∀ i ∉ J, y i = x i) ∧ x ≤ y := by
    have ⟨hx0, hx1⟩ := (Finset.mem_filter.1 hx).2
    -- Flip coordinates in `J` one by one until `f` becomes `true`.
    have hind : ∀ (K : Finset (Fin n)), K ⊆ J →
        ∀ (u : Fin n → Bool), (∀ i ∉ J, u i = x i) → x ≤ u →
          f u = false → f (fun i => if i ∈ K then true else u i) = true →
          ∃ j ∈ K, ∃ y ∈ S_j j, (∀ i ∉ J, y i = x i) ∧ x ≤ y := by
      intro K
      induction K using Finset.induction_on with
      | empty =>
        intro _ u _ _ hu0 hu1
        simp only [Finset.notMem_empty, ↓reduceIte] at hu1
        rw [hu0] at hu1; exact absurd hu1 Bool.false_ne_true
      | insert a K ha ih =>
        intro hKJ u hu_out hxu hu0 hu1
        let u' : Fin n → Bool := Function.update u a true
        by_cases hfa : f u' = true
        · exact ⟨a, Finset.mem_insert_self a K, u,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hu0, hfa⟩, hu_out, hxu⟩
        · have hfa0 : f u' = false := Bool.eq_false_iff.2 hfa
          have haJ : a ∈ J := hKJ (Finset.mem_insert_self a K)
          have hu'_out : ∀ i ∉ J, u' i = x i := fun i hi => by
            have hne : i ≠ a := fun h => hi (h ▸ haJ)
            simp [u', hne, hu_out i hi]
          have hxu' : x ≤ u' := fun i => by
            by_cases hi : i = a
            · subst hi; simp [u']
            · simp [u', hi, hxu i]
          have hu'1 : f (fun i => if i ∈ K then true else u' i) = true := by
            have heq : (fun i => if i ∈ K then true else u' i) =
                (fun i => if i ∈ insert a K then true else u i) := funext fun i => by
              by_cases hia : i = a
              · subst hia; simp [u']
              · simp [u', hia]
            rwa [heq]
          obtain ⟨j, hjK, y, hyS, hy_out, hxy⟩ :=
            ih (Finset.Subset.trans (Finset.subset_insert a K) hKJ) u' hu'_out hxu' hfa0 hu'1
          exact ⟨j, Finset.mem_insert_of_mem hjK, y, hyS, hy_out, hxy⟩
    exact hind J (Finset.Subset.refl J) x (fun _ _ => rfl) le_rfl hx0 hx1
  -- For fixed `y`, summing `μ_q(x)` over `{x | x ≤ y ∧ ∀ i ∉ J, x i = y i}` gives
  -- `μ_q(y) * (1 / q)^{#{i ∈ J | y i = true}} ≤ μ_q(y) * (2 / ε)^M`!
  have hfiber_sum (y : Fin n → Bool) :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (∀ i ∉ J, x i = y i) ∧ x ≤ y),
          bernoulliWeight q x ≤ (2 / ε) ^ M * bernoulliWeight q y := by
    let Y1 : Finset (Fin n) := J.filter fun i => y i = true
    let flipSub (T : Finset (Fin n)) : Fin n → Bool := fun i => if i ∈ T then false else y i
    have hbij : Finset.univ.filter (fun x : Fin n → Bool => (∀ i ∉ J, x i = y i) ∧ x ≤ y) =
        Y1.powerset.image flipSub := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · rintro ⟨hout, hle⟩
        refine ⟨J.filter fun i => y i = true ∧ x i = false,
          fun i hi => Finset.mem_filter.2
            ⟨(Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2.1⟩,
          funext fun i => ?_⟩
        simp only [flipSub]
        by_cases hiJ : i ∈ J
        · cases hyi : y i <;> cases hxi : x i
          · simp [hiJ, hyi]
          · have hle_i := hle i; simp [hyi, hxi, Bool.le_iff_imp] at hle_i
          · simp [hiJ, hyi, hxi]
          · simp [hiJ, hyi, hxi]
        · simp [hiJ, hout i hiJ]
      · rintro ⟨T, hTY, rfl⟩
        refine ⟨fun i hi => by
          have hiT : i ∉ T := fun h => hi (Finset.mem_filter.1 (hTY h)).1
          simp [flipSub, hiT],
          fun i => by simp only [flipSub]; split_ifs <;> simp⟩
    have hinj : Set.InjOn flipSub (Y1.powerset : Set (Finset (Fin n))) := by
      intro T₁ hT1 T₂ hT2 heq
      ext i
      have hi := congrFun heq i
      simp only [flipSub] at hi
      by_cases hi1 : i ∈ T₁ <;> by_cases hi2 : i ∈ T₂
      · exact ⟨fun _ => hi2, fun _ => hi1⟩
      · have hyi : y i = true := (Finset.mem_filter.1 (Finset.mem_powerset.1 hT1 hi1)).2
        simp [hi1, hi2, hyi] at hi
      · have hyi : y i = true := (Finset.mem_filter.1 (Finset.mem_powerset.1 hT2 hi2)).2
        simp [hi1, hi2, hyi] at hi
      · exact ⟨fun h => absurd h hi1, fun h => absurd h hi2⟩
    rw [hbij, Finset.sum_image (fun T₁ hT1 T₂ hT2 h => hinj hT1 hT2 h)]
    have hterm (T : Finset (Fin n)) (hT : T ∈ Y1.powerset) :
        bernoulliWeight q (flipSub T) =
          ((1 - q) / q) ^ T.card * bernoulliWeight q y := by
      have hTY : T ⊆ Y1 := Finset.mem_powerset.1 hT
      simp only [bernoulliWeight]
      rw [← Finset.prod_mul_prod_compl T, ← Finset.prod_mul_prod_compl T]
      have h1 : ∏ i ∈ T, (if flipSub T i = true then q else 1 - q) = (1 - q) ^ T.card := by
        calc ∏ i ∈ T, (if flipSub T i = true then q else 1 - q)
            = ∏ _i ∈ T, (1 - q) := Finset.prod_congr rfl fun i hi => by simp [flipSub, hi]
          _ = (1 - q) ^ T.card := by simp
      have h2 : ∏ i ∈ T, (if y i = true then q else 1 - q) = q ^ T.card := by
        calc ∏ i ∈ T, (if y i = true then q else 1 - q)
            = ∏ _i ∈ T, q := Finset.prod_congr rfl fun i hi => by
              simp [(Finset.mem_filter.1 (hTY hi)).2]
          _ = q ^ T.card := by simp
      have h3 : ∏ i ∈ Tᶜ, (if flipSub T i = true then q else 1 - q) =
          ∏ i ∈ Tᶜ, (if y i = true then q else 1 - q) :=
        Finset.prod_congr rfl fun i hi => by simp [flipSub, Finset.mem_compl.1 hi]
      rw [h1, h2, h3, div_pow]
      field_simp [(pow_pos hq0 T.card).ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hpow_sum : ∑ T ∈ Y1.powerset, ((1 - q) / q) ^ T.card = (1 / q) ^ Y1.card := by
      have hbin := Finset.prod_add (fun _ : Fin n => (1 - q) / q) (fun _ : Fin n => (1 : ℝ)) Y1
      have h1q : (1 - q) / q + 1 = 1 / q := by field_simp [hq0.ne']; ring
      simp only [h1q, Finset.prod_const, one_pow, mul_one] at hbin
      exact hbin.symm
    rw [hpow_sum]
    refine mul_le_mul_of_nonneg_right ?_ (bernoulliWeight_nonneg hq0.le hq1.le y)
    have h1q_le : 1 / q ≤ 2 / ε := by
      have hq_ge : ε / 2 ≤ q := by linarith
      rw [div_le_div_iff₀ hq0 hε0]; linarith
    have hY1_le : Y1.card ≤ M := (Finset.card_filter_le _ _).trans hJ_card
    have h2ε_ge1 : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    calc (1 / q) ^ Y1.card ≤ (2 / ε) ^ Y1.card := pow_le_pow_left₀ (by positivity) h1q_le _
      _ ≤ (2 / ε) ^ M := pow_le_pow_right₀ h2ε_ge1 hY1_le
  -- Sum over all `j ∈ J` and `y ∈ S_j j`.
  let Fib (y : Fin n → Bool) : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => (∀ i ∉ J, x i = y i) ∧ x ≤ y
  have hdouble : ∑ x ∈ F, bernoulliWeight q x ≤
      (2 / ε) ^ M * ∑ j ∈ J, ∑ y ∈ S_j j, bernoulliWeight q y := by
    have hcov : F ⊆ J.biUnion fun j => (S_j j).biUnion Fib := by
      intro x hx
      obtain ⟨j, hjJ, y, hyS, hout, hle⟩ := hwit x hx
      exact Finset.mem_biUnion.2 ⟨j, hjJ, Finset.mem_biUnion.2 ⟨y, hyS,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => (hout i hi).symm, hle⟩⟩⟩
    calc ∑ x ∈ F, bernoulliWeight q x
        ≤ ∑ x ∈ J.biUnion (fun j => (S_j j).biUnion Fib), bernoulliWeight q x :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov
            fun x _ _ => bernoulliWeight_nonneg hq0.le hq1.le x
      _ ≤ ∑ j ∈ J, ∑ x ∈ (S_j j).biUnion Fib, bernoulliWeight q x :=
          sum_biUnion_le_sum J (fun j => (S_j j).biUnion Fib) (bernoulliWeight q)
            (bernoulliWeight_nonneg hq0.le hq1.le)
      _ ≤ ∑ j ∈ J, ∑ y ∈ S_j j, ∑ x ∈ Fib y, bernoulliWeight q x :=
          Finset.sum_le_sum fun j _ =>
            sum_biUnion_le_sum (S_j j) Fib (bernoulliWeight q)
              (bernoulliWeight_nonneg hq0.le hq1.le)
      _ ≤ ∑ j ∈ J, ∑ y ∈ S_j j, (2 / ε) ^ M * bernoulliWeight q y :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y _ => hfiber_sum y
      _ = (2 / ε) ^ M * ∑ j ∈ J, ∑ y ∈ S_j j, bernoulliWeight q y := by
          simp_rw [← Finset.mul_sum]
  have hsum_inf : (ε / 2) ^ (M + 1) ≤ ∑ j ∈ J, biasedInfluence q (boolReal f) j := by
    have h1 : (ε / 2) ≤ (2 / ε) ^ M * ∑ j ∈ J, biasedInfluence q (boolReal f) j :=
      hF_mass.trans (hdouble.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => hInf_ge_Sj j) (by positivity)))
    have hinv : (ε / 2) ^ M * (2 / ε) ^ M = 1 := by
      rw [← mul_pow]; have : (ε / 2) * (2 / ε) = 1 := by field_simp [hε0.ne']
      rw [this, one_pow]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (ε / 2) ^ M)
    rw [← mul_assoc, hinv, one_mul, ← pow_succ] at h2
    linarith
  -- Pigeonhole over `j ∈ J`.
  have hJ_ne : J.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_inf
    linarith [show (0 : ℝ) < (ε / 2) ^ (M + 1) by positivity]
  by_contra hnone; push Not at hnone
  have hlt : ∑ j ∈ J, biasedInfluence q (boolReal f) j <
      ∑ _j ∈ J, (M : ℝ)⁻¹ * (ε / 2) ^ (M + 1) :=
    Finset.sum_lt_sum_of_nonempty hJ_ne hnone
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hle : (J.card : ℝ) * ((M : ℝ)⁻¹ * (ε / 2) ^ (M + 1)) ≤ (ε / 2) ^ (M + 1) := by
    have hJM : (J.card : ℝ) * (M : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact_mod_cast hJ_card
    nlinarith [show (0 : ℝ) < (ε / 2) ^ (M + 1) by positivity]
  linarith

/-- **Claim 5.1 / Appendix C `claim:a2`** (`monotonicity/s.ordered.tex:197-199`,
`appendix/s.ordered.tex:7-53`):
for every `q ∈ (L, R)`, some `j ∈ J` has `Inf_j^{(q)}[f] ≥ M⁻¹ * (ε / 2)^(M + 1)`. -/
theorem junta_coordinate_influential_in_interval {n M : ℕ} {ε p q L R : ℝ}
    (hε0 : 0 < ε) (hL_ge : ε / 2 ≤ L) (hLp : L < p) (hpR : p < R) (hR_le : R ≤ 1 - ε / 2)
    (hqL : L < q) (hqR : q < R) {f h : (Fin n → Bool) → Bool}
    (hf : Monotone f) (hEL : ε ≤ bernoulliAverage L (boolReal f))
    (hER : bernoulliAverage R (boolReal f) ≤ 1 - ε)
    {J : Finset (Fin n)} (hJ_card : J.card ≤ M) (hM_pos : 0 < M)
    (hh_junta : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → h x = h y)
    (hclose : bernoulliAverage p (fun x => if f x ≠ h x then (1 : ℝ) else 0) ≤ ε ^ 2 / 4) :
    ∃ j ∈ J, (M : ℝ)⁻¹ * (ε / 2) ^ (M + 1) ≤ biasedInfluence q (boolReal f) j := by
  by_cases hpq : p ≤ q
  · exact junta_coordinate_influential_ge hε0 hL_ge hLp.le hpq hqR.le hR_le hf hEL hER
      hJ_card hM_pos hh_junta hclose
  · -- Dualize `f ↦ dualBoolFun f`, `h ↦ dualBoolFun h`, `(L,p,q,R) ↦ (1-R,1-p,1-q,1-L)`.
    have hqp : 1 - p ≤ 1 - q := by linarith
    have hh_dual_junta : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) →
        dualBoolFun h x = dualBoolFun h y := fun x y hxy => by
      simp only [dualBoolFun]
      congr 1; exact hh_junta _ _ fun i hi => by simp [hxy i hi]
    have hclose_dual : bernoulliAverage (1 - p)
        (fun x => if dualBoolFun f x ≠ dualBoolFun h x then (1 : ℝ) else 0) ≤ ε ^ 2 / 4 := by
      let neg : (Fin n → Bool) ≃ (Fin n → Bool) :=
        ⟨fun x j => !x j, fun x j => !x j, fun x => by ext j; simp, fun x => by ext j; simp⟩
      have hbw (x : Fin n → Bool) : bernoulliWeight (1 - p) (neg x) = bernoulliWeight p x := by
        simp only [bernoulliWeight, neg]
        exact Finset.prod_congr rfl fun j _ => by cases hxj : x j <;> simp [hxj]
      have heq : bernoulliAverage (1 - p)
          (fun x => if dualBoolFun f x ≠ dualBoolFun h x then (1 : ℝ) else 0) =
          bernoulliAverage p (fun x => if f x ≠ h x then (1 : ℝ) else 0) := by
        simp only [bernoulliAverage]
        rw [← neg.sum_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hbw x]; simp [dualBoolFun, neg]
      rwa [heq]
    have hEL' : ε ≤ bernoulliAverage (1 - R) (boolReal (dualBoolFun f)) := by
      rw [bernoulliAverage_dualBoolFun]; linarith
    have hER' : bernoulliAverage (1 - L) (boolReal (dualBoolFun f)) ≤ 1 - ε := by
      rw [bernoulliAverage_dualBoolFun]; linarith
    obtain ⟨j, hjJ, hinf⟩ := junta_coordinate_influential_ge (L := 1 - R) (p := 1 - p) (q := 1 - q)
      (R := 1 - L) hε0 (by linarith) (by linarith) hqp (by linarith) (by linarith)
      (dualBoolFun_monotone hf) hEL' hER' hJ_card hM_pos hh_dual_junta hclose_dual
    rw [biasedInfluence_dualBoolFun] at hinf
    exact ⟨j, hjJ, hinf⟩

/-! ### Theorem 5.3: Hard Ordered PCSPs via Cube Influence Preservation -/

/-- Continuity of `p ↦ bernoulliWeight p x` on `ℝ`. -/
private theorem continuous_bernoulliWeight_ordered {n : ℕ} (x : Fin n → Bool) :
    Continuous (fun p : ℝ => bernoulliWeight p x) := by
  have hprod : ∀ (t : Finset (Fin n)),
      Continuous (fun p : ℝ => ∏ j ∈ t, if x j = true then p else 1 - p) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j t hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact Continuous.mul (by cases x j <;> continuity) ih
  exact hprod Finset.univ

/-- Continuity of `p ↦ bernoulliAverage p g` on `ℝ`. -/
private theorem continuous_bernoulliAverage_ordered {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    Continuous (fun p : ℝ => bernoulliAverage p g) := by
  have hsum : ∀ (s : Finset (Fin n → Bool)),
      Continuous (fun p : ℝ => ∑ x ∈ s, bernoulliWeight p x * g x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact Continuous.add (Continuous.mul (continuous_bernoulliWeight_ordered x) continuous_const)
        ih
  exact hsum Finset.univ

/-- Continuity of `p ↦ biasedInfluence p (boolReal f) i` on `ℝ`. -/
private theorem continuous_biasedInfluence_ordered {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) : Continuous (fun p : ℝ => biasedInfluence p (boolReal f) i) := by
  simp_rw [biasedInfluence_eq_update]
  exact continuous_bernoulliAverage_ordered _

/-- Abstract Fubini + reverse-Markov averaging lemma for Step 3 of Theorem 5.3. -/
private theorem ordered_fubini_reverse_markov {ι : Type*} (S : Finset ι)
    (E_mid : Set ℝ) (P : ι → ℝ → Prop) [∀ i q, Decidable (P i q)]
    (B : ι → Set ℝ) {c τ : ℝ} (hc0 : 0 ≤ c) (hτ0 : 0 < τ)
    (hEmid_meas : MeasurableSet E_mid) (hEmid_sub : E_mid ⊆ Set.Icc (0 : ℝ) 1)
    (hEmid_vol : c / 2 ≤ volume.real E_mid)
    (hP_meas : ∀ i, MeasurableSet {q : ℝ | P i q})
    (hB_sub : ∀ i, B i ⊆ Set.Icc (0 : ℝ) 1)
    (hPB : ∀ i q, q ∈ E_mid → P i q → q ∈ B i)
    (hCIP : ∀ q ∈ E_mid, τ * (S.card : ℝ) ≤ ∑ i ∈ S, if P i q then (1 : ℝ) else 0) :
    (c * τ / 8) * (S.card : ℝ) ≤
      ((S.filter fun i => c * τ / 8 ≤ volume.real (B i)).card : ℝ) := by
  have hEmid_fin : volume E_mid ≠ ⊤ :=
    ((measure_mono hEmid_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hint_i (i : ι) : IntegrableOn (fun q : ℝ => if P i q then (1 : ℝ) else 0) E_mid volume := by
    have heq : (fun q : ℝ => if P i q then (1 : ℝ) else 0) =
        {q : ℝ | P i q}.indicator (fun _ => 1) := by
      ext q; by_cases hq : P i q <;> simp [hq]
    rw [heq]
    exact (integrableOn_const (hs := hEmid_fin) (hC := eNorm_ne_top)).indicator (hP_meas i)
  have hsum_vol : (c / 2) * τ * (S.card : ℝ) ≤ ∑ i ∈ S, volume.real (B i) := by
    have hint_le : ∫ _q in E_mid, (τ * (S.card : ℝ)) ≤
        ∫ q in E_mid, ∑ i ∈ S, (if P i q then (1 : ℝ) else 0) :=
      setIntegral_mono_on (integrableOn_const (hs := hEmid_fin) (hC := eNorm_ne_top))
        (integrable_finsetSum _ fun i _ => hint_i i) hEmid_meas hCIP
    rw [setIntegral_const, smul_eq_mul, integral_finsetSum _ fun i _ => hint_i i] at hint_le
    have hterm_le (i : ι) :
        ∫ q in E_mid, (if P i q then (1 : ℝ) else 0) ≤ volume.real (B i) := by
      have heq : (fun q : ℝ => if P i q then (1 : ℝ) else 0) =
          {q : ℝ | P i q}.indicator (fun _ => 1) := by
        ext q; by_cases hq : P i q <;> simp [hq]
      rw [heq, setIntegral_indicator (hP_meas i), setIntegral_const, smul_eq_mul, mul_one]
      exact measureReal_mono (fun q ⟨hq1, hq2⟩ => hPB i q hq1 hq2)
        ((measure_mono (hB_sub i)).trans_lt
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hlhs : (c / 2) * τ * (S.card : ℝ) ≤ volume.real E_mid * (τ * (S.card : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hEmid_vol (mul_nonneg hτ0.le (Nat.cast_nonneg _))
    exact hlhs.trans (hint_le.trans (Finset.sum_le_sum fun i _ => hterm_le i))
  let thresh : ℝ := c * τ / 8
  have hthresh_nn : 0 ≤ thresh := by dsimp only [thresh]; positivity
  let Good := S.filter fun i => thresh ≤ volume.real (B i)
  have hB_le1 (i : ι) : volume.real (B i) ≤ 1 := by
    have h1 : volume.real (B i) ≤ volume.real (Set.Icc (0 : ℝ) 1) :=
      measureReal_mono (hB_sub i) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    simpa [Measure.real, Real.volume_Icc] using h1
  have hsplit_sum : ∑ i ∈ S, volume.real (B i) ≤ (Good.card : ℝ) + (S.card : ℝ) * thresh := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := S)
      (fun i => thresh ≤ volume.real (B i)) (fun i => volume.real (B i))
    have hG : ∑ i ∈ Good, volume.real (B i) ≤ (Good.card : ℝ) := by
      calc ∑ i ∈ Good, volume.real (B i) ≤ ∑ _i ∈ Good, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => hB_le1 i
        _ = (Good.card : ℝ) := by simp
    have hNG : ∑ i ∈ S.filter (fun i => ¬ thresh ≤ volume.real (B i)), volume.real (B i) ≤
        (S.card : ℝ) * thresh := by
      calc _ ≤ ∑ _i ∈ S.filter (fun i => ¬ thresh ≤ volume.real (B i)), thresh :=
              Finset.sum_le_sum fun i hi => le_of_not_ge (Finset.mem_filter.1 hi).2
        _ = ((S.filter (fun i => ¬ thresh ≤ volume.real (B i))).card : ℝ) * thresh := by simp
        _ ≤ (S.card : ℝ) * thresh :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hthresh_nn
    linarith only [h1, hG, hNG]
  have hct_nn : 0 ≤ c * τ * (S.card : ℝ) := mul_nonneg (mul_nonneg hc0 hτ0.le) (Nat.cast_nonneg _)
  dsimp only [thresh] at hsplit_sum
  linarith only [hsum_vol, hsplit_sum, hct_nn]

/-- Step 2 cardinality bound for `ordered_hardness_from_cube_influence_preservation`. -/
private theorem ordered_sel_card_le {n : ℕ} {f : (Fin n → Bool) → Bool} (hmono : Monotone f)
    {τ thresh : ℝ} (hτ : 0 < τ) (hth : 0 < thresh) :
    ((Finset.univ.filter fun i : Fin n =>
      thresh ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence p (boolReal f) i}).card) ≤
      Nat.ceil (1 / (τ * thresh)) := by
  have hsh_le : shapleyTotalInfluence (boolReal f) ≤ 1 :=
    shapleyTotalInfluence_le_one_of_monotone hmono
  have hper (i : Fin n) (hi : thresh ≤ volume.real
      {p : ℝ | p ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence p (boolReal f) i}) :
      τ * thresh ≤ shapleyInfluence (boolReal f) i := by
    rw [shapleyInfluence_eq_integral_biasedInfluence]
    let A_i : Set ℝ := {p : ℝ | p ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence p (boolReal f) i}
    have hAm : MeasurableSet A_i :=
      measurableSet_Icc.inter
        (measurableSet_le measurable_const (continuous_biasedInfluence_ordered f i).measurable)
    have hIeq : ∫ p in (0 : ℝ)..1, biasedInfluence p (boolReal f) i =
        ∫ p in Set.Icc (0 : ℝ) 1, biasedInfluence p (boolReal f) i := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hIeq]
    have hint_Icc : IntegrableOn (fun p => biasedInfluence p (boolReal f) i)
        (Set.Icc (0 : ℝ) 1) volume :=
      (continuous_biasedInfluence_ordered f i).continuousOn.integrableOn_Icc
    have hge' : τ * volume.real A_i ≤
        ∫ p in Set.Icc (0 : ℝ) 1, biasedInfluence p (boolReal f) i := by
      have h1 : ∫ p in A_i, τ ≤ ∫ p in A_i, biasedInfluence p (boolReal f) i :=
        setIntegral_mono_on (integrableOn_const (hs :=
          ((measure_mono (s := A_i) (t := Set.Icc (0 : ℝ) 1) (fun _ h => h.1)).trans_lt
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne) (hC := eNorm_ne_top))
          (hint_Icc.mono_set (fun _ h => h.1)) hAm (fun _ hp => hp.2)
      have h2 : ∫ p in A_i, biasedInfluence p (boolReal f) i ≤
          ∫ p in Set.Icc (0 : ℝ) 1, biasedInfluence p (boolReal f) i :=
        setIntegral_mono_set hint_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc fun p hp =>
            biasedInfluence_nonneg hp.1 hp.2 _ i)
          (Filter.Eventually.of_forall fun _ h => h.1)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans h2
    exact (mul_le_mul_of_nonneg_left hi hτ.le).trans hge'
  have hcard_mul : ((Finset.univ.filter fun i : Fin n =>
        thresh ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧
          τ ≤ biasedInfluence p (boolReal f) i}).card : ℝ) * (τ * thresh) ≤ 1 := by
    calc _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin n =>
            thresh ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧
              τ ≤ biasedInfluence p (boolReal f) i}), (τ * thresh) := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n =>
            thresh ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧
              τ ≤ biasedInfluence p (boolReal f) i}), shapleyInfluence (boolReal f) i :=
          Finset.sum_le_sum fun i hi => hper i (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i : Fin n, shapleyInfluence (boolReal f) i :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            influence_nonneg (fun x => shapleyWeight_nonneg x) (boolReal f) i
      _ = shapleyTotalInfluence (boolReal f) := rfl
      _ ≤ 1 := hsh_le
  have hle : ((Finset.univ.filter fun i : Fin n =>
        thresh ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧
          τ ≤ biasedInfluence p (boolReal f) i}).card : ℝ) ≤ 1 / (τ * thresh) :=
    (le_div_iff₀ (mul_pos hτ hth)).2 hcard_mul
  exact (Nat.cast_le (α := ℝ)).1 (hle.trans (Nat.le_ceil _))

/-- **Theorem 5.3** (*Hard Ordered PCSPs*, `monotonicity/s.ordered.tex:146-227`):
if an ordered minion `M` has uniformly bounded-below transition width (`≥ ε`), then `M` satisfies
the random 2-to-1 hardness condition. -/
theorem ordered_hardness_from_cube_influence_preservation {M : Minion Bool Bool}
    (hord : IsOrderedMinion M)
    (hwide : ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), M.mem hn f →
      ε ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧
        bernoulliAverage p (boolReal f) ∈ Set.Ioo ε (1 - ε)}) :
    RandomTwoToOneCondition M := by
  obtain ⟨ε₀, hε0_pos, hwide₀⟩ := hwide
  -- Shrink `ε := min ε₀ (1 / 4)` so `ε / 2 < 1 - ε / 2` and `ε < 1 - ε`.
  let ε : ℝ := min ε₀ (1 / 4)
  have hε_pos : 0 < ε := lt_min hε0_pos (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_le14 : ε ≤ 1 / 4 := min_le_right _ _
  have hwide_ε {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool) (hf : M.mem hn f) :
      ε ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧
        bernoulliAverage p (boolReal f) ∈ Set.Ioo ε (1 - ε)} := by
    refine hε_le.trans ((hwide₀ hn f hf).trans (measureReal_mono ?_ ?_))
    · intro p ⟨hpI, h1, h2⟩; exact ⟨hpI, lt_of_le_of_lt hε_le h1, lt_of_lt_of_le h2 (by linarith)⟩
    · exact ((measure_mono
        (s := {p : ℝ | p ∈ Set.Icc 0 1 ∧ bernoulliAverage p (boolReal f) ∈ Set.Ioo ε (1 - ε)})
        (t := Set.Icc (0 : ℝ) 1) (fun _ h => h.1)).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  -- Apply Friedgut's Junta Theorem with `B = 2 / ε`, `ν = ε^2 / 4`, `lam_F = ε / 2`.
  obtain ⟨M₀, hFriedgut⟩ := biased_friedgut_junta (B := 2 / ε) (ν := ε ^ 2 / 4) (lam := ε / 2)
    (by positivity) (by positivity) (by positivity) (by linarith)
  let M_sz : ℕ := max 1 M₀
  have hM_pos : 0 < M_sz := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := (M_sz : ℝ)⁻¹ * (ε / 2) ^ (M_sz + 1)
  have hδ_pos : 0 < δ := by positivity
  -- Fraction of `p ∈ [0, 1]` covered by some `j ∈ J` is at least `c := ε / (2 * M_sz)`.
  let c : ℝ := ε / (2 * (M_sz : ℝ))
  have hc_pos : 0 < c := by positivity
  let lam : ℝ := min (c / 8) (1 / 4)
  have hlam0 : 0 < lam := lt_min (by positivity) (by norm_num)
  have hlam1 : lam < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlam_c : 2 * lam ≤ c / 4 := by have := min_le_left (c / 8) (1 / 4); linarith
  -- Cube Influence Preservation on `(lam, 1 - lam)` with threshold `δ`.
  obtain ⟨N₀, γ, τ₀, hγ_pos, hτ0_pos, hCIP⟩ := cube_influence_preservation hlam0 hlam1 hδ_pos
  let τ : ℝ := min τ₀ (min δ 1)
  have hτ_pos : 0 < τ := lt_min hτ0_pos (lt_min hδ_pos zero_lt_one)
  have hτ_le_τ0 : τ ≤ τ₀ := min_le_left _ _
  have hτ_le_δ : τ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_le1 : τ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  -- Choose `N` large enough that `√(2n / (lam * (1 - lam))) ≤ γ * (2n)` for `2n ≥ N`.
  let N : ℕ := max (max N₀ 2) (Nat.ceil (1 / (γ ^ 2 * lam * (1 - lam))))
  let thresh : ℝ := c * τ / 8
  have hthresh_pos : 0 < thresh := by positivity
  -- Define `Sel`: `Finset.univ` for small arity `n < N`, otherwise coordinates with
  -- `|{p ∈ [0, 1] | Inf_i^{(p)}[f] ≥ τ}| ≥ c * τ / 8`.
  classical
  let Sel : ∀ {n : ℕ}, 0 < n → ((Fin n → Bool) → Bool) → Finset (Fin n) :=
    fun {n} _ f =>
      if n < N then Finset.univ
      else Finset.univ.filter fun i =>
        thresh ≤ volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence p (boolReal f) i}
  let C : ℕ := max N (Nat.ceil (1 / (τ * thresh)))
  refine ⟨C, min 1 (c * τ / 8), Sel, lt_min zero_lt_one (by positivity), ?_, ?_⟩
  · -- Step 2: cardinality bound `(Sel hn f).card ≤ C`.
    intro n hn f hf
    dsimp only [Sel]
    split_ifs with hlt
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact hlt.le.trans (le_max_left _ _)
    · exact (ordered_sel_card_le (hord hn f hf) hτ_pos hthresh_pos).trans (le_max_right _ _)
  · -- Step 1 & Step 3: preservation under random 2-to-1 minors.
    intro n hn f hf
    have hmono : Monotone f := hord (by omega) f hf
    -- Small arity case `2 * n < N`: both `Sel (2n)` and `Sel n` are `Finset.univ`!
    by_cases hsmall : 2 * n < N
    · have hsmall_n : n < N := by omega
      have hall : (twoToOneMaps n).filter (fun π =>
            ((Sel (by omega) f).image π ∩ Sel hn (minor f π)).Nonempty) = twoToOneMaps n := by
        ext π; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _; simp only [Sel, hsmall, hsmall_n, ↓reduceIte]
        exact ⟨π ⟨0, by omega⟩, Finset.mem_inter.2
          ⟨Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, Finset.mem_univ _⟩⟩
      rw [hall, div_self (by
        have hpos : 0 < (twoToOneMaps n).card := (twoToOneMaps_nonempty n).card_pos
        positivity)]
      exact min_le_left _ _
    push Not at hsmall
    -- Step 1: find `j : Fin (2 * n)` with `|{p ∈ [0, 1] | Inf_j^{(p)}[f] ≥ δ}| ≥ c`.
    have hE_cont : Continuous (fun p : ℝ => bernoulliAverage p (boolReal f)) :=
      continuous_bernoulliAverage_ordered (boolReal f)
    have hE_deriv (p : ℝ) :
        HasDerivAt (fun q => bernoulliAverage q (boolReal f))
          (biasedTotalInfluence p (boolReal f)) p := by
      have hMR := hasDerivAt_bernoulliAverage_bitVal_of_monotone hmono p
      have hEq : biasedTotalInfluence p (boolReal f) =
          ∑ i : Fin (2 * n), bernoulliAverage p (fun x =>
            if f (Function.update x i true) ≠ f (Function.update x i false)
              then (1 : ℝ) else 0) := by
        rw [biasedTotalInfluence_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [biasedInfluence_eq_update]; simp only [bernoulliAverage, boolReal_eq_bitVal]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have hle := hmono (fun r => by by_cases hr : r = i <;> simp [hr] :
          Function.update x i false ≤ Function.update x i true)
        cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
          simp_all [bitVal]
      rwa [hEq]
    have hE_mono : MonotoneOn (fun p : ℝ => bernoulliAverage p (boolReal f)) (Set.Icc 0 1) := by
      by_cases hnc : ∃ x y, f x ≠ f y
      · exact (strictMonoOn_bernoulliAverage_bitVal_of_monotone hmono hnc).monotoneOn
      · push Not at hnc
        intro a _ b _ _
        have heq (x : Fin (2 * n) → Bool) : boolReal f x = boolReal f (fun _ => false) := by
          rw [boolReal_eq_bitVal, boolReal_eq_bitVal, hnc x (fun _ => false)]
        simp only [bernoulliAverage]
        simp_rw [heq, ← Finset.sum_mul]
        have hs1 : ∑ x : Fin (2 * n) → Bool, bernoulliWeight a x = 1 := by
          simpa [prodWeight_const] using sum_prodWeight (ι := Fin (2 * n)) (fun _ => a)
        have hs2 : ∑ x : Fin (2 * n) → Bool, bernoulliWeight b x = 1 := by
          simpa [prodWeight_const] using sum_prodWeight (ι := Fin (2 * n)) (fun _ => b)
        rw [hs1, hs2]
    let W : Set ℝ := {p : ℝ | p ∈ Set.Icc 0 1 ∧ bernoulliAverage p (boolReal f) ∈ Set.Ioo ε (1 - ε)}
    have hW_vol : ε ≤ volume.real W := hwide_ε (by omega) f hf
    -- Let `a = sInf W`, `b = sSup W`. Since `W ⊆ [a, b]`, `b - a ≥ volume.real W ≥ ε`.
    have hW_ne : W.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measureReal_empty] at hW_vol; linarith
    have hW_bdd_lo : BddBelow W := ⟨0, fun _ h => h.1.1⟩
    have hW_bdd_hi : BddAbove W := ⟨1, fun _ h => h.1.2⟩
    let a : ℝ := sInf W
    let b : ℝ := sSup W
    have ha0 : 0 ≤ a := le_csInf hW_ne fun _ h => h.1.1
    have hb1 : b ≤ 1 := csSup_le hW_ne fun _ h => h.1.2
    have hba : ε ≤ b - a := by
      have hsub : W ⊆ Set.Icc a b := fun x hx => ⟨csInf_le hW_bdd_lo hx, le_csSup hW_bdd_hi hx⟩
      have hle := measureReal_mono hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have hab : a ≤ b := by obtain ⟨x, hx⟩ := hW_ne; exact (hsub hx).1.trans (hsub hx).2
      have hv : volume.real (Set.Icc a b) = b - a := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
      linarith
    let L : ℝ := max (ε / 2) a
    let R : ℝ := min (1 - ε / 2) b
    have hL_ge : ε / 2 ≤ L := le_max_left _ _
    have hR_le : R ≤ 1 - ε / 2 := min_le_left _ _
    have hRL_ge : ε / 2 ≤ R - L := by
      dsimp only [L, R]
      rcases le_total (ε / 2) a with h1 | h1 <;> rcases le_total (1 - ε / 2) b with h2 | h2
      · rw [max_eq_right h1, min_eq_left h2]; linarith
      · rw [max_eq_right h1, min_eq_right h2]; linarith
      · rw [max_eq_left h1, min_eq_left h2]; linarith
      · rw [max_eq_left h1, min_eq_right h2]; linarith
    have hLR : L < R := by linarith
    have hEL : ε ≤ bernoulliAverage L (boolReal f) := by
      -- Since `a = sInf W ≤ L` and `E_·[f]` is continuous, `∀ δ' > 0, ∃ x ∈ W` with `x < a + δ'`,
      -- so by continuity of `E_·[f]`, `ε ≤ E_a[f] ≤ E_L[f]`.
      have hEa : ε ≤ bernoulliAverage a (boolReal f) := by
        by_contra hlt; push Not at hlt
        have hev := (hE_cont.continuousAt (x := a)).eventually (Iio_mem_nhds hlt)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨r, hr0, hr⟩ := hev
        obtain ⟨x, hxW, hxlt⟩ := exists_lt_of_csInf_lt hW_ne (by linarith : a < a + r)
        have hax : a ≤ x := csInf_le hW_bdd_lo hxW
        have hdist : dist x a < r := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        linarith [hr hdist, hxW.2.1]
      exact hEa.trans (hE_mono ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ (le_max_right _ _))
    have hER : bernoulliAverage R (boolReal f) ≤ 1 - ε := by
      have hEb : bernoulliAverage b (boolReal f) ≤ 1 - ε := by
        by_contra hgt; push Not at hgt
        have hev := (hE_cont.continuousAt (x := b)).eventually (Ioi_mem_nhds hgt)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨r, hr0, hr⟩ := hev
        obtain ⟨x, hxW, hxgt⟩ := exists_lt_of_lt_csSup hW_ne (by linarith : b - r < b)
        have hxb : x ≤ b := le_csSup hW_bdd_hi hxW
        have hdist : dist x b < r := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
        linarith [hr hdist, hxW.2.2]
      exact (hE_mono ⟨by linarith, by linarith⟩ ⟨by linarith, hb1⟩ (min_le_right _ _)).trans hEb
    -- Apply Mean Value Theorem on `[L, R]` to get `p₀ ∈ (L, R)` with `I^{(p₀)}[f] ≤ 2 / ε`.
    obtain ⟨p₀, hp0Ioo, hp0_eq⟩ := exists_hasDerivAt_eq_slope
      (fun q => bernoulliAverage q (boolReal f)) (fun q => biasedTotalInfluence q (boolReal f))
      hLR hE_cont.continuousOn (fun q _ => hE_deriv q)
    have hIp0 : biasedTotalInfluence p₀ (boolReal f) ≤ 2 / ε := by
      rw [hp0_eq]
      have hnum : bernoulliAverage R (boolReal f) - bernoulliAverage L (boolReal f) ≤ 1 := by
        linarith
      calc (bernoulliAverage R (boolReal f) - bernoulliAverage L (boolReal f)) / (R - L)
          ≤ 1 / (ε / 2) := div_le_div₀ zero_le_one hnum (by positivity) hRL_ge
        _ = 2 / ε := by ring
    -- Apply Friedgut's Junta Theorem at `p₀ ∈ [ε/2, 1 - ε/2]`.
    obtain ⟨J, h_junta, hJ_card, hh_junta, _, hclose⟩ :=
      hFriedgut (hL_ge.trans hp0Ioo.1.le) (hp0Ioo.2.le.trans hR_le) f hIp0
    -- By Claim 5.1 / Appendix C `claim:a2`, `(L, R) ⊆ ⋃_{j ∈ J} {q ∈ (L, R) | Inf_j^{(q)}[f] ≥ δ}`.
    have hJ_le_Msz : J.card ≤ M_sz := hJ_card.trans (le_max_right 1 M₀)
    have hcov_LR : Set.Ioo L R ⊆ ⋃ j ∈ J,
        {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j} := by
      intro q hq
      obtain ⟨j, hjJ, hinf⟩ := junta_coordinate_influential_in_interval hε_pos hL_ge hp0Ioo.1
        hp0Ioo.2 hR_le hq.1 hq.2 hmono hEL hER hJ_le_Msz hM_pos hh_junta hclose
      exact Set.mem_biUnion hjJ ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, hinf⟩
    -- Pigeonhole on Lebesgue measure over `j ∈ J` to find `j₀ ∈ J` with `volume.real E_{j₀} ≥ c`.
    have hex_j0 : ∃ j₀ : Fin (2 * n), c ≤
        volume.real {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j₀} := by
      have hvol_sum : volume.real (Set.Ioo L R) ≤
          ∑ j ∈ J, volume.real
            {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j} := by
        have hfin_j (j : Fin (2 * n)) :
            volume {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j} ≠ ⊤ :=
          ((measure_mono
            (s := {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j})
            (t := Set.Icc (0 : ℝ) 1) (fun _ h => h.1)).trans_lt
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
        have hfin_U : volume (⋃ j ∈ J,
            {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j}) ≠ ⊤ := by
          refine ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _) ?_)
          exact ENNReal.sum_lt_top.2 fun j _ => lt_top_iff_ne_top.2 (hfin_j j)
        calc volume.real (Set.Ioo L R)
            ≤ volume.real (⋃ j ∈ J,
                {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j}) :=
              measureReal_mono hcov_LR hfin_U
          _ ≤ ∑ j ∈ J, volume.real
                {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j} :=
              measureReal_biUnion_finset_le _ _
      have hIoo_ge : ε / 2 ≤ volume.real (Set.Ioo L R) := by
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; exact hRL_ge
      have hJ_ne : J.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hvol_sum; linarith
      by_contra hnone; push Not at hnone
      have hlt : ∑ j ∈ J, volume.real
            {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j} <
          ∑ _j ∈ J, c := Finset.sum_lt_sum_of_nonempty hJ_ne fun j _ => hnone j
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hle : (J.card : ℝ) * c ≤ ε / 2 := by
        dsimp only [c]
        have h1 : (J.card : ℝ) ≤ (M_sz : ℝ) := by exact_mod_cast hJ_le_Msz
        have h2 : (M_sz : ℝ) * (ε / (2 * (M_sz : ℝ))) = ε / 2 := by
          field_simp [(by positivity : (M_sz : ℝ) ≠ 0)]
        nlinarith
      linarith
    obtain ⟨j₀, hj0_vol⟩ := hex_j0
    -- Show `j₀ ∈ Sel (by omega) f`!
    have hj0_sel : j₀ ∈ Sel (by omega) f := by
      simp only [Sel, not_lt.2 hsmall, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j₀} ⊆
          {q : ℝ | q ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence q (boolReal f) j₀} :=
        fun q ⟨hq, hd⟩ => ⟨hq, hτ_le_δ.trans hd⟩
      have hfin : volume {q : ℝ | q ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence q (boolReal f) j₀} ≠ ⊤ :=
        ((measure_mono
          (s := {q : ℝ | q ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence q (boolReal f) j₀})
          (t := Set.Icc (0 : ℝ) 1) (fun _ h => h.1)).trans_lt
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
      have hth_le : thresh ≤ c := by dsimp only [thresh]; nlinarith
      exact hth_le.trans (hj0_vol.trans (measureReal_mono hsub hfin))
    -- Step 3: restrict to `E_mid := {q ∈ (lam, 1 - lam) | Inf_{j₀}^{(q)}[f] ≥ δ}` (vol `≥ c / 2`),
    -- integrate Cube Influence Preservation over `E_mid`, and average over `π ∈ twoToOneMaps n`.
    let E_mid : Set ℝ :=
      {q : ℝ | lam < q ∧ q < 1 - lam ∧ δ ≤ biasedInfluence q (boolReal f) j₀}
    have hEmid_meas : MeasurableSet E_mid :=
      (measurableSet_lt measurable_const measurable_id).inter
        ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (continuous_biasedInfluence_ordered f j₀).measurable))
    have hEmid_vol : c / 2 ≤ volume.real E_mid := by
      let E_all : Set ℝ := {q : ℝ | q ∈ Set.Icc 0 1 ∧ δ ≤ biasedInfluence q (boolReal f) j₀}
      have hsub : E_all ⊆ E_mid ∪ Set.Icc (0 : ℝ) lam ∪ Set.Icc (1 - lam) 1 := by
        intro q ⟨hqI, hd⟩
        by_cases h1 : q ≤ lam
        · exact Or.inl (Or.inr ⟨hqI.1, h1⟩)
        · by_cases h2 : 1 - lam ≤ q
          · exact Or.inr ⟨h2, hqI.2⟩
          · exact Or.inl (Or.inl ⟨lt_of_not_ge h1, lt_of_not_ge h2, hd⟩)
      have hfin_m : volume E_mid ≠ ⊤ := ((measure_mono (s := E_mid) (t := Set.Icc (0 : ℝ) 1)
        (fun q h => ⟨hlam0.le.trans h.1.le, h.2.1.le.trans (by linarith)⟩)).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
      have hfin1 : volume (Set.Icc (0 : ℝ) lam) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hfin2 : volume (Set.Icc (1 - lam) (1 : ℝ)) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hle1 : volume.real E_all ≤ volume.real (E_mid ∪ Set.Icc 0 lam) +
          volume.real (Set.Icc (1 - lam) 1) :=
        (measureReal_mono hsub
          (measure_union_ne_top (measure_union_ne_top hfin_m hfin1) hfin2)).trans
          (measureReal_union_le _ _)
      have hle2 : volume.real (E_mid ∪ Set.Icc 0 lam) ≤
          volume.real E_mid + volume.real (Set.Icc 0 lam) := measureReal_union_le _ _
      have hv1 : volume.real (Set.Icc (0 : ℝ) lam) = lam := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      have hv2 : volume.real (Set.Icc (1 - lam) (1 : ℝ)) = lam := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      linarith
    -- For every `q ∈ E_mid`, Cube Influence Preservation applies at `q`!
    have hCIP_q (q : ℝ) (hq : q ∈ E_mid) :
        τ * ((twoToOneMaps n).card : ℝ) ≤
          ∑ π ∈ twoToOneMaps n,
            if τ ≤ biasedInfluence q (boolReal (minor f π)) (π j₀) then (1 : ℝ) else 0 := by
      have hq0 : 0 < q := lt_trans hlam0 hq.1
      have hq1 : q < 1 := lt_trans hq.2.1 (by linarith)
      have hI_le : biasedTotalInfluence q (boolReal f) ≤ γ * ((2 * n : ℕ) : ℝ) := by
        have h1 := ordered_total_influence_le_sqrt hq0 hq1 hmono
        simp only [Fintype.card_fin] at h1
        have hqq_ge : lam * (1 - lam) ≤ q * (1 - q) := by
          nlinarith only [hq.1, hq.2.1, hlam0, hlam1]
        have h2n_ge : 1 / (γ ^ 2 * lam * (1 - lam)) ≤ ((2 * n : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (max N₀ 2) _).trans hsmall)
        have hsq : ((2 * n : ℕ) : ℝ) / (q * (1 - q)) ≤ (γ * ((2 * n : ℕ) : ℝ)) ^ 2 := by
          have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
          have hqq_pos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.2 hq1)
          have h1' : 1 ≤ γ ^ 2 * (lam * (1 - lam)) * ((2 * n : ℕ) : ℝ) := by
            have h1ml : 0 < 1 - lam := by linarith
            have hd := (div_le_iff₀ (by positivity : 0 < γ ^ 2 * lam * (1 - lam))).1 h2n_ge
            nlinarith only [hd]
          have h2' : 1 ≤ γ ^ 2 * (q * (1 - q)) * ((2 * n : ℕ) : ℝ) := by
            have hγ2 : 0 ≤ γ ^ 2 * ((2 * n : ℕ) : ℝ) := by positivity
            nlinarith only [h1', hqq_ge, hγ2]
          rw [div_le_iff₀ hqq_pos]
          nlinarith only [h2', h2n_pos]
        exact h1.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
      have hres := hCIP hq.1 hq.2.1 n ((le_max_left N₀ 2).trans ((le_max_left _ _).trans hsmall))
        f hI_le j₀ hq.2.2
      have hcard_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) := by
        have := (twoToOneMaps_nonempty n).card_pos; positivity
      have hle_filt : ((twoToOneMaps n).filter fun π =>
            τ₀ ≤ biasedInfluence q (boolReal (minor f π)) (π j₀)).card ≤
          ((twoToOneMaps n).filter fun π =>
            τ ≤ biasedInfluence q (boolReal (minor f π)) (π j₀)).card :=
        Finset.card_le_card fun π hπ => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hπ).1, hτ_le_τ0.trans (Finset.mem_filter.1 hπ).2⟩
      have hsum_eq : ∑ π ∈ twoToOneMaps n,
            (if τ ≤ biasedInfluence q (boolReal (minor f π)) (π j₀) then (1 : ℝ) else 0) =
          (((twoToOneMaps n).filter fun π =>
            τ ≤ biasedInfluence q (boolReal (minor f π)) (π j₀)).card : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hsum_eq]
      have hmul := (le_div_iff₀ hcard_pos).1 (hτ_le_τ0.trans hres)
      exact hmul.trans (by exact_mod_cast hle_filt)
    -- Integrate over `q ∈ E_mid` and reverse-Markov over `π ∈ twoToOneMaps n`.
    let B_π (π : Fin (2 * n) → Fin n) : Set ℝ :=
      {q : ℝ | q ∈ Set.Icc 0 1 ∧ τ ≤ biasedInfluence q (boolReal (minor f π)) (π j₀)}
    have hGood_ge : (c * τ / 8) * ((twoToOneMaps n).card : ℝ) ≤
        (((twoToOneMaps n).filter fun π => thresh ≤ volume.real (B_π π)).card : ℝ) :=
      ordered_fubini_reverse_markov (twoToOneMaps n) E_mid
        (fun π q => τ ≤ biasedInfluence q (boolReal (minor f π)) (π j₀)) B_π
        hc_pos.le hτ_pos hEmid_meas
        (fun q h => ⟨hlam0.le.trans h.1.le, h.2.1.le.trans (sub_le_self 1 hlam0.le)⟩)
        hEmid_vol
        (fun π => measurableSet_le measurable_const
          (continuous_biasedInfluence_ordered (minor f π) (π j₀)).measurable)
        (fun _ _ h => h.1)
        (fun _ _ hq hP => ⟨⟨hlam0.le.trans hq.1.le, hq.2.1.le.trans (sub_le_self 1 hlam0.le)⟩, hP⟩)
        hCIP_q
    have hGood_sub : ((twoToOneMaps n).filter fun π => thresh ≤ volume.real (B_π π)) ⊆
        (twoToOneMaps n).filter fun π =>
          ((Sel (by omega) f).image π ∩ Sel hn (minor f π)).Nonempty := by
      intro π hπ
      have ⟨hπ2, hπth⟩ := Finset.mem_filter.1 hπ
      refine Finset.mem_filter.2 ⟨hπ2, π j₀, Finset.mem_inter.2
        ⟨Finset.mem_image.2 ⟨j₀, hj0_sel, rfl⟩, ?_⟩⟩
      simp only [Sel]
      split_ifs
      · exact Finset.mem_univ _
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hπth⟩
    have hcard_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) :=
      Nat.cast_pos.2 (twoToOneMaps_nonempty n).card_pos
    calc min 1 (c * τ / 8) ≤ c * τ / 8 := min_le_right _ _
      _ ≤ (((twoToOneMaps n).filter fun π => thresh ≤ volume.real (B_π π)).card : ℝ) /
            ((twoToOneMaps n).card : ℝ) := (le_div_iff₀ hcard_pos).2 hGood_ge
      _ ≤ (((twoToOneMaps n).filter fun π =>
            ((Sel (by omega) f).image π ∩ Sel hn (minor f π)).Nonempty).card : ℝ) /
            ((twoToOneMaps n).card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hGood_sub)
            hcard_pos.le

end Papers.arxiv_2604_22742

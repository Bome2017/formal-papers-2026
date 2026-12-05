module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.Defs

import Papers.arxiv_2608_13822.RademacherBinomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Discrete Fisher Information and Discrete Van Trees Inequality

Formalization of `lemma:discrete_van_trees` from Section 6 of `arXiv:2608.13822`, defining the
discrete Fisher information `discreteFisherInfo` ($I_n(\rho)$) and establishing the Bayes risk
lower bound `(1 - ρ 0)^2 / (n^2 * discreteFisherInfo n ρ)` for any estimator under the
symmetric boundary prior `symmetricPriorPMF n ρ hρ`.

## Source correspondence

* `main.tex`:
  - `lemma:discrete_van_trees` (lines 775–821): `discreteFisherInfo`, `discreteFisherInfo_def`,
    `discreteFisherInfo_pos`, `discrete_van_trees`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_13822

/-! ### Discrete Fisher Information -/

/-- Discrete Fisher information `I_n(ρ)` for a probability vector `ρ` on `{0, …, n}`, with
convention `ρ_{n+1} = 0`. -/
def discreteFisherInfo (n : ℕ) (ρ : Fin (n + 1) → ℝ) : ℝ :=
  (∑ k : Fin (n + 1),
      ((if _ : k.1 + 1 ≤ n then ρ ⟨k.1 + 1, by omega⟩ else 0) - ρ k) ^ 2 / ρ k) +
    ∑ k : Fin n, ρ k.succ ^ 2 / (ρ k.castSucc * ((n - k.1 : ℕ) : ℝ))

/-- Definitional unfolding of `discreteFisherInfo`. -/
lemma discreteFisherInfo_def (n : ℕ) (ρ : Fin (n + 1) → ℝ) :
    discreteFisherInfo n ρ =
      (∑ k : Fin (n + 1),
          ((if _ : k.1 + 1 ≤ n then ρ ⟨k.1 + 1, by omega⟩ else 0) - ρ k) ^ 2 / ρ k) +
        ∑ k : Fin n, ρ k.succ ^ 2 / (ρ k.castSucc * ((n - k.1 : ℕ) : ℝ)) := by
  simp only [discreteFisherInfo]

/-- Strict positivity of `discreteFisherInfo n ρ` whenever `ρ` is entrywise positive. -/
theorem discreteFisherInfo_pos {n : ℕ} (ρ : Fin (n + 1) → ℝ) (hpos : ∀ k, 0 < ρ k) :
    0 < discreteFisherInfo n ρ := by
  rw [discreteFisherInfo_def]
  have hterm1 : ∀ k : Fin (n + 1),
      0 ≤ ((if _ : k.1 + 1 ≤ n then ρ ⟨k.1 + 1, by omega⟩ else 0) - ρ k) ^ 2 / ρ k :=
    fun k ↦ div_nonneg (sq_nonneg _) (hpos k).le
  have hterm2 : ∀ k : Fin n, 0 ≤ ρ k.succ ^ 2 / (ρ k.castSucc * ((n - k.1 : ℕ) : ℝ)) :=
    fun k ↦ div_nonneg (sq_nonneg _) (mul_nonneg (hpos k.castSucc).le (Nat.cast_nonneg _))
  have hlast :
      0 < ((if _ : (Fin.last n).1 + 1 ≤ n then ρ ⟨(Fin.last n).1 + 1, by omega⟩ else 0) -
        ρ (Fin.last n)) ^ 2 / ρ (Fin.last n) := by
    have hnot : ¬ (Fin.last n).1 + 1 ≤ n := by simp
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_sub, neg_sq, sq,
      mul_div_cancel_right₀ _ (hpos _).ne']
    exact hpos (Fin.last n)
  have hsum1 : 0 < ∑ k : Fin (n + 1),
      ((if _ : k.1 + 1 ≤ n then ρ ⟨k.1 + 1, by omega⟩ else 0) - ρ k) ^ 2 / ρ k :=
    lt_of_lt_of_le hlast (Finset.single_le_sum (fun k _ ↦ hterm1 k) (Finset.mem_univ (Fin.last n)))
  exact add_pos_of_pos_of_nonneg hsum1 (Finset.sum_nonneg fun k _ ↦ hterm2 k)

/-! ### Symmetric Boundary Prior Helpers and Reflection Reduction -/

private def bdryPos (n : ℕ) (k : Fin (n + 1)) : SignedPoint n :=
  ⟨(k.1 : ℤ), n - k.1, Nat.sub_le _ _, by
    have hk : k.1 ≤ n := by omega
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    omega, by
    have hk : k.1 ≤ n := by omega
    omega⟩

private def bdryNeg (n : ℕ) (j : Fin n) : SignedPoint n :=
  ⟨-((j.1 + 1 : ℕ) : ℤ), n - (j.1 + 1), Nat.sub_le _ _, by
    have hj : j.1 + 1 ≤ n := j.isLt
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    omega, by
    have hj : j.1 + 1 ≤ n := j.isLt
    have heq : -((j.1 + 1 : ℕ) : ℤ) + ((n - (j.1 + 1) : ℕ) : ℤ) =
        (n : ℤ) + 2 * (-((j.1 : ℤ) + 1)) := by omega
    rw [heq, Int.add_mul_emod_self_left]⟩

private lemma symmetricPriorPMF_sum_eq {n : ℕ} (ρ : Fin (n + 1) → ℝ)
    (hρ : ProbabilityTheory.IsProbDist ρ) (f : SignedPoint n → ℝ) :
    (∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * f p) =
      ρ 0 * f (bdryPos n 0) +
        ∑ j : Fin n, (ρ j.succ / 2) * (f (bdryPos n j.succ) + f (bdryNeg n j)) := by
  have hw_support : ∀ p : SignedPoint n,
      (symmetricPriorPMF n ρ hρ p).toReal ≠ 0 →
        p = bdryPos n 0 ∨ (∃ j : Fin n, p = bdryPos n j.succ) ∨
          (∃ j : Fin n, p = bdryNeg n j) := by
    intro p hp
    rw [symmetricPriorPMF_toReal_apply] at hp
    split_ifs at hp with hr h0
    · left
      exact SignedPoint.ext h0 (by rw [hr, h0]; simp [bdryPos])
    · right
      have hpos : 0 < p.theta.natAbs := Int.natAbs_pos.mpr h0
      have habs : (p.theta.natAbs : ℤ) = |p.theta| := Int.natCast_natAbs _
      have hle : p.theta.natAbs ≤ n := by
        have := p.abs_add_le
        have : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _
        omega
      let j : Fin n := ⟨p.theta.natAbs - 1, by omega⟩
      have hjp : j.1 + 1 = p.theta.natAbs := by simp [j]; omega
      rcases Int.natAbs_eq p.theta with hsign | hsign
      · left; refine ⟨j, SignedPoint.ext ?_ ?_⟩
        · simp [bdryPos, hjp, hsign.symm]
        · simp [bdryPos, hjp, hr]
      · right; refine ⟨j, SignedPoint.ext ?_ ?_⟩
        · simp only [bdryNeg, hjp]; exact hsign
        · simp [bdryNeg, hjp, hr]
    · exact False.elim (hp rfl)
  let S : Finset (SignedPoint n) :=
    insert (bdryPos n 0)
      ((Finset.univ.image (fun j : Fin n ↦ bdryPos n j.succ)) ∪
        (Finset.univ.image (bdryNeg n)))
  have hsum_sub :
      ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * f p =
        ∑ p ∈ S, (symmetricPriorPMF n ρ hρ p).toReal * f p := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro p _ hpS
    by_contra hne
    have hw : (symmetricPriorPMF n ρ hρ p).toReal ≠ 0 := fun hz ↦ hne (by simp [hz])
    rcases hw_support p hw with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [S] at hpS
  have hp0_not :
      bdryPos n 0 ∉
        Finset.univ.image (fun j : Fin n ↦ bdryPos n j.succ) ∪
          Finset.univ.image (bdryNeg n) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have := congrArg SignedPoint.theta hj
      simp [bdryPos] at this
      omega
    · have := congrArg SignedPoint.theta hj
      simp [bdryPos, bdryNeg] at this
      omega
  have hdisj :
      Disjoint (Finset.univ.image (fun j : Fin n ↦ bdryPos n j.succ))
        (Finset.univ.image (bdryNeg n)) := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j₂, _, h⟩
    have := congrArg SignedPoint.theta h
    simp [bdryPos, bdryNeg] at this
    omega
  rw [hsum_sub, Finset.sum_insert hp0_not, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by
    have := congrArg SignedPoint.theta h
    simp [bdryPos] at this
    exact Fin.ext (by omega))]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by
    have := congrArg SignedPoint.theta h
    simp [bdryNeg] at this
    exact Fin.ext (by omega))]
  have hp0_w : (symmetricPriorPMF n ρ hρ (bdryPos n 0)).toReal = ρ 0 := by
    rw [symmetricPriorPMF_toReal_apply]
    simp [bdryPos]
  have hpos_w : ∀ j : Fin n,
      (symmetricPriorPMF n ρ hρ (bdryPos n j.succ)).toReal = ρ j.succ / 2 := fun j ↦ by
    have htheta : (bdryPos n j.succ).theta = ((j.1 + 1 : ℕ) : ℤ) := rfl
    have hr : (bdryPos n j.succ).r = n - (j.1 + 1) := rfl
    have hn0 : (bdryPos n j.succ).theta ≠ 0 := by rw [htheta]; positivity
    have hnat : (bdryPos n j.succ).theta.natAbs = j.1 + 1 := by
      rw [htheta, Int.natAbs_natCast]
    rw [symmetricPriorPMF_toReal_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hr, hnat]) h)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
    exact congrArg (· / 2) (congrArg ρ (Fin.ext (by simp [hnat])))
  have hneg_w : ∀ j : Fin n,
      (symmetricPriorPMF n ρ hρ (bdryNeg n j)).toReal = ρ j.succ / 2 := fun j ↦ by
    have htheta : (bdryNeg n j).theta = -((j.1 + 1 : ℕ) : ℤ) := rfl
    have hr : (bdryNeg n j).r = n - (j.1 + 1) := rfl
    have hn0 : (bdryNeg n j).theta ≠ 0 := by rw [htheta]; omega
    have hnat : (bdryNeg n j).theta.natAbs = j.1 + 1 := by
      rw [htheta, Int.natAbs_neg, Int.natAbs_natCast]
    rw [symmetricPriorPMF_toReal_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hr, hnat]) h)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
    exact congrArg (· / 2) (congrArg ρ (Fin.ext (by simp [hnat])))
  rw [hp0_w]
  simp_rw [hpos_w, hneg_w, mul_add]
  rw [Finset.sum_add_distrib]

private lemma secondOrderObsPMF_toReal_apply {n : ℕ} (p : SignedPoint n) (x : ℤ) :
    (secondOrderObsPMF p x).toReal = (rademacherSumPMF p.r (x - p.theta)).toReal := by
  rw [secondOrderObsPMF_def, PMF.map_apply]
  congr 1
  rw [tsum_eq_single (x - p.theta)]
  · split_ifs with h0
    · rfl
    · exact absurd (by omega) h0
  · intro u hu
    split_ifs with h0
    · exact absurd (by omega) hu
    · rfl

private lemma secondOrderRisk_eq_sum {n : ℕ} (δ : ℝ → ℝ) (p : SignedPoint n) :
    secondOrderRisk n δ p =
      ∑ x ∈ Finset.Icc (p.theta - (p.r : ℤ)) (p.theta + (p.r : ℤ)),
        (secondOrderObsPMF p x).toReal * (δ (x : ℝ) - (p.theta : ℝ) / n) ^ 2 := by
  rw [secondOrderRisk_def]
  refine tsum_eq_sum fun x hx ↦ ?_
  rw [secondOrderObsPMF_toReal_apply, rademacherSumPMF_toReal_eq_zero_of_not_mem p.r (by
    simp only [Finset.mem_Icc] at hx ⊢; omega), zero_mul]

private lemma secondOrderRisk_refl_eq {n : ℕ} (δ : ℝ → ℝ) (p q : SignedPoint n)
    (ht : q.theta = -p.theta) (hr : q.r = p.r) :
    secondOrderRisk n (fun x ↦ -δ (-x)) q = secondOrderRisk n δ p := by
  rw [secondOrderRisk_def, secondOrderRisk_def]
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [Equiv.neg_apply, secondOrderObsPMF_toReal_apply, secondOrderObsPMF_toReal_apply, ht, hr]
  have harg : -x - -p.theta = -(x - p.theta) := by omega
  rw [harg, rademacherSumPMF_neg]
  push_cast
  ring

private lemma secondOrderRisk_bdryPos_eq {n : ℕ} (δ : ℝ → ℝ) (k : Fin (n + 1)) :
    secondOrderRisk n δ (bdryPos n k) =
      ∑ j ∈ Finset.range (n + 1),
        radProb n k.1 j * (δ ((n : ℝ) - 2 * (j : ℝ)) - (k.1 : ℝ) / n) ^ 2 := by
  rw [secondOrderRisk_def]
  have hsupp :
      (∑' x : ℤ, (secondOrderObsPMF (bdryPos n k) x).toReal *
          (δ (x : ℝ) - ((bdryPos n k).theta : ℝ) / n) ^ 2) =
        ∑ x ∈ Finset.Icc (-(n : ℤ)) n,
          (secondOrderObsPMF (bdryPos n k) x).toReal *
            (δ (x : ℝ) - (k.1 : ℝ) / n) ^ 2 := by
    refine tsum_eq_sum fun x hx ↦ ?_
    rw [secondOrderObsPMF_toReal_apply]
    have hzero : (rademacherSumPMF (bdryPos n k).r (x - (bdryPos n k).theta)).toReal = 0 := by
      refine rademacherSumPMF_toReal_eq_zero_of_not_mem _ ?_
      simp only [bdryPos, Finset.mem_Icc] at hx ⊢
      omega
    simp [hzero]
  rw [hsupp]
  have hobs : ∀ x : ℤ,
      (secondOrderObsPMF (bdryPos n k) x).toReal =
        ∑ j ∈ Finset.range (n + 1),
          if x = (n : ℤ) - 2 * (j : ℤ) then radProb n k.1 j else 0 := fun x ↦ by
    rw [secondOrderObsPMF_toReal_apply]
    dsimp only [bdryPos]
    rw [rademacherSumPMF_toReal_eq]
    have hsub : Finset.range (n - k.1 + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range] at hj1 hj2
      rw [radProb_eq_zero_of_lt (n := n) (k := k.1) (j := j) (by omega), ite_self]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjk : j ≤ n - k.1 := by omega
    have hle : k.1 ≤ n := by omega
    have heq : (x - (k.1 : ℤ) = ((n - k.1 : ℕ) : ℤ) - 2 * (j : ℤ)) ↔
        (x = (n : ℤ) - 2 * (j : ℤ)) := by
      omega
    by_cases hx : x - (k.1 : ℤ) = ((n - k.1 : ℕ) : ℤ) - 2 * (j : ℤ)
    · have hx' : x = (n : ℤ) - 2 * (j : ℤ) := heq.mp hx
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx' h), radProb_eq_of_le hjk]
    · have hx' : ¬ x = (n : ℤ) - 2 * (j : ℤ) := fun h ↦ hx (heq.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx')]
  simp_rw [hobs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hmem : (n : ℤ) - 2 * (j : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by
    rw [Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single ((n : ℤ) - 2 * (j : ℤ))]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    push_cast
    rfl
  · intro x _ hx
    rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hx), zero_mul]
  · intro hnot
    exact absurd hmem hnot

/-! ### Discrete Van Trees Inequality (`lemma:discrete_van_trees`) -/

/-- Discrete Van Trees inequality (`lemma:discrete_van_trees`): for any `n ≥ 1`, any entrywise
positive probability vector `ρ` on `{0, …, n}`, and any estimator `δ : ℝ → ℝ`, the Bayes risk
under the symmetric boundary prior `symmetricPriorPMF n ρ hρ` is at least
`(1 - ρ 0)^2 / (n^2 * discreteFisherInfo n ρ)`. -/
theorem discrete_van_trees {n : ℕ} (hn : 1 ≤ n) (ρ : Fin (n + 1) → ℝ)
    (hρ : ProbabilityTheory.IsProbDist ρ) (hpos : ∀ k, 0 < ρ k) (δ : ℝ → ℝ) :
    (1 - ρ 0) ^ 2 / ((n : ℝ) ^ 2 * discreteFisherInfo n ρ) ≤
      ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ p := by
  let δ_refl : ℝ → ℝ := fun x ↦ -δ (-x)
  let δ_odd : ℝ → ℝ := fun x ↦ (δ x - δ (-x)) / 2
  have hodd_symm : ∀ x : ℝ, δ_odd (-x) = -δ_odd x := fun x ↦ by
    dsimp only [δ_odd]; rw [neg_neg]; ring
  have hrisk_refl :
      ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_refl p =
        ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ p := by
    rw [symmetricPriorPMF_sum_eq ρ hρ, symmetricPriorPMF_sum_eq ρ hρ]
    have h0 : secondOrderRisk n δ_refl (bdryPos n 0) = secondOrderRisk n δ (bdryPos n 0) :=
      secondOrderRisk_refl_eq δ (bdryPos n 0) (bdryPos n 0) (by simp [bdryPos]) rfl
    have hpair : ∀ j : Fin n,
        secondOrderRisk n δ_refl (bdryPos n j.succ) + secondOrderRisk n δ_refl (bdryNeg n j) =
          secondOrderRisk n δ (bdryPos n j.succ) + secondOrderRisk n δ (bdryNeg n j) := fun j ↦ by
      have h1 : secondOrderRisk n δ_refl (bdryPos n j.succ) =
          secondOrderRisk n δ (bdryNeg n j) :=
        secondOrderRisk_refl_eq δ (bdryNeg n j) (bdryPos n j.succ)
          (by simp [bdryPos, bdryNeg]) (by simp [bdryPos, bdryNeg])
      have h2 : secondOrderRisk n δ_refl (bdryNeg n j) =
          secondOrderRisk n δ (bdryPos n j.succ) :=
        secondOrderRisk_refl_eq δ (bdryPos n j.succ) (bdryNeg n j)
          (by simp [bdryPos, bdryNeg]) (by simp [bdryPos, bdryNeg])
      rw [h1, h2, add_comm]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpair j]
  have hrisk_odd_le_pt : ∀ p : SignedPoint n,
      secondOrderRisk n δ_odd p ≤
        (secondOrderRisk n δ p + secondOrderRisk n δ_refl p) / 2 := fun p ↦ by
    rw [secondOrderRisk_eq_sum, secondOrderRisk_eq_sum, secondOrderRisk_eq_sum,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hw : 0 ≤ (secondOrderObsPMF p x).toReal := ENNReal.toReal_nonneg
    have hsq : (δ_odd (x : ℝ) - (p.theta : ℝ) / n) ^ 2 ≤
        ((δ (x : ℝ) - (p.theta : ℝ) / n) ^ 2 + (δ_refl (x : ℝ) - (p.theta : ℝ) / n) ^ 2) / 2 := by
      dsimp only [δ_odd, δ_refl]
      have hdiff : ((δ (x : ℝ) - δ (-(x : ℝ))) / 2 - (p.theta : ℝ) / n) =
          ((δ (x : ℝ) - (p.theta : ℝ) / n) + (-δ (-(x : ℝ)) - (p.theta : ℝ) / n)) / 2 := by ring
      rw [hdiff]
      nlinarith [sq_nonneg ((δ (x : ℝ) - (p.theta : ℝ) / n) - (-δ (-(x : ℝ)) - (p.theta : ℝ) / n))]
    calc (secondOrderObsPMF p x).toReal * (δ_odd (x : ℝ) - (p.theta : ℝ) / n) ^ 2
        ≤ (secondOrderObsPMF p x).toReal *
            (((δ (x : ℝ) - (p.theta : ℝ) / n) ^ 2 +
              (δ_refl (x : ℝ) - (p.theta : ℝ) / n) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hsq hw
      _ = ((secondOrderObsPMF p x).toReal * (δ (x : ℝ) - (p.theta : ℝ) / n) ^ 2 +
            (secondOrderObsPMF p x).toReal * (δ_refl (x : ℝ) - (p.theta : ℝ) / n) ^ 2) / 2 := by
          ring
  have hrisk_odd_le :
      ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_odd p ≤
        ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ p := by
    have h1 :
        ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_odd p ≤
          ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal *
            ((secondOrderRisk n δ p + secondOrderRisk n δ_refl p) / 2) :=
      Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_left (hrisk_odd_le_pt p) ENNReal.toReal_nonneg
    have h2 :
        (∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal *
            ((secondOrderRisk n δ p + secondOrderRisk n δ_refl p) / 2)) =
          ((∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ p) +
            ∑ p : SignedPoint n,
              (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_refl p) / 2 := by
      simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    linarith [h1, h2, hrisk_refl]
  have hodd_eq_pos :
      ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_odd p =
        ∑ k : Fin (n + 1), ρ k * secondOrderRisk n δ_odd (bdryPos n k) := by
    rw [symmetricPriorPMF_sum_eq ρ hρ, Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg_pos : secondOrderRisk n δ_odd (bdryNeg n j) =
        secondOrderRisk n δ_odd (bdryPos n j.succ) := by
      have hfn : (fun x : ℝ ↦ -δ_odd (-x)) = δ_odd := funext fun x ↦ by
        rw [hodd_symm, neg_neg]
      have h := secondOrderRisk_refl_eq δ_odd (bdryPos n j.succ) (bdryNeg n j)
        (by simp [bdryPos, bdryNeg]) (by simp [bdryPos, bdryNeg])
      simpa [hfn] using h
    rw [hneg_pos]
    ring
  let gTilde : ℕ → ℝ := fun j ↦ δ_odd ((n : ℝ) - 2 * (j : ℝ))
  let ρSucc : Fin (n + 1) → ℝ := fun k ↦ if h : k.1 + 1 ≤ n then ρ ⟨k.1 + 1, by omega⟩ else 0
  let num : Fin (n + 1) → ℕ → ℝ := fun k j ↦ ρSucc k * radProb n (k.1 + 1) j - ρ k * radProb n k.1 j
  let score : Fin (n + 1) → ℕ → ℝ := fun k j ↦
    if 0 < radProb n k.1 j then num k j / (ρ k * radProb n k.1 j) else 0
  have hrisk_binom :
      ∑ k : Fin (n + 1), ρ k * secondOrderRisk n δ_odd (bdryPos n k) =
        ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (n + 1),
          (ρ k * radProb n k.1 j) * (gTilde j - (k.1 : ℝ) / n) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [secondOrderRisk_bdryPos_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [gTilde]
    ring
  have hweight_score : ∀ (k : Fin (n + 1)) (j : ℕ),
      (ρ k * radProb n k.1 j) * score k j = num k j := fun k j ↦ by
    dsimp only [score]
    by_cases hp : 0 < radProb n k.1 j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hden : ρ k * radProb n k.1 j ≠ 0 := mul_ne_zero (hpos k).ne' hp.ne'
      exact mul_div_cancel₀ _ hden
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      have hnot : ¬ j ≤ n - k.1 := fun hle ↦ hp (radProb_pos_iff.mpr hle)
      have h0 : radProb n k.1 j = 0 := radProb_eq_zero_of_lt (by omega)
      have h01 : radProb n (k.1 + 1) j = 0 := radProb_eq_zero_of_lt (by omega)
      dsimp only [num]
      rw [h0, h01]
      ring
  have hcov :
      ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (n + 1),
          (ρ k * radProb n k.1 j) * (gTilde j - (k.1 : ℝ) / n) * score k j =
        (1 - ρ 0) / n := by
    have hrewrite :
        ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (n + 1),
            (ρ k * radProb n k.1 j) * (gTilde j - (k.1 : ℝ) / n) * score k j =
          (∑ k : Fin (n + 1), ρSucc k * ∑ j ∈ Finset.range (n + 1),
              radProb n (k.1 + 1) j * (gTilde j - (k.1 : ℝ) / n)) -
            ∑ k : Fin (n + 1), ρ k * ∑ j ∈ Finset.range (n + 1),
              radProb n k.1 j * (gTilde j - (k.1 : ℝ) / n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hws := hweight_score k j
      calc (ρ k * radProb n k.1 j) * (gTilde j - (k.1 : ℝ) / n) * score k j
          = ((ρ k * radProb n k.1 j) * score k j) * (gTilde j - (k.1 : ℝ) / n) := by ring
        _ = num k j * (gTilde j - (k.1 : ℝ) / n) := by rw [hws]
        _ = ρSucc k * (radProb n (k.1 + 1) j * (gTilde j - (k.1 : ℝ) / n)) -
              ρ k * (radProb n k.1 j * (gTilde j - (k.1 : ℝ) / n)) := by dsimp only [num]; ring
    have hfirst :
        (∑ k : Fin (n + 1), ρSucc k * ∑ j ∈ Finset.range (n + 1),
            radProb n (k.1 + 1) j * (gTilde j - (k.1 : ℝ) / n)) =
          ∑ m : Fin n, ρ m.succ * ∑ j ∈ Finset.range (n + 1),
            radProb n m.succ.1 j * (gTilde j - (m.1 : ℝ) / n) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ρSucc (Fin.last n) = 0 := by
        dsimp only [ρSucc]
        split_ifs with h
        · simp at h
        · rfl
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsucc : ρSucc m.castSucc = ρ m.succ := by
        dsimp only [ρSucc]
        split_ifs with h
        · rfl
        · exact absurd m.isLt h
      rw [hsucc]
      simp only [Fin.val_castSucc, Fin.val_succ]
    have hzero_mean : ∑ j ∈ Finset.range (n + 1), radProb n 0 j * gTilde j = 0 := by
      let S0 := ∑ j ∈ Finset.range (n + 1), radProb n 0 j * gTilde j
      have hS0 : S0 = -S0 := by
        change S0 = -∑ j ∈ Finset.range (n + 1), radProb n 0 j * gTilde j
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun j hj ↦ ⟨n - j, ?_, ?_⟩) (fun j hj ↦ ?_)
        · simp only [Finset.mem_range] at hj ⊢; omega
        · simp only [Finset.mem_range] at hj₁ hj₂; omega
        · simp only [Finset.mem_range] at hj ⊢; omega
        · simp only [Finset.mem_range] at hj; omega
        · simp only [Finset.mem_range] at hj
          have hjn : j ≤ n := by omega
          have hr1 : radProb n 0 (n - j) = radProb n 0 j := by
            rw [radProb_eq_of_le (by omega), radProb_eq_of_le (by omega), Nat.sub_zero,
              Nat.choose_symm hjn]
          have hg1 : gTilde (n - j) = -gTilde j := by
            dsimp only [gTilde]
            have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
            rw [hcast, show (n : ℝ) - 2 * ((n : ℝ) - (j : ℝ)) = -((n : ℝ) - 2 * (j : ℝ)) by ring,
              hodd_symm]
          rw [hr1, hg1, mul_neg, neg_neg]
      linarith
    have hsecond :
        (∑ k : Fin (n + 1), ρ k * ∑ j ∈ Finset.range (n + 1),
            radProb n k.1 j * (gTilde j - (k.1 : ℝ) / n)) =
          ∑ m : Fin n, ρ m.succ * ∑ j ∈ Finset.range (n + 1),
            radProb n m.succ.1 j * (gTilde j - ((m.1 + 1 : ℕ) : ℝ) / n) := by
      rw [Fin.sum_univ_succ]
      have h0 : ∑ j ∈ Finset.range (n + 1), radProb n (0 : Fin (n + 1)).1 j *
          (gTilde j - ((0 : Fin (n + 1)).1 : ℝ) / n) = 0 := by
        simp [hzero_mean]
      rw [h0, mul_zero, zero_add]
      rfl
    rw [hrewrite, hfirst, hsecond, ← Finset.sum_sub_distrib]
    have hdiff_sum :
        (∑ m : Fin n,
            (ρ m.succ * ∑ j ∈ Finset.range (n + 1),
                radProb n m.succ.1 j * (gTilde j - (m.1 : ℝ) / n) -
              ρ m.succ * ∑ j ∈ Finset.range (n + 1),
                radProb n m.succ.1 j * (gTilde j - ((m.1 + 1 : ℕ) : ℝ) / n))) =
          ∑ m : Fin n, ρ m.succ / n := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hinner :
          (∑ j ∈ Finset.range (n + 1),
              (radProb n m.succ.1 j * (gTilde j - (m.1 : ℝ) / n) -
                radProb n m.succ.1 j * (gTilde j - ((m.1 + 1 : ℕ) : ℝ) / n))) =
            1 / (n : ℝ) := by
        have hstep : ∀ j,
            radProb n m.succ.1 j * (gTilde j - (m.1 : ℝ) / n) -
              radProb n m.succ.1 j * (gTilde j - ((m.1 + 1 : ℕ) : ℝ) / n) =
              radProb n m.succ.1 j * (1 / (n : ℝ)) := fun j ↦ by
          push_cast; ring
        simp_rw [hstep, ← Finset.sum_mul, radProb_sum_eq_one (Nat.le_of_lt_succ m.succ.isLt),
          one_mul]
      rw [hinner, mul_one_div]
    rw [hdiff_sum, ← Finset.sum_div]
    have hrho : ∑ m : Fin n, ρ m.succ = 1 - ρ 0 := by
      have h1 := hρ.sum_eq_one
      rw [Fin.sum_univ_succ] at h1
      linarith
    rw [hrho]
  have hinfo :
      ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (n + 1),
          (ρ k * radProb n k.1 j) * score k j ^ 2 =
        discreteFisherInfo n ρ := by
    have hlast_term :
        ∑ j ∈ Finset.range (n + 1),
            (ρ (Fin.last n) * radProb n (Fin.last n).1 j) * score (Fin.last n) j ^ 2 =
          ((if _ : (Fin.last n).1 + 1 ≤ n then ρ ⟨(Fin.last n).1 + 1, by omega⟩ else 0) -
            ρ (Fin.last n)) ^ 2 / ρ (Fin.last n) := by
      have hnot : ¬ (Fin.last n).1 + 1 ≤ n := by simp
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      have hsingle :
          ∑ j ∈ Finset.range (n + 1),
              (ρ (Fin.last n) * radProb n (Fin.last n).1 j) * score (Fin.last n) j ^ 2 =
            (ρ (Fin.last n) * radProb n (Fin.last n).1 0) * score (Fin.last n) 0 ^ 2 := by
        refine Finset.sum_eq_single 0 (fun j _ hj0 ↦ ?_) (fun hnot0 ↦ by simp at hnot0)
        have hlt : n - (Fin.last n).1 < j := by rw [Fin.val_last, Nat.sub_self]; omega
        rw [radProb_eq_zero_of_lt hlt, mul_zero, zero_mul]
      rw [hsingle]
      have hprob0 : radProb n (Fin.last n).1 0 = 1 := by
        rw [radProb_eq_of_le (Nat.zero_le _)]
        simp
      have hscore0 : score (Fin.last n) 0 = -1 := by
        dsimp only [score, num, ρSucc]
        rw [hprob0, ite_eq_left_iff.mpr (fun h ↦ absurd zero_lt_one h),
          dite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        have hne : ρ (Fin.last n) ≠ 0 := (hpos _).ne'
        rw [zero_mul, zero_sub, mul_one, neg_div, div_self hne]
      rw [hprob0, hscore0]
      have hne : ρ (Fin.last n) ≠ 0 := (hpos _).ne'
      rw [mul_one, neg_one_sq, mul_one, zero_sub, neg_sq, sq, mul_div_cancel_right₀ _ hne]
    have hmid_term : ∀ m : Fin n,
        ∑ j ∈ Finset.range (n + 1),
            (ρ m.castSucc * radProb n m.castSucc.1 j) * score m.castSucc j ^ 2 =
          (ρ m.succ - ρ m.castSucc) ^ 2 / ρ m.castSucc +
            ρ m.succ ^ 2 / (ρ m.castSucc * ((n - m.1 : ℕ) : ℝ)) := fun m ↦ by
      let r : ℕ := n - m.1
      have hr_pos : 0 < r := Nat.sub_pos_of_lt m.isLt
      have hr_cast_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      have hrho_ne : ρ m.castSucc ≠ 0 := (hpos _).ne'
      have hsub : Finset.range (r + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      have hsupp :
          ∑ j ∈ Finset.range (n + 1),
              (ρ m.castSucc * radProb n m.castSucc.1 j) * score m.castSucc j ^ 2 =
            ∑ j ∈ Finset.range (r + 1),
              (ρ m.castSucc * radProb n m.castSucc.1 j) * score m.castSucc j ^ 2 := by
        rw [← Finset.sum_subset hsub]
        intro j hj1 hj2
        simp only [Finset.mem_range] at hj1 hj2
        have hlt : n - m.castSucc.1 < j := by dsimp [r] at hj2; simp; omega
        rw [radProb_eq_zero_of_lt hlt, mul_zero, zero_mul]
      rw [hsupp]
      have hterm : ∀ j ∈ Finset.range (r + 1),
          (ρ m.castSucc * radProb n m.castSucc.1 j) * score m.castSucc j ^ 2 =
            ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) *
              (ρ m.castSucc *
                ((ρ m.succ - ρ m.castSucc) / ρ m.castSucc +
                  (ρ m.succ / (ρ m.castSucc * (r : ℝ))) * ((r : ℝ) - 2 * (j : ℝ))) ^ 2) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjr : j ≤ n - m.castSucc.1 := by dsimp only [r] at hj; simp; omega
        have hpos_rad : 0 < radProb n m.castSucc.1 j := radProb_pos_iff.mpr hjr
        have hrad_val : radProb n m.castSucc.1 j = (2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ) := by
          rw [radProb_eq_of_le hjr]
          rfl
        have hsucc_id := radProb_succ_identity (n := n) (k := m.castSucc.1) m.isLt (j := j)
        have hnum_eq : num m.castSucc j =
            radProb n m.castSucc.1 j *
              ((ρ m.succ - ρ m.castSucc) +
                (ρ m.succ / (r : ℝ)) * ((r : ℝ) - 2 * (j : ℝ))) := by
          dsimp only [num, ρSucc]
          have hρsucc_val :
              (if h : m.castSucc.1 + 1 ≤ n then ρ ⟨m.castSucc.1 + 1, by omega⟩ else 0) =
                ρ m.succ := by
            split_ifs with hm
            · rfl
            · exact absurd m.isLt hm
          rw [hρsucc_val]
          have hrad_succ : radProb n (m.castSucc.1 + 1) j =
              (2 * ((r : ℝ) - (j : ℝ)) / (r : ℝ)) * radProb n m.castSucc.1 j := by
            rw [div_mul_eq_mul_div, eq_div_iff hr_cast_ne, mul_comm]
            have := hsucc_id
            dsimp only [r] at *
            simpa [Fin.val_castSucc] using this
          rw [hrad_succ]
          field_simp [hr_cast_ne]
          ring
        have hscore_eq : score m.castSucc j =
            (ρ m.succ - ρ m.castSucc) / ρ m.castSucc +
              (ρ m.succ / (ρ m.castSucc * (r : ℝ))) * ((r : ℝ) - 2 * (j : ℝ)) := by
          dsimp only [score]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos_rad h), hnum_eq]
          have hrad_ne : radProb n m.castSucc.1 j ≠ 0 := hpos_rad.ne'
          field_simp [hrho_ne, hrad_ne, hr_cast_ne]
        rw [hscore_eq, ← hrad_val]
        ring
      rw [Finset.sum_congr rfl hterm]
      let A : ℝ := (ρ m.succ - ρ m.castSucc) / ρ m.castSucc
      let B : ℝ := ρ m.succ / (ρ m.castSucc * (r : ℝ))
      have hexp : ∀ j : ℕ,
          ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) *
              (ρ m.castSucc * (A + B * ((r : ℝ) - 2 * (j : ℝ))) ^ 2) =
            (ρ m.castSucc * A ^ 2) * ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) +
              (2 * ρ m.castSucc * A * B) *
                (((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ))) +
              (ρ m.castSucc * B ^ 2) *
                (((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ)) ^ 2) :=
        fun j ↦ by ring
      have hsum0 : ∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ) = 1 := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
          zpow_neg, zpow_natCast]
        exact inv_mul_cancel₀ (by positivity)
      have hs0 :
          (∑ j ∈ Finset.range (r + 1),
              (ρ m.castSucc * A ^ 2) * ((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ))) =
            ρ m.castSucc * A ^ 2 := by
        rw [← Finset.mul_sum, hsum0, mul_one]
      have hs1 :
          (∑ j ∈ Finset.range (r + 1),
              (2 * ρ m.castSucc * A * B) *
                (((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ)))) = 0 := by
        rw [← Finset.mul_sum, radProb_mean_centered r, mul_zero]
      have hs2 :
          (∑ j ∈ Finset.range (r + 1),
              (ρ m.castSucc * B ^ 2) *
                (((2 : ℝ) ^ (-(r : ℤ)) * (r.choose j : ℝ)) * ((r : ℝ) - 2 * (j : ℝ)) ^ 2)) =
            ρ m.castSucc * B ^ 2 * r := by
        rw [← Finset.mul_sum, radProb_second_moment r]
      rw [Finset.sum_congr rfl fun j _ ↦ hexp j, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hs0, hs1, hs2]
      dsimp only [A, B, r]
      field_simp [hrho_ne, hr_cast_ne]
      ring
    rw [Fin.sum_univ_castSucc, hlast_term]
    rw [show (∑ i : Fin n, ∑ j ∈ Finset.range (n + 1),
          (ρ i.castSucc * radProb n i.castSucc.1 j) * score i.castSucc j ^ 2) =
        ∑ m : Fin n, ((ρ m.succ - ρ m.castSucc) ^ 2 / ρ m.castSucc +
          ρ m.succ ^ 2 / (ρ m.castSucc * ((n - m.1 : ℕ) : ℝ)))
      from Finset.sum_congr rfl fun m _ ↦ hmid_term m]
    rw [Finset.sum_add_distrib, add_right_comm, discreteFisherInfo_def]
    congr 1
    rw [Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2
    split_ifs with hm
    · rfl
    · exact absurd m.isLt hm
  let S : Finset (Fin (n + 1) × ℕ) := Finset.univ ×ˢ Finset.range (n + 1)
  let u : Fin (n + 1) × ℕ → ℝ := fun kj ↦
    Real.sqrt (ρ kj.1 * radProb n kj.1.1 kj.2) * (gTilde kj.2 - (kj.1.1 : ℝ) / n)
  let v : Fin (n + 1) × ℕ → ℝ := fun kj ↦
    Real.sqrt (ρ kj.1 * radProb n kj.1.1 kj.2) * score kj.1 kj.2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S u v
  have hprod_uv : ∑ kj ∈ S, u kj * v kj = (1 - ρ 0) / n := by
    rw [← hcov, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u, v]
    have hnn : 0 ≤ ρ k * radProb n k.1 j := mul_nonneg (hpos k).le (radProb_nonneg n k.1 j)
    calc (Real.sqrt (ρ k * radProb n k.1 j) * (gTilde j - (k.1 : ℝ) / n)) *
            (Real.sqrt (ρ k * radProb n k.1 j) * score k j)
        = (Real.sqrt (ρ k * radProb n k.1 j) * Real.sqrt (ρ k * radProb n k.1 j)) *
            (gTilde j - (k.1 : ℝ) / n) * score k j := by ring
      _ = (ρ k * radProb n k.1 j) * (gTilde j - (k.1 : ℝ) / n) * score k j := by
          rw [Real.mul_self_sqrt hnn]
  have hsq_u : ∑ kj ∈ S, u kj ^ 2 =
      ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_odd p := by
    rw [hodd_eq_pos, hrisk_binom, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u]
    have hnn : 0 ≤ ρ k * radProb n k.1 j := mul_nonneg (hpos k).le (radProb_nonneg n k.1 j)
    rw [mul_pow, Real.sq_sqrt hnn]
  have hsq_v : ∑ kj ∈ S, v kj ^ 2 = discreteFisherInfo n ρ := by
    rw [← hinfo, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [v]
    have hnn : 0 ≤ ρ k * radProb n k.1 j := mul_nonneg (hpos k).le (radProb_nonneg n k.1 j)
    rw [mul_pow, Real.sq_sqrt hnn]
  rw [hprod_uv, hsq_u, hsq_v] at hCS
  have hI_pos : 0 < discreteFisherInfo n ρ := discreteFisherInfo_pos ρ hpos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : (1 - ρ 0) ^ 2 / ((n : ℝ) ^ 2 * discreteFisherInfo n ρ) ≤
      ∑ p : SignedPoint n, (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_odd p := by
    rw [div_pow] at hCS
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hI_pos)]
    have h1 : (1 - ρ 0) ^ 2 / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (1 - ρ 0) ^ 2 :=
      div_mul_cancel₀ _ (sq_pos_of_pos hn_pos).ne'
    calc (1 - ρ 0) ^ 2
        = ((1 - ρ 0) ^ 2 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := h1.symm
      _ ≤ (∑ p : SignedPoint n,
              (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_odd p) *
            discreteFisherInfo n ρ * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hCS (sq_nonneg _)
      _ = (∑ p : SignedPoint n,
              (symmetricPriorPMF n ρ hρ p).toReal * secondOrderRisk n δ_odd p) *
            ((n : ℝ) ^ 2 * discreteFisherInfo n ρ) := by ring
  exact hdiv.trans hrisk_odd_le

end Papers.arxiv_2608_13822

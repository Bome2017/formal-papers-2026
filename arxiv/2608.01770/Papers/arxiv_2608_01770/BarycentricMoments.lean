module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barycentric Moment Measures and Endpoint Concentration (Section 3.1.1)

This module formalizes the barycentric cancellation and endpoint concentration lemmas from
Section 3.1 of *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller
Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `baryNode`, `baryWeight`, `baryEvenMass`, `baryOddMass`, `baryProb0`, `baryProb1`: power-spaced
  nodes `x_j = j^M`, barycentric weights (`eq:bary-weights`), and normalized sign-class weights.

## Main results

* `barycentric_cancellation`: barycentric cancellation (`lem:bary-cancel`) and alternating signs.
* `endpoint_concentration`: endpoint concentration (`lem:endpoint-concentration`) and rescaling.
-/

public section

open Polynomial Filter
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Barycentric moment measures (`lem:bary-cancel`, `lem:endpoint-concentration`) -/

section Barycentric

/-- Power-spaced interpolation node `x_j = j^M`. -/
def baryNode (M : ℕ) (j : ℕ) : ℝ := (j : ℝ) ^ M

/-- Barycentric weight `w_j = (∏_{ℓ ≠ j} (x_j - x_ℓ))⁻¹` (`eq:bary-weights`). -/
noncomputable def baryWeight (K M : ℕ) (j : Fin (K + 2)) : ℝ :=
  (∏ l ∈ Finset.univ.erase j, (baryNode M j - baryNode M l))⁻¹

/-- Total absolute weight on even indices (containing `j = 0`). -/
noncomputable def baryEvenMass (K M : ℕ) : ℝ :=
  ∑ j : Fin (K + 2), if Even (j : ℕ) then |baryWeight K M j| else 0

/-- Total absolute weight on odd indices (containing `j = 1`). -/
noncomputable def baryOddMass (K M : ℕ) : ℝ :=
  ∑ j : Fin (K + 2), if Odd (j : ℕ) then |baryWeight K M j| else 0

/-- Normalized probability weight on the sign class containing `j = 0` (`ν₀`). -/
noncomputable def baryProb0 (K M : ℕ) (j : Fin (K + 2)) : ℝ :=
  (if Even (j : ℕ) then |baryWeight K M j| else 0) / baryEvenMass K M

/-- Normalized probability weight on the sign class containing `j = 1` (`ν₁`). -/
noncomputable def baryProb1 (K M : ℕ) (j : Fin (K + 2)) : ℝ :=
  (if Odd (j : ℕ) then |baryWeight K M j| else 0) / baryOddMass K M

theorem baryNode_zero {M : ℕ} (hM : 1 ≤ M) : baryNode M 0 = 0 := by
  unfold baryNode
  simp [zero_pow (by omega : M ≠ 0)]

private theorem baryNode_strictMono {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (baryNode M) := by
  intro a b hab
  unfold baryNode
  exact pow_lt_pow_left₀ (Nat.cast_lt.mpr hab) (Nat.cast_nonneg a) (by omega)

private theorem baryNode_injOn {K M : ℕ} (hM : 1 ≤ M) :
    Set.InjOn (fun j : Fin (K + 2) ↦ baryNode M j) (Finset.univ : Finset (Fin (K + 2))) := by
  intro a _ b _ hab
  exact Fin.ext ((baryNode_strictMono hM).injective hab)

theorem baryWeight_ne_zero {K M : ℕ} (hM : 1 ≤ M) (j : Fin (K + 2)) :
    baryWeight K M j ≠ 0 := by
  unfold baryWeight
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_)
  intro heq
  exact (Finset.mem_erase.mp hl).1 (Fin.ext ((baryNode_strictMono hM).injective heq)).symm

/-- Exact sign formula for barycentric weights: `(-1)^(K + 1 - j) * w_j = |w_j| > 0`. -/
theorem baryWeight_sign {K M : ℕ} (hM : 1 ≤ M) (j : Fin (K + 2)) :
    (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * baryWeight K M j = |baryWeight K M j| ∧
    0 < |baryWeight K M j| := by
  have hne := baryWeight_ne_zero (K := K) hM j
  have hpos : 0 < |baryWeight K M j| := abs_pos.mpr hne
  refine ⟨?_, hpos⟩
  set P : ℝ := ∏ l ∈ Finset.univ.erase j, (baryNode M j - baryNode M l)
  have hP_sign : (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * P = |P| := by
    have hsplit : (Finset.univ.erase j : Finset (Fin (K + 2))) =
        (Finset.univ.filter fun l : Fin (K + 2) ↦ l < j) ∪
        (Finset.univ.filter fun l : Fin (K + 2) ↦ j < l) := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter fun l : Fin (K + 2) ↦ l < j)
        (Finset.univ.filter fun l : Fin (K + 2) ↦ j < l) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hcard : (Finset.univ.filter fun l : Fin (K + 2) ↦ j < l).card = K + 1 - (j : ℕ) := by
      have hbij : (Finset.univ.filter fun l : Fin (K + 2) ↦ j < l).card =
          (Finset.Ioo (j : ℕ) (K + 2)).card := by
        refine Finset.card_bij (fun l _ ↦ (l : ℕ)) ?_ ?_ ?_
        · intro l hl
          exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro n hn
          rcases Finset.mem_Ioo.mp hn with ⟨h1, h2⟩
          exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]
      omega
    have hpos1 : 0 < ∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ l < j),
        (baryNode M j - baryNode M l) := by
      refine Finset.prod_pos fun l hl ↦ sub_pos.mpr ?_
      exact baryNode_strictMono hM (Finset.mem_filter.mp hl).2
    have hneg2 : (-1 : ℝ) ^ (K + 1 - (j : ℕ)) *
        (∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ j < l),
          (baryNode M j - baryNode M l)) =
        ∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ j < l),
          (baryNode M l - baryNode M j) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ by ring
    have hpos2 : 0 < ∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ j < l),
        (baryNode M l - baryNode M j) := by
      refine Finset.prod_pos fun l hl ↦ sub_pos.mpr ?_
      exact baryNode_strictMono hM (Finset.mem_filter.mp hl).2
    have hP_eq : (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * P =
        (∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ l < j),
          (baryNode M j - baryNode M l)) *
        (∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ j < l),
          (baryNode M l - baryNode M j)) := by
      dsimp [P]
      rw [hsplit, Finset.prod_union hdisj, ← hneg2]
      ring
    have hnonneg : 0 ≤ (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * P := by
      rw [hP_eq]; exact (mul_pos hpos1 hpos2).le
    rw [← abs_of_nonneg hnonneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  change (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * P⁻¹ = |P⁻¹|
  rw [abs_inv]
  have hP0 : P ≠ 0 := by
    intro h0; exact hne (by simp [baryWeight, P, h0])
  have hsq : ((-1 : ℝ) ^ (K + 1 - (j : ℕ))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : |P| * ((-1 : ℝ) ^ (K + 1 - (j : ℕ)) * P⁻¹) = 1 := by
    rw [← hP_sign]
    have : ((-1 : ℝ) ^ (K + 1 - (j : ℕ)) * P) * ((-1 : ℝ) ^ (K + 1 - (j : ℕ)) * P⁻¹) =
        ((-1 : ℝ) ^ (K + 1 - (j : ℕ))) ^ 2 * (P * P⁻¹) := by ring
    rw [this, hsq, mul_inv_cancel₀ hP0, one_mul]
  exact eq_inv_of_mul_eq_one_right h1

/-- **Lemma 3.2 (Barycentric cancellation, `lem:bary-cancel`)**: for every polynomial `P` of
degree at most `K`, `∑_{j=0}^{K+1} w_j P(x_j) = 0`. -/
theorem barycentric_cancellation {K M : ℕ} (hM : 1 ≤ M)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ K) :
    ∑ j : Fin (K + 2), baryWeight K M j * P.eval (baryNode M j) = 0 := by
  let v : Fin (K + 2) → ℝ := fun j ↦ baryNode M j
  have hvinj : Set.InjOn v (Finset.univ : Finset (Fin (K + 2))) := baryNode_injOn hM
  have hdeg : P.degree < (Finset.univ : Finset (Fin (K + 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le (Nat.le_succ_of_le hP))
  have hinterp : Lagrange.interpolate Finset.univ v (fun j ↦ P.eval (v j)) = P :=
    (Lagrange.eq_interpolate hvinj hdeg).symm
  have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff (K + 1)) hinterp
  have hPcoeff : P.coeff (K + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hPcoeff, Lagrange.interpolate_apply] at hcoeff
  have hsum_coeff :
      (∑ i : Fin (K + 2), C (P.eval (v i)) * Lagrange.basis Finset.univ v i).coeff (K + 1) =
      ∑ i : Fin (K + 2), (C (P.eval (v i)) * Lagrange.basis Finset.univ v i).coeff (K + 1) := by
    simp
  rw [hsum_coeff] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, mul_comm]
  congr 1
  have hbasis_deg : (Lagrange.basis Finset.univ v j).natDegree = K + 1 := by
    rw [Lagrange.natDegree_basis hvinj (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hbasis_deg, ← Polynomial.leadingCoeff, Lagrange.basis, Polynomial.leadingCoeff_prod]
  unfold baryWeight
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X_sub_C, mul_one]

/-- The even and odd sign-class total masses are equal and strictly positive. -/
theorem baryEvenMass_eq_baryOddMass {K M : ℕ} (hM : 1 ≤ M) :
    baryEvenMass K M = baryOddMass K M ∧ 0 < baryEvenMass K M := by
  have h0 := barycentric_cancellation (K := K) hM 1 (by simp)
  have hsign (j : Fin (K + 2)) :
      baryWeight K M j = (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * |baryWeight K M j| := by
    have h := (baryWeight_sign (K := K) hM j).1
    have hsq : ((-1 : ℝ) ^ (K + 1 - (j : ℕ))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc
      baryWeight K M j = ((-1 : ℝ) ^ (K + 1 - (j : ℕ))) ^ 2 * baryWeight K M j := by
        rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * ((-1 : ℝ) ^ (K + 1 - (j : ℕ)) * baryWeight K M j) := by
        ring
      _ = (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * |baryWeight K M j| := by rw [h]
  have hsplit : (-1 : ℝ) ^ (K + 1) * (baryEvenMass K M - baryOddMass K M) = 0 := by
    rw [← h0]
    simp only [Polynomial.eval_one, mul_one, baryEvenMass, baryOddMass, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [hsign j]
    rcases Nat.even_or_odd (j : ℕ) with he | ho
    · have hno : ¬ Odd (j : ℕ) := Nat.not_odd_iff_even.mpr he
      simp only [he, hno, ↓reduceIte, sub_zero]
      have hpar : (-1 : ℝ) ^ (K + 1 - (j : ℕ)) = (-1 : ℝ) ^ (K + 1) := by
        obtain ⟨t, ht⟩ := he
        have hjle : (j : ℕ) ≤ K + 1 := Nat.lt_succ_iff.mp j.isLt
        have hK1 : K + 1 = (K + 1 - (j : ℕ)) + 2 * t := by omega
        conv_rhs => rw [hK1, pow_add, pow_mul]
        norm_num
      rw [hpar]
    · have hne : ¬ Even (j : ℕ) := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ho, ↓reduceIte, zero_sub, mul_neg]
      have hpar : (-1 : ℝ) ^ (K + 1 - (j : ℕ)) = -((-1 : ℝ) ^ (K + 1)) := by
        obtain ⟨t, ht⟩ := ho
        have hjle : (j : ℕ) ≤ K + 1 := Nat.lt_succ_iff.mp j.isLt
        have hK1 : K + 1 = (K + 1 - (j : ℕ)) + (2 * t + 1) := by omega
        conv_rhs => rw [hK1, pow_add, pow_add, pow_mul]
        norm_num
      rw [hpar, neg_mul]
  have heq : baryEvenMass K M = baryOddMass K M := by
    have hpow : (-1 : ℝ) ^ (K + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsplit).resolve_left hpow)
  have hpos : 0 < baryEvenMass K M := by
    unfold baryEvenMass
    have h0pos : 0 < |baryWeight K M 0| := (baryWeight_sign hM 0).2
    have hle : |baryWeight K M 0| ≤
        ∑ j : Fin (K + 2), if Even (j : ℕ) then |baryWeight K M j| else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin (K + 2) ↦ if Even (j : ℕ) then |baryWeight K M j| else 0)
        (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (0 : Fin (K + 2)))
      simpa using hsingle
    linarith
  exact ⟨heq, hpos⟩

/-- The two barycentric probability distributions `baryProb0` and `baryProb1` are nonnegative,
sum to `1`, and have identical moments through degree `K` (`lem:bary-cancel`). -/
theorem baryProb_properties {K M : ℕ} (hM : 1 ≤ M) :
    (∀ j, 0 ≤ baryProb0 K M j) ∧
    (∀ j, 0 ≤ baryProb1 K M j) ∧
    (∑ j, baryProb0 K M j = 1) ∧
    (∑ j, baryProb1 K M j = 1) ∧
    (∀ k ≤ K, ∑ j, baryProb0 K M j * (baryNode M j) ^ k =
      ∑ j, baryProb1 K M j * (baryNode M j) ^ k) := by
  obtain ⟨hmass_eq, hmass_pos⟩ := baryEvenMass_eq_baryOddMass (K := K) hM
  have hodd_pos : 0 < baryOddMass K M := hmass_eq ▸ hmass_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j; unfold baryProb0; exact div_nonneg (by split_ifs <;> positivity) hmass_pos.le
  · intro j; unfold baryProb1; exact div_nonneg (by split_ifs <;> positivity) hodd_pos.le
  · unfold baryProb0
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hmass_pos)
  · unfold baryProb1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hodd_pos)
  · intro k hk
    have hcancel := barycentric_cancellation (K := K) hM (X ^ k)
      (by simpa [Polynomial.natDegree_X_pow] using hk)
    have hsign (j : Fin (K + 2)) :
        baryWeight K M j = (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * |baryWeight K M j| := by
      have h := (baryWeight_sign (K := K) hM j).1
      have hsq : ((-1 : ℝ) ^ (K + 1 - (j : ℕ))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc
        baryWeight K M j = ((-1 : ℝ) ^ (K + 1 - (j : ℕ))) ^ 2 * baryWeight K M j := by
          rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * ((-1 : ℝ) ^ (K + 1 - (j : ℕ)) * baryWeight K M j) := by
          ring
        _ = (-1 : ℝ) ^ (K + 1 - (j : ℕ)) * |baryWeight K M j| := by rw [h]
    have hdiff :
        (-1 : ℝ) ^ (K + 1) *
        ((∑ j : Fin (K + 2), (if Even (j : ℕ) then |baryWeight K M j| else 0) *
            (baryNode M j) ^ k) -
         (∑ j : Fin (K + 2), (if Odd (j : ℕ) then |baryWeight K M j| else 0) *
            (baryNode M j) ^ k)) = 0 := by
      conv_rhs => rw [← hcancel]
      simp only [Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_rhs => rw [hsign j]
      rcases Nat.even_or_odd (j : ℕ) with he | ho
      · have hno : ¬ Odd (j : ℕ) := Nat.not_odd_iff_even.mpr he
        simp only [he, hno, ↓reduceIte, zero_mul, sub_zero]
        have hpar : (-1 : ℝ) ^ (K + 1 - (j : ℕ)) = (-1 : ℝ) ^ (K + 1) := by
          obtain ⟨t, ht⟩ := he
          have hjle : (j : ℕ) ≤ K + 1 := Nat.lt_succ_iff.mp j.isLt
          have hK1 : K + 1 = (K + 1 - (j : ℕ)) + 2 * t := by omega
          conv_rhs => rw [hK1, pow_add, pow_mul]
          norm_num
        rw [hpar]; ring
      · have hne : ¬ Even (j : ℕ) := Nat.not_even_iff_odd.mpr ho
        simp only [hne, ho, ↓reduceIte, zero_mul, zero_sub]
        have hpar : (-1 : ℝ) ^ (K + 1 - (j : ℕ)) = -((-1 : ℝ) ^ (K + 1)) := by
          obtain ⟨t, ht⟩ := ho
          have hjle : (j : ℕ) ≤ K + 1 := Nat.lt_succ_iff.mp j.isLt
          have hK1 : K + 1 = (K + 1 - (j : ℕ)) + (2 * t + 1) := by omega
          conv_rhs => rw [hK1, pow_add, pow_add, pow_mul]
          norm_num
        rw [hpar]; ring
    have hpow : (-1 : ℝ) ^ (K + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsum_eq :
        ∑ j : Fin (K + 2), (if Even (j : ℕ) then |baryWeight K M j| else 0) *
          (baryNode M j) ^ k =
        ∑ j : Fin (K + 2), (if Odd (j : ℕ) then |baryWeight K M j| else 0) *
          (baryNode M j) ^ k :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpow)
    unfold baryProb0 baryProb1
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hmass_eq, hsum_eq]

/-! #### Quantitative estimates for endpoint concentration (`lem:endpoint-concentration`) -/

private lemma neg_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have h3 : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [ne_of_gt h1]; ring
  rw [h3] at h2
  have h4 : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ h1]; nlinarith
  exact h2.trans h4

private lemma sum_Icc_inv_pow_le {q j N : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) :
    ∑ l ∈ Finset.Icc (j + 1) N, ((l : ℝ) ^ q)⁻¹ ≤
      ((q : ℝ) - 1)⁻¹ * ((j : ℝ) ^ (q - 1))⁻¹ := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hstep (l : ℕ) (hl : 2 ≤ l) :
      ((q : ℝ) - 1) * ((l : ℝ) ^ q)⁻¹ ≤
        (((l - 1 : ℕ) : ℝ) ^ (q - 1))⁻¹ - ((l : ℝ) ^ (q - 1))⁻¹ := by
    have hl_pos : (0 : ℝ) < l := by positivity
    have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < l - 1)
    have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    have hbern : 1 + ((q - 1 : ℕ) : ℝ) * (((l - 1 : ℕ) : ℝ)⁻¹) ≤
        (1 + ((l - 1 : ℕ) : ℝ)⁻¹) ^ (q - 1) :=
      one_add_mul_le_pow (by linarith [inv_nonneg.mpr hl1_pos.le]) (q - 1)
    have hratio : 1 + ((l - 1 : ℕ) : ℝ)⁻¹ = (l : ℝ) / ((l - 1 : ℕ) : ℝ) := by
      rw [hcast]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < (l : ℝ) - 1)]; ring
    rw [hratio, div_pow] at hbern
    have hqcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hqcast] at hbern
    have hinv_le : ((l : ℝ)⁻¹) ≤ ((l - 1 : ℕ) : ℝ)⁻¹ := by
      rw [inv_le_inv₀ hl_pos hl1_pos, hcast]; linarith
    have h1 : 1 + ((q : ℝ) - 1) * (l : ℝ)⁻¹ ≤
        (l : ℝ) ^ (q - 1) / ((l - 1 : ℕ) : ℝ) ^ (q - 1) := by
      have hm := mul_le_mul_of_nonneg_left hinv_le hq1_pos.le
      linarith
    have hpow_pos : (0 : ℝ) < (l : ℝ) ^ (q - 1) := pow_pos hl_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpow_pos.le)
    have hqpow : (l : ℝ)⁻¹ * ((l : ℝ) ^ (q - 1))⁻¹ = ((l : ℝ) ^ q)⁻¹ := by
      rw [← mul_inv, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hdiv : (l : ℝ) ^ (q - 1) / ((l - 1 : ℕ) : ℝ) ^ (q - 1) * ((l : ℝ) ^ (q - 1))⁻¹ =
        (((l - 1 : ℕ) : ℝ) ^ (q - 1))⁻¹ := by
      field_simp [ne_of_gt hpow_pos, ne_of_gt (pow_pos hl1_pos (q - 1))]
    rw [add_mul, one_mul, mul_assoc, hqpow, hdiv] at hmul
    linarith
  have htel :
      ∑ l ∈ Finset.Icc (j + 1) N,
        ((((l - 1 : ℕ) : ℝ) ^ (q - 1))⁻¹ - ((l : ℝ) ^ (q - 1))⁻¹) ≤
      ((j : ℝ) ^ (q - 1))⁻¹ := by
    by_cases hlt : N < j + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · push Not at hlt
      have hshift :
          ∑ l ∈ Finset.Icc (j + 1) N,
            ((((l - 1 : ℕ) : ℝ) ^ (q - 1))⁻¹ - ((l : ℝ) ^ (q - 1))⁻¹) =
          ∑ k ∈ Finset.range (N - j),
            ((((j + k : ℕ) : ℝ) ^ (q - 1))⁻¹ - (((j + (k + 1) : ℕ) : ℝ) ^ (q - 1))⁻¹) := by
        refine Finset.sum_bij (fun l _ ↦ l - (j + 1)) ?_ ?_ ?_ ?_
        · intro l hl
          rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
          rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
          omega
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨j + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro l hl
          rcases Finset.mem_Icc.mp hl with ⟨h1, _⟩
          have e1 : l - 1 = j + (l - (j + 1)) := by omega
          have e2 : l = j + (l - (j + 1) + 1) := by omega
          congr 1
          · congr 2; exact_mod_cast e1
          · congr 2; exact_mod_cast e2
      rw [hshift, Finset.sum_range_sub']
      simp only [add_zero]
      have hnonneg : (0 : ℝ) ≤ (((j + (N - j) : ℕ) : ℝ) ^ (q - 1))⁻¹ := by positivity
      linarith
  have hsum :
      ((q : ℝ) - 1) * ∑ l ∈ Finset.Icc (j + 1) N, ((l : ℝ) ^ q)⁻¹ ≤
        ((j : ℝ) ^ (q - 1))⁻¹ := by
    rw [Finset.mul_sum]
    calc
      ∑ l ∈ Finset.Icc (j + 1) N, ((q : ℝ) - 1) * ((l : ℝ) ^ q)⁻¹
        ≤ ∑ l ∈ Finset.Icc (j + 1) N,
            ((((l - 1 : ℕ) : ℝ) ^ (q - 1))⁻¹ - ((l : ℝ) ^ (q - 1))⁻¹) :=
          Finset.sum_le_sum fun l hl ↦ hstep l (by have := (Finset.mem_Icc.mp hl).1; omega)
      _ ≤ ((j : ℝ) ^ (q - 1))⁻¹ := htel
  rwa [← le_div_iff₀' hq1_pos, div_eq_inv_mul] at hsum

private lemma tsum_inv_sq_succ_le_two :
    (∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ≤ 2 := by
  have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
    cases N with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : ((((0 + 1 : ℕ) : ℝ) ^ 2)⁻¹) = 1 := by norm_num
      rw [h0]
      have hle :
          ∑ k ∈ Finset.range m, ((((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
          ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have h2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hdiff : (((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹ =
            (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))⁻¹ := by
          field_simp [ne_of_gt h1, ne_of_gt h2]; rw [hcast]; ring
        rw [hdiff]
        exact inv_anti₀ (mul_pos h1 h2) (by
          have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
          nlinarith)
      have htel :
          ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹) =
          1 - (((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ))⁻¹)) m
        have heq :
            ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹) =
            ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 1 + 1 : ℕ) : ℝ))⁻¹) :=
          Finset.sum_congr rfl fun k _ ↦ by rfl
        rw [heq, hsub]; norm_num
      have hpos_m : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith
  exact Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hpartial

private lemma log_B_le {K M j : ℕ} (hM : 2 ≤ M) (hj : 1 ≤ j) :
    ∑ l ∈ Finset.Icc (j + 1) (K + 1), (-Real.log (1 - ((j : ℝ) / (l : ℝ)) ^ M)) ≤
      (4 / (M : ℝ)) * (j : ℝ) := by
  have hterm (l : ℕ) (hl : l ∈ Finset.Icc (j + 1) (K + 1)) :
      HasSum (fun n : ℕ ↦ (((j : ℝ) / (l : ℝ)) ^ M) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (-Real.log (1 - ((j : ℝ) / (l : ℝ)) ^ M)) := by
    have hjl_lt : (j : ℝ) / (l : ℝ) < 1 := by
      have hl_pos : (0 : ℝ) < l := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hl).1; omega : 0 < l)
      rw [div_lt_one hl_pos]
      exact_mod_cast (by have := (Finset.mem_Icc.mp hl).1; omega : j < l)
    have hjl_nonneg : 0 ≤ (j : ℝ) / (l : ℝ) := by positivity
    have hpow_lt : ((j : ℝ) / (l : ℝ)) ^ M < 1 := pow_lt_one₀ hjl_nonneg hjl_lt (by omega)
    have habs : |((j : ℝ) / (l : ℝ)) ^ M| < 1 := by
      rw [abs_of_nonneg (pow_nonneg hjl_nonneg M)]; exact hpow_lt
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum_hasSum :
      HasSum (fun n : ℕ ↦ ∑ l ∈ Finset.Icc (j + 1) (K + 1),
        (((j : ℝ) / (l : ℝ)) ^ M) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (∑ l ∈ Finset.Icc (j + 1) (K + 1), (-Real.log (1 - ((j : ℝ) / (l : ℝ)) ^ M))) :=
    hasSum_sum fun l hl ↦ hterm l hl
  rw [← hsum_hasSum.tsum_eq]
  have hbound (n : ℕ) :
      (∑ l ∈ Finset.Icc (j + 1) (K + 1),
        (((j : ℝ) / (l : ℝ)) ^ M) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ≤
      (2 * (j : ℝ) / (M : ℝ)) * ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hrewrite :
        (∑ l ∈ Finset.Icc (j + 1) (K + 1),
          (((j : ℝ) / (l : ℝ)) ^ M) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        (((j : ℝ) ^ (M * (n + 1))) / ((n + 1 : ℕ) : ℝ)) *
          ∑ l ∈ Finset.Icc (j + 1) (K + 1), ((l : ℝ) ^ (M * (n + 1)))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← pow_mul, div_pow]
      ring
    rw [hrewrite]
    have hq : 2 ≤ M * (n + 1) := by nlinarith
    have htel := sum_Icc_inv_pow_le (N := K + 1) hq hj
    have hMn_sub : ((M : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ≤ ((M * (n + 1) : ℕ) : ℝ) - 1 := by
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      push_cast
      nlinarith
    have hMn_pos : (0 : ℝ) < ((M : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) := by positivity
    have hinv_le : (((M * (n + 1) : ℕ) : ℝ) - 1)⁻¹ ≤
        (((M : ℝ) / 2) * ((n + 1 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ hMn_pos hMn_sub
    have hpow_cancel :
        (j : ℝ) ^ (M * (n + 1)) * ((j : ℝ) ^ (M * (n + 1) - 1))⁻¹ = (j : ℝ) := by
      have hjpos : (j : ℝ) ≠ 0 := by positivity
      have h1 : (j : ℝ) ^ (M * (n + 1)) = (j : ℝ) ^ (M * (n + 1) - 1) * (j : ℝ) := by
        conv_lhs => rw [show M * (n + 1) = (M * (n + 1) - 1) + 1 by omega, pow_succ]
      rw [h1]
      field_simp [hjpos]
    calc
      ((j : ℝ) ^ (M * (n + 1)) / ((n + 1 : ℕ) : ℝ)) *
          ∑ l ∈ Finset.Icc (j + 1) (K + 1), ((l : ℝ) ^ (M * (n + 1)))⁻¹
        ≤ ((j : ℝ) ^ (M * (n + 1)) / ((n + 1 : ℕ) : ℝ)) *
            ((((M * (n + 1) : ℕ) : ℝ) - 1)⁻¹ * ((j : ℝ) ^ (M * (n + 1) - 1))⁻¹) :=
          mul_le_mul_of_nonneg_left htel (by positivity)
      _ = ((j : ℝ) ^ (M * (n + 1)) * ((j : ℝ) ^ (M * (n + 1) - 1))⁻¹) /
            ((n + 1 : ℕ) : ℝ) * (((M * (n + 1) : ℕ) : ℝ) - 1)⁻¹ := by ring
      _ = (j : ℝ) / ((n + 1 : ℕ) : ℝ) * (((M * (n + 1) : ℕ) : ℝ) - 1)⁻¹ := by rw [hpow_cancel]
      _ ≤ (j : ℝ) / ((n + 1 : ℕ) : ℝ) * (((M : ℝ) / 2) * ((n + 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 * (j : ℝ) / (M : ℝ)) * ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          have hMpos : (M : ℝ) ≠ 0 := by positivity
          have hnpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hMpos, hnpos]
  have hsum_rhs :
      Summable (fun n : ℕ ↦ (2 * (j : ℝ) / (M : ℝ)) * ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      Nat.succ_injective).congr (fun n ↦ by simp) |>.mul_left _
  calc
    ∑' n : ℕ, ∑ l ∈ Finset.Icc (j + 1) (K + 1),
        (((j : ℝ) / (l : ℝ)) ^ M) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
      ≤ ∑' n : ℕ, (2 * (j : ℝ) / (M : ℝ)) * ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        hsum_hasSum.summable.tsum_le_tsum hbound hsum_rhs
    _ = (2 * (j : ℝ) / (M : ℝ)) * ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ (2 * (j : ℝ) / (M : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left tsum_inv_sq_succ_le_two (by positivity)
    _ = (4 / (M : ℝ)) * (j : ℝ) := by ring

private lemma B_prod_le {K M j : ℕ} (hM : 2 ≤ M) (hj : 1 ≤ j) :
    (∏ l ∈ Finset.Icc (j + 1) (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - (j : ℝ) ^ M))) ≤
      Real.exp ((4 / (M : ℝ)) * (j : ℝ)) := by
  have hpos (l : ℕ) (hl : l ∈ Finset.Icc (j + 1) (K + 1)) :
      0 < (l : ℝ) ^ M / ((l : ℝ) ^ M - (j : ℝ) ^ M) := by
    have hlt : j < l := by have := (Finset.mem_Icc.mp hl).1; omega
    have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    exact div_pos (pow_pos hlpos M) (sub_pos.mpr (baryNode_strictMono (by omega) hlt))
  have hlog :
      Real.log (∏ l ∈ Finset.Icc (j + 1) (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - (j : ℝ) ^ M))) =
      ∑ l ∈ Finset.Icc (j + 1) (K + 1), (-Real.log (1 - ((j : ℝ) / (l : ℝ)) ^ M)) := by
    rw [Real.log_prod (fun l hl ↦ ne_of_gt (hpos l hl))]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : j < l := by have := (Finset.mem_Icc.mp hl).1; omega
    have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have hsubpos : (0 : ℝ) < (l : ℝ) ^ M - (j : ℝ) ^ M :=
      sub_pos.mpr (baryNode_strictMono (by omega) hlt)
    have heq : (l : ℝ) ^ M / ((l : ℝ) ^ M - (j : ℝ) ^ M) =
        (1 - ((j : ℝ) / (l : ℝ)) ^ M)⁻¹ := by
      rw [div_pow]
      field_simp [ne_of_gt hlpos, ne_of_gt hsubpos]
    rw [heq, Real.log_inv]
  rw [← Real.exp_log (Finset.prod_pos hpos), hlog]
  exact Real.exp_le_exp.mpr (log_B_le hM hj)

private lemma baryWeight_ratio_eq {K M : ℕ} (hM : 1 ≤ M) (j : Fin (K + 2)) (hj : 1 ≤ (j : ℕ)) :
    |baryWeight K M j| / |baryWeight K M 0| =
      (∏ l ∈ Finset.Icc 1 ((j : ℕ) - 1), ((l : ℝ) ^ M / ((j : ℝ) ^ M - (l : ℝ) ^ M))) *
      (∏ l ∈ Finset.Icc ((j : ℕ) + 1) (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - (j : ℝ) ^ M))) := by
  have habs0 : |baryWeight K M 0| = (∏ l ∈ Finset.Icc 1 (K + 1), (l : ℝ) ^ M)⁻¹ := by
    unfold baryWeight
    rw [abs_inv, Finset.abs_prod]
    congr 1
    refine Finset.prod_bij (fun l _ ↦ (l : ℕ)) ?_ ?_ ?_ ?_
    · intro l hl
      have hne : l ≠ 0 := (Finset.mem_erase.mp hl).1
      exact Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne), Nat.lt_succ_iff.mp l.isLt⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact ⟨⟨n, by omega⟩,
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp; omega), Finset.mem_univ _⟩, rfl⟩
    · intro l _
      unfold baryNode
      rw [Fin.val_zero, Nat.cast_zero, zero_pow (by omega : M ≠ 0), zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
  have habsj : |baryWeight K M j| =
      ((j : ℝ) ^ M *
        (∏ l ∈ Finset.Icc 1 ((j : ℕ) - 1), ((j : ℝ) ^ M - (l : ℝ) ^ M)) *
        (∏ l ∈ Finset.Icc ((j : ℕ) + 1) (K + 1), ((l : ℝ) ^ M - (j : ℝ) ^ M)))⁻¹ := by
    unfold baryWeight
    rw [abs_inv, Finset.abs_prod]
    congr 1
    have hsplit : (Finset.univ.erase j : Finset (Fin (K + 2))) =
        {0} ∪ (Finset.univ.filter fun l : Fin (K + 2) ↦ 0 < (l : ℕ) ∧ (l : ℕ) < j) ∪
        (Finset.univ.filter fun l : Fin (K + 2) ↦ (j : ℕ) < l) := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_filter, true_and]
      constructor
      · intro hne
        by_cases hl0 : l = 0
        · exact Or.inl (Or.inl hl0)
        · have hpos : 0 < (l : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hl0)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact Or.inl (Or.inr ⟨hpos, hlt⟩)
          · exact Or.inr hgt
      · rintro ((rfl | ⟨_, hlt⟩) | hgt)
        · exact Fin.ne_of_val_ne (by simp; omega)
        · exact Fin.ne_of_val_ne (by omega)
        · exact Fin.ne_of_val_ne (by omega)
    have hd1 : Disjoint ({0} : Finset (Fin (K + 2)))
        (Finset.univ.filter fun l : Fin (K + 2) ↦ 0 < (l : ℕ) ∧ (l : ℕ) < j) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      rw [Finset.mem_singleton] at h1
      subst h1
      exact lt_irrefl 0 (Finset.mem_filter.mp h2).2.1
    have hd2 : Disjoint
        (({0} : Finset (Fin (K + 2))) ∪
          Finset.univ.filter fun l : Fin (K + 2) ↦ 0 < (l : ℕ) ∧ (l : ℕ) < j)
        (Finset.univ.filter fun l : Fin (K + 2) ↦ (j : ℕ) < l) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      have hgt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0 | hmid
      · rw [Finset.mem_singleton] at h0; subst h0; simp at hgt
      · have hlt := (Finset.mem_filter.mp hmid).2.2; omega
    rw [hsplit, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
    have h0eq : |baryNode M j - baryNode M 0| = (j : ℝ) ^ M := by
      unfold baryNode
      rw [Nat.cast_zero, zero_pow (by omega : M ≠ 0), sub_zero, abs_of_nonneg (by positivity)]
    have h1eq :
        ∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ 0 < (l : ℕ) ∧ (l : ℕ) < j),
          |baryNode M j - baryNode M l| =
        ∏ l ∈ Finset.Icc 1 ((j : ℕ) - 1), ((j : ℝ) ^ M - (l : ℝ) ^ M) := by
      refine Finset.prod_bij (fun l _ ↦ (l : ℕ)) ?_ ?_ ?_ ?_
      · intro l hl
        rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1, by dsimp; omega⟩⟩, rfl⟩
      · intro l hl
        have hlt := (Finset.mem_filter.mp hl).2.2
        rw [abs_of_pos (sub_pos.mpr (baryNode_strictMono hM hlt))]
        rfl
    have h2eq :
        ∏ l ∈ Finset.univ.filter (fun l : Fin (K + 2) ↦ (j : ℕ) < l),
          |baryNode M j - baryNode M l| =
        ∏ l ∈ Finset.Icc ((j : ℕ) + 1) (K + 1), ((l : ℝ) ^ M - (j : ℝ) ^ M) := by
      refine Finset.prod_bij (fun l _ ↦ (l : ℕ)) ?_ ?_ ?_ ?_
      · intro l hl
        have hgt := (Finset.mem_filter.mp hl).2
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp l.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      · intro l hl
        have hgt := (Finset.mem_filter.mp hl).2
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (baryNode_strictMono hM hgt))]
        rfl
    rw [Fin.val_zero, h0eq, h1eq, h2eq]
  have hnum_split :
      ∏ l ∈ Finset.Icc 1 (K + 1), (l : ℝ) ^ M =
      (j : ℝ) ^ M *
        (∏ l ∈ Finset.Icc 1 ((j : ℕ) - 1), (l : ℝ) ^ M) *
        (∏ l ∈ Finset.Icc ((j : ℕ) + 1) (K + 1), (l : ℝ) ^ M) := by
    have hset : Finset.Icc 1 (K + 1) =
        {(j : ℕ)} ∪ Finset.Icc 1 ((j : ℕ) - 1) ∪ Finset.Icc ((j : ℕ) + 1) (K + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      have hjle : (j : ℕ) ≤ K + 1 := Nat.lt_succ_iff.mp j.isLt
      omega
    have hd1 : Disjoint ({(j : ℕ)} : Finset ℕ) (Finset.Icc 1 ((j : ℕ) - 1)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      rw [Finset.mem_singleton] at h1; subst h1
      have := (Finset.mem_Icc.mp h2).2; omega
    have hd2 : Disjoint ({(j : ℕ)} ∪ Finset.Icc 1 ((j : ℕ) - 1))
        (Finset.Icc ((j : ℕ) + 1) (K + 1)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have hge := (Finset.mem_Icc.mp h2).1
      rcases Finset.mem_union.mp h1 with h0 | hlt
      · rw [Finset.mem_singleton] at h0; omega
      · have := (Finset.mem_Icc.mp hlt).2; omega
    rw [hset, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
  rw [habsj, habs0, div_eq_mul_inv, inv_inv, hnum_split, Finset.prod_div_distrib,
    Finset.prod_div_distrib]
  have hjpos : (j : ℝ) ^ M ≠ 0 := by positivity
  have hd1ne : (∏ l ∈ Finset.Icc 1 ((j : ℕ) - 1), ((j : ℝ) ^ M - (l : ℝ) ^ M)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr (ne_of_gt (baryNode_strictMono hM
      (by have := (Finset.mem_Icc.mp hl).2; omega)))
  have hd2ne : (∏ l ∈ Finset.Icc ((j : ℕ) + 1) (K + 1), ((l : ℝ) ^ M - (j : ℝ) ^ M)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr (ne_of_gt (baryNode_strictMono hM
      (by have := (Finset.mem_Icc.mp hl).1; omega)))
  field_simp [hjpos, hd1ne, hd2ne]

private lemma A_bound {M j : ℕ} (hM : 1 ≤ M) (hj : 2 ≤ j) :
    (∏ l ∈ Finset.Icc 1 (j - 1), ((l : ℝ) ^ M / ((j : ℝ) ^ M - (l : ℝ) ^ M))) ≤
      (((j - 1).factorial : ℝ) / (j : ℝ) ^ (j - 1)) ^ (M - 1) := by
  have hsub (l : ℕ) (hl : l ∈ Finset.Icc 1 (j - 1)) :
      ((j - l : ℕ) : ℝ) * (j : ℝ) ^ (M - 1) ≤ (j : ℝ) ^ M - (l : ℝ) ^ M := by
    have hlj : l < j := by have := (Finset.mem_Icc.mp hl).2; omega
    have h1 : (j : ℝ) ^ M - (l : ℝ) ^ M =
        ((j : ℝ) - (l : ℝ)) * ∑ q ∈ Finset.range M, (j : ℝ) ^ q * (l : ℝ) ^ (M - 1 - q) := by
      have := geom_sum₂_mul (j : ℝ) (l : ℝ) M
      linarith
    have hsum : (j : ℝ) ^ (M - 1) ≤
        ∑ q ∈ Finset.range M, (j : ℝ) ^ q * (l : ℝ) ^ (M - 1 - q) := by
      have hmem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun q ↦ (j : ℝ) ^ q * (l : ℝ) ^ (M - 1 - q))
        (fun q _ ↦ by positivity) hmem
      simpa using hsingle
    rw [Nat.cast_sub hlj.le, h1]
    exact mul_le_mul_of_nonneg_left hsum (by exact_mod_cast (by omega : 0 ≤ (j : ℤ) - l))
  have hle :
      (∏ l ∈ Finset.Icc 1 (j - 1), ((l : ℝ) ^ M / ((j : ℝ) ^ M - (l : ℝ) ^ M))) ≤
      ∏ l ∈ Finset.Icc 1 (j - 1), ((l : ℝ) ^ M / (((j - l : ℕ) : ℝ) * (j : ℝ) ^ (M - 1))) := by
    refine Finset.prod_le_prod₀ (fun l hl ↦ ?_) (fun l hl ↦ ?_)
    · have hlj : l < j := by have := (Finset.mem_Icc.mp hl).2; omega
      exact div_nonneg (by positivity) (sub_nonneg.mpr (baryNode_strictMono hM hlj).le)
    · have hlj : l < j := by have := (Finset.mem_Icc.mp hl).2; omega
      have hpos : (0 : ℝ) < ((j - l : ℕ) : ℝ) * (j : ℝ) ^ (M - 1) := by
        have : 0 < j - l := by omega
        positivity
      exact div_le_div_of_nonneg_left (by positivity) hpos (hsub l hl)
  have hprod_fact : ∏ l ∈ Finset.Icc 1 (j - 1), (l : ℝ) = ((j - 1).factorial : ℝ) := by
    have hnat : ∏ l ∈ Finset.Icc 1 (j - 1), l = (j - 1).factorial := by
      clear hle hsub hM hj
      induction (j - 1) with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
    rw [← Nat.cast_prod, hnat]
  have hprod_rev : ∏ l ∈ Finset.Icc 1 (j - 1), ((j - l : ℕ) : ℝ) = ((j - 1).factorial : ℝ) := by
    rw [← hprod_fact]
    refine Finset.prod_bij (fun l _ ↦ j - l) ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
      rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
      omega
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact ⟨j - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hprod_const :
      ∏ _l ∈ Finset.Icc 1 (j - 1), (j : ℝ) ^ (M - 1) = ((j : ℝ) ^ (j - 1)) ^ (M - 1) := by
    rw [Finset.prod_const, Nat.card_Icc, show j - 1 + 1 - 1 = j - 1 by omega, ← pow_mul, mul_comm,
      pow_mul]
  refine hle.trans_eq ?_
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, hprod_fact, hprod_rev,
    hprod_const, div_pow]
  have hfac_ne : (((j - 1).factorial : ℝ)) ≠ 0 := by positivity
  have hpowM : (((j - 1).factorial : ℝ)) ^ M =
      (((j - 1).factorial : ℝ)) * (((j - 1).factorial : ℝ)) ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ']
  rw [hpowM]
  field_simp [hfac_ne]

private lemma s_ratio_le {j : ℕ} (hj : 3 ≤ j) :
    (((j : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ (j - 1)) ≤ 9 / 16 := by
  have hjpos : (0 : ℝ) < j := by positivity
  suffices hinv : (16 : ℝ) / 9 ≤ (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ (j - 1) by
    have h1 : (((j : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ (j - 1)) =
        ((((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ (j - 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [h1]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 16 / 9) hinv
    simpa using this
  have hrew : ((j + 1 : ℕ) : ℝ) / (j : ℝ) = (j : ℝ)⁻¹ + 1 := by
    push_cast; field_simp [ne_of_gt hjpos]; ring
  rw [hrew, add_pow]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (j - 1 + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact Finset.mem_range.mpr (by omega)
  have hge := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun m ↦ ((j : ℝ)⁻¹) ^ m * (1 : ℝ) ^ (j - 1 - m) * ((j - 1).choose m : ℝ))
    hsub fun k _ _ ↦ by positivity
  have hchoose2 : ((j - 1).choose 2 : ℝ) = (((j : ℝ) - 1) * ((j : ℝ) - 2)) / 2 := by
    have hnat : 2 * (j - 1).choose 2 = (j - 1) * (j - 2) := by
      rw [Nat.choose_two_right, show j - 1 - 1 = j - 2 by omega]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (j - 1)).two_dvd
    have hreal : (2 : ℝ) * ((j - 1).choose 2 : ℝ) = ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 2 ≤ j)] at hreal
    push_cast at hreal
    linarith
  have hsum_eval :
      ∑ m ∈ ({0, 1, 2} : Finset ℕ), ((j : ℝ)⁻¹) ^ m * (1 : ℝ) ^ (j - 1 - m) *
        ((j - 1).choose m : ℝ) =
      1 + ((j : ℝ) - 1) / (j : ℝ) + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (2 * (j : ℝ) ^ 2) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ j), hchoose2]
    field_simp [ne_of_gt hjpos]
    ring
  have hge169 : (16 : ℝ) / 9 ≤
      1 + ((j : ℝ) - 1) / (j : ℝ) + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (2 * (j : ℝ) ^ 2) := by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
    have hsqpos : (0 : ℝ) < 18 * (j : ℝ) ^ 2 := by positivity
    have hdiff :
        1 + ((j : ℝ) - 1) / (j : ℝ) + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (2 * (j : ℝ) ^ 2) -
          16 / 9 = ((j : ℝ) - 3) * (13 * (j : ℝ) - 6) / (18 * (j : ℝ) ^ 2) := by
      field_simp [ne_of_gt hjpos]; ring
    have hnum : 0 ≤ ((j : ℝ) - 3) * (13 * (j : ℝ) - 6) := by nlinarith
    have hdiv := div_nonneg hnum hsqpos.le
    linarith
  exact hge169.trans (hsum_eval ▸ hge)

private lemma s_seq_le {j : ℕ} (hj : 3 ≤ j) :
    (((j - 1).factorial : ℝ) / (j : ℝ) ^ (j - 2)) ≤ (2 / 3 : ℝ) * (9 / 16 : ℝ) ^ (j - 3) := by
  induction j, hj using Nat.le_induction with
  | base =>
    norm_num [Nat.factorial]
  | succ k hk ih =>
    have hstep :
        (((k.factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (k - 1))) =
        (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k - 1)) *
        (((k - 1).factorial : ℝ) / (k : ℝ) ^ (k - 2)) := by
      have hkpos : (k : ℝ) ≠ 0 := by positivity
      have hk1pos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have hnat : k.factorial = k * (k - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.factorial_succ]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        exact_mod_cast hnat
      have hpow : (k : ℝ) ^ (k - 1) = (k : ℝ) * (k : ℝ) ^ (k - 2) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
      rw [div_pow, hfac, hpow]
      field_simp [hkpos, hk1pos]
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    have hsub3 : k + 1 - 3 = (k - 3) + 1 := by omega
    rw [hsub1, hsub2, hsub3, hstep, pow_succ]
    calc
      (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k - 1)) *
          (((k - 1).factorial : ℝ) / (k : ℝ) ^ (k - 2))
        ≤ (9 / 16 : ℝ) * ((2 / 3 : ℝ) * (9 / 16 : ℝ) ^ (k - 3)) :=
          mul_le_mul (s_ratio_le hk) ih (by positivity) (by positivity)
      _ = (2 / 3 : ℝ) * ((9 / 16 : ℝ) ^ (k - 3) * (9 / 16 : ℝ)) := by ring

private lemma weighted_tail_sum_le {K M : ℕ} (hM : 6 ≤ M) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)),
      (j : ℝ) ^ M * (|baryWeight K M j| / |baryWeight K M 0|) ≤
      100 * (2 / 3 : ℝ) ^ M := by
  have hexp_le : Real.exp (4 / (M : ℝ)) ≤ 2 := by
    have h4M : (4 : ℝ) / (M : ℝ) ≤ 2 / 3 := by
      have hM6 : (6 : ℝ) ≤ M := by exact_mod_cast hM
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc
      Real.exp (4 / (M : ℝ)) ≤ Real.exp (2 / 3) := Real.exp_le_exp.mpr h4M
      _ ≤ 2 := by
        have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have hpow : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have hlt : Real.exp 2 < 2 ^ 3 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          rw [this]
          have h27 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos 1]
        nlinarith [Real.exp_pos (2 / 3), sq_nonneg (Real.exp (2 / 3) - 2)]
  have hterm (j : Fin (K + 2)) (hj : 3 ≤ (j : ℕ)) :
      (j : ℝ) ^ M * (|baryWeight K M j| / |baryWeight K M 0|) ≤
        36 * (2 / 3 : ℝ) ^ M * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) := by
    rw [baryWeight_ratio_eq (by omega) j (by omega)]
    have hA := A_bound (M := M) (j := (j : ℕ)) (by omega) (by omega)
    have hB := B_prod_le (K := K) (M := M) (j := (j : ℕ)) (by omega) (by omega)
    have hcomb :
        (j : ℝ) ^ M * (((((j : ℕ) - 1).factorial : ℝ) / (j : ℝ) ^ ((j : ℕ) - 1)) ^ (M - 1)) =
        (j : ℝ) * (((((j : ℕ) - 1).factorial : ℝ) / (j : ℝ) ^ ((j : ℕ) - 2)) ^ (M - 1)) := by
      have hjpos : (j : ℝ) ≠ 0 := by positivity
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
      have h1 : ((j : ℕ) - 1) * (M - 1) = ((j : ℕ) - 2) * (M - 1) + (M - 1) := by
        have : (j : ℕ) - 1 = ((j : ℕ) - 2) + 1 := by omega
        rw [this, add_mul, one_mul]
      have hjM : (j : ℝ) ^ M = (j : ℝ) * (j : ℝ) ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
      rw [h1, pow_add, hjM]
      field_simp [hjpos]
    have hs := s_seq_le hj
    have hspow :
        (((((j : ℕ) - 1).factorial : ℝ) / (j : ℝ) ^ ((j : ℕ) - 2)) ^ (M - 1)) ≤
        ((2 / 3 : ℝ) * (9 / 16 : ℝ) ^ ((j : ℕ) - 3)) ^ (M - 1) :=
      pow_le_pow_left₀ (by positivity) hs (M - 1)
    have hexp_j : Real.exp ((4 / (M : ℝ)) * (j : ℝ)) ≤ 2 ^ (j : ℕ) := by
      have hnat : (4 / (M : ℝ)) * (j : ℝ) = ((j : ℕ) : ℝ) * (4 / (M : ℝ)) := by ring
      rw [hnat, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le (j : ℕ)
    have h916 : (9 / 16 : ℝ) ^ (M - 1) ≤ (9 / 16 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hstep_r : (j : ℝ) * (9 / 16 : ℝ) ^ (((j : ℕ) - 3) * (M - 1)) * (2 : ℝ) ^ (j : ℕ) ≤
        24 * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) := by
      set d := (j : ℕ) - 3
      have hj_eq : (j : ℕ) = d + 3 := by omega
      rw [hj_eq]
      have hd_lin : ((d + 3 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ d := by
        clear * -
        induction d with
        | zero => norm_num
        | succ m ih =>
          push_cast at ih ⊢
          rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
      have hpow_d :
          (9 / 16 : ℝ) ^ (d * (M - 1)) * (2 : ℝ) ^ (d + 3) ≤
            8 * ((9 / 16 : ℝ) ^ 5 * 2) ^ d := by
        rw [pow_mul, pow_add, mul_pow]
        have hle1 : ((9 / 16 : ℝ) ^ (M - 1)) ^ d ≤ ((9 / 16 : ℝ) ^ 5) ^ d :=
          pow_le_pow_left₀ (by positivity) h916 d
        have hle2 : (9 / 16 : ℝ) ^ (d * (M - 1)) = ((9 / 16 : ℝ) ^ (M - 1)) ^ d := by
          rw [mul_comm, pow_mul]
        rw [← hle2] at hle1
        have : (2 : ℝ) ^ 3 = 8 := by norm_num
        calc
          ((9 / 16 : ℝ) ^ d) ^ (M - 1) * ((2 : ℝ) ^ d * (2 : ℝ) ^ 3)
            = (2 : ℝ) ^ 3 * ((9 / 16 : ℝ) ^ (d * (M - 1)) * (2 : ℝ) ^ d) := by
              rw [pow_mul]; ring
          _ ≤ 8 * (((9 / 16 : ℝ) ^ 5) ^ d * (2 : ℝ) ^ d) := by
              rw [this]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hle1 (by positivity)) (by positivity)
      have hbase : (9 / 16 : ℝ) ^ 5 * 2 * 2 ≤ 1 / 2 := by norm_num
      calc
        ((d + 3 : ℕ) : ℝ) * (9 / 16 : ℝ) ^ (d * (M - 1)) * (2 : ℝ) ^ (d + 3)
          = ((d + 3 : ℕ) : ℝ) * ((9 / 16 : ℝ) ^ (d * (M - 1)) * (2 : ℝ) ^ (d + 3)) := by ring
        _ ≤ (3 * (2 : ℝ) ^ d) * (8 * ((9 / 16 : ℝ) ^ 5 * 2) ^ d) :=
            mul_le_mul hd_lin hpow_d (by positivity) (by positivity)
        _ = 24 * (((9 / 16 : ℝ) ^ 5 * 2) ^ d * (2 : ℝ) ^ d) := by ring
        _ = 24 * ((9 / 16 : ℝ) ^ 5 * 2 * 2) ^ d := by rw [← mul_pow]
        _ ≤ 24 * (1 / 2 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by positivity)
    have h23 : (2 / 3 : ℝ) ^ (M - 1) = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ M := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), pow_succ']
      ring
    calc
      (j : ℝ) ^ M *
          ((∏ l ∈ Finset.Icc 1 ((j : ℕ) - 1), ((l : ℝ) ^ M / ((j : ℝ) ^ M - (l : ℝ) ^ M))) *
           (∏ l ∈ Finset.Icc ((j : ℕ) + 1) (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - (j : ℝ) ^ M))))
        ≤ (j : ℝ) ^ M *
            ((((((j : ℕ) - 1).factorial : ℝ) / (j : ℝ) ^ ((j : ℕ) - 1)) ^ (M - 1)) *
              Real.exp ((4 / (M : ℝ)) * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hA hB (Finset.prod_nonneg fun l hl ↦ by
              have hlt : (j : ℕ) < l := by have := (Finset.mem_Icc.mp hl).1; omega
              exact div_nonneg (by positivity)
                (sub_nonneg.mpr (baryNode_strictMono (by omega) hlt).le))
              (by positivity)) (by positivity)
      _ = (j : ℝ) * (((((j : ℕ) - 1).factorial : ℝ) / (j : ℝ) ^ ((j : ℕ) - 2)) ^ (M - 1)) *
            Real.exp ((4 / (M : ℝ)) * (j : ℝ)) := by
          rw [← mul_assoc, hcomb]
      _ ≤ (j : ℝ) * (((2 / 3 : ℝ) * (9 / 16 : ℝ) ^ ((j : ℕ) - 3)) ^ (M - 1)) *
            (2 : ℝ) ^ (j : ℕ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hspow (by positivity)) hexp_j
            (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) ^ (M - 1) *
            ((j : ℝ) * (9 / 16 : ℝ) ^ (((j : ℕ) - 3) * (M - 1)) * (2 : ℝ) ^ (j : ℕ)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (2 / 3 : ℝ) ^ (M - 1) * (24 * (1 / 2 : ℝ) ^ ((j : ℕ) - 3)) :=
          mul_le_mul_of_nonneg_left hstep_r (by positivity)
      _ = 36 * (2 / 3 : ℝ) ^ M * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) := by
          rw [h23]; ring
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)),
        (j : ℝ) ^ M * (|baryWeight K M j| / |baryWeight K M 0|)
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)),
          36 * (2 / 3 : ℝ) ^ M * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) :=
        Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_filter.mp hj).2
    _ = 36 * (2 / 3 : ℝ) ^ M *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)),
            (1 / 2 : ℝ) ^ ((j : ℕ) - 3) := by rw [← Finset.mul_sum]
    _ ≤ 36 * (2 / 3 : ℝ) ^ M * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hbij :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)),
              (1 / 2 : ℝ) ^ ((j : ℕ) - 3) ≤
            ∑ d ∈ Finset.range (K + 2), (1 / 2 : ℝ) ^ d := by
          have hinj :
              ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)),
                (1 / 2 : ℝ) ^ ((j : ℕ) - 3) =
              ∑ d ∈ (Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ))).image
                (fun j : Fin (K + 2) ↦ (j : ℕ) - 3), (1 / 2 : ℝ) ^ d := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            dsimp at hab
            exact Fin.ext (by omega)
          rw [hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
          exact Finset.mem_range.mpr (by omega)
        have hgeom : ∑ d ∈ Finset.range (K + 2), (1 / 2 : ℝ) ^ d ≤ 2 := by
          rw [geom_sum_eq (by norm_num)]
          have hdiv : ((1 / 2 : ℝ) ^ (K + 2) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (K + 2) := by ring
          rw [hdiv]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 2) := by positivity
          linarith
        exact hbij.trans hgeom
    _ ≤ 100 * (2 / 3 : ℝ) ^ M := by
        have : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ M := by positivity
        linarith

private lemma R1_bounds {K M : ℕ} (hM : 6 ≤ M) (hK : 2 ≤ K) :
    1 ≤ |baryWeight K M ⟨1, by omega⟩| / |baryWeight K M 0| ∧
    |baryWeight K M ⟨1, by omega⟩| / |baryWeight K M 0| ≤ 1 + 16 * (2 / 3 : ℝ) ^ M := by
  have heq := baryWeight_ratio_eq (K := K) (M := M) (by omega) ⟨1, by omega⟩ le_rfl
  simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, one_mul,
    Nat.cast_one, one_pow] at heq
  rw [heq]
  have hge1 : 1 ≤ ∏ l ∈ Finset.Icc 2 (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - 1)) := by
    calc
      (1 : ℝ) = ∏ _l ∈ Finset.Icc 2 (K + 1), (1 : ℝ) := by simp
      _ ≤ ∏ l ∈ Finset.Icc 2 (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun l hl ↦ ?_
          have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
          have hpow : (1 : ℝ) < (l : ℝ) ^ M :=
            one_lt_pow₀ (by exact_mod_cast (by omega : 1 < l)) (by omega)
          rw [one_le_div (by linarith)]
          linarith
  refine ⟨hge1, ?_⟩
  have hlog :
      Real.log (∏ l ∈ Finset.Icc 2 (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - 1))) ≤
        8 * (2⁻¹ : ℝ) ^ M := by
    have hpos (l : ℕ) (hl : l ∈ Finset.Icc 2 (K + 1)) :
        0 < (l : ℝ) ^ M / ((l : ℝ) ^ M - 1) := by
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      have hpow : (1 : ℝ) < (l : ℝ) ^ M :=
        one_lt_pow₀ (by exact_mod_cast (by omega : 1 < l)) (by omega)
      exact div_pos (by positivity) (by linarith)
    rw [Real.log_prod (fun l hl ↦ ne_of_gt (hpos l hl))]
    have hle_sum :
        ∑ l ∈ Finset.Icc 2 (K + 1), Real.log ((l : ℝ) ^ M / ((l : ℝ) ^ M - 1)) ≤
        ∑ l ∈ Finset.Icc 2 (K + 1), 2 * ((l : ℝ) ^ M)⁻¹ := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlpos : (0 : ℝ) < l := by positivity
      have hpow_ge : (2 : ℝ) ≤ (l : ℝ) ^ M := by
        have h1 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
        exact le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1)
          (le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ M))
            (pow_le_pow_left₀ (by positivity) h1 M))
      have hsub_pos : (0 : ℝ) < (l : ℝ) ^ M - 1 := by linarith
      have hrw : (l : ℝ) ^ M / ((l : ℝ) ^ M - 1) = (1 - ((l : ℝ) ^ M)⁻¹)⁻¹ := by
        field_simp [ne_of_gt hlpos, ne_of_gt hsub_pos]
      rw [hrw, Real.log_inv]
      exact neg_log_one_sub_le_two_mul (by positivity) (by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith)
    have hsplit :
        ∑ l ∈ Finset.Icc 2 (K + 1), ((l : ℝ) ^ M)⁻¹ ≤ 4 * (2⁻¹ : ℝ) ^ M := by
      have hmem2 : 2 ∈ Finset.Icc 2 (K + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have herase : Finset.Icc 2 (K + 1) = insert 2 (Finset.Icc 3 (K + 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [herase, Finset.sum_insert (by simp)]
      have htail := sum_Icc_inv_pow_le (q := M) (j := 2) (N := K + 1) (by omega) (by omega)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
        have : (6 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      have htail2 :
          ((M : ℝ) - 1)⁻¹ * ((2 : ℝ) ^ (M - 1))⁻¹ ≤ 2 * (2⁻¹ : ℝ) ^ M := by
        have h1 : ((M : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
        have h2 : ((2 : ℝ) ^ (M - 1))⁻¹ = 2 * (2⁻¹ : ℝ) ^ M := by
          rw [inv_pow]
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), pow_succ']
          field_simp
        calc
          ((M : ℝ) - 1)⁻¹ * ((2 : ℝ) ^ (M - 1))⁻¹ ≤ 1 * ((2 : ℝ) ^ (M - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * (2⁻¹ : ℝ) ^ M := by rw [one_mul, h2]
      have h2inv : (((2 : ℕ) : ℝ) ^ M)⁻¹ = (2⁻¹ : ℝ) ^ M := by
        push_cast; exact (inv_pow (2 : ℝ) M).symm
      rw [h2inv]
      push_cast at htail
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2⁻¹ : ℝ)) M]
    rw [← Finset.mul_sum] at hle_sum
    linarith
  have hx_le : 8 * (2⁻¹ : ℝ) ^ M ≤ 1 / 2 := by
    have : (2⁻¹ : ℝ) ^ M ≤ (2⁻¹ : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hM
    nlinarith
  have hexp_bound : Real.exp (8 * (2⁻¹ : ℝ) ^ M) ≤ 1 + 16 * (2⁻¹ : ℝ) ^ M := by
    have h1 := Real.exp_bound (x := 8 * (2⁻¹ : ℝ) ^ M) (n := 1) (by
      rw [abs_of_nonneg (by positivity)]; linarith) (by omega)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    have h2 : Real.exp (8 * (2⁻¹ : ℝ) ^ M) - 1 ≤ |Real.exp (8 * (2⁻¹ : ℝ) ^ M) - 1| := le_abs_self _
    have h3 : |8 * (2⁻¹ : ℝ) ^ M| = 8 * (2⁻¹ : ℝ) ^ M := abs_of_nonneg (by positivity)
    rw [h3] at h1
    norm_num at h1
    linarith
  have h23 : (2⁻¹ : ℝ) ^ M ≤ (2 / 3 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) (by norm_num) M
  calc
    ∏ l ∈ Finset.Icc 2 (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - 1))
      = Real.exp (Real.log (∏ l ∈ Finset.Icc 2 (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - 1)))) :=
        (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (8 * (2⁻¹ : ℝ) ^ M) := Real.exp_le_exp.mpr hlog
    _ ≤ 1 + 16 * (2⁻¹ : ℝ) ^ M := hexp_bound
    _ ≤ 1 + 16 * (2 / 3 : ℝ) ^ M := by linarith

private lemma R2_le {K M : ℕ} (hM : 6 ≤ M) (hK : 2 ≤ K) :
    |baryWeight K M ⟨2, by omega⟩| / |baryWeight K M 0| ≤ 4 * (2 / 3 : ℝ) ^ M := by
  have heq := baryWeight_ratio_eq (K := K) (M := M) (by omega) ⟨2, by omega⟩ (by dsimp; omega)
  rw [heq]
  have hA : (∏ l ∈ Finset.Icc (1 : ℕ) (2 - 1), ((l : ℝ) ^ M / ((2 : ℝ) ^ M - (l : ℝ) ^ M))) ≤
      2 * (2⁻¹ : ℝ) ^ M := by
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, one_pow]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ M :=
      le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ M))
    rw [inv_pow, div_le_iff₀ (by linarith)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    field_simp [ne_of_gt hpos]
    linarith
  have hB :
      (∏ l ∈ Finset.Icc 3 (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - (2 : ℝ) ^ M))) ≤ 2 := by
    have hpos (l : ℕ) (hl : l ∈ Finset.Icc 3 (K + 1)) :
        0 < (l : ℝ) ^ M / ((l : ℝ) ^ M - (2 : ℝ) ^ M) := by
      have hlt : 2 < l := by have := (Finset.mem_Icc.mp hl).1; omega
      have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
      exact div_pos (pow_pos hlpos M) (sub_pos.mpr (baryNode_strictMono (by omega) hlt))
    have hlog :
        Real.log (∏ l ∈ Finset.Icc 3 (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - (2 : ℝ) ^ M))) ≤
          3 / 5 := by
      rw [Real.log_prod (fun l hl ↦ ne_of_gt (hpos l hl))]
      have hle_sum :
          ∑ l ∈ Finset.Icc 3 (K + 1), Real.log ((l : ℝ) ^ M / ((l : ℝ) ^ M - (2 : ℝ) ^ M)) ≤
          ∑ l ∈ Finset.Icc 3 (K + 1), 2 * ((2 : ℝ) / (l : ℝ)) ^ M := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl3 : 3 ≤ l := (Finset.mem_Icc.mp hl).1
        have hlpos : (0 : ℝ) < l := by positivity
        have hlt : 2 < l := by omega
        have hsub_pos : (0 : ℝ) < (l : ℝ) ^ M - (2 : ℝ) ^ M :=
          sub_pos.mpr (baryNode_strictMono (by omega) hlt)
        have h2l : (2 : ℝ) / (l : ℝ) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ hlpos (by norm_num)]
          have : (3 : ℝ) ≤ l := by exact_mod_cast hl3
          linarith
        have hpow_le : ((2 : ℝ) / (l : ℝ)) ^ M ≤ 1 / 2 := by
          calc
            ((2 : ℝ) / (l : ℝ)) ^ M ≤ (2 / 3 : ℝ) ^ M :=
              pow_le_pow_left₀ (by positivity) h2l M
            _ ≤ (2 / 3 : ℝ) ^ 6 := pow_le_pow_of_le_one (by positivity) (by norm_num) hM
            _ ≤ 1 / 2 := by norm_num
        have hrw : (l : ℝ) ^ M / ((l : ℝ) ^ M - (2 : ℝ) ^ M) =
            (1 - ((2 : ℝ) / (l : ℝ)) ^ M)⁻¹ := by
          rw [div_pow]
          field_simp [ne_of_gt hlpos, ne_of_gt hsub_pos]
        rw [hrw, Real.log_inv]
        exact neg_log_one_sub_le_two_mul (by positivity) hpow_le
      have hsum_le :
          ∑ l ∈ Finset.Icc 3 (K + 1), ((2 : ℝ) / (l : ℝ)) ^ M ≤ 3 * (2 / 3 : ℝ) ^ M := by
        have hsplit : Finset.Icc 3 (K + 1) =
            if 3 ≤ K + 1 then insert 3 (Finset.Icc 4 (K + 1)) else ∅ := by
          split_ifs with h
          · ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          · exact Finset.Icc_eq_empty h
        have h3K : 3 ≤ K + 1 := by omega
        rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ absurd h3K h), Finset.sum_insert (by simp)]
        have htail :
            ∑ l ∈ Finset.Icc 4 (K + 1), ((2 : ℝ) / (l : ℝ)) ^ M ≤ 2 * (2 / 3 : ℝ) ^ M := by
          have hrw : ∑ l ∈ Finset.Icc 4 (K + 1), ((2 : ℝ) / (l : ℝ)) ^ M =
              (2 : ℝ) ^ M * ∑ l ∈ Finset.Icc 4 (K + 1), ((l : ℝ) ^ M)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by rw [div_pow, div_eq_mul_inv]
          rw [hrw]
          have htel := sum_Icc_inv_pow_le (q := M) (j := 3) (N := K + 1) (by omega) (by omega)
          have hM1 : (3 : ℝ) / 2 ≤ (M : ℝ) - 1 := by
            have : (6 : ℝ) ≤ M := by exact_mod_cast hM
            linarith
          have hinv : ((M : ℝ) - 1)⁻¹ ≤ 2 / 3 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
          calc
            (2 : ℝ) ^ M * ∑ l ∈ Finset.Icc 4 (K + 1), ((l : ℝ) ^ M)⁻¹
              ≤ (2 : ℝ) ^ M * (((M : ℝ) - 1)⁻¹ * ((3 : ℝ) ^ (M - 1))⁻¹) :=
                mul_le_mul_of_nonneg_left htel (by positivity)
            _ ≤ (2 : ℝ) ^ M * ((2 / 3 : ℝ) * ((3 : ℝ) ^ (M - 1))⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hinv (by positivity)) (by positivity)
            _ = 2 * (2 / 3 : ℝ) ^ M := by
                have h3M : (3 : ℝ) ^ M = 3 * (3 : ℝ) ^ (M - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), pow_succ']
                rw [div_pow, h3M]
                field_simp
        linarith
      rw [← Finset.mul_sum] at hle_sum
      have h6 : (2 / 3 : ℝ) ^ M ≤ (2 / 3 : ℝ) ^ 6 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hM
      have hnum : 6 * (2 / 3 : ℝ) ^ 6 ≤ 3 / 5 := by norm_num
      linarith
    have hexp : Real.exp (3 / 5) ≤ 2 := by
      have h272 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (Real.exp (3 / 5)) ^ 5 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have hlt : (Real.exp (3 / 5)) ^ 5 < (2 : ℝ) ^ 5 := by
        rw [hpow]
        have h1 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h272 (Real.exp_pos 1).le (by norm_num)
        linarith [show (2.72 : ℝ) ^ 3 < (2 : ℝ) ^ 5 by norm_num]
      by_contra hgt
      push Not at hgt
      have : (2 : ℝ) ^ 5 < (Real.exp (3 / 5)) ^ 5 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    rw [← Real.exp_log (Finset.prod_pos hpos)]
    exact (Real.exp_le_exp.mpr hlog).trans hexp
  have h23 : (2⁻¹ : ℝ) ^ M ≤ (2 / 3 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) (by norm_num) M
  calc
    (∏ l ∈ Finset.Icc (1 : ℕ) (2 - 1), ((l : ℝ) ^ M / ((2 : ℝ) ^ M - (l : ℝ) ^ M))) *
        (∏ l ∈ Finset.Icc (2 + 1 : ℕ) (K + 1), ((l : ℝ) ^ M / ((l : ℝ) ^ M - (2 : ℝ) ^ M)))
      ≤ (2 * (2⁻¹ : ℝ) ^ M) * 2 :=
        mul_le_mul hA hB (Finset.prod_nonneg fun l hl ↦ by
          have hlt : 2 < l := by have := (Finset.mem_Icc.mp hl).1; omega
          exact div_nonneg (by positivity) (sub_nonneg.mpr (baryNode_strictMono (by omega) hlt).le))
          (by positivity)
    _ = 4 * (2⁻¹ : ℝ) ^ M := by ring
    _ ≤ 4 * (2 / 3 : ℝ) ^ M := by linarith

/-- **Lemma 3.3 (Endpoint concentration, `lem:endpoint-concentration`)**: there is a universal
constant `C > 0` and threshold `M₀` such that for every `M ≥ M₀` and every `K ≥ 2`, the
barycentric probability distributions `baryProb0 K M` and `baryProb1 K M` concentrate near `0`
and `1` with tail `≤ C (2/3)^M`, have common mean `μ_{K,M}` satisfying `|μ_{K,M} - 1| ≤ C (2/3)^M`,
and after rescaling by `μ_{K,M}` are supported in `[0, 2 (K + 1)^M]` with the distinguished atom
of the second distribution lying in `[1/2, 2]`. -/
theorem endpoint_concentration :
    ∃ C > 0, ∃ M₀ ≥ 6, ∀ M ≥ M₀, ∀ K ≥ 2,
      let μ := ∑ j : Fin (K + 2), baryProb1 K M j * baryNode M j
      1 - C * (2 / 3 : ℝ) ^ M ≤ baryProb0 K M 0 ∧
      1 - C * (2 / 3 : ℝ) ^ M ≤ baryProb1 K M ⟨1, by omega⟩ ∧
      |μ - 1| ≤ C * (2 / 3 : ℝ) ^ M ∧
      (1 / 2 : ℝ) ≤ μ ∧ μ ≤ 2 ∧
      (∀ j : Fin (K + 2), 0 ≤ baryNode M j / μ ∧ baryNode M j / μ ≤ 2 * ((K + 1 : ℕ) : ℝ) ^ M) ∧
      (1 / 2 : ℝ) ≤ baryNode M 1 / μ ∧ baryNode M 1 / μ ≤ 2 := by
  refine ⟨250, by norm_num, 20, by norm_num, fun M hM K hK ↦ ?_⟩
  have hM6 : 6 ≤ M := by omega
  have h0pos : 0 < |baryWeight K M 0| := (baryWeight_sign (K := K) (by omega) 0).2
  set R : Fin (K + 2) → ℝ := fun j ↦ |baryWeight K M j| / |baryWeight K M 0|
  have hR_nonneg (j : Fin (K + 2)) : 0 ≤ R j := div_nonneg (abs_nonneg _) h0pos.le
  have hR0 : R 0 = 1 := div_self (ne_of_gt h0pos)
  have ⟨hR1_ge, hR1_le⟩ := R1_bounds hM6 hK
  have hR2_le := R2_le hM6 hK
  have htail_w := weighted_tail_sum_le (K := K) hM6
  have htail_u :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)), R j ≤
        100 * (2 / 3 : ℝ) ^ M := by
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) htail_w
    have hj3 : (1 : ℝ) ≤ (j : ℝ) ^ M :=
      one_le_pow₀ (by exact_mod_cast (by have := (Finset.mem_filter.mp hj).2; omega : 1 ≤ (j : ℕ)))
    exact le_mul_of_one_le_left (hR_nonneg j) hj3
  -- Bound the scaled total even mass `baryEvenMass K M / |w_0|`.
  have heven_eq : baryEvenMass K M / |baryWeight K M 0| =
      ∑ j : Fin (K + 2), if Even (j : ℕ) then R j else 0 := by
    unfold baryEvenMass
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [R]
  have heven_ge : 1 ≤ baryEvenMass K M / |baryWeight K M 0| := by
    rw [heven_eq, ← hR0]
    have := Finset.single_le_sum
      (f := fun j : Fin (K + 2) ↦ if Even (j : ℕ) then R j else 0)
      (fun j _ ↦ by split_ifs; exacts [hR_nonneg j, le_rfl])
      (Finset.mem_univ (0 : Fin (K + 2)))
    simpa using this
  have heven_le : baryEvenMass K M / |baryWeight K M 0| ≤ 1 + 104 * (2 / 3 : ℝ) ^ M := by
    rw [heven_eq]
    have hsub :
        ∑ j : Fin (K + 2), (if Even (j : ℕ) then R j else 0) ≤
        R 0 + R ⟨2, by omega⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)), R j := by
      have hdecomp :
          ∑ j : Fin (K + 2), (if Even (j : ℕ) then R j else 0) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ (j : ℕ) < 3),
              if Even (j : ℕ) then R j else 0) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ ¬ (j : ℕ) < 3),
              if Even (j : ℕ) then R j else 0) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hdecomp]
      have hlt3 :
          Finset.univ.filter (fun j : Fin (K + 2) ↦ (j : ℕ) < 3) =
            {0, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
        omega
      have hpart1 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ (j : ℕ) < 3),
            (if Even (j : ℕ) then R j else 0) = R 0 + R ⟨2, by omega⟩ := by
        rw [hlt3]
        simp [Fin.ext_iff]
      have hpart2 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ ¬ (j : ℕ) < 3),
            (if Even (j : ℕ) then R j else 0) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)), R j := by
        have hfilt : (Finset.univ.filter fun j : Fin (K + 2) ↦ ¬ (j : ℕ) < 3) =
            Finset.univ.filter fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        rw [hfilt]
        refine Finset.sum_le_sum fun j _ ↦ by split_ifs; exacts [le_rfl, hR_nonneg j]
      linarith
    linarith
  have hodd_eq : baryOddMass K M / |baryWeight K M 0| = baryEvenMass K M / |baryWeight K M 0| := by
    rw [(baryEvenMass_eq_baryOddMass (K := K) (by omega)).1]
  have hsmall : (2 / 3 : ℝ) ^ M ≤ (2 / 3 : ℝ) ^ 20 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hM
  have hsmall_num : (2 / 3 : ℝ) ^ 20 ≤ 1 / 3000 := by norm_num
  have hprob0 : 1 - 250 * (2 / 3 : ℝ) ^ M ≤ baryProb0 K M 0 := by
    have hrew : baryProb0 K M 0 = (baryEvenMass K M / |baryWeight K M 0|)⁻¹ := by
      unfold baryProb0
      simp [inv_div]
    rw [hrew]
    have hpos : 0 < baryEvenMass K M / |baryWeight K M 0| := by linarith
    have hinv : (1 + 104 * (2 / 3 : ℝ) ^ M)⁻¹ ≤ (baryEvenMass K M / |baryWeight K M 0|)⁻¹ :=
      inv_anti₀ hpos heven_le
    have hlin : 1 - 250 * (2 / 3 : ℝ) ^ M ≤ (1 + 104 * (2 / 3 : ℝ) ^ M)⁻¹ := by
      have hx : 0 ≤ (2 / 3 : ℝ) ^ M := by positivity
      have hmul : (1 - 250 * (2 / 3 : ℝ) ^ M) * (1 + 104 * (2 / 3 : ℝ) ^ M) ≤ 1 := by nlinarith
      exact (le_div_iff₀ (by positivity)).mpr hmul |>.trans_eq (by rw [one_div])
    exact hlin.trans hinv
  have hprob1 : 1 - 250 * (2 / 3 : ℝ) ^ M ≤ baryProb1 K M ⟨1, by omega⟩ := by
    have hrew : baryProb1 K M ⟨1, by omega⟩ =
        R ⟨1, by omega⟩ / (baryEvenMass K M / |baryWeight K M 0|) := by
      unfold baryProb1
      rw [← hodd_eq]
      have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩
      simp only [hodd1, ↓reduceIte, R]
      have h0ne : |baryWeight K M 0| ≠ 0 := ne_of_gt h0pos
      have hmne : baryOddMass K M ≠ 0 := by
        rw [← (baryEvenMass_eq_baryOddMass (K := K) (by omega)).1]
        exact ne_of_gt (baryEvenMass_eq_baryOddMass (K := K) (by omega)).2
      field_simp [h0ne, hmne]
    rw [hrew]
    have hpos : 0 < baryEvenMass K M / |baryWeight K M 0| := by linarith
    have hge_inv : (baryEvenMass K M / |baryWeight K M 0|)⁻¹ ≤
        R ⟨1, by omega⟩ / (baryEvenMass K M / |baryWeight K M 0|) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hR1_ge hpos.le
    have h0' : 1 - 250 * (2 / 3 : ℝ) ^ M ≤ (baryEvenMass K M / |baryWeight K M 0|)⁻¹ := by
      have hrew0 : baryProb0 K M 0 = (baryEvenMass K M / |baryWeight K M 0|)⁻¹ := by
        unfold baryProb0; simp [inv_div]
      rwa [← hrew0]
    exact h0'.trans hge_inv
  -- Compute bounds on the mean `μ`.
  set μ : ℝ := ∑ j : Fin (K + 2), baryProb1 K M j * baryNode M j
  have hμ_eq : μ = (∑ j : Fin (K + 2), if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) /
      (baryEvenMass K M / |baryWeight K M 0|) := by
    dsimp [μ, baryProb1]
    rw [← hodd_eq]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    have h0ne : |baryWeight K M 0| ≠ 0 := ne_of_gt h0pos
    rw [← div_div_div_cancel_right₀ h0ne]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [R, baryNode, div_mul_eq_mul_div]
  have hnum_ge : 1 ≤ ∑ j : Fin (K + 2), if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0 := by
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin (K + 2) ↦ if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0)
      (fun j _ ↦ by split_ifs; exacts [mul_nonneg (hR_nonneg j) (by positivity), le_rfl])
      (Finset.mem_univ (⟨1, by omega⟩ : Fin (K + 2)))
    have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩
    simp only [hodd1, Nat.cast_one, one_pow, mul_one, ↓reduceIte] at hsingle
    exact hR1_ge.trans hsingle
  have hnum_le :
      ∑ j : Fin (K + 2), (if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) ≤
        1 + 116 * (2 / 3 : ℝ) ^ M := by
    have hdecomp :
        ∑ j : Fin (K + 2), (if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ (j : ℕ) < 3),
            if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ ¬ (j : ℕ) < 3),
            if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hdecomp]
    have hlt3 :
        Finset.univ.filter (fun j : Fin (K + 2) ↦ (j : ℕ) < 3) =
          {0, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      omega
    have hpart1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ (j : ℕ) < 3),
          (if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) = R ⟨1, by omega⟩ := by
      rw [hlt3]; simp [Fin.ext_iff]
    have hpart2 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ ¬ (j : ℕ) < 3),
          (if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ)),
          (j : ℝ) ^ M * R j := by
      have hfilt : (Finset.univ.filter fun j : Fin (K + 2) ↦ ¬ (j : ℕ) < 3) =
          Finset.univ.filter fun j : Fin (K + 2) ↦ 3 ≤ (j : ℕ) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hfilt]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · rw [mul_comm]
      · exact mul_nonneg (by positivity) (hR_nonneg j)
    linarith
  have hμ_ge : 1 - 250 * (2 / 3 : ℝ) ^ M ≤ μ := by
    rw [hμ_eq]
    have hpos : 0 < baryEvenMass K M / |baryWeight K M 0| := by linarith
    have h1 : (baryEvenMass K M / |baryWeight K M 0|)⁻¹ ≤
        (∑ j : Fin (K + 2), if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) /
        (baryEvenMass K M / |baryWeight K M 0|) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hnum_ge hpos.le
    have h0' : 1 - 250 * (2 / 3 : ℝ) ^ M ≤ (baryEvenMass K M / |baryWeight K M 0|)⁻¹ := by
      have hrew0 : baryProb0 K M 0 = (baryEvenMass K M / |baryWeight K M 0|)⁻¹ := by
        unfold baryProb0; simp [inv_div]
      rwa [← hrew0]
    exact h0'.trans h1
  have hμ_le : μ ≤ 1 + 250 * (2 / 3 : ℝ) ^ M := by
    rw [hμ_eq]
    have hpos : 0 < baryEvenMass K M / |baryWeight K M 0| := by linarith
    calc
      (∑ j : Fin (K + 2), if Odd (j : ℕ) then R j * (j : ℝ) ^ M else 0) /
          (baryEvenMass K M / |baryWeight K M 0|)
        ≤ (1 + 116 * (2 / 3 : ℝ) ^ M) / 1 :=
          div_le_div₀ (by positivity) hnum_le zero_lt_one heven_ge
      _ ≤ 1 + 250 * (2 / 3 : ℝ) ^ M := by
          rw [div_one]
          have : 0 ≤ (2 / 3 : ℝ) ^ M := by positivity
          linarith
  have hμ_abs : |μ - 1| ≤ 250 * (2 / 3 : ℝ) ^ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hμ_half : (1 / 2 : ℝ) ≤ μ := by nlinarith
  have hμ_two : μ ≤ 2 := by nlinarith
  refine ⟨hprob0, hprob1, hμ_abs, hμ_half, hμ_two, ?_, ?_, ?_⟩
  · intro j
    refine ⟨div_nonneg (by unfold baryNode; positivity) (by linarith), ?_⟩
    have hj_le : baryNode M j ≤ ((K + 1 : ℕ) : ℝ) ^ M := by
      unfold baryNode
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) M
    calc
      baryNode M j / μ ≤ ((K + 1 : ℕ) : ℝ) ^ M / (1 / 2) :=
        div_le_div₀ (by positivity) hj_le (by norm_num) hμ_half
      _ = 2 * ((K + 1 : ℕ) : ℝ) ^ M := by ring
  · simp only [baryNode, Nat.cast_one, one_pow]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · simp only [baryNode, Nat.cast_one, one_pow]
    rw [div_le_iff₀ (by linarith)]
    linarith

end Barycentric

end Papers.arxiv_2608_01770

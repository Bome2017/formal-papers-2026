module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25380.AffineBirthRates
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Binomial.Complement

/-!
# Binomial Stein Operator, Reflection Symmetry, and Elementary Bounds

Formalization under standard Lean axioms of the structural foundations, reflection
symmetry, and elementary unit bound for the binomial Stein-method theory from Section 5 of Peter
Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential
Distributions* (`arXiv:2609.25380v1`):

1. **Binomial Stein operator, unit-death detailed balance, and scaling**: connection between the
   standard binomial Stein operator `binomialSteinOp` on `ℕ` and the unit-death birth--death chain
   with affine birth rate `b k = (p / (1 - p)) * (n - k)` for `k ≤ n`, scaled indicator solutions
   `binomialSteinSetSol`, pointwise envelope `binomialEnvelope`, and global factor
   `binomialSteinFactor`.
2. **Reflection symmetry and interior maximizer existence**: parameter symmetry
   `H_{n,p}(k) = H_{n,1-p}(n - k + 1)` and existence of an interior maximizer `1 ≤ k ≤ n - 1`
   when `n ≥ 2` and `p ≤ 1 - p`.
3. **Elementary upper bound and single-trial equality**: `C_0^{Bin}(n, p) ≤ 1` for `n ≥ 1` and
   `C_0^{Bin}(1, p) = 1`.

## Main declarations

* `Papers.«arxiv-2609.25380».binomialSteinOp`,
  `Papers.«arxiv-2609.25380».binomialWeights`,
  `Papers.«arxiv-2609.25380».binomialUnitBirth`,
  `Papers.«arxiv-2609.25380».binomialUnitBirth_of_le`,
  `Papers.«arxiv-2609.25380».binomialWeights_eq_choose`,
  `Papers.«arxiv-2609.25380».binomialWeights_eq_zero_of_lt`,
  `Papers.«arxiv-2609.25380».binomialWeights_pos`,
  `Papers.«arxiv-2609.25380».binomialWeights_ne_zero_iff`,
  `Papers.«arxiv-2609.25380».choose_succ_mul_real`,
  `Papers.«arxiv-2609.25380».sum_range_binomialWeights`,
  `Papers.«arxiv-2609.25380».binomialBirthDeathDetailedBalance`: standard binomial Stein operator,
  mass/birth-rate lemmas, and unit-death detailed-balance structure.
* `Papers.«arxiv-2609.25380».binomialSteinSetSol`,
  `Papers.«arxiv-2609.25380».binomialEnvelope`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor`,
  `Papers.«arxiv-2609.25380».sSup_const_mul_univ`,
  `Papers.«arxiv-2609.25380».indicator_mem_Icc_zero_one`,
  `Papers.«arxiv-2609.25380».binomialSteinOp_binomialSteinSetSol`,
  `Papers.«arxiv-2609.25380».iSup_abs_binomialSteinSetSol_eq_envelope`,
  `Papers.«arxiv-2609.25380».binomialEnvelope_eq_mills_ratio`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor_eq_iSup_envelope`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor_eq_iSup_setSol`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor_eq_iSup`: scaled indicator solutions, exact
  pointwise envelope, and global Stein factor characterizations.
* `Papers.«arxiv-2609.25380».binomialEnvelope_symm`,
  `Papers.«arxiv-2609.25380».binomialEnvelope_one_eq`,
  `Papers.«arxiv-2609.25380».exists_interior_max_binomialEnvelope`: parameter reflection symmetry,
  boundary evaluation at `k = 1`, and interior maximizer existence for `n ≥ 2`.
* `Papers.«arxiv-2609.25380».binomial_tail_product_le`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor_le_one`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor_one_eq`: universal bound `C_0^{Bin}(n, p) ≤ 1` and
  exact value `1` at `n = 1`.

## Source correspondence

Formalizes the binomial Stein operator setup (`\label{eq:bin-standard}` through
`\label{eq:bin-envelope}`), Lemma `lem:bin-boundary` (`\label{eq:bin-symmetry}`), and Lemma
`lem:bin-one` (`\label{eq:bin-one}`) in Section 5 (`\label{sec:binomial}`) of
`MillsBirthDeath_Symmetric.tex` on Mathlib's
`ProbabilityTheory.binomial` measure.

-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval

namespace Papers.arxiv_2609_25380

/-! ### 1. Binomial Stein Operator, Unit-Death Detailed Balance, and Scaling -/

section OperatorAndScaling

/-- The standard binomial Stein difference operator on `ℕ`:
`binomialSteinOp p n f k = p * (n - k) * f (k + 1) - (1 - p) * k * f k`. -/
def binomialSteinOp (p : unitInterval) (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (p : ℝ) * ((n : ℝ) - (k : ℝ)) * f (k + 1) - (1 - (p : ℝ)) * (k : ℝ) * f k

/-- Definitional equation for `binomialSteinOp`. -/
theorem binomialSteinOp_def (p : unitInterval) (n : ℕ) (f : ℕ → ℝ) :
    binomialSteinOp p n f =
      fun k : ℕ ↦ (p : ℝ) * ((n : ℝ) - (k : ℝ)) * f (k + 1) - (1 - (p : ℝ)) * (k : ℝ) * f k :=
  rfl

/-- Pointwise evaluation of `binomialSteinOp p n f k`. -/
@[simp, grind =] theorem binomialSteinOp_apply (p : unitInterval) (n : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    binomialSteinOp p n f k =
      (p : ℝ) * ((n : ℝ) - (k : ℝ)) * f (k + 1) - (1 - (p : ℝ)) * (k : ℝ) * f k :=
  rfl

/-- Stationary probability mass function `π k = (binomial n p).real {k}` on `ℕ`. -/
def binomialWeights (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ := (binomial n p).real {k}

/-- Definitional equation for `binomialWeights`. -/
theorem binomialWeights_def (n : ℕ) (p : unitInterval) :
    binomialWeights n p = fun k : ℕ ↦ (binomial n p).real {k} := rfl

/-- Pointwise evaluation of `binomialWeights n p k`. -/
@[simp, grind =] theorem binomialWeights_apply (n : ℕ) (p : unitInterval) (k : ℕ) :
    binomialWeights n p k = (binomial n p).real {k} := rfl

/-- Unit-death birth rates `b k = (p / (1 - p)) * (n - k)` for `k ≤ n` and `0` above `n`. -/
def binomialUnitBirth (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  if k ≤ n then ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - (k : ℝ)) else 0

/-- Definitional equation for `binomialUnitBirth`. -/
theorem binomialUnitBirth_def (n : ℕ) (p : unitInterval) :
    binomialUnitBirth n p =
      fun k : ℕ ↦ if k ≤ n then ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - (k : ℝ)) else 0 := rfl

/-- Pointwise evaluation of `binomialUnitBirth n p k`. -/
@[simp, grind =] theorem binomialUnitBirth_apply (n : ℕ) (p : unitInterval) (k : ℕ) :
    binomialUnitBirth n p k =
      if k ≤ n then ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - (k : ℝ)) else 0 := rfl

/-- Evaluation of `binomialUnitBirth n p k` on `k ≤ n`. -/
lemma binomialUnitBirth_of_le {n k : ℕ} (p : unitInterval) (hk : k ≤ n) :
    binomialUnitBirth n p k = ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - (k : ℝ)) := by
  rw [binomialUnitBirth_apply]
  split_ifs
  · rfl

private lemma binomialUnitBirth_of_gt {n k : ℕ} (p : unitInterval) (hk : n < k) :
    binomialUnitBirth n p k = 0 := by
  rw [binomialUnitBirth_apply]
  split_ifs
  · omega
  · rfl

/-- Explicit binomial probability mass formula for `binomialWeights n p k`. -/
lemma binomialWeights_eq_choose (n : ℕ) (p : unitInterval) (k : ℕ) :
    binomialWeights n p k = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [binomialWeights_apply, binomial_real_singleton]

/-- Vanishing of `binomialWeights n p k` above the support `n < k`. -/
lemma binomialWeights_eq_zero_of_lt {n k : ℕ} (p : unitInterval) (hk : n < k) :
    binomialWeights n p k = 0 := by
  rw [binomialWeights_eq_choose, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, zero_mul]

/-- Strict positivity of `binomialWeights n p k` on `k ≤ n` for `p ∈ (0, 1)`. -/
lemma binomialWeights_pos {n k : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hk : k ≤ n) :
    0 < binomialWeights n p k := by
  rw [binomialWeights_eq_choose]
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hc : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  positivity

/-- Characterization of nonzero weights `binomialWeights n p k ≠ 0 ↔ k ≤ n` for `p ∈ (0, 1)`. -/
lemma binomialWeights_ne_zero_iff {n k : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialWeights n p k ≠ 0 ↔ k ≤ n :=
  ⟨fun hne ↦ not_lt.mp fun hlt ↦ hne (binomialWeights_eq_zero_of_lt p hlt),
    fun hkn ↦ (binomialWeights_pos hp0 hp1 hkn).ne'⟩

/-- Real absorption identity `((n + 1).choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (n + 1)`.
-/
lemma choose_succ_mul_real (n k : ℕ) :
    ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) + 1) := by
  have hcast : (((n + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) =
      ((n.choose k * (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm.trans (Nat.mul_comm _ _)
  push_cast at hcast; exact hcast

/-- Total mass identity `∑ k ∈ Finset.range (n + 1), binomialWeights n p k = 1`. -/
lemma sum_range_binomialWeights (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.range (n + 1), binomialWeights n p k = 1 := by
  have hsum : ∑ k ∈ Finset.range (n + 1), binomialWeights n p k =
      ((p : ℝ) + (1 - (p : ℝ))) ^ n := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [binomialWeights_eq_choose]; ring
  rw [hsum, add_sub_cancel, one_pow]

/-- For `p ∈ (0, 1)`, `binomialWeights n p` and `binomialUnitBirth n p` satisfy unit-death
detailed balance on `ℕ`. -/
theorem binomialBirthDeathDetailedBalance (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsBirthDeathDetailedBalance (binomialWeights n p) (binomialUnitBirth n p) where
  pi_zero_pos := by
    rw [binomialWeights_apply, binomial_real_zero]
    exact pow_pos (sub_pos.mpr hp1) n
  pi_nonneg k := by rw [binomialWeights_apply]; exact measureReal_nonneg
  summable_pi := by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
    exact binomialWeights_eq_zero_of_lt p (not_lt.mp (Finset.mem_range.not.mp hk))
  tsum_pi_eq_one := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦
      binomialWeights_eq_zero_of_lt p (not_lt.mp (Finset.mem_range.not.mp hk))]
    exact sum_range_binomialWeights n p
  support_contiguous k hk1 := by
    rw [binomialWeights_ne_zero_iff hp0 hp1] at hk1 ⊢; omega
  detailed_balance k := by
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · have hk_le : k ≤ n := hlt.le
      have hq_ne : 1 - (p : ℝ) ≠ 0 := (sub_pos.mpr hp1).ne'
      have hchoose : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
          ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) := by
        have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
            ((n.choose k * (n - k) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq n k
        push_cast [hk_le] at hcast ⊢; linarith
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [binomialUnitBirth_of_le p hk_le, binomialWeights_eq_choose,
        binomialWeights_eq_choose, hsub, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
      calc
        ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - (k : ℝ)) *
            ((n.choose k : ℝ) * (p : ℝ) ^ k * ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ))))
          = ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) *
              ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1)) := by field_simp
        _ = ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) *
              ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1)) := by rw [hchoose]
        _ = (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) *
              (1 - (p : ℝ)) ^ (n - (k + 1))) := by push_cast; ring
    · rw [binomialUnitBirth_of_le p le_rfl,
        binomialWeights_eq_zero_of_lt p (Nat.lt_succ_self k)]; ring
    · rw [binomialUnitBirth_of_gt p hgt,
        binomialWeights_eq_zero_of_lt p (Nat.lt_succ_of_lt hgt), zero_mul, mul_zero]
  birth_zero_of_succ_zero k hk1 := by
    have hn_lt : n < k + 1 := by
      by_contra hle; rw [not_lt] at hle
      exact (binomialWeights_pos hp0 hp1 hle).ne' hk1
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn_lt) with rfl | hgt
    · rw [binomialUnitBirth_of_le p le_rfl]; ring
    · exact binomialUnitBirth_of_gt p hgt

/-- Scaled canonical indicator solution `f_A = (1 - p)⁻¹ * g_A` for the standard binomial
Stein equation. -/
def binomialSteinSetSol (n : ℕ) (p : unitInterval) (A : Set ℕ) (k : ℕ) : ℝ :=
  (1 - (p : ℝ))⁻¹ * birthDeathSteinSetSol (binomialWeights n p) A k

/-- Definitional equation for `binomialSteinSetSol`. -/
theorem binomialSteinSetSol_def (n : ℕ) (p : unitInterval) (A : Set ℕ) :
    binomialSteinSetSol n p A =
      fun k ↦ (1 - (p : ℝ))⁻¹ * birthDeathSteinSetSol (binomialWeights n p) A k := rfl

/-- Pointwise evaluation of `binomialSteinSetSol n p A k`. -/
@[simp, grind =] theorem binomialSteinSetSol_apply (n : ℕ) (p : unitInterval) (A : Set ℕ)
    (k : ℕ) :
    binomialSteinSetSol n p A k =
      (1 - (p : ℝ))⁻¹ * birthDeathSteinSetSol (binomialWeights n p) A k := rfl

/-- Pointwise binomial Stein envelope `H_{n,p}(k) = H_k / (1 - p)`. -/
def binomialEnvelope (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  birthDeathEnvelope (binomialWeights n p) k / (1 - (p : ℝ))

/-- Definitional equation for `binomialEnvelope`. -/
theorem binomialEnvelope_def (n : ℕ) (p : unitInterval) :
    binomialEnvelope n p = fun k ↦ birthDeathEnvelope (binomialWeights n p) k / (1 - (p : ℝ)) :=
  rfl

/-- Pointwise evaluation of `binomialEnvelope n p k`. -/
@[simp, grind =] theorem binomialEnvelope_apply (n : ℕ) (p : unitInterval) (k : ℕ) :
    binomialEnvelope n p k = birthDeathEnvelope (binomialWeights n p) k / (1 - (p : ℝ)) := rfl

/-- Global binomial Stein solution factor `C_0^{Bin}(n, p) = C_0(π_{n,p}) / (1 - p)`. -/
def binomialSteinFactor (n : ℕ) (p : unitInterval) : ℝ :=
  birthDeathSteinFactor (binomialWeights n p) / (1 - (p : ℝ))

/-- Definitional equation for `binomialSteinFactor`. -/
theorem binomialSteinFactor_def (n : ℕ) (p : unitInterval) :
    binomialSteinFactor n p = birthDeathSteinFactor (binomialWeights n p) / (1 - (p : ℝ)) := rfl

/-- Pointwise evaluation of `binomialSteinFactor n p`. -/
@[simp, grind =] theorem binomialSteinFactor_apply (n : ℕ) (p : unitInterval) :
    binomialSteinFactor n p = birthDeathSteinFactor (binomialWeights n p) / (1 - (p : ℝ)) := rfl

/-- Nonnegative scalar multiplication commutes with `sSup` over a bounded image of `Set.univ`. -/
lemma sSup_const_mul_univ {α : Type*} [Nonempty α] (c : ℝ) (hc : 0 ≤ c)
    (g : α → ℝ) (hg : BddAbove (g '' Set.univ)) :
    sSup ((fun x ↦ c * g x) '' Set.univ) = c * sSup (g '' Set.univ) := by
  have hne : (g '' Set.univ).Nonempty := ⟨_, ⟨Classical.arbitrary α, Set.mem_univ _, rfl⟩⟩
  have hne_mul : ((fun x ↦ c * g x) '' Set.univ).Nonempty :=
    ⟨_, ⟨Classical.arbitrary α, Set.mem_univ _, rfl⟩⟩
  obtain ⟨M, hM⟩ := hg
  have hbdd_mul : BddAbove ((fun x ↦ c * g x) '' Set.univ) := by
    refine ⟨c * M, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM ⟨x, Set.mem_univ _, rfl⟩) hc
  refine le_antisymm (csSup_le hne_mul ?_) ?_
  · rintro _ ⟨x, -, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ ⟨x, Set.mem_univ _, rfl⟩) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hmem : (0 : ℝ) ∈ (fun x ↦ (0 : ℝ) * g x) '' Set.univ :=
        ⟨Classical.arbitrary α, Set.mem_univ _, zero_mul _⟩
      simpa only [zero_mul] using le_csSup hbdd_mul hmem
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le hne ?_
      rintro _ ⟨x, -, rfl⟩
      rw [le_div_iff₀' hc_pos]
      exact le_csSup hbdd_mul ⟨x, Set.mem_univ _, rfl⟩

/-- Any set indicator takes values in `Set.Icc (0 : ℝ) 1`. -/
lemma indicator_mem_Icc_zero_one (A : Set ℕ) (j : ℕ) :
    (A.indicator (fun _ ↦ (1 : ℝ))) j ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases hj : j ∈ A
  · rw [Set.indicator_of_mem hj]; exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem hj]; exact ⟨le_rfl, zero_le_one⟩

private lemma tsum_indicator_mul_binomialWeights (n : ℕ) (p : unitInterval) (A : Set ℕ) :
    ∑' j : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) j * binomialWeights n p j =
      (binomial n p).real A := by
  have hint : ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂binomial n p = (binomial n p).real A :=
    integral_indicator_one (MeasurableSet.of_discrete (s := A))
  rw [← hint, integral_binomial, ← Nat.range_succ_eq_Iic]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj ↦ ?_]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, binomialWeights_eq_choose, mul_comm]
  · rw [binomialWeights_eq_zero_of_lt p (not_lt.mp (Finset.mem_range.not.mp hj)), mul_zero]

/-- Exact binomial Stein equation for indicator test functions: for `p ∈ (0, 1)`, `A : Set ℕ`,
and `k ≤ n`, `binomialSteinOp p n (binomialSteinSetSol n p A) k` equals
`A.indicator (fun _ ↦ 1) k - (binomial n p).real A`. -/
theorem binomialSteinOp_binomialSteinSetSol (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (A : Set ℕ) {k : ℕ} (hk : k ≤ n) :
    binomialSteinOp p n (binomialSteinSetSol n p A) k =
      A.indicator (fun _ ↦ (1 : ℝ)) k - (binomial n p).real A := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_ne : 1 - (p : ℝ) ≠ 0 := (sub_pos.mpr hp1).ne'
  have hop_rel : binomialSteinOp p n (binomialSteinSetSol n p A) k =
      (1 - (p : ℝ)) * birthDeathSteinOp (binomialUnitBirth n p) (binomialSteinSetSol n p A) k := by
    rw [binomialSteinOp_apply, birthDeathSteinOp_apply, binomialUnitBirth_of_le p hk]
    field_simp
  have hscale : birthDeathSteinOp (binomialUnitBirth n p) (binomialSteinSetSol n p A) k =
      (1 - (p : ℝ))⁻¹ * birthDeathSteinOp (binomialUnitBirth n p)
        (birthDeathSteinSetSol (binomialWeights n p) A) k := by
    simpa [binomialSteinSetSol_def] using birthDeathSteinOp_const_mul
      (binomialUnitBirth n p) (1 - (p : ℝ))⁻¹ (birthDeathSteinSetSol (binomialWeights n p) A) k
  have hbd := birthDeathSteinOp_birthDeathSteinSetSol
    (b := binomialUnitBirth n p) A (binomialWeights_pos hp0 hp1 hk).ne'
  rw [hop_rel, hscale, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul, hbd,
    tsum_indicator_mul_binomialWeights]

/-- Pointwise envelope attainment over indicator test functions:
`sSup ((fun A ↦ |binomialSteinSetSol n p A k|) '' Set.univ) = binomialEnvelope n p k`. -/
theorem iSup_abs_binomialSteinSetSol_eq_envelope (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (k : ℕ) :
    sSup ((fun A ↦ |binomialSteinSetSol n p A k|) '' Set.univ) = binomialEnvelope n p k := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hinv_nn : 0 ≤ (1 - (p : ℝ))⁻¹ := inv_nonneg.mpr hq_pos.le
  have habs :
      (fun A : Set ℕ ↦ |binomialSteinSetSol n p A k|) =
        fun A : Set ℕ ↦ (1 - (p : ℝ))⁻¹ * |birthDeathSteinSetSol (binomialWeights n p) A k| := by
    ext A; rw [binomialSteinSetSol_apply, abs_mul, abs_of_nonneg hinv_nn]
  have hbdd :
      BddAbove ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol (binomialWeights n p) A k|) '' Set.univ) := by
    refine ⟨birthDeathEnvelope (binomialWeights n p) k, ?_⟩
    rintro _ ⟨A, -, rfl⟩
    exact abs_birthDeathSteinSol_le_envelope (b := binomialUnitBirth n p)
      (indicator_mem_Icc_zero_one A) k
  rw [habs, sSup_const_mul_univ (1 - (p : ℝ))⁻¹ hinv_nn _ hbdd,
    iSup_abs_birthDeathSteinSetSol_eq_envelope (b := binomialUnitBirth n p) k,
    binomialEnvelope_apply, div_eq_inv_mul]

/-- Explicit Mills-ratio representation of the binomial Stein envelope:
`binomialEnvelope n p k = F_{k-1} * Q_k / ((1 - p) * k * π_k)`. -/
theorem binomialEnvelope_eq_mills_ratio (n : ℕ) (p : unitInterval) (k : ℕ) :
    binomialEnvelope n p k =
      discreteLowerTail (binomialWeights n p) k * discreteUpperTail (binomialWeights n p) k /
        ((1 - (p : ℝ)) * (k : ℝ) * binomialWeights n p k) := by
  rw [binomialEnvelope_apply, birthDeathEnvelope_apply, div_div]; ring

private lemma binomialEnvelope_eq_zero_of_lt {n k : ℕ} (p : unitInterval) (hk : n < k) :
    binomialEnvelope n p k = 0 := by
  rw [binomialEnvelope_eq_mills_ratio, binomialWeights_eq_zero_of_lt p hk, mul_zero, div_zero]

private lemma bddAbove_range_binomialEnvelope (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    BddAbove (Set.range (binomialEnvelope n p)) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_nn : 0 ≤ 1 - (p : ℝ) := (sub_pos.mpr hp1).le
  refine ⟨Finset.sup' (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (binomialEnvelope n p), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hkn : k ≤ n
  · exact Finset.le_sup' (binomialEnvelope n p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  · rw [binomialEnvelope_eq_zero_of_lt p (not_le.mp hkn)]
    have h0_nn : 0 ≤ binomialEnvelope n p 0 := by
      rw [binomialEnvelope_apply]
      exact div_nonneg (birthDeathEnvelope_nonneg (b := binomialUnitBirth n p) 0) hq_nn
    exact h0_nn.trans (Finset.le_sup' (binomialEnvelope n p)
      (Finset.mem_range.mpr (Nat.succ_pos n)))

/-- Global binomial Stein factor as the supremum of `binomialEnvelope n p k` over `1 ≤ k ≤ n`. -/
theorem binomialSteinFactor_eq_iSup_envelope (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor n p =
      sSup ((fun k : {k : ℕ // 1 ≤ k ∧ k ≤ n} ↦ binomialEnvelope n p k.1) '' Set.univ) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hinv_nn : 0 ≤ (1 - (p : ℝ))⁻¹ := inv_nonneg.mpr hq_pos.le
  let e : {k : ℕ // 1 ≤ k ∧ binomialWeights n p k ≠ 0} ≃ {k : ℕ // 1 ≤ k ∧ k ≤ n} :=
    Equiv.subtypeEquivRight fun k ↦ and_congr_right fun _ ↦ binomialWeights_ne_zero_iff hp0 hp1
  have himg_eq :
      (fun k : {k : ℕ // 1 ≤ k ∧ binomialWeights n p k ≠ 0} ↦
          birthDeathEnvelope (binomialWeights n p) k.1) '' Set.univ =
        (fun k : {k : ℕ // 1 ≤ k ∧ k ≤ n} ↦
          birthDeathEnvelope (binomialWeights n p) k.1) '' Set.univ := by
    ext x
    constructor <;> rintro ⟨k, -, rfl⟩
    · exact ⟨e k, Set.mem_univ _, rfl⟩
    · exact ⟨e.symm k, Set.mem_univ _, rfl⟩
  rw [binomialSteinFactor_apply, birthDeathSteinFactor_def, himg_eq, div_eq_inv_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp1 : ((fun k : {k : ℕ // 1 ≤ k ∧ k ≤ 0} ↦
        birthDeathEnvelope (binomialWeights 0 p) k.1) '' Set.univ) = ∅ := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false,
        not_exists]; rintro ⟨k, hk1, hk0⟩; omega
    have hemp2 : ((fun k : {k : ℕ // 1 ≤ k ∧ k ≤ 0} ↦
        binomialEnvelope 0 p k.1) '' Set.univ) = ∅ := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false,
        not_exists]; rintro ⟨k, hk1, hk0⟩; omega
    rw [hemp1, hemp2, Real.sSup_empty, mul_zero]
  · let : Nonempty {k : ℕ // 1 ≤ k ∧ k ≤ n} := ⟨⟨1, le_rfl, hn⟩⟩
    obtain ⟨M, hM⟩ := bddAbove_range_binomialEnvelope n hp0 hp1
    have hbdd_bd : BddAbove ((fun k : {k : ℕ // 1 ≤ k ∧ k ≤ n} ↦
        birthDeathEnvelope (binomialWeights n p) k.1) '' Set.univ) := by
      refine ⟨(1 - (p : ℝ)) * M, ?_⟩
      rintro _ ⟨k, -, rfl⟩
      have hkM : binomialEnvelope n p k.1 ≤ M := hM ⟨k.1, rfl⟩
      rw [binomialEnvelope_apply, div_le_iff₀ hq_pos] at hkM
      linarith
    have hfun :
        (fun k : {k : ℕ // 1 ≤ k ∧ k ≤ n} ↦ binomialEnvelope n p k.1) =
          fun k : {k : ℕ // 1 ≤ k ∧ k ≤ n} ↦
            (1 - (p : ℝ))⁻¹ * birthDeathEnvelope (binomialWeights n p) k.1 := by
      ext k; rw [binomialEnvelope_apply, div_eq_inv_mul]
    rw [hfun, sSup_const_mul_univ (1 - (p : ℝ))⁻¹ hinv_nn _ hbdd_bd]

/-- Global binomial Stein factor as the supremum of `sup_k |binomialSteinSetSol n p A k|` over
`A : Set ℕ`. -/
theorem binomialSteinFactor_eq_iSup_setSol (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor n p =
      sSup ((fun A ↦ sSup (Set.range (fun k ↦ |binomialSteinSetSol n p A k|))) '' Set.univ) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hinv_nn : 0 ≤ (1 - (p : ℝ))⁻¹ := inv_nonneg.mpr hq_pos.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ A k, binomialSteinSetSol 0 p A k = 0 := by
      intro A k
      cases k with
      | zero => rw [binomialSteinSetSol_apply, birthDeathSteinSetSol_zero, mul_zero]
      | succ m =>
        have hpi0 : binomialWeights 0 p (m + 1) = 0 :=
          binomialWeights_eq_zero_of_lt p (Nat.succ_pos m)
        rw [binomialSteinSetSol_apply, birthDeathSteinSetSol_apply, birthDeathSteinSol_succ,
          discreteUpperMills_apply, discreteLowerMills_apply, hpi0]
        simp
    have hemp : ((fun k : {k : ℕ // 1 ≤ k ∧ k ≤ 0} ↦
        binomialEnvelope 0 p k.1) '' Set.univ) = ∅ := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false,
        not_exists]; rintro ⟨k, hk1, hk0⟩; omega
    have h_inner : ∀ A : Set ℕ,
        sSup (Set.range (fun k ↦ |binomialSteinSetSol 0 p A k|)) = 0 := by
      intro A
      have hr : Set.range (fun k ↦ |binomialSteinSetSol 0 p A k|) = {0} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, hzero A k, abs_zero],
          fun hx ↦ ⟨0, by rw [hx, hzero A 0, abs_zero]⟩⟩
      rw [hr, csSup_singleton]
    have h_outer :
        ((fun A ↦ sSup (Set.range (fun k ↦ |binomialSteinSetSol 0 p A k|))) '' Set.univ) = {0} := by
      ext x
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨A, hA⟩ ↦ by rw [← hA, h_inner A], fun hx ↦ ⟨∅, by rw [hx, h_inner ∅]⟩⟩
    rw [binomialSteinFactor_eq_iSup_envelope 0 hp0 hp1, hemp, Real.sSup_empty, h_outer,
      csSup_singleton]
  · obtain ⟨M, hM⟩ := bddAbove_range_binomialEnvelope n hp0 hp1
    have hle_env : ∀ j : ℕ, birthDeathEnvelope (binomialWeights n p) j ≤ (1 - (p : ℝ)) * M := by
      intro j
      have hkM : binomialEnvelope n p j ≤ M := hM ⟨j, rfl⟩
      rw [binomialEnvelope_apply, div_le_iff₀ hq_pos] at hkM
      linarith
    have hbdd_env : BddAbove (Set.range (birthDeathEnvelope (binomialWeights n p))) :=
      ⟨(1 - (p : ℝ)) * M, by rintro _ ⟨k, rfl⟩; exact hle_env k⟩
    have hbd := birthDeathSteinFactor_eq_iSup_setSol
      (b := binomialUnitBirth n p) (binomialWeights_pos hp0 hp1 hn).ne' hbdd_env
    have h_inner : ∀ A : Set ℕ,
        sSup (Set.range (fun k ↦ |binomialSteinSetSol n p A k|)) =
          (1 - (p : ℝ))⁻¹ *
            sSup (Set.range (fun k ↦ |birthDeathSteinSetSol (binomialWeights n p) A k|)) := by
      intro A
      have hr1 :
          Set.range (fun k ↦ |binomialSteinSetSol n p A k|) =
            (fun k ↦ (1 - (p : ℝ))⁻¹ * |birthDeathSteinSetSol (binomialWeights n p) A k|) ''
              Set.univ := by
        ext x; simp [binomialSteinSetSol_apply, abs_mul, abs_of_nonneg hinv_nn]
      have hr2 :
          Set.range (fun k ↦ |birthDeathSteinSetSol (binomialWeights n p) A k|) =
            (fun k ↦ |birthDeathSteinSetSol (binomialWeights n p) A k|) '' Set.univ := by
        ext x; simp
      have hbdd_A :
          BddAbove ((fun k ↦ |birthDeathSteinSetSol (binomialWeights n p) A k|) '' Set.univ) := by
        refine ⟨(1 - (p : ℝ)) * M, ?_⟩
        rintro _ ⟨k, -, rfl⟩
        exact (abs_birthDeathSteinSol_le_envelope (b := binomialUnitBirth n p)
          (indicator_mem_Icc_zero_one A) k).trans (hle_env k)
      rw [hr1, hr2, sSup_const_mul_univ (1 - (p : ℝ))⁻¹ hinv_nn _ hbdd_A]
    have hbdd_outer :
        BddAbove ((fun A ↦ sSup (Set.range (fun k ↦
          |birthDeathSteinSetSol (binomialWeights n p) A k|))) '' Set.univ) := by
      refine ⟨(1 - (p : ℝ)) * M, ?_⟩
      rintro _ ⟨A, -, rfl⟩
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      exact (abs_birthDeathSteinSol_le_envelope (b := binomialUnitBirth n p)
        (indicator_mem_Icc_zero_one A) k).trans (hle_env k)
    simp_rw [h_inner]
    rw [sSup_const_mul_univ (1 - (p : ℝ))⁻¹ hinv_nn _ hbdd_outer, ← hbd,
      binomialSteinFactor_apply, div_eq_inv_mul]

/-- Global binomial Stein factor supremum characterizations over `{1, ..., n}` and `Set ℕ`. -/
theorem binomialSteinFactor_eq_iSup (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor n p =
      sSup ((fun k : {k : ℕ // 1 ≤ k ∧ k ≤ n} ↦ binomialEnvelope n p k.1) '' Set.univ) ∧
    binomialSteinFactor n p =
      sSup ((fun A ↦ sSup (Set.range (fun k ↦ |binomialSteinSetSol n p A k|))) '' Set.univ) :=
  ⟨binomialSteinFactor_eq_iSup_envelope n hp0 hp1, binomialSteinFactor_eq_iSup_setSol n hp0 hp1⟩

end OperatorAndScaling

/-! ### 2. Reflection Symmetry and Interior Maximizer Existence -/

section ReflectionAndInteriorMax

private lemma discreteUpperTail_binomialWeights_eq_sum_range (n : ℕ) (p : unitInterval)
    {k : ℕ} (hkn : k ≤ n) :
    discreteUpperTail (binomialWeights n p) k =
      ∑ j ∈ Finset.range (n - k + 1), binomialWeights n p (k + j) := by
  rw [discreteUpperTail_apply]
  refine tsum_eq_sum fun j hj ↦ ?_
  exact binomialWeights_eq_zero_of_lt p (by have := not_lt.mp (Finset.mem_range.not.mp hj); omega)

/-- Reflection symmetry of the binomial Stein envelope: for `p ∈ (0, 1)` and `1 ≤ k ≤ n`,
`binomialEnvelope n p k = binomialEnvelope n (unitInterval.symm p) (n - k + 1)`. -/
theorem binomialEnvelope_symm {n k : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    binomialEnvelope n p k = binomialEnvelope n (unitInterval.symm p) (n - k + 1) := by
  set q : unitInterval := unitInterval.symm p
  have hq0 : 0 < (q : ℝ) := by rw [unitInterval.coe_symm_eq]; exact sub_pos.mpr hp1
  have hq1 : (q : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; exact sub_lt_self 1 hp0
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have := binomialBirthDeathDetailedBalance n hq0 hq1
  have hlow_q :
      discreteLowerTail (binomialWeights n q) (n - k + 1) =
        discreteUpperTail (binomialWeights n p) k := by
    rw [discreteLowerTail_apply, ← Finset.sum_range_reflect,
      discreteUpperTail_binomialWeights_eq_sum_range n p hkn]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n - k + 1 := Finset.mem_range.mp hj
    have hsub1 : n - k + 1 - 1 - j = n - (k + j) := by omega
    have hsub2 : n - (n - (k + j)) = k + j := by omega
    rw [binomialWeights_eq_choose, binomialWeights_eq_choose, hsub1, hsub2,
      Nat.choose_symm (by omega : k + j ≤ n), unitInterval.coe_symm_eq, sub_sub_cancel]
    ring
  have hupp_q :
      discreteUpperTail (binomialWeights n q) (n - k + 1) =
        discreteLowerTail (binomialWeights n p) k := by
    have hp_comp :=
      @discreteLowerTail_add_discreteUpperTail (binomialWeights n p) (binomialUnitBirth n p) _ k
    have hq_comp := @discreteLowerTail_add_discreteUpperTail
      (binomialWeights n q) (binomialUnitBirth n q) _ (n - k + 1)
    linarith
  have hden :
      (1 - (q : ℝ)) * ((n - k + 1 : ℕ) : ℝ) * binomialWeights n q (n - k + 1) =
        (1 - (p : ℝ)) * (k : ℝ) * binomialWeights n p k := by
    have hchoose : ((n - k + 1 : ℕ) : ℝ) * (n.choose (n - k + 1) : ℝ) =
        (n.choose k : ℝ) * (k : ℝ) := by
      have hsymm : n.choose (n - k + 1) = n.choose (k - 1) := by
        rw [← Nat.choose_symm (by omega : n - k + 1 ≤ n),
          show n - (n - k + 1) = k - 1 by omega]
      have hnat : n.choose ((k - 1) + 1) * ((k - 1) + 1) = n.choose (k - 1) * (n - (k - 1)) :=
        Nat.choose_succ_right_eq n (k - 1)
      rw [show (k - 1) + 1 = k by omega, show n - (k - 1) = n - k + 1 by omega] at hnat
      have hcast : ((n.choose k * k : ℕ) : ℝ) = ((n.choose (k - 1) * (n - k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hsymm]
      push_cast at hcast ⊢
      linarith
    have hsub_q : n - (n - k + 1) = k - 1 := by omega
    have hpow_p : (p : ℝ) * (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have hpow_q : (1 - (p : ℝ)) ^ (n - k + 1) = (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (n - k) := by
      rw [pow_succ]; ring
    rw [binomialWeights_eq_choose, binomialWeights_eq_choose, hsub_q, unitInterval.coe_symm_eq]
    calc
      (1 - (1 - (p : ℝ))) * ((n - k + 1 : ℕ) : ℝ) *
          ((n.choose (n - k + 1) : ℝ) * (1 - (p : ℝ)) ^ (n - k + 1) *
            (1 - (1 - (p : ℝ))) ^ (k - 1))
        = (((n - k + 1 : ℕ) : ℝ) * (n.choose (n - k + 1) : ℝ)) *
            ((p : ℝ) * (p : ℝ) ^ (k - 1)) * (1 - (p : ℝ)) ^ (n - k + 1) := by ring
      _ = ((n.choose k : ℝ) * (k : ℝ)) * (p : ℝ) ^ k *
            ((1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (n - k)) := by rw [hchoose, hpow_p, hpow_q]
      _ = (1 - (p : ℝ)) * (k : ℝ) *
            ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by ring
  rw [binomialEnvelope_eq_mills_ratio, binomialEnvelope_eq_mills_ratio, hlow_q, hupp_q, hden,
    mul_comm (discreteUpperTail (binomialWeights n p) k)]

/-- Closed-form binomial envelope evaluation at the left endpoint `k = 1`:
`binomialEnvelope n p 1 = (1 - (1 - p) ^ n) / (n * p)`. -/
lemma binomialEnvelope_one_eq {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialEnvelope n p 1 = (1 - (1 - (p : ℝ)) ^ n) / ((n : ℝ) * (p : ℝ)) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hlow : discreteLowerTail (binomialWeights n p) 1 = (1 - (p : ℝ)) ^ n := by
    rw [discreteLowerTail_apply, Finset.sum_range_one, binomialWeights_apply, binomial_real_zero]
  have hupp : discreteUpperTail (binomialWeights n p) 1 = 1 - (1 - (p : ℝ)) ^ n := by
    linarith [@discreteLowerTail_add_discreteUpperTail
      (binomialWeights n p) (binomialUnitBirth n p) _ 1]
  have hpi1 : binomialWeights n p 1 = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (n - 1) := by
    rw [binomialWeights_eq_choose, Nat.choose_one_right, pow_one]
  have hpow : (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (n - 1) = (1 - (p : ℝ)) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hqn_ne : (1 - (p : ℝ)) ^ n ≠ 0 := pow_ne_zero n (sub_pos.mpr hp1).ne'
  rw [binomialEnvelope_eq_mills_ratio, hlow, hupp, hpi1, Nat.cast_one, mul_one]
  calc
    (1 - (p : ℝ)) ^ n * (1 - (1 - (p : ℝ)) ^ n) /
        ((1 - (p : ℝ)) * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (n - 1)))
      = (1 - (p : ℝ)) ^ n * (1 - (1 - (p : ℝ)) ^ n) /
          ((1 - (p : ℝ)) ^ n * ((n : ℝ) * (p : ℝ))) := by rw [← hpow]; ring
    _ = (1 - (1 - (p : ℝ)) ^ n) / ((n : ℝ) * (p : ℝ)) := by field_simp

private lemma binomialEnvelope_self_le_one {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hpq : (p : ℝ) ≤ 1 - (p : ℝ)) :
    binomialEnvelope n p n ≤ binomialEnvelope n p 1 := by
  have hp1 : (p : ℝ) < 1 := by linarith
  set q : ℝ := 1 - (p : ℝ)
  have hq_pos : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have h1 : binomialEnvelope n p 1 = (1 - q ^ n) / ((n : ℝ) * (p : ℝ)) :=
    binomialEnvelope_one_eq hn hp0 hp1
  have hn_eq : binomialEnvelope n p n = (1 - (p : ℝ) ^ n) / ((n : ℝ) * q) := by
    rw [binomialEnvelope_symm hp0 hp1 hn le_rfl, Nat.sub_self, zero_add,
      binomialEnvelope_one_eq hn hq_pos hq1, unitInterval.coe_symm_eq, sub_sub_cancel]
  rw [h1, hn_eq]
  rcases eq_or_lt_of_le hpq with hpq_eq | hpq_lt
  · rw [hpq_eq]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ (mul_pos hn_pos hq_pos) (mul_pos hn_pos hp0)]
    have hgeom :
        (∑ i ∈ Finset.range (n + 1), q ^ i * (p : ℝ) ^ (n - i)) * (q - (p : ℝ)) =
          q ^ (n + 1) - (p : ℝ) ^ (n + 1) := by
      simpa [Nat.add_sub_cancel] using geom_sum₂_mul q (p : ℝ) (n + 1)
    have hsum_le : ∑ i ∈ Finset.range (n + 1), q ^ i * (p : ℝ) ^ (n - i) ≤ 1 := by
      calc
        ∑ i ∈ Finset.range (n + 1), q ^ i * (p : ℝ) ^ (n - i)
          ≤ ∑ i ∈ Finset.range (n + 1), q ^ i * (p : ℝ) ^ (n - i) * (n.choose i : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hc1 : (1 : ℝ) ≤ (n.choose i : ℝ) := by
              exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
            have hterm_nn : 0 ≤ q ^ i * (p : ℝ) ^ (n - i) :=
              mul_nonneg (pow_nonneg hq_pos.le i) (pow_nonneg hp0.le (n - i))
            nlinarith
        _ = (q + (p : ℝ)) ^ n := (add_pow q (p : ℝ) n).symm
        _ = 1 := by rw [show q + (p : ℝ) = 1 by dsimp only [q]; ring, one_pow]
    have hqp_pos : 0 < q - (p : ℝ) := sub_pos.mpr hpq_lt
    have hpow_le : q ^ (n + 1) - (p : ℝ) ^ (n + 1) ≤ q - (p : ℝ) := by
      calc
        q ^ (n + 1) - (p : ℝ) ^ (n + 1)
          = (∑ i ∈ Finset.range (n + 1), q ^ i * (p : ℝ) ^ (n - i)) * (q - (p : ℝ)) :=
            hgeom.symm
        _ ≤ 1 * (q - (p : ℝ)) := mul_le_mul_of_nonneg_right hsum_le hqp_pos.le
        _ = q - (p : ℝ) := one_mul _
    have hdiff :
        (1 - q ^ n) * ((n : ℝ) * q) - (1 - (p : ℝ) ^ n) * ((n : ℝ) * (p : ℝ)) =
          (n : ℝ) * ((q - (p : ℝ)) - (q ^ (n + 1) - (p : ℝ) ^ (n + 1))) := by ring
    nlinarith

/-- For `n ≥ 2` and `0 < p ≤ 1 - p`, the binomial Stein envelope attains its maximum over
`{1, ..., n}` at an interior index `1 ≤ k ≤ n - 1`. -/
theorem exists_interior_max_binomialEnvelope {n : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hpq : (p : ℝ) ≤ 1 - (p : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧
      ∀ j : ℕ, 1 ≤ j → binomialEnvelope n p j ≤ binomialEnvelope n p k := by
  have hp1 : (p : ℝ) < 1 := by linarith
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_nn : 0 ≤ 1 - (p : ℝ) := (sub_pos.mpr hp1).le
  let s : Finset ℕ := Finset.Icc 1 n
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ :=
    Finset.exists_max_image s (binomialEnvelope n p) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rcases Finset.mem_Icc.mp hk₀_mem with ⟨hk₀_1, hk₀_n⟩
  have hglobal : ∀ j : ℕ, 1 ≤ j → binomialEnvelope n p j ≤ binomialEnvelope n p k₀ := by
    intro j hj1
    by_cases hjn : j ≤ n
    · exact hk₀_max j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)
    · rw [binomialEnvelope_eq_zero_of_lt p (not_le.mp hjn), binomialEnvelope_apply]
      exact div_nonneg (birthDeathEnvelope_nonneg (b := binomialUnitBirth n p) k₀) hq_nn
  by_cases hk₀_int : k₀ ≤ n - 1
  · exact ⟨k₀, hk₀_1, hk₀_int, hglobal⟩
  · have hk₀_eq : k₀ = n := by omega
    rw [hk₀_eq] at hglobal
    exact ⟨1, le_rfl, by omega,
      fun j hj1 ↦ (hglobal j hj1).trans (binomialEnvelope_self_le_one (by omega) hp0 hpq)⟩

end ReflectionAndInteriorMax

/-! ### 3. Elementary Bound `C_0^{Bin}(n, p) ≤ 1` and `n = 1` Equality -/

section ElementaryOneBound

private lemma centered_binomialWeights_eq {n : ℕ} (p : unitInterval) (hp1 : (p : ℝ) < 1) (j : ℕ) :
    ((j : ℝ) - (n : ℝ) * (p : ℝ)) * binomialWeights n p j =
      (1 - (p : ℝ)) *
        ((j : ℝ) * binomialWeights n p j - ((j + 1 : ℕ) : ℝ) * binomialWeights n p (j + 1)) := by
  have hq_ne : 1 - (p : ℝ) ≠ 0 := (sub_pos.mpr hp1).ne'
  rcases le_or_gt j n with hjn | hnj
  · have hdb :
        ((j + 1 : ℕ) : ℝ) * binomialWeights n p (j + 1) =
          binomialUnitBirth n p j * binomialWeights n p j := by
      have hchoose : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
          ((n : ℝ) - (j : ℝ)) * (n.choose j : ℝ) := by
        have hcast : ((n.choose (j + 1) * (j + 1) : ℕ) : ℝ) =
            ((n.choose j * (n - j) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq n j
        push_cast [hjn] at hcast ⊢
        linarith
      rcases eq_or_lt_of_le hjn with rfl | hj_lt
      · rw [binomialUnitBirth_of_le p le_rfl,
          binomialWeights_eq_zero_of_lt p (Nat.lt_succ_self j)]
        ring
      · have hsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [binomialUnitBirth_of_le p hjn, binomialWeights_eq_choose,
          binomialWeights_eq_choose, hsub, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
        calc
          ((j + 1 : ℕ) : ℝ) *
              ((n.choose (j + 1) : ℝ) * ((p : ℝ) ^ j * (p : ℝ)) *
                (1 - (p : ℝ)) ^ (n - (j + 1)))
            = ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) *
                ((p : ℝ) ^ j * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (j + 1)) := by ring
          _ = ((n : ℝ) - (j : ℝ)) * (n.choose j : ℝ) *
                ((p : ℝ) ^ j * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (j + 1)) := by rw [hchoose]
          _ = ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - (j : ℝ)) *
                ((n.choose j : ℝ) * (p : ℝ) ^ j *
                  ((1 - (p : ℝ)) ^ (n - (j + 1)) * (1 - (p : ℝ)))) := by field_simp
    rw [hdb, binomialUnitBirth_of_le p hjn]
    field_simp
    ring
  · rw [binomialWeights_eq_zero_of_lt p hnj,
      binomialWeights_eq_zero_of_lt p (Nat.lt_succ_of_lt hnj)]
    ring

/-- Covariance inequality for binomial tails: for `p ∈ (0, 1)` and `k ≤ n`,
`F_{k-1} * Q_k ≤ (1 - p) * k * π_k`. -/
theorem binomial_tail_product_le {n k : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hkn : k ≤ n) :
    discreteLowerTail (binomialWeights n p) k * discreteUpperTail (binomialWeights n p) k ≤
      (1 - (p : ℝ)) * (k : ℝ) * binomialWeights n p k := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  let w := binomialWeights n p
  let f : ℕ → ℝ := fun j ↦ (j : ℝ) * w j
  have hk_le_n1 : k ≤ n + 1 := Nat.le_trans hkn (Nat.le_succ n)
  have hf_n1 : f (n + 1) = 0 := by
    change ((n + 1 : ℕ) : ℝ) * binomialWeights n p (n + 1) = 0
    rw [binomialWeights_eq_zero_of_lt p (Nat.lt_succ_self n), mul_zero]
  have hf_0 : f 0 = 0 := by dsimp only [f]; rw [Nat.cast_zero, zero_mul]
  have h_upper_cov :
      ∑ j ∈ Finset.Ico k (n + 1), ((j : ℝ) - (n : ℝ) * (p : ℝ)) * w j =
        (1 - (p : ℝ)) * (k : ℝ) * w k := by
    have hterm :
        ∑ j ∈ Finset.Ico k (n + 1), ((j : ℝ) - (n : ℝ) * (p : ℝ)) * w j =
          ∑ j ∈ Finset.Ico k (n + 1), (1 - (p : ℝ)) * (f j - f (j + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ centered_binomialWeights_eq (n := n) p hp1 j
    have htele : ∑ j ∈ Finset.Ico k (n + 1), (f j - f (j + 1)) = f k - f (n + 1) := by
      rw [Finset.sum_Ico_eq_sub _ hk_le_n1, Finset.sum_range_sub' f (n + 1),
        Finset.sum_range_sub' f k]
      ring
    rw [hterm, ← Finset.mul_sum, htele, hf_n1, sub_zero]
    dsimp only [f]; ring
  have h_mean : ∑ j ∈ Finset.range (n + 1), (j : ℝ) * w j = (n : ℝ) * (p : ℝ) := by
    have hzero : ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - (n : ℝ) * (p : ℝ)) * w j = 0 := by
      have hterm :
          ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - (n : ℝ) * (p : ℝ)) * w j =
            ∑ j ∈ Finset.range (n + 1), (1 - (p : ℝ)) * (f j - f (j + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ centered_binomialWeights_eq (n := n) p hp1 j
      rw [hterm, ← Finset.mul_sum, Finset.sum_range_sub' f (n + 1), hf_0, hf_n1, sub_self,
        mul_zero]
    have hsplit :
        ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - (n : ℝ) * (p : ℝ)) * w j =
          (∑ j ∈ Finset.range (n + 1), (j : ℝ) * w j) -
            (n : ℝ) * (p : ℝ) * ∑ j ∈ Finset.range (n + 1), w j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, sum_range_binomialWeights n p, mul_one] at hzero
    linarith
  have h_mean_split :
      (∑ j ∈ Finset.range k, (j : ℝ) * w j) + (∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i) =
        (n : ℝ) * (p : ℝ) := by
    rw [Finset.sum_range_add_sum_Ico (fun j ↦ (j : ℝ) * w j) hk_le_n1, h_mean]
  let F : ℝ := discreteLowerTail w k
  let Q : ℝ := discreteUpperTail w k
  have hF_def : F = ∑ j ∈ Finset.range k, w j := discreteLowerTail_apply w k
  have hFQ1 : F + Q = 1 :=
    @discreteLowerTail_add_discreteUpperTail (binomialWeights n p) (binomialUnitBirth n p) _ k
  have hQ_eq : Q = ∑ i ∈ Finset.Ico k (n + 1), w i := by
    have h2 : F + ∑ i ∈ Finset.Ico k (n + 1), w i = 1 := by
      rw [hF_def, Finset.sum_range_add_sum_Ico w hk_le_n1]
      exact sum_range_binomialWeights n p
    linarith
  have h_double_le :
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico k (n + 1), w j * w i ≤
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico k (n + 1), ((i : ℝ) - (j : ℝ)) * w j * w i := by
    refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ ?_
    have hij : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) :=
        Nat.cast_le.mpr (Nat.le_trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
          (Finset.mem_Ico.mp hi).1)
      push_cast at hcast; linarith
    have hpi_nn : 0 ≤ w j * w i :=
      mul_nonneg (IsBirthDeathDetailedBalance.pi_nonneg j)
        (IsBirthDeathDetailedBalance.pi_nonneg i)
    calc
      w j * w i = 1 * (w j * w i) := (one_mul _).symm
      _ ≤ ((i : ℝ) - (j : ℝ)) * (w j * w i) := mul_le_mul_of_nonneg_right hij hpi_nn
      _ = ((i : ℝ) - (j : ℝ)) * w j * w i := by ring
  have hlhs_eq : ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico k (n + 1), w j * w i = F * Q := by
    rw [hF_def, hQ_eq, Finset.sum_mul_sum]
  have hrhs_eq :
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico k (n + 1), ((i : ℝ) - (j : ℝ)) * w j * w i =
        (1 - (p : ℝ)) * (k : ℝ) * w k := by
    have hsplit_ij :
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico k (n + 1), ((i : ℝ) - (j : ℝ)) * w j * w i =
          F * (∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i) -
            (∑ j ∈ Finset.range k, (j : ℝ) * w j) * Q := by
      have h1 :
          ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico k (n + 1), ((i : ℝ) - (j : ℝ)) * w j * w i =
            ∑ j ∈ Finset.range k,
              (w j * (∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i) -
                ((j : ℝ) * w j) * (∑ i ∈ Finset.Ico k (n + 1), w i)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hF_def, ← hQ_eq]
    have h_upper_split :
        ∑ i ∈ Finset.Ico k (n + 1), ((i : ℝ) - (n : ℝ) * (p : ℝ)) * w i =
          (∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i) - (n : ℝ) * (p : ℝ) * Q := by
      rw [hQ_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico k (n + 1), ((i : ℝ) - (j : ℝ)) * w j * w i
        = F * (∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i) -
            ((n : ℝ) * (p : ℝ) - ∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i) * Q := by
          rw [hsplit_ij, show ∑ j ∈ Finset.range k, (j : ℝ) * w j =
            (n : ℝ) * (p : ℝ) - ∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i by linarith]
      _ = (F + Q) * (∑ i ∈ Finset.Ico k (n + 1), (i : ℝ) * w i) - (n : ℝ) * (p : ℝ) * Q := by ring
      _ = ∑ i ∈ Finset.Ico k (n + 1), ((i : ℝ) - (n : ℝ) * (p : ℝ)) * w i := by
          rw [hFQ1, one_mul, h_upper_split]
      _ = (1 - (p : ℝ)) * (k : ℝ) * w k := h_upper_cov
  linarith

/-- Universal upper bound `binomialSteinFactor n p ≤ 1` for `n ≥ 1` and `p ∈ (0, 1)`. -/
theorem binomialSteinFactor_le_one {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor n p ≤ 1 := by
  rw [binomialSteinFactor_eq_iSup_envelope n hp0 hp1]
  have hne : ((fun k : {k : ℕ // 1 ≤ k ∧ k ≤ n} ↦ binomialEnvelope n p k.1) '' Set.univ).Nonempty :=
    ⟨binomialEnvelope n p 1, ⟨⟨1, le_rfl, hn⟩, Set.mem_univ _, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨k, hk1, hkn⟩, -, rfl⟩
  dsimp only
  rw [binomialEnvelope_eq_mills_ratio]
  have hden_nn : 0 ≤ (1 - (p : ℝ)) * (k : ℝ) * binomialWeights n p k :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hp1).le (Nat.cast_nonneg k))
      (binomialWeights_pos hp0 hp1 hkn).le
  exact div_le_one_of_le₀ (binomial_tail_product_le hp0 hp1 hkn) hden_nn

/-- At `n = 1` and `p ∈ (0, 1)`, the binomial Stein factor equals `1`. -/
theorem binomialSteinFactor_one_eq {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor 1 p = 1 := by
  have h1 : binomialEnvelope 1 p 1 = 1 := by
    rw [binomialEnvelope_one_eq le_rfl hp0 hp1, pow_one, Nat.cast_one, one_mul,
      sub_sub_cancel, div_self hp0.ne']
  rw [binomialSteinFactor_eq_iSup_envelope 1 hp0 hp1]
  have himg :
      (fun k : {k : ℕ // 1 ≤ k ∧ k ≤ 1} ↦ binomialEnvelope 1 p k.1) '' Set.univ = {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨k, hk1, hkn⟩, rfl⟩
      obtain rfl : k = 1 := by omega
      exact h1
    · rintro rfl
      exact ⟨⟨1, le_rfl, le_rfl⟩, h1⟩
  rw [himg, csSup_singleton]

end ElementaryOneBound

end Papers.arxiv_2609_25380

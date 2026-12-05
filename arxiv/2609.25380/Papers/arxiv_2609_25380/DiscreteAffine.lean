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
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds


/-!
# Discrete Birth--Death Stein Factors, Affine Birth Rates, and Poisson Law

Formalization under standard Lean axioms of the discrete birth--death Mills-ratio calculus,
Brown--Xia first-increment characterization, affine birth-rate solution-factor bounds, uniform
nonnegative-slope correction, and Poisson distribution specialization in Sections 1--4.1 of
Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric
Potential Distributions* (`arXiv:2609.25380v1`).

## Main declarations

* `Papers.«arxiv-2609.25380».lowerMills_recurrence`,
  `Papers.«arxiv-2609.25380».upperMills_recurrence`,
  `Papers.«arxiv-2609.25380».indicator_steinSol_mills_decomposition`,
  `Papers.«arxiv-2609.25380».pointwise_envelope_identity`,
  `Papers.«arxiv-2609.25380».global_steinFactor_eq_iSup_unit`,
  `Papers.«arxiv-2609.25380».brownXia_mills_proposition`,
  `Papers.«arxiv-2609.25380».brownXia_condition_C4`: discrete Mills recurrences, indicator
  Stein-solution representation, pointwise and global Stein factors, and the Brown--Xia
  first-increment characterization.
* `Papers.«arxiv-2609.25380».poissonWeights`, `Papers.«arxiv-2609.25380».poissonEnvelope`,
  `Papers.«arxiv-2609.25380».poissonSteinFactor`,
  `Papers.«arxiv-2609.25380».poissonLatticeCorrection`,
  `Papers.«arxiv-2609.25380».poissonBirthDeathDetailedBalance`,
  `Papers.«arxiv-2609.25380».poisson_steinEq`,
  `Papers.«arxiv-2609.25380».poissonEnvelope_le_one`,
  `Papers.«arxiv-2609.25380».poissonSteinFactor_le_one`,
  `Papers.«arxiv-2609.25380».poissonSteinFactor_le_lattice`,
  `Papers.«arxiv-2609.25380».exists_eq_poissonLatticeCorrection`,
  `Papers.«arxiv-2609.25380».poissonSteinFactor_le_min`,
  `Papers.«arxiv-2609.25380».poissonSteinFactor_le_coarse`,
  `Papers.«arxiv-2609.25380».poisson_coarse_lt_barbour`,
  `Papers.«arxiv-2609.25380».poisson_increment_eq_and_le`,
  `Papers.«arxiv-2609.25380».poisson_increment_eq_at_one`,
  `Papers.«arxiv-2609.25380».poisson_increment_eq_at_zero`,
  `Papers.«arxiv-2609.25380».poisson_uniform_increment_le`,
  `Papers.«arxiv-2609.25380».poisson_increment_sup_eq`,
  `Papers.«arxiv-2609.25380».poisson_increment_bound_le_min`: Poisson detailed balance, indicator
  Stein equation, elementary unit bound, lattice-corrected and coarse Stein-factor bounds,
  comparison with the Barbour--Holst--Janson constant, and Brown--Xia increment bounds.

## Source correspondence

Formalizes the Poisson benchmark in Section 1 (`\label{eq:intro-poisson-stein}` and
`\label{eq:intro-poisson-factors}`), Sections 2 and 3, Remark `rem:poisson-coarse`, and
Subsection 4.1 (`\label{subsec:poisson}`, including `\label{eq:kappa-P}`) plus the Poisson
specialization of Remark `rem:three-increments` of
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2609_25380

/-! ### Section 2: Discrete Mills Ratios and the Brown--Xia Increment Structure -/

section DiscreteGeneral

/-- Interior recurrence for the lower discrete Mills ratio:
`b k * discreteLowerMills μ (k + 1) - k * discreteLowerMills μ k = 1`. -/
theorem lowerMills_recurrence {μ b : ℕ → ℝ} [IsBirthDeathDetailedBalance μ b]
    {k : ℕ} (hk : 1 ≤ k) (hμ : μ (k + 1) ≠ 0) :
    b k * discreteLowerMills μ (k + 1) - (k : ℝ) * discreteLowerMills μ k = 1 :=
  birth_mul_lowerMills_succ_sub hk hμ

/-- Interior recurrence for the upper discrete Mills ratio:
`b k * discreteUpperMills μ (k + 1) - k * discreteUpperMills μ k = -1`. -/
theorem upperMills_recurrence {μ b : ℕ → ℝ} [IsBirthDeathDetailedBalance μ b]
    {k : ℕ} (hk : 1 ≤ k) (hμ : μ (k + 1) ≠ 0) :
    b k * discreteUpperMills μ (k + 1) - (k : ℝ) * discreteUpperMills μ k = -1 :=
  birth_mul_upperMills_succ_sub hk hμ

/-- Mills-ratio decomposition of the indicator birth--death Stein solution `g_A`:
`g_A k = M_k^+ * ∑_{j < k} 1_A(j) μ_j - M_k^- * ∑_{j ≥ k} 1_A(j) μ_j`. -/
theorem indicator_steinSol_mills_decomposition (μ : ℕ → ℝ) (A : Set ℕ) (k : ℕ) :
    birthDeathSteinSetSol μ A k =
      discreteUpperMills μ k *
          (∑ j ∈ Finset.range k, A.indicator (fun _ ↦ (1 : ℝ)) j * μ j) -
        discreteLowerMills μ k *
          (∑' j : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) (k + j) * μ (k + j)) := by
  cases k with
  | zero =>
    simp
  | succ m =>
    rw [birthDeathSteinSetSol_apply, birthDeathSteinSol_succ]

/-- Pointwise indicator envelope identity and harmonic-mean Mills representation:
`sSup_A |g_A(k)| = birthDeathEnvelope μ k = M_k^- M_k^+ / (M_k^- + M_k^+)`. -/
theorem pointwise_envelope_identity {μ b : ℕ → ℝ} [IsBirthDeathDetailedBalance μ b] (k : ℕ) :
    sSup ((fun A : Set ℕ ↦ |birthDeathSteinSetSol μ A k|) '' Set.univ) =
        birthDeathEnvelope μ k ∧
      birthDeathEnvelope μ k =
        discreteLowerMills μ k * discreteUpperMills μ k /
          (discreteLowerMills μ k + discreteUpperMills μ k) :=
  ⟨iSup_abs_birthDeathSteinSetSol_eq_envelope k,
    birthDeathEnvelope_eq_mills k⟩

private lemma birthDeathSteinSetSol_lt_eq (μ : ℕ → ℝ) (m : ℕ) :
    birthDeathSteinSetSol μ {j : ℕ | j < m + 1} (m + 1) = birthDeathEnvelope μ (m + 1) := by
  rw [birthDeathSteinSetSol_apply, birthDeathSteinSol_succ]
  have hS : ∑ j ∈ Finset.range (m + 1),
      ({j : ℕ | j < m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j * μ j =
      discreteLowerTail μ (m + 1) := by
    rw [discreteLowerTail_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Set.indicator_of_mem (Finset.mem_range.mp hj), one_mul]
  have hT : ∑' j : ℕ,
      ({j : ℕ | j < m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (m + 1 + j) *
        μ (m + 1 + j) = 0 := by
    have hz : ∀ j : ℕ,
        ({j : ℕ | j < m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (m + 1 + j) *
          μ (m + 1 + j) = 0 := fun j ↦ by
      rw [Set.indicator_of_notMem (by dsimp; omega), zero_mul]
    rw [tsum_congr hz, tsum_zero]
  rw [hS, hT, mul_zero, sub_zero, discreteUpperMills_apply, birthDeathEnvelope_apply]
  ring

/-- Global Stein factor identity over indicator and `[0, 1]`-valued test functions:
`C_0(μ) = sup_{0 ≤ h ≤ 1} ‖g_h‖_∞ = sup_A ‖g_A‖_∞`. -/
theorem global_steinFactor_eq_iSup_unit {μ b : ℕ → ℝ} [IsBirthDeathDetailedBalance μ b]
    (hμ1 : μ 1 ≠ 0) (hbdd : BddAbove (Set.range (birthDeathEnvelope μ))) :
    birthDeathSteinFactor μ =
        sSup ((fun h : {h : ℕ → ℝ // ∀ j, h j ∈ Set.Icc (0 : ℝ) 1} ↦
          sSup (Set.range fun k ↦ |birthDeathSteinSol μ h.1 k|)) '' Set.univ) ∧
      birthDeathSteinFactor μ =
        sSup ((fun A : Set ℕ ↦
          sSup (Set.range fun k ↦ |birthDeathSteinSetSol μ A k|)) '' Set.univ) := by
  have hset := birthDeathSteinFactor_eq_iSup_setSol hμ1 hbdd
  refine ⟨?_, hset⟩
  let U := {h : ℕ → ℝ // ∀ j, h j ∈ Set.Icc (0 : ℝ) 1}
  let S₁ := (fun k : {k : ℕ // 1 ≤ k ∧ μ k ≠ 0} ↦ birthDeathEnvelope μ k.1) '' Set.univ
  let S₂ := (fun h : U ↦ sSup (Set.range fun k ↦ |birthDeathSteinSol μ h.1 k|)) '' Set.univ
  obtain ⟨M, hM⟩ := hbdd
  have hMk : ∀ k : ℕ, birthDeathEnvelope μ k ≤ M := fun k ↦ hM ⟨k, rfl⟩
  have hS₁_ne : S₁.Nonempty := ⟨_, ⟨⟨1, le_rfl, hμ1⟩, Set.mem_univ _, rfl⟩⟩
  have hS₁_bdd : BddAbove S₁ := ⟨M, by rintro _ ⟨k, -, rfl⟩; exact hMk k.1⟩
  have h0_mem : (0 : ℕ → ℝ) ∈ {h : ℕ → ℝ | ∀ j, h j ∈ Set.Icc (0 : ℝ) 1} :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, ⟨⟨0, h0_mem⟩, Set.mem_univ _, rfl⟩⟩
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨M, ?_⟩
    rintro _ ⟨h, -, rfl⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    exact (abs_birthDeathSteinSol_le_envelope h.2 k).trans (hMk k)
  rw [birthDeathSteinFactor_def]
  refine le_antisymm (csSup_le hS₁_ne ?_) (csSup_le hS₂_ne ?_)
  · rintro _ ⟨⟨k, hk1, _⟩, -, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
    let hA : U := ⟨({j : ℕ | j < m + 1} : Set ℕ).indicator fun _ ↦ (1 : ℝ), fun j ↦ by
      by_cases hj : j < m + 1
      · rw [Set.indicator_of_mem hj]; exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem hj]; exact ⟨le_rfl, zero_le_one⟩⟩
    have hA_bdd : BddAbove (Set.range fun n ↦ |birthDeathSteinSol μ hA.1 n|) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (abs_birthDeathSteinSol_le_envelope hA.2 n).trans (hMk n)
    have hlt_eq : |birthDeathSteinSol μ hA.1 (m + 1)| = birthDeathEnvelope μ (m + 1) := by
      have h1 : birthDeathSteinSol μ hA.1 (m + 1) =
          birthDeathSteinSetSol μ {j : ℕ | j < m + 1} (m + 1) := rfl
      rw [h1, birthDeathSteinSetSol_lt_eq μ m, abs_of_nonneg (birthDeathEnvelope_nonneg (m + 1))]
    have hle_sup : birthDeathEnvelope μ (m + 1) ≤
        sSup (Set.range fun n ↦ |birthDeathSteinSol μ hA.1 n|) := by
      rw [← hlt_eq]
      exact le_csSup hA_bdd (Set.mem_range_self (m + 1))
    exact hle_sup.trans (le_csSup hS₂_bdd ⟨hA, Set.mem_univ _, rfl⟩)
  · rintro _ ⟨h, -, rfl⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    refine (abs_birthDeathSteinSol_le_envelope h.2 k).trans ?_
    cases k with
    | zero =>
      rw [birthDeathEnvelope_zero]
      exact (birthDeathEnvelope_nonneg 1).trans
        (le_csSup hS₁_bdd ⟨⟨1, le_rfl, hμ1⟩, Set.mem_univ _, rfl⟩)
    | succ m =>
      by_cases hm : μ (m + 1) = 0
      · simp only [birthDeathEnvelope_apply, hm, mul_zero, div_zero]
        exact (birthDeathEnvelope_nonneg 1).trans
          (le_csSup hS₁_bdd ⟨⟨1, le_rfl, hμ1⟩, Set.mem_univ _, rfl⟩)
      · exact le_csSup hS₁_bdd ⟨⟨m + 1, Nat.succ_pos m, hm⟩, Set.mem_univ _, rfl⟩

/-- Mills-ratio form of the Brown--Xia first-increment characterization at an interior state
`1 ≤ k` with `μ (k + 1) ≠ 0`:
1. Monotonicity of the discrete Mills ratios (`M_{k+1}^- ≥ M_k^-` and `M_{k+1}^+ ≤ M_k^+`) holds
   if and only if `F_k / F_{k-1} ≥ b k / k ≥ Q_{k+1} / Q_k`.
2. Under these equivalent conditions,
   `sSup_A |g_A(k + 1) - g_A(k)| = F_{k-1} / k + Q_{k+1} / b k`. -/
theorem brownXia_mills_proposition {μ b : ℕ → ℝ} [IsBirthDeathDetailedBalance μ b]
    {k : ℕ} (hk : 1 ≤ k) (hμ : μ (k + 1) ≠ 0) :
    ((discreteLowerMills μ (k + 1) - discreteLowerMills μ k ≥ 0 ∧
        discreteUpperMills μ (k + 1) - discreteUpperMills μ k ≤ 0) ↔
      (discreteLowerTail μ (k + 1) / discreteLowerTail μ k ≥ b k / (k : ℝ) ∧
        b k / (k : ℝ) ≥ discreteUpperTail μ (k + 1) / discreteUpperTail μ k)) ∧
    ((discreteLowerTail μ (k + 1) / discreteLowerTail μ k ≥ b k / (k : ℝ) ∧
        b k / (k : ℝ) ≥ discreteUpperTail μ (k + 1) / discreteUpperTail μ k) →
      sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol μ A (k + 1) - birthDeathSteinSetSol μ A k|) '' Set.univ) =
        discreteLowerTail μ k / (k : ℝ) + discreteUpperTail μ (k + 1) / b k) := by
  have hiff := brownXia_mills_iff_ratio hk hμ
  refine ⟨hiff, fun hratio ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := hiff.mpr hratio
  exact brownXia_increment_eq hk hμ hlow hupp

/-- Brown--Xia sufficient birth-increment condition `b j - b (j - 1) ≤ 1`: implies Mills-ratio
monotonicity and the exact pointwise increment formula at every interior state `k`. -/
theorem brownXia_condition_C4 {μ b : ℕ → ℝ} [IsBirthDeathDetailedBalance μ b]
    (hC4 : ∀ j : ℕ, 1 ≤ j → μ (j + 1) ≠ 0 → b j - b (j - 1) ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (hμ : μ (k + 1) ≠ 0) :
    (discreteLowerMills μ (k + 1) - discreteLowerMills μ k ≥ 0 ∧
        discreteUpperMills μ (k + 1) - discreteUpperMills μ k ≤ 0) ∧
      sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol μ A (k + 1) - birthDeathSteinSetSol μ A k|) '' Set.univ) =
        discreteLowerTail μ k / (k : ℝ) + discreteUpperTail μ (k + 1) / b k := by
  have hdiff : ∀ j : ℕ, μ (j + 1) ≠ 0 → b (j + 1) - b j ≤ 1 := by
    intro j _
    by_cases hj2 : μ ((j + 1) + 1) = 0
    · have hbj1 : b (j + 1) = 0 :=
        IsBirthDeathDetailedBalance.birth_zero_of_succ_zero (j + 1) hj2
      have hbj0 : 0 ≤ b j := @birth_nonneg μ b _ j
      linarith
    · simpa using hC4 (j + 1) (Nat.succ_pos j) hj2
  obtain ⟨hlow, hupp⟩ := brownXia_of_birth_diff_le_one hdiff hk hμ
  exact ⟨⟨hlow, hupp⟩, brownXia_increment_eq hk hμ hlow hupp⟩

end DiscreteGeneral


/-! ### Subsection 4.1: Poisson Distribution (Zero Affine Slope) -/

section PoissonCase

/-- Point-mass weights `k ↦ (poissonMeasure r).real {k}` of the Poisson law on `ℕ`. -/
def poissonWeights (r : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure r).real {k}

/-- Definitional equation for `poissonWeights`. -/
theorem poissonWeights_def (r : ℝ≥0) :
    poissonWeights r = fun k : ℕ ↦ (poissonMeasure r).real {k} := by rfl

/-- Pointwise evaluation of `poissonWeights r k`. -/
@[simp, grind =] theorem poissonWeights_apply (r : ℝ≥0) (k : ℕ) :
    poissonWeights r k = (poissonMeasure r).real {k} := by rfl

/-- Pointwise birth--death Stein envelope for the Poisson distribution with rate `r`. -/
def poissonEnvelope (r : ℝ≥0) (k : ℕ) : ℝ := birthDeathEnvelope (poissonWeights r) k

/-- Definitional equation for `poissonEnvelope`. -/
theorem poissonEnvelope_def (r : ℝ≥0) :
    poissonEnvelope r = fun k : ℕ ↦ birthDeathEnvelope (poissonWeights r) k := by rfl

/-- Pointwise evaluation of `poissonEnvelope r k`. -/
@[simp, grind =] theorem poissonEnvelope_apply (r : ℝ≥0) (k : ℕ) :
    poissonEnvelope r k = birthDeathEnvelope (poissonWeights r) k := by rfl

/-- Global birth--death Stein factor `C_0^P(r)` for the Poisson distribution with rate `r`. -/
def poissonSteinFactor (r : ℝ≥0) : ℝ := birthDeathSteinFactor (poissonWeights r)

/-- Definitional equation for `poissonSteinFactor`. -/
theorem poissonSteinFactor_def (r : ℝ≥0) :
    poissonSteinFactor r = birthDeathSteinFactor (poissonWeights r) := by rfl

/-- Evaluation of `poissonSteinFactor r`. -/
@[simp, grind =] theorem poissonSteinFactor_apply (r : ℝ≥0) :
    poissonSteinFactor r = birthDeathSteinFactor (poissonWeights r) := by rfl

/-- Lattice-sensitive Poisson correction
`κ_P(r) = sInf ((fun k ↦ (k - r)^2 + (r / (k + r))^2) '' {k : ℕ | 1 ≤ k})`. -/
def poissonLatticeCorrection (r : ℝ≥0) : ℝ :=
  sInf ((fun k : ℕ ↦ ((k : ℝ) - r) ^ 2 + ((r : ℝ) / (k + r)) ^ 2) '' {k : ℕ | 1 ≤ k})

/-- Definitional equation for `poissonLatticeCorrection`. -/
theorem poissonLatticeCorrection_def (r : ℝ≥0) :
    poissonLatticeCorrection r =
      sInf ((fun k : ℕ ↦ ((k : ℝ) - r) ^ 2 + ((r : ℝ) / (k + r)) ^ 2) ''
        {k : ℕ | 1 ≤ k}) := by
  rfl

/-- Evaluation of `poissonLatticeCorrection r`. -/
@[simp, grind =] theorem poissonLatticeCorrection_apply (r : ℝ≥0) :
    poissonLatticeCorrection r =
      sInf ((fun k : ℕ ↦ ((k : ℝ) - r) ^ 2 + ((r : ℝ) / (k + r)) ^ 2) ''
        {k : ℕ | 1 ≤ k}) := by
  rfl

private lemma poissonWeights_eq_formula (r : ℝ≥0) (k : ℕ) :
    poissonWeights r k = Real.exp (-r) * (r : ℝ) ^ k / (k ! : ℝ) := by
  rw [poissonWeights_apply, poissonMeasure_real_singleton]

/-- For every `0 < r`, `poissonWeights r` and constant birth rate `fun _ ↦ (r : ℝ)` satisfy
`IsBirthDeathDetailedBalance`. -/
theorem poissonBirthDeathDetailedBalance {r : ℝ≥0} (hr : 0 < r) :
    IsBirthDeathDetailedBalance (poissonWeights r) (fun _ ↦ (r : ℝ)) where
  pi_zero_pos := by
    rw [poissonWeights_apply]
    exact poissonMeasure_real_singleton_pos 0 hr
  pi_nonneg k := by
    rw [poissonWeights_apply]
    exact measureReal_nonneg
  summable_pi := by
    have h := (hasSum_one_poissonMeasure r).summable
    refine h.congr fun k ↦ ?_
    exact (poissonWeights_eq_formula r k).symm
  tsum_pi_eq_one := by
    have h : poissonWeights r = fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / (k ! : ℝ) :=
      funext (poissonWeights_eq_formula r)
    rw [h]
    exact (hasSum_one_poissonMeasure r).tsum_eq
  support_contiguous k _ := by
    rw [poissonWeights_apply]
    exact (poissonMeasure_real_singleton_pos k hr).ne'
  detailed_balance k := by
    rw [poissonWeights_eq_formula r k, poissonWeights_eq_formula r (k + 1)]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  birth_zero_of_succ_zero k hk := by
    exfalso
    rw [poissonWeights_apply] at hk
    exact (poissonMeasure_real_singleton_pos (k + 1) hr).ne' hk

private lemma factorial_mul_factorial_le {j n : ℕ} (hjn : j ≤ n) (m : ℕ) :
    n ! * (j + m + 1)! ≤ j ! * (n + 1 + m)! := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  induction d with
  | zero =>
    simp only [add_zero]
    rw [show j + 1 + m = j + m + 1 by omega]
  | succ d ih =>
    have ih' := ih (Nat.le_add_right j d)
    have h1 : (j + (d + 1))! * (j + m + 1)! = (j + d + 1) * ((j + d)! * (j + m + 1)!) := by
      rw [← Nat.add_assoc j d 1, Nat.factorial_succ (j + d)]
      ring
    have h2 : (j + d + 1) * ((j + d)! * (j + m + 1)!) ≤
        (j + d + 1) * (j ! * (j + d + 1 + m)!) :=
      Nat.mul_le_mul_left _ ih'
    have h3 : (j + d + 1) * (j ! * (j + d + 1 + m)!) ≤
        (j + d + 2 + m) * (j ! * (j + d + 1 + m)!) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (j + d + 2 + m) * (j ! * (j + d + 1 + m)!) = j ! * (j + (d + 1) + 1 + m)! := by
      rw [show j + (d + 1) + 1 + m = (j + d + 1 + m) + 1 by omega, Nat.factorial_succ]
      ring
    exact h1.trans_le (h2.trans (h3.trans h4.le))

private lemma poissonWeights_mul_le {r : ℝ≥0} {j n : ℕ} (hjn : j ≤ n) (m : ℕ) :
    poissonWeights r j * poissonWeights r (n + 1 + m) ≤
      ((n + 1 : ℝ) * poissonWeights r (n + 1)) *
        (poissonWeights r (j + m) / ((j + m : ℕ) + 1 : ℝ)) := by
  rw [poissonWeights_eq_formula r j, poissonWeights_eq_formula r (n + 1 + m),
    poissonWeights_eq_formula r (n + 1), poissonWeights_eq_formula r (j + m)]
  have hfac_nat : n ! * (j + m + 1)! ≤ j ! * (n + 1 + m)! :=
    factorial_mul_factorial_le hjn m
  have hfac_real : (n ! : ℝ) * ((j + m + 1)! : ℝ) ≤ (j ! : ℝ) * ((n + 1 + m)! : ℝ) := by
    exact_mod_cast hfac_nat
  have hden1 : 0 < (n ! : ℝ) * ((j + m + 1)! : ℝ) := by positivity
  have hinv : 1 / ((j ! : ℝ) * ((n + 1 + m)! : ℝ)) ≤
      1 / ((n ! : ℝ) * ((j + m + 1)! : ℝ)) :=
    one_div_le_one_div_of_le hden1 hfac_real
  have hnum_nn : 0 ≤ Real.exp (-r) ^ 2 * (r : ℝ) ^ (j + n + 1 + m) := by positivity
  have hlhs :
      (Real.exp (-r) * (r : ℝ) ^ j / (j ! : ℝ)) *
        (Real.exp (-r) * (r : ℝ) ^ (n + 1 + m) / ((n + 1 + m)! : ℝ)) =
      (Real.exp (-r) ^ 2 * (r : ℝ) ^ (j + n + 1 + m)) *
        (1 / ((j ! : ℝ) * ((n + 1 + m)! : ℝ))) := by
    rw [show j + n + 1 + m = j + (n + 1 + m) by omega, pow_add]
    ring
  have hrhs :
      ((n + 1 : ℝ) * (Real.exp (-r) * (r : ℝ) ^ (n + 1) / ((n + 1)! : ℝ))) *
        ((Real.exp (-r) * (r : ℝ) ^ (j + m) / ((j + m)! : ℝ)) /
          ((j + m : ℕ) + 1 : ℝ)) =
      (Real.exp (-r) ^ 2 * (r : ℝ) ^ (j + n + 1 + m)) *
        (1 / ((n ! : ℝ) * ((j + m + 1)! : ℝ))) := by
    rw [Nat.factorial_succ n, Nat.factorial_succ (j + m)]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hjm1 : ((j + m : ℝ) + 1) ≠ 0 := by positivity
    have hpow : (r : ℝ) ^ (j + n + 1 + m) = (r : ℝ) ^ (n + 1) * (r : ℝ) ^ (j + m) := by
      rw [← pow_add, show (n + 1) + (j + m) = j + n + 1 + m by omega]
    push_cast
    rw [hpow]
    field_simp
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hinv hnum_nn

/-- Elementary pointwise Poisson envelope bound `poissonEnvelope r k ≤ 1` for all `r : ℝ≥0` and
`k : ℕ`. -/
theorem poissonEnvelope_le_one (r : ℝ≥0) (k : ℕ) : poissonEnvelope r k ≤ 1 := by
  cases k with
  | zero =>
    rw [poissonEnvelope_apply, birthDeathEnvelope_zero]
    exact zero_le_one
  | succ n =>
    let p : ℕ → ℝ := poissonWeights r
    have hp_nn : ∀ s, 0 ≤ p s := fun s ↦ by
      dsimp only [p]; rw [poissonWeights_apply]; exact measureReal_nonneg
    have hp_sum : Summable p := by
      refine (hasSum_one_poissonMeasure r).summable.congr fun s ↦ ?_
      exact (poissonWeights_eq_formula r s).symm
    have hp_tsum : ∑' s : ℕ, p s = 1 := by
      have h : p = fun s : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ s / (s ! : ℝ) :=
        funext (poissonWeights_eq_formula r)
      rw [h]
      exact (hasSum_one_poissonMeasure r).tsum_eq
    let F : ℕ → ℝ := fun j ↦ if j < n + 1 then p j else 0
    let G : ℕ → ℝ := fun m ↦ p (n + 1 + m)
    have hF_nn : ∀ j, 0 ≤ F j := fun j ↦ by
      dsimp only [F]
      split_ifs
      · exact hp_nn j
      · exact le_rfl
    have hF_sum : Summable F := by
      refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_
      have hlt : ¬ (j < n + 1) := by simpa [Finset.mem_range] using hj
      dsimp only [F]
      exact ite_eq_right hlt
    have hF_tsum : ∑' j : ℕ, F j = discreteLowerTail p (n + 1) := by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj ↦ by
        have hlt : ¬ (j < n + 1) := by simpa [Finset.mem_range] using hj
        dsimp only [F]
        exact ite_eq_right hlt]
      rw [discreteLowerTail_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [F]
      exact ite_eq_left (Finset.mem_range.mp hj)
    have hG_sum : Summable G := by
      simpa [G, add_comm] using (summable_nat_add_iff (n + 1)).mpr hp_sum
    have hFG_sum : Summable fun x : ℕ × ℕ ↦ F x.1 * G x.2 :=
      Summable.mul_of_nonneg hF_sum hG_sum hF_nn (fun m ↦ hp_nn (n + 1 + m))
    have hprod_eq :
        discreteLowerTail p (n + 1) * discreteUpperTail p (n + 1) =
          ∑' s : ℕ, ∑ j ∈ Finset.range (s + 1), F j * G (s - j) := by
      rw [← hF_tsum, discreteUpperTail_apply]
      exact hF_sum.tsum_mul_tsum_eq_tsum_sum_range hG_sum hFG_sum
    let C : ℝ := ((n + 1 : ℕ) : ℝ) * p (n + 1)
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (hp_nn (n + 1))
    have hterm_le : ∀ s : ℕ, ∑ j ∈ Finset.range (s + 1), F j * G (s - j) ≤ C * p s := by
      intro s
      have hbound :
          ∑ j ∈ Finset.range (s + 1), F j * G (s - j) ≤
            ∑ _j ∈ Finset.range (s + 1), C * (p s / ((s : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjs : j ≤ s := by have := Finset.mem_range.mp hj; omega
        dsimp only [F, G]
        split_ifs with hjn
        · have hjn' : j ≤ n := by omega
          have hmul := poissonWeights_mul_le (r := r) hjn' (s - j)
          have hs_eq : j + (s - j) = s := Nat.add_sub_cancel' hjs
          rw [hs_eq] at hmul
          simpa [p, C] using hmul
        · rw [zero_mul]
          exact mul_nonneg hC_nn (div_nonneg (hp_nn s) (by positivity))
      have hconst_sum :
          ∑ _j ∈ Finset.range (s + 1), C * (p s / ((s : ℝ) + 1)) = C * p s := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hs1 : ((s : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
      exact hbound.trans_eq hconst_sum
    have hsum_all : Summable (fun s : ℕ ↦ ∑ j ∈ Finset.range (s + 1), F j * G (s - j)) :=
      summable_sum_mul_range_of_summable_mul hFG_sum
    have hfq_le : discreteLowerTail p (n + 1) * discreteUpperTail p (n + 1) ≤ C := by
      rw [hprod_eq]
      calc ∑' s : ℕ, ∑ j ∈ Finset.range (s + 1), F j * G (s - j)
        _ ≤ ∑' s : ℕ, C * p s := hsum_all.tsum_le_tsum hterm_le (hp_sum.mul_left C)
        _ = C * ∑' s : ℕ, p s := tsum_mul_left
        _ = C := by rw [hp_tsum, mul_one]
    rw [poissonEnvelope_apply, birthDeathEnvelope_apply]
    change discreteLowerTail p (n + 1) * discreteUpperTail p (n + 1) / C ≤ 1
    by_cases hC0 : C = 0
    · rw [hC0, div_zero]
      exact zero_le_one
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      exact (div_le_one hC_pos).mpr hfq_le

/-- Elementary global Poisson Stein factor bound `poissonSteinFactor r ≤ 1` for all `r : ℝ≥0`. -/
theorem poissonSteinFactor_le_one (r : ℝ≥0) : poissonSteinFactor r ≤ 1 := by
  rw [poissonSteinFactor_apply, birthDeathSteinFactor_def]
  let S := (fun k : {k : ℕ // 1 ≤ k ∧ poissonWeights r k ≠ 0} ↦
    birthDeathEnvelope (poissonWeights r) k.1) '' Set.univ
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨k, -, rfl⟩
    exact poissonEnvelope_le_one r k.1
  · change sSup S ≤ 1
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

/-- Lattice-sensitive Poisson Stein factor bound: for every `0 < r`,
`poissonSteinFactor r ≤ 1 / √(2 * r + poissonLatticeCorrection r)`. -/
theorem poissonSteinFactor_le_lattice {r : ℝ≥0} (hr : 0 < r) :
    poissonSteinFactor r ≤ 1 / √(2 * (r : ℝ) + poissonLatticeCorrection r) := by
  have hinst := poissonBirthDeathDetailedBalance hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr
  obtain ⟨k, hk1, hμk, hbk, hmax⟩ :=
    @exists_max_birthDeathEnvelope_of_affine (poissonWeights r) (fun _ ↦ (r : ℝ)) hinst
      (r : ℝ) 0 le_rfl zero_lt_one hr_pos (fun _ ↦ by ring)
  have hmax_all :
      ∀ j : ℕ, 1 ≤ j → poissonWeights r j ≠ 0 →
        birthDeathEnvelope (poissonWeights r) j ≤ birthDeathEnvelope (poissonWeights r) k := by
    intro j hj1 hμj
    rw [hmax, birthDeathSteinFactor_def]
    have htend := @birthDeathEnvelope_tendsto_zero_of_affine (poissonWeights r)
      (fun _ ↦ (r : ℝ)) hinst (r : ℝ) 0 le_rfl zero_lt_one hr_pos (fun _ ↦ by ring)
    obtain ⟨M, hM⟩ := @bddAbove_range_birthDeathEnvelope_of_tendsto_zero (poissonWeights r)
      (fun _ ↦ (r : ℝ)) hinst htend
    have hbdd : BddAbove
        ((fun i : {i : ℕ // 1 ≤ i ∧ poissonWeights r i ≠ 0} ↦
          birthDeathEnvelope (poissonWeights r) i.1) '' Set.univ) :=
      ⟨M, by rintro _ ⟨i, -, rfl⟩; exact hM ⟨i.1, rfl⟩⟩
    exact le_csSup hbdd ⟨⟨j, hj1, hμj⟩, Set.mem_univ _, rfl⟩
  have href := @birthDeathEnvelope_le_refined_affine (poissonWeights r)
    (fun _ ↦ (r : ℝ)) hinst (r : ℝ) 0 hr_pos zero_lt_one hr_pos.le (fun _ _ ↦ by ring)
    k hk1 hμk hbk hmax_all
  have hlat_nn : 0 ≤ poissonLatticeCorrection r := by
    rw [poissonLatticeCorrection_apply]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨j, -, rfl⟩
    positivity
  have hlat_le :
      poissonLatticeCorrection r ≤ ((k : ℝ) - r) ^ 2 + ((r : ℝ) / (k + r)) ^ 2 := by
    rw [poissonLatticeCorrection_apply]
    refine csInf_le ⟨0, ?_⟩ ⟨k, hk1, rfl⟩
    rintro _ ⟨j, -, rfl⟩
    positivity
  have hden_pos : 0 < 2 * (r : ℝ) + poissonLatticeCorrection r := by linarith
  have hsqrt_pos : 0 < √(2 * (r : ℝ) + poissonLatticeCorrection r) :=
    Real.sqrt_pos.mpr hden_pos
  have hrad_eq :
      2 * ((r : ℝ) - 0) + ((1 - 0) * (k : ℝ) - ((r : ℝ) - 0)) ^ 2 +
          (((r : ℝ) - 0 + 2 * 0 * (k : ℝ)) / ((r : ℝ) - 0 + (1 + 0) * (k : ℝ))) ^ 2 =
        2 * (r : ℝ) + ((k : ℝ) - r) ^ 2 + ((r : ℝ) / (k + r)) ^ 2 := by
    ring_nf
  have hle_rad :
      2 * (r : ℝ) + poissonLatticeCorrection r ≤
        2 * ((r : ℝ) - 0) + ((1 - 0) * (k : ℝ) - ((r : ℝ) - 0)) ^ 2 +
          (((r : ℝ) - 0 + 2 * 0 * (k : ℝ)) / ((r : ℝ) - 0 + (1 + 0) * (k : ℝ))) ^ 2 := by
    rw [hrad_eq]
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hle_rad
  rw [poissonSteinFactor_apply, ← hmax]
  exact href.2.trans (one_div_le_one_div_of_le hsqrt_pos hsqrt_le)

/-- Uniform Poisson Stein factor bound with `affineNonnegCorrection 0` and rational enclosure:
for every `0 < r`,
`poissonSteinFactor r ≤ min 1 (1 / √(2 * r + affineNonnegCorrection 0))`, and
`23333 / 100000 < affineNonnegCorrection 0 < 23334 / 100000`. -/
theorem poissonSteinFactor_le_min {r : ℝ≥0} (hr : 0 < r) :
    poissonSteinFactor r ≤ min 1 (1 / √(2 * (r : ℝ) + affineNonnegCorrection 0)) ∧
      (23333 / 100000 : ℝ) < affineNonnegCorrection 0 ∧
      affineNonnegCorrection 0 < 23334 / 100000 := by
  have hinst := poissonBirthDeathDetailedBalance hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr
  have haff := @birthDeathSteinFactor_le_refined_affine (poissonWeights r)
    (fun _ ↦ (r : ℝ)) hinst (r : ℝ) 0 le_rfl zero_lt_one hr_pos hr_pos.le (fun _ ↦ by ring)
  have haff' : poissonSteinFactor r ≤ 1 / √(2 * (r : ℝ) + affineNonnegCorrection 0) := by
    simpa [poissonSteinFactor_apply] using haff
  exact ⟨le_min (poissonSteinFactor_le_one r) haff', affineNonnegCorrection_zero_bounds⟩

/-- Pointwise and uniform Brown--Xia first-increment bound for the Poisson law:
for every `0 < r` and `1 ≤ k`,
1. `sSup_A |g_A(k + 1) - g_A(k)| = F_{k-1} / k + Q_{k+1} / r`,
2. `F_{k-1} / k + Q_{k+1} / r ≤ (1 - exp (-r)) / r`. -/
theorem poisson_increment_eq_and_le {r : ℝ≥0} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol (poissonWeights r) A (k + 1) -
          birthDeathSteinSetSol (poissonWeights r) A k|) '' Set.univ) =
        discreteLowerTail (poissonWeights r) k / (k : ℝ) +
          discreteUpperTail (poissonWeights r) (k + 1) / (r : ℝ) ∧
      discreteLowerTail (poissonWeights r) k / (k : ℝ) +
          discreteUpperTail (poissonWeights r) (k + 1) / (r : ℝ) ≤
        (1 - Real.exp (-r)) / (r : ℝ) := by
  have hinst := poissonBirthDeathDetailedBalance hr
  have hμ : poissonWeights r (k + 1) ≠ 0 := by
    rw [poissonWeights_apply]
    exact (poissonMeasure_real_singleton_pos (k + 1) hr).ne'
  obtain ⟨⟨hlow, hupp⟩, heq⟩ := @brownXia_condition_C4 (poissonWeights r)
    (fun _ ↦ (r : ℝ)) hinst (fun _ _ _ ↦ by norm_num) k hk hμ
  refine ⟨heq, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let x : ℝ := (r : ℝ)
  have hx_pos : 0 < x := hr
  let S : ℝ := ∑ j ∈ Finset.range (n + 1), x ^ j / (j ! : ℝ)
  have hS_step : x * S ≤ ((n + 1 : ℕ) : ℝ) * (S - 1 + x ^ (n + 1) / ((n + 1)! : ℝ)) := by
    have hmul : x * S = ∑ j ∈ Finset.range (n + 1), x ^ (j + 1) / (j ! : ℝ) := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    have hsplit1 :
        ∑ j ∈ Finset.range (n + 1), x ^ (j + 1) / (j ! : ℝ) =
          (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (x ^ (j + 1) / ((j + 1)! : ℝ))) +
            ((n : ℝ) + 1) * (x ^ (n + 1) / ((n + 1)! : ℝ)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.factorial_succ]
        push_cast
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      · rw [Nat.factorial_succ]
        push_cast
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
    have hle_sum :
        (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (x ^ (j + 1) / ((j + 1)! : ℝ))) +
            ((n : ℝ) + 1) * (x ^ (n + 1) / ((n + 1)! : ℝ)) ≤
          (∑ j ∈ Finset.range n, ((n : ℝ) + 1) * (x ^ (j + 1) / ((j + 1)! : ℝ))) +
            ((n : ℝ) + 1) * (x ^ (n + 1) / ((n + 1)! : ℝ)) := by
      have hsum_le :
          ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (x ^ (j + 1) / ((j + 1)! : ℝ)) ≤
            ∑ j ∈ Finset.range n, ((n : ℝ) + 1) * (x ^ (j + 1) / ((j + 1)! : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        have hjn : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 ≤ n + 1)
        exact mul_le_mul_of_nonneg_right hjn (div_nonneg (pow_nonneg hx_pos.le _) (by positivity))
      linarith
    have hsplit2 :
        (∑ j ∈ Finset.range n, ((n : ℝ) + 1) * (x ^ (j + 1) / ((j + 1)! : ℝ))) +
            ((n : ℝ) + 1) * (x ^ (n + 1) / ((n + 1)! : ℝ)) =
          ((n : ℝ) + 1) * ∑ j ∈ Finset.range (n + 1), x ^ (j + 1) / ((j + 1)! : ℝ) := by
      rw [Finset.sum_range_succ, ← Finset.mul_sum]
      ring
    have hshift :
        ∑ j ∈ Finset.range (n + 1), x ^ (j + 1) / ((j + 1)! : ℝ) =
          S - 1 + x ^ (n + 1) / ((n + 1)! : ℝ) := by
      have h1 :
          ∑ j ∈ Finset.range (n + 2), x ^ j / (j ! : ℝ) =
            1 + ∑ j ∈ Finset.range (n + 1), x ^ (j + 1) / ((j + 1)! : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h2 :
          ∑ j ∈ Finset.range (n + 2), x ^ j / (j ! : ℝ) =
            S + x ^ (n + 1) / ((n + 1)! : ℝ) := by
        dsimp only [S]
        rw [Finset.sum_range_succ]
      linarith
    have htot : x * S ≤ ((n : ℝ) + 1) * (S - 1 + x ^ (n + 1) / ((n + 1)! : ℝ)) := by
      rw [← hshift, ← hsplit2]
      exact hmul.trans_le (hsplit1.trans_le hle_sum)
    push_cast
    exact htot
  have hF_eq : discreteLowerTail (poissonWeights r) (n + 1) = Real.exp (-x) * S := by
    rw [discreteLowerTail_apply]
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [poissonWeights_eq_formula r j]
    ring
  have hp_eq : poissonWeights r (n + 1) = Real.exp (-x) * (x ^ (n + 1) / ((n + 1)! : ℝ)) := by
    rw [poissonWeights_eq_formula r (n + 1)]
    ring
  have hQ_eq :
      discreteUpperTail (poissonWeights r) (n + 2) =
        1 - discreteLowerTail (poissonWeights r) (n + 1) - poissonWeights r (n + 1) := by
    have hcomp := @discreteLowerTail_add_discreteUpperTail (poissonWeights r)
      (fun _ ↦ (r : ℝ)) hinst (n + 2)
    have hsucc := discreteLowerTail_succ (poissonWeights r) (n + 1)
    linarith
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hkey :
      Real.exp (-x) ≤
        (1 - x / ((n + 1 : ℕ) : ℝ)) * discreteLowerTail (poissonWeights r) (n + 1) +
          poissonWeights r (n + 1) := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 :
        Real.exp (-x) * ((n + 1 : ℕ) : ℝ) ≤
          Real.exp (-x) * ((((n + 1 : ℕ) : ℝ) - x) * S +
            ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1)! : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hexp_pos.le
      linarith
    have h2 :
        Real.exp (-x) * ((((n + 1 : ℕ) : ℝ) - x) * S +
            ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1)! : ℝ))) =
          ((n + 1 : ℕ) : ℝ) *
            ((1 - x / ((n + 1 : ℕ) : ℝ)) * discreteLowerTail (poissonWeights r) (n + 1) +
              poissonWeights r (n + 1)) := by
      rw [hF_eq, hp_eq]
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
      field_simp
    rw [h2, mul_comm (Real.exp (-x))] at h1
    exact le_of_mul_le_mul_left h1 hn1_pos
  have hrew :
      discreteLowerTail (poissonWeights r) (n + 1) / ((n + 1 : ℕ) : ℝ) +
          discreteUpperTail (poissonWeights r) (n + 2) / x =
        (1 - ((1 - x / ((n + 1 : ℕ) : ℝ)) * discreteLowerTail (poissonWeights r) (n + 1) +
          poissonWeights r (n + 1))) / x := by
    rw [hQ_eq]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp
    ring
  change discreteLowerTail (poissonWeights r) (n + 1) / ((n + 1 : ℕ) : ℝ) +
      discreteUpperTail (poissonWeights r) (n + 2) / x ≤
    (1 - Real.exp (-x)) / x
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hx_pos.le

/-- Exact attainment of the Poisson Brown--Xia increment bound `(1 - exp (-r)) / r` at `k = 1`. -/
theorem poisson_increment_eq_at_one {r : ℝ≥0} (hr : 0 < r) :
    discreteLowerTail (poissonWeights r) 1 / (1 : ℝ) +
        discreteUpperTail (poissonWeights r) 2 / (r : ℝ) =
      (1 - Real.exp (-r)) / (r : ℝ) := by
  have hinst := poissonBirthDeathDetailedBalance hr
  have hF1 : discreteLowerTail (poissonWeights r) 1 = Real.exp (-r) := by
    rw [discreteLowerTail_apply, Finset.sum_range_one, poissonWeights_eq_formula r 0]
    simp
  have hp1 : poissonWeights r 1 = Real.exp (-r) * (r : ℝ) := by
    rw [poissonWeights_eq_formula r 1]
    simp
  have hQ2 : discreteUpperTail (poissonWeights r) 2 =
      1 - discreteLowerTail (poissonWeights r) 1 - poissonWeights r 1 := by
    have hcomp := @discreteLowerTail_add_discreteUpperTail (poissonWeights r)
      (fun _ ↦ (r : ℝ)) hinst 2
    have hsucc := discreteLowerTail_succ (poissonWeights r) 1
    linarith
  let x : ℝ := (r : ℝ)
  have hx : x ≠ 0 := NNReal.coe_ne_zero.mpr hr.ne'
  change discreteLowerTail (poissonWeights r) 1 / (1 : ℝ) +
      discreteUpperTail (poissonWeights r) 2 / x = (1 - Real.exp (-x)) / x
  rw [hQ2, hF1, hp1]
  field_simp
  ring

private lemma tsum_indicator_mul_poissonWeights (r : ℝ≥0) (A : Set ℕ) :
    ∑' j : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) j * poissonWeights r j =
      (poissonMeasure r).real A := by
  let μ := poissonMeasure r
  classical
  let f : ℕ → Set ℕ := fun j ↦ if j ∈ A then {j} else ∅
  have hf_union : (⋃ j : ℕ, f j) = A := by
    ext j
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [f] at hi
      split_ifs at hi with hia
      · simp only [Set.mem_singleton_iff] at hi
        rwa [hi]
      · simp at hi
    · intro hj
      refine ⟨j, ?_⟩
      dsimp only [f]
      simp only [hj, ↓reduceIte, Set.mem_singleton_iff]
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    dsimp only [Function.onFun, f]
    split_ifs <;> simp [hij]
  have htsum_enn : μ A = ∑' j : ℕ, μ (f j) := by
    rw [← hf_union]
    exact measure_iUnion hf_disj fun _ ↦ MeasurableSet.of_discrete
  have htsum_real : ∑' j : ℕ, (μ (f j)).toReal = (μ A).toReal := by
    rw [← ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top μ (f j), ← htsum_enn]
  rw [measureReal_def, ← htsum_real]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j ∈ A
  · simp [f, hj, poissonWeights_apply, measureReal_def, μ]
  · simp [f, hj]

/-- Exact Poisson indicator Stein equation (`eq:intro-poisson-stein`): for `0 < r`, `A : Set ℕ`,
and `k : ℕ`,
`r * g_A (k + 1) - k * g_A k = indicator A 1 k - (poissonMeasure r).real A`. -/
theorem poisson_steinEq {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (k : ℕ) :
    (r : ℝ) * birthDeathSteinSetSol (poissonWeights r) A (k + 1) -
        (k : ℝ) * birthDeathSteinSetSol (poissonWeights r) A k =
      Set.indicator A (fun _ ↦ (1 : ℝ)) k - (poissonMeasure r).real A := by
  have hinst := poissonBirthDeathDetailedBalance hr
  have hμk : poissonWeights r k ≠ 0 := by
    rw [poissonWeights_apply]
    exact (poissonMeasure_real_singleton_pos k hr).ne'
  have heq := @birthDeathSteinOp_birthDeathSteinSetSol (poissonWeights r)
    (fun _ ↦ (r : ℝ)) hinst A k hμk
  rw [birthDeathSteinOp_apply] at heq
  rw [heq, tsum_indicator_mul_poissonWeights r A]

/-- Coarse Poisson Stein solution bound (`rem:poisson-coarse`): for `0 < r`,
`poissonSteinFactor r ≤ min 1 (1 / √(2 * r))`. -/
theorem poissonSteinFactor_le_coarse {r : ℝ≥0} (hr : 0 < r) :
    poissonSteinFactor r ≤ min 1 (1 / √(2 * (r : ℝ))) := by
  obtain ⟨hmin, hk_lo, _⟩ := poissonSteinFactor_le_min hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr
  have hk_nn : 0 ≤ affineNonnegCorrection 0 := by linarith
  have hsqrt_pos : 0 < √(2 * (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hle : 1 / √(2 * (r : ℝ) + affineNonnegCorrection 0) ≤ 1 / √(2 * (r : ℝ)) :=
    one_div_le_one_div_of_le hsqrt_pos (Real.sqrt_le_sqrt (by linarith))
  exact hmin.trans (min_le_min le_rfl hle)

/-- Strict comparison with the classical Barbour--Holst--Janson Poisson constant
(`eq:intro-poisson-factors`): for every `0 < r`,
`1 / √(2 * r) < √(2 / (Real.exp 1 * r))` and hence
`min 1 (1 / √(2 * r)) ≤ min 1 (√(2 / (Real.exp 1 * r)))`. -/
theorem poisson_coarse_lt_barbour {r : ℝ≥0} (hr : 0 < r) :
    1 / √(2 * (r : ℝ)) < √(2 / (Real.exp 1 * (r : ℝ))) ∧
      min 1 (1 / √(2 * (r : ℝ))) ≤ min 1 (√(2 / (Real.exp 1 * (r : ℝ)))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hden_pos : 0 < 2 * (r : ℝ) := by positivity
  have hrad_lt : 1 / (2 * (r : ℝ)) < 2 / (Real.exp 1 * (r : ℝ)) := by
    rw [div_lt_div_iff₀ hden_pos (mul_pos hexp_pos hr_pos)]
    nlinarith
  have hsqrt_lt : √(1 / (2 * (r : ℝ))) < √(2 / (Real.exp 1 * (r : ℝ))) :=
    Real.sqrt_lt_sqrt (by positivity) hrad_lt
  have hsqrt_eq : 1 / √(2 * (r : ℝ)) = √(1 / (2 * (r : ℝ))) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [← hsqrt_eq] at hsqrt_lt
  exact ⟨hsqrt_lt, min_le_min le_rfl hsqrt_lt.le⟩

/-- Attainment of the minimum in the lattice-sensitive Poisson correction
`poissonLatticeCorrection r` (`eq:kappa-P`). -/
theorem exists_eq_poissonLatticeCorrection (r : ℝ≥0) :
    ∃ k : ℕ, 1 ≤ k ∧
      poissonLatticeCorrection r = ((k : ℝ) - r) ^ 2 + ((r : ℝ) / (k + r)) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ ((k : ℝ) - r) ^ 2 + ((r : ℝ) / (k + r)) ^ 2
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by dsimp only [f]; positivity
  let N : ℕ := Nat.ceil (r : ℝ) + Nat.ceil (√(f 1)) + 2
  have h1N : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image (Finset.Icc 1 N) f ⟨1, h1N⟩
  have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀_mem).1
  have htail : ∀ k : ℕ, N < k → f 1 ≤ f k := by
    intro k hkN
    have hr_le : (r : ℝ) ≤ (Nat.ceil (r : ℝ) : ℝ) := Nat.le_ceil (r : ℝ)
    have hsq_le : √(f 1) ≤ (Nat.ceil (√(f 1)) : ℝ) := Nat.le_ceil (√(f 1))
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN.le
    have hdiff : √(f 1) ≤ (k : ℝ) - (r : ℝ) := by
      have hN_cast : (N : ℝ) = (Nat.ceil (r : ℝ) : ℝ) + (Nat.ceil (√(f 1)) : ℝ) + 2 := by
        dsimp only [N]
        push_cast
        ring
      linarith
    have hsq : f 1 ≤ ((k : ℝ) - (r : ℝ)) ^ 2 := by
      have h1 : √(f 1) ^ 2 ≤ ((k : ℝ) - (r : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
      rwa [Real.sq_sqrt (hf_nn 1)] at h1
    have h2 : 0 ≤ ((r : ℝ) / (k + r)) ^ 2 := sq_nonneg _
    dsimp only [f] at hsq h2 ⊢
    linarith
  have hglobal : ∀ k : ℕ, 1 ≤ k → f k₀ ≤ f k := by
    intro k hk1
    by_cases hkN : k ≤ N
    · exact hk₀_min k (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)
    · exact (hk₀_min 1 h1N).trans (htail k (not_le.mp hkN))
  refine ⟨k₀, hk₀_1, ?_⟩
  rw [poissonLatticeCorrection_apply]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨k₀, hk₀_1, rfl⟩
    rintro _ ⟨k, -, rfl⟩
    exact hf_nn k
  · refine le_csInf ⟨f 1, ⟨1, Set.mem_ofPred.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨k, hk1, rfl⟩
    exact hglobal k hk1

/-- Exact attainment of the Poisson Brown--Xia increment bound `(1 - exp (-r)) / r` at `k = 0`. -/
theorem poisson_increment_eq_at_zero {r : ℝ≥0} (hr : 0 < r) :
    sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol (poissonWeights r) A 1 -
          birthDeathSteinSetSol (poissonWeights r) A 0|) '' Set.univ) =
      (1 - Real.exp (-r)) / (r : ℝ) := by
  have hinst := poissonBirthDeathDetailedBalance hr
  have h0 : ∀ A : Set ℕ, birthDeathSteinSetSol (poissonWeights r) A 0 = 0 := fun A ↦ by
    rw [birthDeathSteinSetSol_apply, birthDeathSteinSol_zero]
  simp_rw [h0, sub_zero]
  rw [iSup_abs_birthDeathSteinSetSol_eq_envelope 1, birthDeathEnvelope_apply]
  have hF1 : discreteLowerTail (poissonWeights r) 1 = Real.exp (-r) := by
    rw [discreteLowerTail_apply, Finset.sum_range_one, poissonWeights_eq_formula r 0]
    simp
  have hQ1 : discreteUpperTail (poissonWeights r) 1 = 1 - Real.exp (-r) := by
    have hcomp := @discreteLowerTail_add_discreteUpperTail (poissonWeights r)
      (fun _ ↦ (r : ℝ)) hinst 1
    linarith
  have hw1 : poissonWeights r 1 = Real.exp (-r) * (r : ℝ) := by
    rw [poissonWeights_eq_formula r 1]
    simp
  rw [hF1, hQ1, hw1]
  have hx : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr.ne'
  have hexp : Real.exp (-(r : ℝ)) ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

/-- Uniform Brown--Xia Poisson first-increment bound across all `A : Set ℕ` and `k : ℕ`:
`|g_A (k + 1) - g_A k| ≤ (1 - exp (-r)) / r`. -/
theorem poisson_uniform_increment_le {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (k : ℕ) :
    |birthDeathSteinSetSol (poissonWeights r) A (k + 1) -
        birthDeathSteinSetSol (poissonWeights r) A k| ≤
      (1 - Real.exp (-r)) / (r : ℝ) := by
  have hinst := poissonBirthDeathDetailedBalance hr
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hbdd : BddAbove ((fun B : Set ℕ ↦
        |birthDeathSteinSetSol (poissonWeights r) B 1 -
          birthDeathSteinSetSol (poissonWeights r) B 0|) '' Set.univ) := by
      refine ⟨birthDeathEnvelope (poissonWeights r) 1, ?_⟩
      rintro _ ⟨B, -, rfl⟩
      dsimp only
      simp only [birthDeathSteinSetSol_apply, birthDeathSteinSol_zero, sub_zero]
      exact abs_birthDeathSteinSol_le_envelope (b := fun _ ↦ (r : ℝ))
        (fun j ↦ by by_cases hj : j ∈ B <;> simp [hj]) 1
    exact (le_csSup hbdd ⟨A, Set.mem_univ _, rfl⟩).trans
      (poisson_increment_eq_at_zero hr).le
  · obtain ⟨heq, hle⟩ := poisson_increment_eq_and_le hr hk1
    have hbdd : BddAbove ((fun B : Set ℕ ↦
        |birthDeathSteinSetSol (poissonWeights r) B (k + 1) -
          birthDeathSteinSetSol (poissonWeights r) B k|) '' Set.univ) := by
      have hμ : poissonWeights r (k + 1) ≠ 0 := by
        rw [poissonWeights_apply]
        exact (poissonMeasure_real_singleton_pos (k + 1) hr).ne'
      obtain ⟨⟨hlow, hupp⟩, _⟩ := @brownXia_condition_C4 (poissonWeights r)
        (fun _ ↦ (r : ℝ)) hinst (fun _ _ _ ↦ by norm_num) k hk1 hμ
      refine ⟨discreteLowerTail (poissonWeights r) k / (k : ℝ) +
        discreteUpperTail (poissonWeights r) (k + 1) / (r : ℝ), ?_⟩
      rintro _ ⟨B, -, rfl⟩
      exact abs_birthDeathSteinSol_succ_sub_le (b := fun _ ↦ (r : ℝ))
        hk1 hμ hlow hupp (fun j ↦ by by_cases hj : j ∈ B <;> simp [hj])
    exact (le_csSup hbdd ⟨A, Set.mem_univ _, rfl⟩).trans (heq ▸ hle)

/-- Global Poisson increment supremum (`rem:three-increments`):
`sSup_A sSup_k |g_A (k + 1) - g_A k| = (1 - exp (-r)) / r`. -/
theorem poisson_increment_sup_eq {r : ℝ≥0} (hr : 0 < r) :
    sSup (Set.range fun A : Set ℕ ↦ sSup (Set.range fun k : ℕ ↦
        |birthDeathSteinSetSol (poissonWeights r) A (k + 1) -
          birthDeathSteinSetSol (poissonWeights r) A k|)) =
      (1 - Real.exp (-r)) / (r : ℝ) := by
  have hle : ∀ A : Set ℕ, sSup (Set.range fun k : ℕ ↦
      |birthDeathSteinSetSol (poissonWeights r) A (k + 1) -
        birthDeathSteinSetSol (poissonWeights r) A k|) ≤ (1 - Real.exp (-r)) / (r : ℝ) := by
    intro A
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    exact poisson_uniform_increment_le hr A k
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨A, rfl⟩
    exact hle A
  · rw [← poisson_increment_eq_at_zero hr]
    refine csSup_le ⟨_, ⟨∅, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨A, -, rfl⟩
    have hbdd_k : BddAbove (Set.range fun k : ℕ ↦
        |birthDeathSteinSetSol (poissonWeights r) A (k + 1) -
          birthDeathSteinSetSol (poissonWeights r) A k|) :=
      ⟨(1 - Real.exp (-r)) / (r : ℝ),
        by rintro _ ⟨k, rfl⟩; exact poisson_uniform_increment_le hr A k⟩
    have hbdd_A : BddAbove (Set.range fun B : Set ℕ ↦ sSup (Set.range fun k : ℕ ↦
        |birthDeathSteinSetSol (poissonWeights r) B (k + 1) -
          birthDeathSteinSetSol (poissonWeights r) B k|)) :=
      ⟨(1 - Real.exp (-r)) / (r : ℝ), by rintro _ ⟨B, rfl⟩; exact hle B⟩
    exact (le_csSup hbdd_k ⟨0, rfl⟩).trans (le_csSup hbdd_A ⟨A, rfl⟩)

/-- Classical Poisson increment factor comparison (`eq:intro-poisson-factors`): for `0 < r`,
`(1 - exp (-r)) / r ≤ min 1 (1 / r)`. -/
theorem poisson_increment_bound_le_min {r : ℝ≥0} (hr : 0 < r) :
    (1 - Real.exp (-r)) / (r : ℝ) ≤ min 1 (1 / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr
  have hexp_ge : 1 - (r : ℝ) ≤ Real.exp (-r) := by
    have h := Real.add_one_le_exp (-(r : ℝ))
    linarith
  have h1 : (1 - Real.exp (-r)) / (r : ℝ) ≤ 1 :=
    (div_le_one hr_pos).mpr (by linarith)
  have h2 : (1 - Real.exp (-r)) / (r : ℝ) ≤ 1 / (r : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(r : ℝ))]) hr_pos.le
  exact le_min h1 h2

end PoissonCase

end Papers.arxiv_2609_25380



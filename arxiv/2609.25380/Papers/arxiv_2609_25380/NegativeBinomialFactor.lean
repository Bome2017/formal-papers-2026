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
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Cdf
public import TauCeti.Probability.Distributions.Beta.PDF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Negative Binomial Stein Solution Factors and Increment Bounds

Formalization under standard Lean axioms of the negative binomial (`NB(r, p)`, positive affine
slope `b_k = (1 - p) * (r + k)`) Stein-method theory from Section 4.2 of Peter Eichelsbacher,
*Stein Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential
Distributions* (`arXiv:2609.25380v1`):

1. **Detailed balance and Stein equation (`nb_steinEq`)**: identification of the negative binomial
   weights on `ℕ` with affine birth rate `(1 - p) * (r + k)`, and exact indicator Stein equation.
2. **Elementary unit bound and geometric exactness**: beta interior-minimum proof that
   `F_{k-1} * Q_k ≤ k * π_k` for `r ≥ 1`, universal bound `C_0^{NB}(r, p) ≤ 1`, and exact
   equality `C_0^{NB}(1, p) = 1`.
3. **Refined and simplified affine bounds and Cloez--Delplancke comparison**: refined bound with
   `affineNonnegCorrection (1 - p)`, simplified bound `min 1 (1 / √((1 - p) * (2 * r - 1)))`,
   and strict dominance over the Cloez--Delplancke factor
   `min (1 / p) (√π / √((r + 1) * p * (1 - p)))` (`eq:CD`).
4. **Brown--Xia first-increment bounds (`rem:three-increments`)**: pointwise formula
   `F_{k-1} / k + Q_{k+1} / ((1 - p) * (r + k))`, uniform upper bound
   `(1 - p ^ r) / (r * (1 - p))` for all `k : ℕ`, exact attainment at `k = 0`, and global
   increment supremum equality.

## Main declarations

* `Papers.«arxiv-2609.25380».nbWeights`, `Papers.«arxiv-2609.25380».nbEnvelope`,
  `Papers.«arxiv-2609.25380».nbSteinFactor`,
  `Papers.«arxiv-2609.25380».nbBirthDeathDetailedBalance`,
  `Papers.«arxiv-2609.25380».nb_steinEq`: negative binomial weights, envelope, Stein factor,
  detailed balance, and indicator Stein equation.
* `Papers.«arxiv-2609.25380».nb_tail_product_le`,
  `Papers.«arxiv-2609.25380».nbSteinFactor_le_one`,
  `Papers.«arxiv-2609.25380».nbSteinFactor_one_eq`,
  `Papers.«arxiv-2609.25380».nbSteinFactor_le_refined`,
  `Papers.«arxiv-2609.25380».nbSteinFactor_le_simple`,
  `Papers.«arxiv-2609.25380».nb_factor_le_cloezDelplancke`: beta interior-minimum bound,
  `C_0^{NB} ≤ 1`, `C_0^{NB}(1, p) = 1`, refined/simplified affine bounds, and Cloez--Delplancke
  comparison.
* `Papers.«arxiv-2609.25380».nb_increment_eq_and_le`,
  `Papers.«arxiv-2609.25380».nb_increment_eq_at_zero`,
  `Papers.«arxiv-2609.25380».nb_uniform_increment_le`,
  `Papers.«arxiv-2609.25380».nb_increment_sup_eq`: Brown--Xia first-increment identity, uniform
  upper bound, attainment at `k = 0`, and global increment supremum equality.

## Source correspondence

Formalizes Subsection 4.2 (`\label{subsec:NB}`, including `\label{eq:CD}`) and the negative
binomial specialization of Remark `rem:three-increments` in
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2609_25380

/-! ### Subsection 4.2: Negative Binomial Distribution (Positive Affine Slope) -/

section NegativeBinomialCase

/-- Point-mass weights `k ↦ (negativeBinomialMeasure r p).real {k}` of the negative binomial
law on `ℕ`. -/
def nbWeights (r p : ℝ) (k : ℕ) : ℝ :=
  (TauCeti.Probability.negativeBinomialMeasure r p).real {k}

/-- Definitional equation for `nbWeights`. -/
theorem nbWeights_def (r p : ℝ) :
    nbWeights r p = fun k : ℕ ↦
      (TauCeti.Probability.negativeBinomialMeasure r p).real {k} := by
  rfl

/-- Pointwise evaluation of `nbWeights r p k`. -/
@[simp, grind =] theorem nbWeights_apply (r p : ℝ) (k : ℕ) :
    nbWeights r p k = (TauCeti.Probability.negativeBinomialMeasure r p).real {k} := by
  rfl

/-- Pointwise birth--death Stein envelope for the negative binomial law `NB(r, p)`. -/
def nbEnvelope (r p : ℝ) (k : ℕ) : ℝ := birthDeathEnvelope (nbWeights r p) k

/-- Definitional equation for `nbEnvelope`. -/
theorem nbEnvelope_def (r p : ℝ) :
    nbEnvelope r p = fun k : ℕ ↦ birthDeathEnvelope (nbWeights r p) k := by
  rfl

/-- Pointwise evaluation of `nbEnvelope r p k`. -/
@[simp, grind =] theorem nbEnvelope_apply (r p : ℝ) (k : ℕ) :
    nbEnvelope r p k = birthDeathEnvelope (nbWeights r p) k := by
  rfl

/-- Global birth--death Stein factor `C_0^NB(r, p)` for the negative binomial law `NB(r, p)`. -/
def nbSteinFactor (r p : ℝ) : ℝ := birthDeathSteinFactor (nbWeights r p)

/-- Definitional equation for `nbSteinFactor`. -/
theorem nbSteinFactor_def (r p : ℝ) :
    nbSteinFactor r p = birthDeathSteinFactor (nbWeights r p) := by
  rfl

/-- Evaluation of `nbSteinFactor r p`. -/
@[simp, grind =] theorem nbSteinFactor_apply (r p : ℝ) :
    nbSteinFactor r p = birthDeathSteinFactor (nbWeights r p) := by
  rfl

/-- For `0 < r` and `0 < p < 1`, `nbWeights r p` and affine birth rate
`fun k ↦ (1 - p) * (r + k)` satisfy `IsBirthDeathDetailedBalance`. -/
theorem nbBirthDeathDetailedBalance {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    IsBirthDeathDetailedBalance (nbWeights r p) (fun k : ℕ ↦ (1 - p) * (r + (k : ℝ))) where
  pi_zero_pos := by
    rw [nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hr.le hp0 hp1.le]
    exact Real.rpow_pos_of_pos hp0 r
  pi_nonneg k := by
    rw [nbWeights_apply]
    exact measureReal_nonneg
  summable_pi := by
    have hprob := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      hr.le hp0 hp1.le
    let μ := TauCeti.Probability.negativeBinomialMeasure r p
    have huniv : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by ext k; simp
    have htsum : ∑' k : ℕ, μ {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ by simp [hij])
        (fun _ ↦ measurableSet_singleton _), huniv]
      exact measure_univ
    exact ENNReal.summable_toReal (by rw [htsum]; exact ENNReal.one_ne_top)
  tsum_pi_eq_one := by
    have hprob := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      hr.le hp0 hp1.le
    let μ := TauCeti.Probability.negativeBinomialMeasure r p
    have huniv : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by ext k; simp
    have htsum : ∑' k : ℕ, μ {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ by simp [hij])
        (fun _ ↦ measurableSet_singleton _), huniv]
      exact measure_univ
    change ∑' k : ℕ, (μ {k}).toReal = 1
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ {k}), htsum, ENNReal.toReal_one]
  support_contiguous k _ := by
    rw [nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le]
    exact ((TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr.le hp0 hp1.le k).mpr
      (Or.inr ⟨hr, hp1⟩)).ne'
  detailed_balance k := by
    rw [nbWeights_apply, nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne' k,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne' (k + 1)]
    have hkr_pos : 0 < (k : ℝ) + r := by positivity
    have hgam_succ : Real.Gamma (((k + 1 : ℕ) : ℝ) + r) =
        ((k : ℝ) + r) * Real.Gamma ((k : ℝ) + r) := by
      rw [show (((k + 1 : ℕ) : ℝ) + r) = ((k : ℝ) + r) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hkr_pos.ne'
    have hgam1 : Real.Gamma ((k : ℝ) + r) ≠ 0 := (Real.Gamma_pos_of_pos hkr_pos).ne'
    have hgamr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [hgam_succ, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  birth_zero_of_succ_zero k hk := by
    exfalso
    rw [nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le] at hk
    exact ((TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr.le hp0 hp1.le
      (k + 1)).mpr (Or.inr ⟨hr, hp1⟩)).ne' hk

private lemma tsum_indicator_mul_nbWeights {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set ℕ) :
    ∑' j : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) j * nbWeights r p j =
      (TauCeti.Probability.negativeBinomialMeasure r p).real A := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    hr.le hp0 hp1.le
  let μ := TauCeti.Probability.negativeBinomialMeasure r p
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
      simp only [hj, ↓reduceIte]
      exact Set.mem_singleton j
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    dsimp only [Function.onFun, f]
    split_ifs <;> simp [hij]
  have htsum_enn : μ A = ∑' j : ℕ, μ (f j) := by
    rw [← hf_union]
    exact measure_iUnion hf_disj fun _ ↦ MeasurableSet.of_discrete
  have htsum_real :
      ∑' j : ℕ, (μ (f j)).toReal = (μ A).toReal := by
    rw [← ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top μ (f j), ← htsum_enn]
  rw [measureReal_def, ← htsum_real]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j ∈ A
  · simp [f, hj, nbWeights_apply, measureReal_def, μ]
  · simp [f, hj]

/-- Exact negative binomial indicator Stein equation: for `0 < r`, `0 < p < 1`, `A : Set ℕ`,
and `k : ℕ`,
`(1 - p) * (r + k) * g_A (k + 1) - k * g_A k =
indicator A 1 k - (negativeBinomialMeasure r p).real A`. -/
theorem nb_steinEq {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set ℕ) (k : ℕ) :
    (1 - p) * (r + (k : ℝ)) * birthDeathSteinSetSol (nbWeights r p) A (k + 1) -
        (k : ℝ) * birthDeathSteinSetSol (nbWeights r p) A k =
      Set.indicator A (fun _ ↦ (1 : ℝ)) k -
        (TauCeti.Probability.negativeBinomialMeasure r p).real A := by
  have hinst := nbBirthDeathDetailedBalance hr hp0 hp1
  have hμk : nbWeights r p k ≠ 0 := by
    rw [nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le]
    exact ((TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr.le hp0 hp1.le k).mpr
      (Or.inr ⟨hr, hp1⟩)).ne'
  have heq := @birthDeathSteinOp_birthDeathSteinSetSol (nbWeights r p)
    (fun j : ℕ ↦ (1 - p) * (r + (j : ℝ))) hinst A k hμk
  rw [birthDeathSteinOp_apply] at heq
  rw [heq, tsum_indicator_mul_nbWeights hr hp0 hp1 A]

private lemma nb_lowerTail_eq {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    discreteLowerTail (nbWeights r p) (m + 1) =
      TauCeti.regularizedIncompleteBeta r ((m + 1 : ℕ) : ℝ) p := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    hr.le hp0 hp1.le
  let μ := TauCeti.Probability.negativeBinomialMeasure r p
  rw [discreteLowerTail_apply]
  have hsum_real :
      ∑ j ∈ Finset.range (m + 1), (μ {j}).toReal =
        (∑ j ∈ Finset.range (m + 1), μ {j}).toReal :=
    (ENNReal.toReal_sum fun j _ ↦ measure_ne_top μ {j}).symm
  have hset : (Finset.range (m + 1) : Set ℕ) = Set.Iic m := by
    ext j
    simp
  change ∑ j ∈ Finset.range (m + 1), (μ {j}).toReal =
    TauCeti.regularizedIncompleteBeta r ((m + 1 : ℕ) : ℝ) p
  rw [hsum_real, sum_measure_singleton, hset, ← MeasureTheory.measureReal_def]
  simpa using TauCeti.Probability.negativeBinomialMeasure_real_Iic hr hp0 hp1.le m

private lemma nb_weight_mul_eq {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * nbWeights r p (m + 1) =
      p ^ r * (1 - p) ^ (m + 1) / beta r ((m + 1 : ℕ) : ℝ) := by
  rw [nbWeights_apply,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne' (m + 1),
    ProbabilityTheory.beta]
  have hgam_nat : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m ! : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial m
  have hgam_add : Real.Gamma (((m + 1 : ℕ) : ℝ) + r) =
      Real.Gamma (r + ((m + 1 : ℕ) : ℝ)) := by
    rw [add_comm]
  have hgam_pos : Real.Gamma (r + ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgam_r : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hm_fac : (m ! : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [hgam_nat, hgam_add, Nat.factorial_succ]
  push_cast
  field_simp
  rfl

/-- Tail-product inequality for `NB(r, p)` when `1 ≤ r`, `0 < p < 1`, and `1 ≤ k`:
`F_{k-1} * Q_k ≤ k * π_k` (equivalently `nbEnvelope r p k ≤ 1`). -/
theorem nb_tail_product_le {r p : ℝ} (hr : 1 ≤ r) (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    discreteLowerTail (nbWeights r p) k * discreteUpperTail (nbWeights r p) k ≤
      (k : ℝ) * nbWeights r p k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hr0 : 0 < r := by linarith
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hinst := nbBirthDeathDetailedBalance hr0 hp0 hp1
  let B : ℝ := beta r ((m + 1 : ℕ) : ℝ)
  have hB_pos : 0 < B := beta_pos hr0 hm1_pos
  have hB_ne : B ≠ 0 := hB_pos.ne'
  let G : ℝ → ℝ := TauCeti.regularizedIncompleteBeta r ((m + 1 : ℕ) : ℝ)
  let β : ℝ → ℝ := fun x ↦ x ^ (r - 1) * (1 - x) ^ m / B
  let J : ℝ → ℝ := fun x ↦ x ^ r * (1 - x) ^ (m + 1) / B - G x * (1 - G x)
  let K : ℝ → ℝ := fun x ↦ r - 1 - (r + (m : ℝ) + 1) * x + 2 * G x
  have hG_cont : Continuous G :=
    TauCeti.continuous_regularizedIncompleteBeta hr0.ne' ((m + 1 : ℕ) : ℝ)
  have hJ_cont : Continuous J := by
    have hrpow : Continuous fun x : ℝ ↦ x ^ r := Real.continuous_rpow_const hr0.le
    have hpoly : Continuous fun x : ℝ ↦ (1 - x) ^ (m + 1) := by fun_prop
    exact (hrpow.mul hpoly).div_const B |>.sub (hG_cont.mul (continuous_const.sub hG_cont))
  have hJ0 : J 0 = 0 := by
    dsimp only [J, G]
    rw [Real.zero_rpow hr0.ne',
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hr0.ne' _ le_rfl]
    ring
  have hJ1 : J 1 = 0 := by
    dsimp only [J, G]
    rw [sub_self, zero_pow (Nat.succ_ne_zero m),
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hr0.le hm1_pos le_rfl]
    ring
  have hG_deriv : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt G (β x) x := by
    intro x hx
    have hd := TauCeti.hasDerivAt_regularizedIncompleteBeta hr0 hm1_pos hx.1 hx.2
    have hexp : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
    have hrpow : (1 - x) ^ (((m + 1 : ℕ) : ℝ) - 1) = (1 - x) ^ m := by
      rw [hexp, Real.rpow_natCast]
    simpa [G, β, B, hrpow] using hd
  have hJ_deriv : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt J (β x * K x) x := by
    intro x hx
    have hx_rpow : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * x ^ (r - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
    have h1x_pow :=
      (hasDerivAt_pow (m + 1) (1 - x)).comp x (by simpa using (hasDerivAt_id x).const_sub (1 : ℝ))
    have hnum_deriv := (hx_rpow.mul h1x_pow).div_const B
    have hG_prod := (hG_deriv hx).mul ((hasDerivAt_const x (1 : ℝ)).sub (hG_deriv hx))
    have hsub_deriv := hnum_deriv.sub hG_prod
    have hxr_eq : x ^ r = x * x ^ (r - 1) := by
      have h1 : x ^ (1 + (r - 1)) = x ^ (1 : ℝ) * x ^ (r - 1) :=
        Real.rpow_add hx.1 1 (r - 1)
      have h2 : (1 : ℝ) + (r - 1) = r := by ring
      rw [h2, Real.rpow_one] at h1
      exact h1
    have hderiv_eq :
        (r * x ^ (r - 1) * (1 - x) ^ (m + 1) +
            x ^ r * (↑(m + 1) * (1 - x) ^ (m + 1 - 1) * (-1))) / B -
          (β x * (1 - G x) + G x * (0 - β x)) =
        β x * K x := by
      dsimp only [β, K]
      rw [Nat.add_sub_cancel m 1, hxr_eq, pow_succ' (1 - x) m]
      push_cast
      field_simp
      ring
    rw [← hderiv_eq]
    exact hsub_deriv
  have hK_deriv :
      ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt K (2 * β x - (r + (m : ℝ) + 1)) x := by
    intro x hx
    have hlin :
        HasDerivAt (fun t : ℝ ↦ r - 1 - (r + (m : ℝ) + 1) * t)
          (0 - (r + (m : ℝ) + 1) * 1) x :=
      (hasDerivAt_const x (r - 1)).sub ((hasDerivAt_id x).const_mul (r + (m : ℝ) + 1))
    convert hlin.add ((hG_deriv hx).const_mul 2) using 1
    ring
  have hJ_nonneg : 0 ≤ J p := by
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hJ_cont.continuousOn
    suffices h0 : 0 ≤ J x₀ from h0.trans (hx₀_min ⟨hp0.le, hp1.le⟩)
    by_contra! hJ_neg
    have hx0_ne : x₀ ≠ 0 := by rintro rfl; linarith [hJ0]
    have hx1_ne : x₀ ≠ 1 := by rintro rfl; linarith [hJ1]
    have hx₀_oo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hx0_ne), lt_of_le_of_ne hx₀_mem.2 hx1_ne⟩
    have hloc : IsLocalMin J x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2)
    have hderiv0 : deriv J x₀ = 0 := hloc.deriv_eq_zero
    rw [(hJ_deriv hx₀_oo).deriv] at hderiv0
    have hβ_pos : 0 < β x₀ := by
      dsimp only [β]
      exact div_pos
        (mul_pos (Real.rpow_pos_of_pos hx₀_oo.1 _) (pow_pos (sub_pos.mpr hx₀_oo.2) _)) hB_pos
    have hK0 : K x₀ = 0 := (mul_eq_zero.mp hderiv0).resolve_left hβ_pos.ne'
    have hr_le : r + (m : ℝ) + 1 ≤ 2 * β x₀ := by
      by_contra! hK_neg
      have hβ_contAt : ContinuousAt β x₀ := by
        have h1 : ContinuousAt (fun t : ℝ ↦ t ^ (r - 1)) x₀ :=
          Real.continuousAt_rpow_const x₀ (r - 1) (Or.inl hx₀_oo.1.ne')
        have h2 : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ m) x₀ := by fun_prop
        exact (h1.mul h2).div_const B
      have hK'_contAt : ContinuousAt (fun t : ℝ ↦ 2 * β t - (r + (m : ℝ) + 1)) x₀ :=
        (continuousAt_const.mul hβ_contAt).sub continuousAt_const
      set ε : ℝ := -(2 * β x₀ - (r + (m : ℝ) + 1))
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hK'_contAt ε hε
      let δ : ℝ := min δ₁ (min x₀ (1 - x₀))
      have hδ : 0 < δ := lt_min hδ₁ (lt_min hx₀_oo.1 (sub_pos.mpr hx₀_oo.2))
      let y : ℝ := x₀ + δ / 2
      have hxy : x₀ < y := by dsimp [y]; linarith
      have hy1 : y < 1 := by
        have : δ ≤ 1 - x₀ := (min_le_right _ _).trans (min_le_right _ _)
        dsimp [y]
        linarith
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx₀_oo.1], hy1.le⟩
      have hK_neg_on : ∀ c ∈ Set.Ioo x₀ y, K c < 0 := by
        intro c hc
        have hK_contOn : ContinuousOn K (Set.Icc x₀ c) := by
          have hK_cont : Continuous K := by
            dsimp only [K]
            exact (continuous_const.sub (continuous_const.mul continuous_id)).add
              (continuous_const.mul hG_cont)
          exact hK_cont.continuousOn
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope K
          (fun t ↦ 2 * β t - (r + (m : ℝ) + 1)) hc.1 hK_contOn fun t ht ↦
          hK_deriv ⟨hx₀_oo.1.trans ht.1, ht.2.trans (hc.2.trans hy1)⟩
        have hξ_dist : dist ξ x₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
          have hδ_le : δ ≤ δ₁ := min_le_left _ _
          have hξ_lt : ξ < y := hξ.2.trans hc.2
          dsimp [y] at hξ_lt
          linarith
        have hξ_neg : 2 * β ξ - (r + (m : ℝ) + 1) < 0 := by
          have hb := hball hξ_dist
          rw [Real.dist_eq, abs_lt] at hb
          dsimp [ε] at hb
          linarith
        have hK_lt : (K c - K x₀) / (c - x₀) < 0 := by linarith
        have hcx : 0 < c - x₀ := sub_pos.mpr hc.1
        have hsub_neg : K c - K x₀ < 0 := (div_neg_iff.mp hK_lt).elim
          (fun h ↦ absurd h.2 hcx.not_gt) (fun h ↦ h.1)
        linarith
      obtain ⟨c, hc, hJ_slope⟩ := exists_hasDerivAt_eq_slope J (fun t ↦ β t * K t)
        hxy hJ_cont.continuousOn fun t ht ↦
        hJ_deriv ⟨hx₀_oo.1.trans ht.1, ht.2.trans hy1⟩
      have hc_oo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_oo.1.trans hc.1, hc.2.trans hy1⟩
      have hβc_pos : 0 < β c := by
        dsimp only [β]
        exact div_pos
          (mul_pos (Real.rpow_pos_of_pos hc_oo.1 _) (pow_pos (sub_pos.mpr hc_oo.2) _)) hB_pos
      have hJ_neg_slope : (J y - J x₀) / (y - x₀) < 0 := by
        rw [← hJ_slope]
        exact mul_neg_of_pos_of_neg hβc_pos (hK_neg_on c hc)
      have hyx : 0 < y - x₀ := sub_pos.mpr hxy
      have hJy_lt : J y < J x₀ := by
        have hsub : J y - J x₀ < 0 := (div_neg_iff.mp hJ_neg_slope).elim
          (fun h ↦ absurd h.2 hyx.not_gt) (fun h ↦ h.1)
        linarith
      exact hJy_lt.not_ge (hx₀_min hy_mem)
    let s : ℝ := r + (m : ℝ) + 1
    let z : ℝ := s * x₀ - r
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hGx₀ : G x₀ = (1 + z) / 2 := by
      have : r - 1 - s * x₀ + 2 * G x₀ = 0 := hK0
      linarith
    have hG_prod_eq : G x₀ * (1 - G x₀) = (1 - z ^ 2) / 4 := by
      rw [hGx₀]
      ring
    have hpoly_id :
        2 * s * x₀ * (1 - x₀) - (1 - z ^ 2) =
          (2 * (r - 1) * (m : ℝ) + (r - 1) * (z - 1) ^ 2 + (m : ℝ) * (z + 1) ^ 2) / s := by
      have hs_ne : s ≠ 0 := hs_pos.ne'
      dsimp only [z, s]
      field_simp
      ring
    have hpoly_nn : 0 ≤ 2 * s * x₀ * (1 - x₀) - (1 - z ^ 2) := by
      rw [hpoly_id]
      have ha_nn : 0 ≤ r - 1 := sub_nonneg.mpr hr
      have hb_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      positivity
    have hz_le : (1 - z ^ 2) / 4 ≤ (s / 2) * (x₀ * (1 - x₀)) := by linarith
    have hx01_nn : 0 ≤ x₀ * (1 - x₀) := mul_nonneg hx₀_oo.1.le (sub_pos.mpr hx₀_oo.2).le
    have hs2_le : s / 2 ≤ β x₀ := by
      have : s ≤ 2 * β x₀ := hr_le
      linarith
    have hprod_le : (s / 2) * (x₀ * (1 - x₀)) ≤ β x₀ * (x₀ * (1 - x₀)) :=
      mul_le_mul_of_nonneg_right hs2_le hx01_nn
    have hβ_prod_eq : β x₀ * (x₀ * (1 - x₀)) = x₀ ^ r * (1 - x₀) ^ (m + 1) / B := by
      dsimp only [β]
      have hxr_eq : x₀ ^ r = x₀ * x₀ ^ (r - 1) := by
        have h1 : x₀ ^ (1 + (r - 1)) = x₀ ^ (1 : ℝ) * x₀ ^ (r - 1) :=
          Real.rpow_add hx₀_oo.1 1 (r - 1)
        have h2 : (1 : ℝ) + (r - 1) = r := by ring
        rw [h2, Real.rpow_one] at h1
        exact h1
      rw [hxr_eq, pow_succ' (1 - x₀) m]
      ring
    have hJ_ge : 0 ≤ J x₀ := by
      dsimp only [J]
      linarith
    exact hJ_neg.not_ge hJ_ge
  have hF_eq : discreteLowerTail (nbWeights r p) (m + 1) = G p :=
    nb_lowerTail_eq hr0 hp0 hp1 m
  have hQ_eq : discreteUpperTail (nbWeights r p) (m + 1) = 1 - G p := by
    have hcomp := @discreteLowerTail_add_discreteUpperTail (nbWeights r p)
      (fun k : ℕ ↦ (1 - p) * (r + (k : ℝ))) hinst (m + 1)
    linarith
  have hw_eq : ((m + 1 : ℕ) : ℝ) * nbWeights r p (m + 1) = p ^ r * (1 - p) ^ (m + 1) / B :=
    nb_weight_mul_eq hr0 hp0 hp1 m
  rw [hF_eq, hQ_eq, hw_eq]
  change G p * (1 - G p) ≤ p ^ r * (1 - p) ^ (m + 1) / B
  dsimp only [J] at hJ_nonneg
  linarith

/-- Elementary global negative binomial Stein factor bound `nbSteinFactor r p ≤ 1` for `1 ≤ r`
and `0 < p < 1`. -/
theorem nbSteinFactor_le_one {r p : ℝ} (hr : 1 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) :
    nbSteinFactor r p ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hinst := nbBirthDeathDetailedBalance hr0 hp0 hp1
  rw [nbSteinFactor_apply, birthDeathSteinFactor_def]
  let S := (fun k : {k : ℕ // 1 ≤ k ∧ nbWeights r p k ≠ 0} ↦
    birthDeathEnvelope (nbWeights r p) k.1) '' Set.univ
  have hne : S.Nonempty := by
    have h1 : nbWeights r p 1 ≠ 0 := by
      rw [nbWeights_apply,
        TauCeti.Probability.negativeBinomialMeasure_real_singleton hr0.le hp0 hp1.le]
      exact ((TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr0.le hp0 hp1.le 1).mpr
        (Or.inr ⟨hr0, hp1⟩)).ne'
    exact ⟨_, ⟨⟨1, le_rfl, h1⟩, Set.mem_univ _, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨k, hk1, hμk⟩, -, rfl⟩
  change birthDeathEnvelope (nbWeights r p) k ≤ 1
  rw [birthDeathEnvelope_apply]
  have hprod := nb_tail_product_le hr hp0 hp1 hk1
  have hden_pos : 0 < (k : ℝ) * nbWeights r p k := by
    have hnn := @IsBirthDeathDetailedBalance.pi_nonneg (nbWeights r p) _ hinst k
    have hpos : 0 < nbWeights r p k := lt_of_le_of_ne hnn (Ne.symm hμk)
    positivity
  exact (div_le_one hden_pos).mpr hprod

/-- Exact negative binomial Stein factor `nbSteinFactor 1 p = 1` at shape `r = 1` (geometric
distribution) for all `0 < p < 1`. -/
theorem nbSteinFactor_one_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    nbSteinFactor 1 p = 1 := by
  have hinst := nbBirthDeathDetailedBalance zero_lt_one hp0 hp1
  refine le_antisymm (nbSteinFactor_le_one le_rfl hp0 hp1) ?_
  have h1 : nbWeights 1 p 1 ≠ 0 := by
    rw [nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton zero_le_one hp0 hp1.le]
    exact ((TauCeti.Probability.negativeBinomialWeightReal_pos_iff zero_le_one hp0 hp1.le 1).mpr
      (Or.inr ⟨zero_lt_one, hp1⟩)).ne'
  have hF1 : discreteLowerTail (nbWeights 1 p) 1 = p := by
    rw [discreteLowerTail_apply, Finset.sum_range_one, nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero zero_le_one hp0 hp1.le,
      Real.rpow_one]
  have hQ1 : discreteUpperTail (nbWeights 1 p) 1 = 1 - p := by
    have hcomp := @discreteLowerTail_add_discreteUpperTail (nbWeights 1 p)
      (fun k : ℕ ↦ (1 - p) * (1 + (k : ℝ))) hinst 1
    linarith
  have hw1 : nbWeights 1 p 1 = p * (1 - p) := by
    have hdb := @IsBirthDeathDetailedBalance.detailed_balance (nbWeights 1 p)
      (fun k : ℕ ↦ (1 - p) * (1 + (k : ℝ))) hinst 0
    have hw0 : nbWeights 1 p 0 = p := by
      rw [nbWeights_apply,
        TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero zero_le_one hp0 hp1.le,
        Real.rpow_one]
    simp only [Nat.cast_zero, add_zero, zero_add, one_mul] at hdb
    rw [hw0] at hdb
    linarith
  have henv1 : birthDeathEnvelope (nbWeights 1 p) 1 = 1 := by
    rw [birthDeathEnvelope_apply, hF1, hQ1, hw1]
    have hpq : (1 : ℝ) * (p * (1 - p)) ≠ 0 := by nlinarith
    field_simp
    norm_num
  rw [nbSteinFactor_apply, birthDeathSteinFactor_def]
  have htend := @birthDeathEnvelope_tendsto_zero_of_affine (nbWeights 1 p)
    (fun k : ℕ ↦ (1 - p) * (1 + (k : ℝ))) hinst (1 - p) (1 - p)
    (sub_nonneg.mpr hp1.le) (sub_lt_self 1 hp0) (sub_pos.mpr hp1) (fun k ↦ by ring)
  obtain ⟨M, hM⟩ := @bddAbove_range_birthDeathEnvelope_of_tendsto_zero (nbWeights 1 p)
    (fun k : ℕ ↦ (1 - p) * (1 + (k : ℝ))) hinst htend
  have hbdd : BddAbove
      ((fun k : {k : ℕ // 1 ≤ k ∧ nbWeights 1 p k ≠ 0} ↦
        birthDeathEnvelope (nbWeights 1 p) k.1) '' Set.univ) :=
    ⟨M, by rintro _ ⟨k, -, rfl⟩; exact hM ⟨k.1, rfl⟩⟩
  have hmem : (1 : ℝ) ∈
      (fun k : {k : ℕ // 1 ≤ k ∧ nbWeights 1 p k ≠ 0} ↦
        birthDeathEnvelope (nbWeights 1 p) k.1) '' Set.univ :=
    ⟨⟨1, le_rfl, h1⟩, Set.mem_univ _, henv1⟩
  exact le_csSup hbdd hmem

/-- Refined affine negative binomial Stein factor bound: for `1 ≤ r` and `0 < p < 1` (`q := 1 - p`),
`nbSteinFactor r p ≤ min 1 (1 / √(2 * q * (r - 1) + affineNonnegCorrection q))`, with
`q < affineNonnegCorrection q`. -/
theorem nbSteinFactor_le_refined {r p : ℝ} (hr : 1 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) :
    nbSteinFactor r p ≤
        min 1 (1 / √(2 * (1 - p) * (r - 1) + affineNonnegCorrection (1 - p))) ∧
      1 - p < affineNonnegCorrection (1 - p) := by
  have hr0 : 0 < r := by linarith
  have hinst := nbBirthDeathDetailedBalance hr0 hp0 hp1
  let q : ℝ := 1 - p
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1.le
  have hq_pos : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have ha_pos : 0 < q * r := mul_pos hq_pos hr0
  have haq : q ≤ q * r := le_mul_of_one_le_right hq_pos.le hr
  have haff := @birthDeathSteinFactor_le_refined_affine (nbWeights r p)
    (fun k : ℕ ↦ (1 - p) * (r + (k : ℝ))) hinst (q * r) q hq0 hq1 ha_pos haq
    (fun k ↦ by dsimp [q]; ring)
  have hrad : 2 * (q * r - q) + affineNonnegCorrection q =
      2 * (1 - p) * (r - 1) + affineNonnegCorrection (1 - p) := by
    dsimp [q]
    ring
  rw [hrad, ← nbSteinFactor_apply] at haff
  exact ⟨le_min (nbSteinFactor_le_one hr hp0 hp1) haff, lt_affineNonnegCorrection hq0 hq1⟩

/-- Simplified negative binomial Stein factor bound: for `1 ≤ r` and `0 < p < 1` (`q := 1 - p`),
`nbSteinFactor r p ≤ min 1 (1 / √(q * (2 * r - 1)))`. -/
theorem nbSteinFactor_le_simple {r p : ℝ} (hr : 1 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) :
    nbSteinFactor r p ≤ min 1 (1 / √((1 - p) * (2 * r - 1))) := by
  obtain ⟨href, hlt⟩ := nbSteinFactor_le_refined hr hp0 hp1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h2r_pos : 0 < 2 * r - 1 := by linarith
  have hden_pos : 0 < (1 - p) * (2 * r - 1) := mul_pos hq_pos h2r_pos
  have hsqrt_pos : 0 < √((1 - p) * (2 * r - 1)) := Real.sqrt_pos.mpr hden_pos
  have hrad_le : (1 - p) * (2 * r - 1) ≤
      2 * (1 - p) * (r - 1) + affineNonnegCorrection (1 - p) := by
    linarith
  have hinv_le : 1 / √(2 * (1 - p) * (r - 1) + affineNonnegCorrection (1 - p)) ≤
      1 / √((1 - p) * (2 * r - 1)) :=
    one_div_le_one_div_of_le hsqrt_pos (Real.sqrt_le_sqrt hrad_le)
  exact href.trans (min_le_min le_rfl hinv_le)

/-- Strict comparison with the Cloez--Delplancke negative binomial factor (`eq:CD`): for `1 ≤ r`
and `0 < p < 1`,
`min 1 (1 / √((1 - p) * (2 * r - 1))) ≤ min (1 / p) (√π / √((r + 1) * p * (1 - p)))`, and in
particular `nbSteinFactor r p` satisfies the Cloez--Delplancke bound with strict dominance on both
branches (`1 < 1 / p` and `1 / √((1 - p) * (2 * r - 1)) < √π / √((r + 1) * p * (1 - p))`). -/
theorem nb_factor_le_cloezDelplancke {r p : ℝ} (hr : 1 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) :
    nbSteinFactor r p ≤ min 1 (1 / √((1 - p) * (2 * r - 1))) ∧
      1 < 1 / p ∧
      1 / √((1 - p) * (2 * r - 1)) < √π / √((r + 1) * p * (1 - p)) ∧
      min 1 (1 / √((1 - p) * (2 * r - 1))) ≤
        min (1 / p) (√π / √((r + 1) * p * (1 - p))) := by
  have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h2r_pos : 0 < 2 * r - 1 := by linarith
  have hden1_pos : 0 < (1 - p) * (2 * r - 1) := mul_pos hq_pos h2r_pos
  have hden2_pos : 0 < (r + 1) * p * (1 - p) := by positivity
  have hsqrt1_pos : 0 < √((1 - p) * (2 * r - 1)) := Real.sqrt_pos.mpr hden1_pos
  have hsqrt2_pos : 0 < √((r + 1) * p * (1 - p)) := Real.sqrt_pos.mpr hden2_pos
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hcomp : (r + 1) * p < π * (2 * r - 1) := by
    have h1 : (r + 1) * p < (r + 1) * 1 := mul_lt_mul_of_pos_left hp1 (by linarith)
    have h2 : r + 1 ≤ 3 * (2 * r - 1) := by linarith
    have h3 : 3 * (2 * r - 1) < π * (2 * r - 1) := mul_lt_mul_of_pos_right hpi3 h2r_pos
    linarith
  have hsq : (r + 1) * p * (1 - p) < π * ((1 - p) * (2 * r - 1)) := by
    have h := mul_lt_mul_of_pos_right hcomp hq_pos
    linarith
  have hsqrt_lt : √((r + 1) * p * (1 - p)) < √π * √((1 - p) * (2 * r - 1)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt hden2_pos.le hsq
  have hlt : 1 / √((1 - p) * (2 * r - 1)) < √π / √((r + 1) * p * (1 - p)) := by
    rw [div_lt_div_iff₀ hsqrt1_pos hsqrt2_pos, one_mul]
    exact hsqrt_lt
  exact ⟨nbSteinFactor_le_simple hr hp0 hp1, h1p, hlt, min_le_min h1p.le hlt.le⟩

private lemma nb_telescoping_sum {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (1 - p) * r * (∑ j ∈ Finset.range n, nbWeights r p j) =
      p * (∑ j ∈ Finset.range n, (j : ℝ) * nbWeights r p j) +
        (n : ℝ) * nbWeights r p n := by
  have hinst := nbBirthDeathDetailedBalance hr hp0 hp1
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdb := @IsBirthDeathDetailedBalance.detailed_balance (nbWeights r p)
      (fun k : ℕ ↦ (1 - p) * (r + (k : ℝ))) hinst n
    push_cast
    linarith

/-- Pointwise and uniform Brown--Xia first-increment bound for the negative binomial law:
for every `0 < r`, `0 < p < 1` (`q := 1 - p`), and `1 ≤ k`:
1. `sSup_A |g_A(k + 1) - g_A(k)| = F_{k-1} / k + Q_{k+1} / (q * (r + k))`,
2. `F_{k-1} / k + Q_{k+1} / (q * (r + k)) ≤ (1 - p ^ r) / (r * q)`. -/
theorem nb_increment_eq_and_le {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol (nbWeights r p) A (k + 1) -
          birthDeathSteinSetSol (nbWeights r p) A k|) '' Set.univ) =
        discreteLowerTail (nbWeights r p) k / (k : ℝ) +
          discreteUpperTail (nbWeights r p) (k + 1) / ((1 - p) * (r + (k : ℝ))) ∧
      discreteLowerTail (nbWeights r p) k / (k : ℝ) +
          discreteUpperTail (nbWeights r p) (k + 1) / ((1 - p) * (r + (k : ℝ))) ≤
        (1 - p ^ r) / (r * (1 - p)) := by
  have hinst := nbBirthDeathDetailedBalance hr hp0 hp1
  have hμ : nbWeights r p (k + 1) ≠ 0 := by
    rw [nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le]
    exact ((TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr.le hp0 hp1.le
      (k + 1)).mpr (Or.inr ⟨hr, hp1⟩)).ne'
  have hdiff : ∀ j : ℕ, nbWeights r p (j + 1) ≠ 0 →
      (1 - p) * (r + ((j + 1 : ℕ) : ℝ)) - (1 - p) * (r + (j : ℝ)) ≤ 1 := by
    intro j _
    have hval : (1 - p) * (r + ((j + 1 : ℕ) : ℝ)) - (1 - p) * (r + (j : ℝ)) = 1 - p := by
      push_cast
      ring
    rw [hval]
    linarith
  have hbx := brownXia_of_birth_diff_le_one
    (b := fun j : ℕ ↦ (1 - p) * (r + (j : ℝ))) hdiff hk hμ
  have heq := brownXia_increment_eq
    (b := fun j : ℕ ↦ (1 - p) * (r + (j : ℝ))) hk hμ hbx.1 hbx.2
  refine ⟨heq, ?_⟩
  let q : ℝ := 1 - p
  have hq_pos : 0 < q := sub_pos.mpr hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrk_pos : 0 < r + (k : ℝ) := by positivity
  have hlog_le : (1 + r * q) * p ^ r ≤ 1 := by
    have hp_pos : 0 < p := hp0
    have hpr_pos : 0 < p ^ r := Real.rpow_pos_of_pos hp_pos r
    have h1rq_pos : 0 < 1 + r * q := by positivity
    have hlog1 : Real.log (1 + r * q) ≤ r * q := by
      linarith [Real.log_le_sub_one_of_pos h1rq_pos]
    have hlog2 : Real.log p ≤ -q := by
      have h := Real.log_le_sub_one_of_pos hp_pos
      dsimp [q]
      linarith
    have hlog3 : Real.log ((1 + r * q) * p ^ r) ≤ 0 := by
      rw [Real.log_mul h1rq_pos.ne' hpr_pos.ne', Real.log_rpow hp_pos]
      nlinarith
    rw [← Real.log_le_log_iff (mul_pos h1rq_pos hpr_pos) zero_lt_one, Real.log_one]
    exact hlog3
  have hpr_le_one : p ^ r ≤ 1 := Real.rpow_le_one hp0.le hp1.le hr.le
  have hrqk_le : (r * q + (k : ℝ)) * p ^ r ≤ (k : ℝ) := by
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
    have hmul : ((k : ℝ) - 1) * p ^ r ≤ ((k : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left hpr_le_one hk1_nn
    nlinarith
  let F : ℝ := discreteLowerTail (nbWeights r p) k
  let πk : ℝ := nbWeights r p k
  let Qnext : ℝ := discreteUpperTail (nbWeights r p) (k + 1)
  have hQ_eq : Qnext = 1 - F - πk := by
    have hcomp := @discreteLowerTail_add_discreteUpperTail (nbWeights r p)
      (fun j : ℕ ↦ (1 - p) * (r + (j : ℝ))) hinst (k + 1)
    have hsucc := discreteLowerTail_succ (nbWeights r p) k
    dsimp [Qnext, F, πk]
    linarith
  have htel := nb_telescoping_sum hr hp0 hp1 k
  have hF_eq : F = ∑ j ∈ Finset.range k, nbWeights r p j := discreteLowerTail_apply _ k
  have hsum_neg :
      r * (q * (r + (k : ℝ)) - (k : ℝ)) * F - (k : ℝ) * r * πk =
        r * p * ∑ j ∈ Finset.range k, ((j : ℝ) - (k : ℝ)) * nbWeights r p j := by
    have h1 : q * r * F - (k : ℝ) * πk =
        p * ∑ j ∈ Finset.range k, (j : ℝ) * nbWeights r p j := by
      rw [← hF_eq] at htel
      dsimp [q, πk]
      linarith
    have h2 :
        ∑ j ∈ Finset.range k, ((j : ℝ) - (k : ℝ)) * nbWeights r p j =
          (∑ j ∈ Finset.range k, (j : ℝ) * nbWeights r p j) - (k : ℝ) * F := by
      rw [hF_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h2]
    dsimp [q] at h1 ⊢
    linear_combination r * h1
  have hsum_le_zero :
      ∑ j ∈ Finset.range k, ((j : ℝ) - (k : ℝ)) * nbWeights r p j ≤
        -((k : ℝ) * p ^ r) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Finset.sum_range_succ']
    have hw0 : nbWeights r p 0 = p ^ r := by
      rw [nbWeights_apply,
        TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hr.le hp0 hp1.le]
    have hrest_le :
        ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) - (m.succ : ℝ)) *
          nbWeights r p (j + 1) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hneg : (((j + 1 : ℕ) : ℝ) - (m.succ : ℝ)) ≤ 0 := by
        exact_mod_cast (by omega : (j + 1 : ℤ) - (m.succ : ℤ) ≤ 0)
      exact mul_nonpos_of_nonpos_of_nonneg hneg
        (@IsBirthDeathDetailedBalance.pi_nonneg (nbWeights r p) _ hinst _)
    simp only [Nat.cast_zero, zero_sub, hw0]
    linarith
  have hmain_ineq :
      r * (q * (r + (k : ℝ)) - (k : ℝ)) * F - (k : ℝ) * r * πk ≤
        (k : ℝ) ^ 2 - (k : ℝ) * (r + (k : ℝ)) * p ^ r := by
    have h1 :
        r * p * ∑ j ∈ Finset.range k, ((j : ℝ) - (k : ℝ)) * nbWeights r p j ≤
          r * p * -((k : ℝ) * p ^ r) :=
      mul_le_mul_of_nonneg_left hsum_le_zero (mul_pos hr hp0).le
    have h2 : r * p * -((k : ℝ) * p ^ r) =
        -(r * (k : ℝ) * p ^ r) + r * q * (k : ℝ) * p ^ r := by
      dsimp [q]
      ring
    have h3 : r * q * (k : ℝ) * p ^ r ≤ (k : ℝ) ^ 2 - (k : ℝ) ^ 2 * p ^ r := by
      have hmul := mul_le_mul_of_nonneg_left hrqk_le hk_pos.le
      linarith
    linarith
  change F / (k : ℝ) + Qnext / (q * (r + (k : ℝ))) ≤ (1 - p ^ r) / (r * q)
  rw [hQ_eq]
  have hden1 : 0 < (k : ℝ) * (q * (r + (k : ℝ))) := mul_pos hk_pos (mul_pos hq_pos hrk_pos)
  have hden2 : 0 < r * q := mul_pos hr hq_pos
  rw [div_add_div _ _ hk_pos.ne' (mul_pos hq_pos hrk_pos).ne', div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Exact attainment of the negative binomial Brown--Xia increment bound `(1 - p ^ r) / (r * q)`
at `k = 0`. -/
theorem nb_increment_eq_at_zero {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol (nbWeights r p) A 1 -
          birthDeathSteinSetSol (nbWeights r p) A 0|) '' Set.univ) =
      (1 - p ^ r) / (r * (1 - p)) := by
  have hinst := nbBirthDeathDetailedBalance hr hp0 hp1
  have h0 : ∀ A : Set ℕ, birthDeathSteinSetSol (nbWeights r p) A 0 = 0 := fun A ↦ by
    rw [birthDeathSteinSetSol_apply, birthDeathSteinSol_zero]
  simp_rw [h0, sub_zero]
  rw [iSup_abs_birthDeathSteinSetSol_eq_envelope 1, birthDeathEnvelope_apply]
  have hF1 : discreteLowerTail (nbWeights r p) 1 = p ^ r := by
    rw [discreteLowerTail_apply, Finset.sum_range_one, nbWeights_apply,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hr.le hp0 hp1.le]
  have hQ1 : discreteUpperTail (nbWeights r p) 1 = 1 - p ^ r := by
    have hcomp := @discreteLowerTail_add_discreteUpperTail (nbWeights r p)
      (fun k : ℕ ↦ (1 - p) * (r + (k : ℝ))) hinst 1
    linarith
  have hw1 : nbWeights r p 1 = (1 - p) * r * p ^ r := by
    have hdb := @IsBirthDeathDetailedBalance.detailed_balance (nbWeights r p)
      (fun k : ℕ ↦ (1 - p) * (r + (k : ℝ))) hinst 0
    have hw0 : nbWeights r p 0 = p ^ r := by
      rw [nbWeights_apply,
        TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hr.le hp0 hp1.le]
    simp only [Nat.cast_zero, add_zero, zero_add, one_mul] at hdb
    rw [hw0] at hdb
    linarith
  rw [hF1, hQ1, hw1]
  have hpr_ne : p ^ r ≠ 0 := (Real.rpow_pos_of_pos hp0 r).ne'
  have hq_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- Uniform Brown--Xia negative binomial first-increment bound across all `A : Set ℕ` and
`k : ℕ`:
`|g_A (k + 1) - g_A k| ≤ (1 - p ^ r) / (r * (1 - p))`. -/
theorem nb_uniform_increment_le {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set ℕ) (k : ℕ) :
    |birthDeathSteinSetSol (nbWeights r p) A (k + 1) -
        birthDeathSteinSetSol (nbWeights r p) A k| ≤
      (1 - p ^ r) / (r * (1 - p)) := by
  have hinst := nbBirthDeathDetailedBalance hr hp0 hp1
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hbdd : BddAbove ((fun B : Set ℕ ↦
        |birthDeathSteinSetSol (nbWeights r p) B 1 -
          birthDeathSteinSetSol (nbWeights r p) B 0|) '' Set.univ) := by
      refine ⟨birthDeathEnvelope (nbWeights r p) 1, ?_⟩
      rintro _ ⟨B, -, rfl⟩
      dsimp only
      simp only [birthDeathSteinSetSol_apply, birthDeathSteinSol_zero, sub_zero]
      exact abs_birthDeathSteinSol_le_envelope (b := fun j : ℕ ↦ (1 - p) * (r + (j : ℝ)))
        (fun j ↦ by by_cases hj : j ∈ B <;> simp [hj]) 1
    exact (le_csSup hbdd ⟨A, Set.mem_univ _, rfl⟩).trans
      (nb_increment_eq_at_zero hr hp0 hp1).le
  · obtain ⟨heq, hle⟩ := nb_increment_eq_and_le hr hp0 hp1 hk1
    have hbdd : BddAbove ((fun B : Set ℕ ↦
        |birthDeathSteinSetSol (nbWeights r p) B (k + 1) -
          birthDeathSteinSetSol (nbWeights r p) B k|) '' Set.univ) := by
      have hμ : nbWeights r p (k + 1) ≠ 0 := by
        rw [nbWeights_apply,
          TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1.le]
        exact ((TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr.le hp0 hp1.le
          (k + 1)).mpr (Or.inr ⟨hr, hp1⟩)).ne'
      have hdiff : ∀ j : ℕ, nbWeights r p (j + 1) ≠ 0 →
          (1 - p) * (r + ((j + 1 : ℕ) : ℝ)) - (1 - p) * (r + (j : ℝ)) ≤ 1 := by
        intro j _
        have hval : (1 - p) * (r + ((j + 1 : ℕ) : ℝ)) - (1 - p) * (r + (j : ℝ)) = 1 - p := by
          push_cast
          ring
        rw [hval]
        linarith
      obtain ⟨hlow, hupp⟩ := brownXia_of_birth_diff_le_one
        (b := fun j : ℕ ↦ (1 - p) * (r + (j : ℝ))) hdiff hk1 hμ
      refine ⟨discreteLowerTail (nbWeights r p) k / (k : ℝ) +
        discreteUpperTail (nbWeights r p) (k + 1) / ((1 - p) * (r + (k : ℝ))), ?_⟩
      rintro _ ⟨B, -, rfl⟩
      exact abs_birthDeathSteinSol_succ_sub_le (b := fun j : ℕ ↦ (1 - p) * (r + (j : ℝ)))
        hk1 hμ hlow hupp (fun j ↦ by by_cases hj : j ∈ B <;> simp [hj])
    exact (le_csSup hbdd ⟨A, Set.mem_univ _, rfl⟩).trans (heq ▸ hle)

/-- Global negative binomial increment supremum (`rem:three-increments`):
`sSup_A sSup_k |g_A (k + 1) - g_A k| = (1 - p ^ r) / (r * (1 - p))`. -/
theorem nb_increment_sup_eq {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    sSup (Set.range fun A : Set ℕ ↦ sSup (Set.range fun k : ℕ ↦
        |birthDeathSteinSetSol (nbWeights r p) A (k + 1) -
          birthDeathSteinSetSol (nbWeights r p) A k|)) =
      (1 - p ^ r) / (r * (1 - p)) := by
  have hle : ∀ A : Set ℕ, sSup (Set.range fun k : ℕ ↦
      |birthDeathSteinSetSol (nbWeights r p) A (k + 1) -
        birthDeathSteinSetSol (nbWeights r p) A k|) ≤ (1 - p ^ r) / (r * (1 - p)) := by
    intro A
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    exact nb_uniform_increment_le hr hp0 hp1 A k
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨A, rfl⟩
    exact hle A
  · rw [← nb_increment_eq_at_zero hr hp0 hp1]
    refine csSup_le ⟨_, ⟨∅, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨A, -, rfl⟩
    have hbdd_k : BddAbove (Set.range fun k : ℕ ↦
        |birthDeathSteinSetSol (nbWeights r p) A (k + 1) -
          birthDeathSteinSetSol (nbWeights r p) A k|) :=
      ⟨(1 - p ^ r) / (r * (1 - p)),
        by rintro _ ⟨k, rfl⟩; exact nb_uniform_increment_le hr hp0 hp1 A k⟩
    have hbdd_A : BddAbove (Set.range fun B : Set ℕ ↦ sSup (Set.range fun k : ℕ ↦
        |birthDeathSteinSetSol (nbWeights r p) B (k + 1) -
          birthDeathSteinSetSol (nbWeights r p) B k|)) :=
      ⟨(1 - p ^ r) / (r * (1 - p)), by rintro _ ⟨B, rfl⟩; exact hle B⟩
    exact (le_csSup hbdd_k ⟨0, rfl⟩).trans (le_csSup hbdd_A ⟨A, rfl⟩)

end NegativeBinomialCase

end Papers.arxiv_2609_25380

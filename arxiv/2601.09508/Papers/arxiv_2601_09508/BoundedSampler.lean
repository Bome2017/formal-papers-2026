module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2601_09508.ThinnedProposal
public import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Bounded Counting-Sequence Thinned Sampler (Proposition 7) and Size-Rejection Schemes

This module instantiates the unified thinned Poisson proposal framework of `ThinnedProposal.lean`
to formalize:
1. **Section 3, Proposition 7 & Algorithm 1** (, ,
   `main.tex`, lines 211–240) of Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets*
   (`arXiv:2601.09508v3`): for bounded counting sequences `a_n ≤ aBar`, using size proposal
   `Geom(1 - z)`, upper Poisson rate `aBar / (1 - z)`, and acceptance
   `(a_n / aBar) * (ln (1 + z ^ n) / z ^ n)` produces an exact Boltzmann sampler for `PSet(A)`.
2. **Section 4, Rejection Schemes** (`main.tex`, lines 244–249): exact size-`n` rejection
   (`exactRejectionMeasure`, conditional uniformity over `{γ : Finset A | N(γ) = n}`) and
   approximate `[(1 - ε) n, (1 + ε) n]` rejection (`approxRejectionMeasure`).

## Main declarations

* `Papers.arxiv_2601_09508.geomParam`,
  `Papers.arxiv_2601_09508.boundedAlgoLambdaBar`,
  `Papers.arxiv_2601_09508.boundedAlgoAcceptProb`,
  `Papers.arxiv_2601_09508.boundedAlgo_clock_prob_eq_geom`,
  `Papers.arxiv_2601_09508.boundedAlgoIterPMF`,
  `Papers.arxiv_2601_09508.boundedAlgoSampler`,
  `Papers.arxiv_2601_09508.hasLaw_acceptedCount_boundedAlgoSampler`,
  `Papers.arxiv_2601_09508.prob_thinnedOutputFinset_boundedAlgoSampler`.
* `Papers.arxiv_2601_09508.exactRejectionMeasure`,
  `Papers.arxiv_2601_09508.approxRejectionMeasure`,
  `Papers.arxiv_2601_09508.exactRejectionMeasure_eq_of_powersetSize_eq`.

## Source correspondence

* Section 3, Proposition 7 & Algorithm 1 (, ,
  `main.tex`, lines 211–240) ↔ `boundedAlgoLambdaBar`, `boundedAlgoAcceptProb`,
  `boundedAlgo_clock_prob_eq_geom`, `boundedAlgoSampler`,
  `prob_thinnedOutputFinset_boundedAlgoSampler`.
* Section 4, rejection schemes (`main.tex`, lines 244–249) ↔ `exactRejectionMeasure`,
  `approxRejectionMeasure`, `exactRejectionMeasure_eq_of_powersetSize_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2601_09508

/-- Nonnegativity of the generic thinned acceptance ratio `(a_n / B) * (ln (1 + z ^ n) / z ^ n)`
for `0 ≤ B` and `0 ≤ z`. -/
theorem acceptRatio_nonneg {A : Type*} (N : A → ℕ) {B z : ℝ} (hB : 0 ≤ B) (hz0 : 0 ≤ z)
    (n : ℕ) :
    0 ≤ ((combCountingSeq N n : ℝ) / B) * (Real.log (1 + z ^ n) / z ^ n) :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) hB)
    (log_one_add_div_self_mem_Icc (pow_nonneg hz0 n)).1

/-- Upper bound `≤ 1` on the generic thinned acceptance ratio `(a_n / B) * (ln (1 + z ^ n) / z ^ n)`
when `0 ≤ B`, `0 ≤ z`, and `a_n ≤ B`. -/
theorem acceptRatio_le_one {A : Type*} (N : A → ℕ) {B z : ℝ} (hB : 0 ≤ B) (hz0 : 0 ≤ z)
    {n : ℕ} (hbound : (combCountingSeq N n : ℝ) ≤ B) :
    ((combCountingSeq N n : ℝ) / B) * (Real.log (1 + z ^ n) / z ^ n) ≤ 1 := by
  have h1 : (combCountingSeq N n : ℝ) / B ≤ 1 := by
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · simp
    · exact (div_le_one hB_pos).mpr hbound
  have hlog := log_one_add_div_self_mem_Icc (pow_nonneg hz0 n)
  nlinarith [hlog.1, hlog.2]

/-! ### Section 3, Proposition 7 & Algorithm 1: Bounded counting sequence `a_n ≤ aBar` -/

section BoundedCountingSeq

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- The geometric success parameter `1 - z ∈ [0, 1]` obtained by projecting `1 - z` onto
`unitInterval`. -/
def geomParam (z : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (1 - z)

theorem geomParam_def (z : ℝ) : geomParam z = Set.projIcc (0 : ℝ) 1 zero_le_one (1 - z) := (rfl)

@[simp]
theorem geomParam_coe {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((geomParam z : unitInterval) : ℝ) = 1 - z := by
  rw [geomParam_def, Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- For `z < 1`, the geometric success parameter `geomParam z` is nonzero. -/
theorem geomParam_ne_zero {z : ℝ} (hz1 : z < 1) : geomParam z ≠ 0 := by
  intro h0
  have hval : ((geomParam z : unitInterval) : ℝ) = 0 := congrArg Subtype.val h0
  rw [geomParam_def, Set.coe_projIcc] at hval
  have hpos : 0 < min 1 (1 - z) := lt_min zero_lt_one (by linarith)
  have hmax : 0 < max 0 (min 1 (1 - z)) := lt_max_of_lt_right hpos
  linarith

@[simp]
theorem geometricMeasure_geomParam_real_singleton {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    (geometricMeasure (geomParam z)).real {n} = z ^ n * (1 - z) := by
  rw [geometricMeasure_real_singleton (geomParam_ne_zero hz1), geomParam_coe hz0 hz1.le]
  ring

/-- The upper Poisson parameter `λ_bar = aBar / (1 - z)` for bounded counting sequences
`a_n ≤ aBar`. -/
def boundedAlgoLambdaBar (aBar : ℝ≥0) (z : ℝ) : ℝ≥0 := ((aBar : ℝ) / (1 - z)).toNNReal

theorem boundedAlgoLambdaBar_def (aBar : ℝ≥0) (z : ℝ) :
    boundedAlgoLambdaBar aBar z = ((aBar : ℝ) / (1 - z)).toNNReal := (rfl)

@[simp]
theorem boundedAlgoLambdaBar_coe (aBar : ℝ≥0) {z : ℝ} (hz1 : z < 1) :
    (boundedAlgoLambdaBar aBar z : ℝ) = (aBar : ℝ) / (1 - z) :=
  Real.coe_toNNReal _ (div_nonneg aBar.coe_nonneg (by linarith))

/-- The Bernoulli acceptance probability `(a_n / aBar) * (ln (1 + z ^ n) / z ^ n)` at size `n`
for bounded counting sequences `a_n ≤ aBar`. -/
def boundedAlgoAcceptProb (N : A → ℕ) (aBar : ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  ((combCountingSeq N n : ℝ) / aBar) * (Real.log (1 + z ^ n) / z ^ n)

theorem boundedAlgoAcceptProb_def (N : A → ℕ) (aBar : ℝ) (z : ℝ) (n : ℕ) :
    boundedAlgoAcceptProb N aBar z n =
      ((combCountingSeq N n : ℝ) / aBar) * (Real.log (1 + z ^ n) / z ^ n) := (rfl)

/-- For `0 ≤ aBar` and `0 ≤ z`, `boundedAlgoAcceptProb N aBar z n ≥ 0`. -/
theorem boundedAlgoAcceptProb_nonneg (N : A → ℕ) {aBar z : ℝ} (ha : 0 ≤ aBar) (hz0 : 0 ≤ z)
    (n : ℕ) : 0 ≤ boundedAlgoAcceptProb N aBar z n := acceptRatio_nonneg N ha hz0 n

/-- For `0 ≤ aBar`, `0 ≤ z`, and `(combCountingSeq N n : ℝ) ≤ aBar`,
`boundedAlgoAcceptProb N aBar z n ≤ 1`. -/
theorem boundedAlgoAcceptProb_le_one (N : A → ℕ) {aBar z : ℝ} (ha : 0 ≤ aBar) (hz0 : 0 ≤ z)
    {n : ℕ} (hbound : (combCountingSeq N n : ℝ) ≤ aBar) :
    boundedAlgoAcceptProb N aBar z n ≤ 1 := acceptRatio_le_one N ha hz0 hbound

/-- Normalizing the faster exponential clock rates `aBar * z ^ n` across `n : ℕ` yields the
geometric probability mass `z ^ n * (1 - z)`. -/
theorem boundedAlgo_clock_prob_eq_geom {aBar z : ℝ} (ha : aBar ≠ 0) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (n : ℕ) : (aBar * z ^ n) / (∑' k : ℕ, aBar * z ^ k) = z ^ n * (1 - z) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hz0 hz1]
  have h1z : 1 - z ≠ 0 := by linarith
  field_simp

/-- Under `(combCountingSeq N n : ℝ) ≤ aBar` and `0 ≤ z < 1`, `∑' ℓ, Real.log (1 + z ^ N ℓ)` is
summable. -/
theorem summable_log_powerset_of_counting_le_const (N : A → ℕ) {aBar z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) :=
  (summable_and_powersetLogGenFun_le_of_hasSum_bound N hfin hbound hz0
    ((hasSum_geometric_of_lt_one hz0 hz1).mul_left aBar)).1

/-- Under `(combCountingSeq N n : ℝ) ≤ aBar` and `0 ≤ z < 1`,
`powersetLogGenFun N z ≤ boundedAlgoLambdaBar aBar z`. -/
theorem powersetLogGenFun_le_boundedAlgoLambdaBar (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    powersetLogGenFun N z ≤ (boundedAlgoLambdaBar aBar z : ℝ) := by
  rw [boundedAlgoLambdaBar_coe aBar hz1, div_eq_mul_inv]
  exact (summable_and_powersetLogGenFun_le_of_hasSum_bound N hfin hbound hz0
    ((hasSum_geometric_of_lt_one hz0 hz1).mul_left (aBar : ℝ))).2

/-- Single-iteration proposal distribution on `Option A` for the bounded counting-sequence
sampler. -/
def boundedAlgoIterPMF (N : A → ℕ) (aBar : ℝ≥0) (z : ℝ) : Option A → ℝ :=
  thinnedIterPMF N (geometricMeasure (geomParam z)) (boundedAlgoAcceptProb N aBar z)

theorem boundedAlgoIterPMF_def (N : A → ℕ) (aBar : ℝ≥0) (z : ℝ) :
    boundedAlgoIterPMF N aBar z =
      thinnedIterPMF N (geometricMeasure (geomParam z)) (boundedAlgoAcceptProb N aBar z) := (rfl)

/-- Thinning rate balance identity
`(boundedAlgoLambdaBar aBar z : ℝ) * g (some ℓ) = ln (1 + z ^ N ℓ)` for bounded counting
sequences. -/
theorem boundedAlgo_rate_mul_iterPMF_some (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar)
    (hz0 : 0 < z) (hz1 : z < 1) (ℓ : A) :
    (boundedAlgoLambdaBar aBar z : ℝ) * boundedAlgoIterPMF N aBar z (some ℓ) =
      Real.log (1 + z ^ N ℓ) := by
  have han_pos : 0 < (combCountingSeq N (N ℓ) : ℝ) :=
    Nat.cast_pos.mpr (combCountingSeq_pos_of_finite N hfin ℓ)
  have haBar_ne : (aBar : ℝ) ≠ 0 := (lt_of_lt_of_le han_pos (hbound (N ℓ))).ne'
  have han_ne : (combCountingSeq N (N ℓ) : ℝ) ≠ 0 := han_pos.ne'
  have h1z_ne : 1 - z ≠ 0 := by linarith
  have hzn_ne : z ^ N ℓ ≠ 0 := (pow_pos hz0 (N ℓ)).ne'
  rw [boundedAlgoIterPMF_def, thinnedIterPMF_some, boundedAlgoLambdaBar_coe aBar hz1,
    geometricMeasure_geomParam_real_singleton hz0.le hz1, boundedAlgoAcceptProb_def]
  field_simp

/-- Single-iteration probability `ln (1 + z ^ N ℓ) / λ_bar` of selecting `ℓ : A`, depending only on
`N ℓ` and hence uniform on each level set `𝒜_n`. -/
theorem boundedAlgoIterPMF_some (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar)
    (hz0 : 0 < z) (hz1 : z < 1) (ℓ : A) :
    boundedAlgoIterPMF N aBar z (some ℓ) =
      Real.log (1 + z ^ N ℓ) / (boundedAlgoLambdaBar aBar z : ℝ) := by
  have han_pos : 0 < (combCountingSeq N (N ℓ) : ℝ) :=
    Nat.cast_pos.mpr (combCountingSeq_pos_of_finite N hfin ℓ)
  have hlam_ne : (boundedAlgoLambdaBar aBar z : ℝ) ≠ 0 := by
    rw [boundedAlgoLambdaBar_coe aBar hz1]
    exact div_ne_zero (lt_of_lt_of_le han_pos (hbound (N ℓ))).ne' (by linarith)
  rw [← boundedAlgo_rate_mul_iterPMF_some N aBar hfin hbound hz0 hz1 ℓ,
    mul_div_cancel_left₀ _ hlam_ne]

/-- Under `a_n ≤ aBar` and `0 < z < 1`, any occupancy realization of the bounded thinned proposal
with `M ~ Poiss(aBar / (1 - z))` outputs `γ : Finset A` with Boltzmann probability
`powersetBoltzmannPMF N z γ`. -/
theorem IsOccupancyModel.prob_thinnedOutputFinset_boundedAlgo {M : Ω → ℕ}
    {Y : ℕ → Ω → Option A} {P : Measure Ω} (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar) (hz0 : 0 < z) (hz1 : z < 1)
    (h : IsOccupancyModel M Y (boundedAlgoIterPMF N aBar z) P)
    (hM : HasLaw M (poissonMeasure (boundedAlgoLambdaBar aBar z)) P) (γ : Finset A) :
    P.real {ω | thinnedOutputFinset M Y ω = γ} = powersetBoltzmannPMF N z γ :=
  h.prob_thinnedOutputFinset_eq_powersetBoltzmannPMF N hz0.le hM
    (boundedAlgo_rate_mul_iterPMF_some N aBar hfin hbound hz0 hz1) γ

/-- Canonical probability measure on `OccupancySpace (Option A)` realizing the oracle-free thinned
Boltzmann sampler for bounded counting sequences `a_n ≤ aBar`. -/
def boundedAlgoSampler (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar) (hz0 : 0 ≤ z) :
    Measure (OccupancySpace (Option A)) :=
  thinnedSamplerMeasure N (geometricMeasure (geomParam z))
    (boundedAlgoLambdaBar aBar z) (boundedAlgoAcceptProb N aBar z) hfin
    (boundedAlgoAcceptProb_nonneg N aBar.coe_nonneg hz0)
    (fun n ↦ boundedAlgoAcceptProb_le_one N aBar.coe_nonneg hz0 (hbound n))

theorem boundedAlgoSampler_def (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar) (hz0 : 0 ≤ z) :
    boundedAlgoSampler N aBar hfin hbound hz0 =
      thinnedSamplerMeasure N (geometricMeasure (geomParam z))
        (boundedAlgoLambdaBar aBar z) (boundedAlgoAcceptProb N aBar z) hfin
        (boundedAlgoAcceptProb_nonneg N aBar.coe_nonneg hz0)
        (fun n ↦ boundedAlgoAcceptProb_le_one N aBar.coe_nonneg hz0 (hbound n)) := (rfl)

/-- `boundedAlgoSampler` is a probability measure on `OccupancySpace (Option A)`. -/
instance isProbabilityMeasure_boundedAlgoSampler (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar) (hz0 : 0 ≤ z) :
    IsProbabilityMeasure (boundedAlgoSampler N aBar hfin hbound hz0) := by
  rw [boundedAlgoSampler_def]; infer_instance

/-- Under `boundedAlgoSampler`, the number of accepted loop iterations follows
`poissonMeasure (powersetLogGenFun N z).toNNReal`. -/
theorem hasLaw_acceptedCount_boundedAlgoSampler (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar) (hz0 : 0 < z) (hz1 : z < 1) :
    HasLaw (thinnedAcceptedCount Prod.fst (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val))
      (poissonMeasure (powersetLogGenFun N z).toNNReal)
      (boundedAlgoSampler N aBar hfin hbound hz0.le) :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _)
    |>.hasLaw_thinnedAcceptedCount_powersetLogGenFun N
      (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _)
      (boundedAlgo_rate_mul_iterPMF_some N aBar hfin hbound hz0 hz1)

/-- Under `a_n ≤ aBar` and `0 < z < 1`, `boundedAlgoSampler` outputs each `γ : Finset A` with exact
Boltzmann probability `powersetBoltzmannPMF N z γ`. -/
theorem prob_thinnedOutputFinset_boundedAlgoSampler (N : A → ℕ) (aBar : ℝ≥0) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ aBar)
    (hz0 : 0 < z) (hz1 : z < 1) (γ : Finset A) :
    (boundedAlgoSampler N aBar hfin hbound hz0.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF N z γ :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _)
    |>.prob_thinnedOutputFinset_boundedAlgo N aBar hfin hbound hz0 hz1
      (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _) γ

end BoundedCountingSeq

/-! ### Section 4: Exact and approximate size-rejection schemes -/

section RejectionSchemes

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- Conditional probability measure obtained by conditioning a sampler `P` with output
`Γ : Ω → Finset A` on producing an element of exact size `powersetSize N (Γ ω) = n`. -/
def exactRejectionMeasure (P : Measure Ω) (N : A → ℕ) (Γ : Ω → Finset A) (n : ℕ) : Measure Ω :=
  P[|{ω | powersetSize N (Γ ω) = n}]

theorem exactRejectionMeasure_def (P : Measure Ω) (N : A → ℕ) (Γ : Ω → Finset A) (n : ℕ) :
    exactRejectionMeasure P N Γ n = P[|{ω | powersetSize N (Γ ω) = n}] := (rfl)

/-- Conditional probability measure obtained by conditioning a sampler `P` with output
`Γ : Ω → Finset A` on producing an element whose size lies in `[(1 - ε) * n, (1 + ε) * n]`. -/
def approxRejectionMeasure (P : Measure Ω) (N : A → ℕ) (Γ : Ω → Finset A) (ε : ℝ) (n : ℕ) :
    Measure Ω :=
  P[|{ω | (powersetSize N (Γ ω) : ℝ) ∈ Set.Icc ((1 - ε) * (n : ℝ)) ((1 + ε) * (n : ℝ))}]

theorem approxRejectionMeasure_def (P : Measure Ω) (N : A → ℕ) (Γ : Ω → Finset A) (ε : ℝ)
    (n : ℕ) :
    approxRejectionMeasure P N Γ ε n =
      P[|{ω | (powersetSize N (Γ ω) : ℝ) ∈ Set.Icc ((1 - ε) * (n : ℝ)) ((1 + ε) * (n : ℝ))}] :=
  (rfl)

/-- Exact size-`n` rejection sampling on any powerset Boltzmann sampler assigns equal conditional
probability to all finite subsets `γ₁, γ₂ : Finset A` of size `n`. -/
theorem exactRejectionMeasure_eq_of_powersetSize_eq {P : Measure Ω} [IsFiniteMeasure P]
    {N : A → ℕ} {Γ : Ω → Finset A} {z : ℝ} {n : ℕ} {γ₁ γ₂ : Finset A}
    (hmeas₁ : MeasurableSet {ω | Γ ω = γ₁}) (hmeas₂ : MeasurableSet {ω | Γ ω = γ₂})
    (hB : ∀ γ : Finset A, P.real {ω | Γ ω = γ} = powersetBoltzmannPMF N z γ)
    (h₁ : powersetSize N γ₁ = n) (h₂ : powersetSize N γ₂ = n) :
    (exactRejectionMeasure P N Γ n).real {ω | Γ ω = γ₁} =
      (exactRejectionMeasure P N Γ n).real {ω | Γ ω = γ₂} := by
  have hint₁ : {ω | powersetSize N (Γ ω) = n} ∩ {ω | Γ ω = γ₁} = {ω | Γ ω = γ₁} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro h; rw [h, h₁]
  have hint₂ : {ω | powersetSize N (Γ ω) = n} ∩ {ω | Γ ω = γ₂} = {ω | Γ ω = γ₂} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro h; rw [h, h₂]
  have hprob_eq : P {ω | Γ ω = γ₁} = P {ω | Γ ω = γ₂} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | Γ ω = γ₁}),
      ← ENNReal.ofReal_toReal (measure_ne_top P {ω | Γ ω = γ₂}),
      ← measureReal_def, ← measureReal_def, hB γ₁, hB γ₂,
      powersetBoltzmannPMF_def, powersetBoltzmannPMF_def, h₁, h₂]
  rw [exactRejectionMeasure_def, measureReal_def, measureReal_def,
    cond_apply' hmeas₁, cond_apply' hmeas₂, hint₁, hint₂, hprob_eq]

end RejectionSchemes

end Papers.arxiv_2601_09508

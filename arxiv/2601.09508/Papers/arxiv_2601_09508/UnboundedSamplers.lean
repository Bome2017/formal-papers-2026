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

public import Papers.arxiv_2601_09508.BoundedSampler
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

/-!
# Unbounded Counting-Sequence Thinned Samplers (Section 5)

This module formalizes Section 5 of Jean C. Peyen, *Oracle-free
Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`):
1. **Exponential growth (`a_n ≤ b * c ^ n`, `main.tex`, lines 402–415)**: `Geom(1 - c * z)`,
   rate `b / (1 - c * z)`, acceptance `(a_n / (b * c ^ n)) * (ln (1 + z ^ n) / z ^ n)`, and
   `List Bool` (`a_n = 2 ^ n`).
2. **Linear growth and pointing (`a_n ≤ b * n`, `main.tex`, lines 417–438)**: `Geom_•(1 - z)` with
   `p_n = n * z ^ (n - 1) * (1 - z) ^ 2` (bridged to `negativeBinomialMeasure 2 (1 - z)` shifted
   by `+ 1` and `Z = X + Y + 1` for independent `X, Y ~ Geom(1 - z)`), rate `b * z / (1 - z) ^ 2`,
   and acceptance `(a_n / (b * n)) * (ln (1 + z ^ n) / z ^ n)`.
3. **Pointed powersets `PSet(ℕ_•)` (Example 10, , `main.tex`,
   lines 441–459)**: instantiation (`b = 1`) on `Σ m : ℕ, Fin m` (`a_n = n`).
4. **Generic dominating sequence (`main.tex`, lines 461–484)**: for
   `λ_n = a_n * ln (1 + z ^ n) ≤ λ̄_n` with `HasSum λ̄_n λ̄` (`0 < λ̄`), proposal `λ̄_n / λ̄`, rate
   `λ̄`, and acceptance `λ_n / λ̄_n`.

## Main declarations

* Exponential: `expAlgoLambdaBar`, `expAlgoAcceptProb`, `powersetLogGenFun_le_expAlgoLambdaBar`,
  `expAlgoSampler`, `hasLaw_acceptedCount_expAlgoSampler`,
  `prob_thinnedOutputFinset_expAlgoSampler`, `combCountingSeq_boolList_eq_two_pow`,
  `prob_thinnedOutputFinset_boolList`.
* Linear & pointing: `geomPointedWeight`, `geomPointedMeasure`,
  `geomPointedMeasure_eq_map_negativeBinomialMeasure`, `geomPointedMeasure_eq_map_add_geom`,
  `hasLaw_add_add_one_geomPointedMeasure`, `linearAlgoLambdaBar`, `linearAlgoAcceptProb`,
  `powersetLogGenFun_le_linearAlgoLambdaBar`, `linearAlgoSampler`,
  `hasLaw_acceptedCount_linearAlgoSampler`, `prob_thinnedOutputFinset_linearAlgoSampler`,
  `combCountingSeq_pointedNat_eq_self`, `prob_thinnedOutputFinset_pointedNat`.
* Dominating sequence: `domSeqProposalWeight`, `domSeqProposalMeasure`, `domSeqAcceptProb`,
  `summable_log_powerset_of_domSeq`, `powersetLogGenFun_le_of_domSeq`, `domSeqIterPMF`,
  `domSeqSampler`, `hasLaw_acceptedCount_domSeqSampler`, `prob_thinnedOutputFinset_domSeqSampler`.

## Source correspondence

* Exponential bound (, `main.tex`, lines 402–415) ↔ `expAlgoLambdaBar`,
  `expAlgoAcceptProb`, `powersetLogGenFun_le_expAlgoLambdaBar`, `expAlgoSampler`,
  `prob_thinnedOutputFinset_expAlgoSampler`, `prob_thinnedOutputFinset_boolList`.
* Linear bound & pointing (`main.tex`, lines 417–438) ↔ `geomPointedMeasure`,
  `geomPointedMeasure_eq_map_negativeBinomialMeasure`, `geomPointedMeasure_eq_map_add_geom`,
  `hasLaw_add_add_one_geomPointedMeasure`, `linearAlgoLambdaBar`, `linearAlgoAcceptProb`,
  `powersetLogGenFun_le_linearAlgoLambdaBar`, `linearAlgoSampler`,
  `prob_thinnedOutputFinset_linearAlgoSampler`.
* Example 10 (, `main.tex`, lines 441–459) ↔
  `finite_combLevelSet_pointedNat`, `combCountingSeq_pointedNat_eq_self`,
  `prob_thinnedOutputFinset_pointedNat`.
* Generic dominating sequence (`main.tex`, lines 461–484) ↔ `domSeqProposalWeight`,
  `domSeqProposalMeasure`, `domSeqAcceptProb`, `summable_log_powerset_of_domSeq`,
  `powersetLogGenFun_le_of_domSeq`, `domSeqIterPMF`, `domSeq_rate_mul_iterPMF_some`,
  `IsOccupancyModel.prob_thinnedOutputFinset_domSeq`, `domSeqSampler`,
  `hasLaw_acceptedCount_domSeqSampler`, `prob_thinnedOutputFinset_domSeqSampler`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2601_09508

/-! ### Section 5: Exponential growth bound `a_n ≤ b * c ^ n` -/

section ExponentialCountingSeq

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- The upper Poisson parameter `λ_bar = b / (1 - c * z)` for exponentially bounded counting
sequences `a_n ≤ b * c ^ n`. -/
def expAlgoLambdaBar (b c z : ℝ) : ℝ≥0 := (b / (1 - c * z)).toNNReal
theorem expAlgoLambdaBar_def (b c z : ℝ) :
    expAlgoLambdaBar b c z = (b / (1 - c * z)).toNNReal := (rfl)

@[simp]
theorem expAlgoLambdaBar_coe {b c z : ℝ} (hb : 0 ≤ b) (hcz : c * z < 1) :
    (expAlgoLambdaBar b c z : ℝ) = b / (1 - c * z) :=
  Real.coe_toNNReal _ (div_nonneg hb (by linarith))

/-- The Bernoulli acceptance probability `(a_n / (b * c ^ n)) * (ln (1 + z ^ n) / z ^ n)` at size
`n` for exponentially bounded counting sequences `a_n ≤ b * c ^ n`. -/
def expAlgoAcceptProb (N : A → ℕ) (b c z : ℝ) (n : ℕ) : ℝ :=
  ((combCountingSeq N n : ℝ) / (b * c ^ n)) * (Real.log (1 + z ^ n) / z ^ n)
theorem expAlgoAcceptProb_def (N : A → ℕ) (b c z : ℝ) (n : ℕ) :
    expAlgoAcceptProb N b c z n =
      ((combCountingSeq N n : ℝ) / (b * c ^ n)) * (Real.log (1 + z ^ n) / z ^ n) := (rfl)

/-- For `0 ≤ b`, `0 ≤ c`, and `0 ≤ z`, `expAlgoAcceptProb N b c z n ≥ 0`. -/
theorem expAlgoAcceptProb_nonneg (N : A → ℕ) {b c z : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hz0 : 0 ≤ z)
    (n : ℕ) : 0 ≤ expAlgoAcceptProb N b c z n :=
  acceptRatio_nonneg N (mul_nonneg hb (pow_nonneg hc n)) hz0 n

/-- For `0 ≤ b`, `0 ≤ c`, `0 ≤ z`, and `(combCountingSeq N n : ℝ) ≤ b * c ^ n`,
`expAlgoAcceptProb N b c z n ≤ 1`. -/
theorem expAlgoAcceptProb_le_one (N : A → ℕ) {b c z : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hz0 : 0 ≤ z)
    {n : ℕ} (hbound : (combCountingSeq N n : ℝ) ≤ b * c ^ n) :
    expAlgoAcceptProb N b c z n ≤ 1 :=
  acceptRatio_le_one N (mul_nonneg hb (pow_nonneg hc n)) hz0 hbound

private lemma hasSum_exp_bound {b c z : ℝ} (hc : 0 ≤ c) (hz0 : 0 ≤ z) (hcz : c * z < 1) :
    HasSum (fun n : ℕ ↦ (b * c ^ n) * z ^ n) (b / (1 - c * z)) := by
  have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg hc hz0) hcz).mul_left b
  rw [← div_eq_mul_inv] at hgeom
  convert hgeom using 1; funext n; rw [mul_pow, mul_assoc]

/-- Under `(combCountingSeq N n : ℝ) ≤ b * c ^ n` with `0 ≤ c`, `0 ≤ z`, and `c * z < 1`,
`∑' ℓ : A, Real.log (1 + z ^ N ℓ)` is summable. -/
theorem summable_log_powerset_of_counting_le_exp (N : A → ℕ) {b c z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n)
    (hc : 0 ≤ c) (hz0 : 0 ≤ z) (hcz : c * z < 1) :
    Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) :=
  (summable_and_powersetLogGenFun_le_of_hasSum_bound N hfin hbound hz0
    (hasSum_exp_bound hc hz0 hcz)).1

/-- Under `(combCountingSeq N n : ℝ) ≤ b * c ^ n` with `0 ≤ c`, `0 ≤ z`, and `c * z < 1`,
`powersetLogGenFun N z ≤ (expAlgoLambdaBar b c z : ℝ)`. -/
theorem powersetLogGenFun_le_expAlgoLambdaBar (N : A → ℕ) {b c z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n)
    (hc : 0 ≤ c) (hz0 : 0 ≤ z) (hcz : c * z < 1) :
    powersetLogGenFun N z ≤ (expAlgoLambdaBar b c z : ℝ) := by
  have hb : 0 ≤ b := by simpa using le_trans (Nat.cast_nonneg _) (hbound 0)
  rw [expAlgoLambdaBar_coe hb hcz]
  exact (summable_and_powersetLogGenFun_le_of_hasSum_bound N hfin hbound hz0
    (hasSum_exp_bound hc hz0 hcz)).2

/-- Single-iteration proposal distribution on `Option A` for exponentially bounded counting
sequences. -/
def expAlgoIterPMF (N : A → ℕ) (b c z : ℝ) : Option A → ℝ :=
  thinnedIterPMF N (geometricMeasure (geomParam (c * z))) (expAlgoAcceptProb N b c z)
theorem expAlgoIterPMF_def (N : A → ℕ) (b c z : ℝ) :
    expAlgoIterPMF N b c z =
      thinnedIterPMF N (geometricMeasure (geomParam (c * z))) (expAlgoAcceptProb N b c z) := (rfl)

/-- Thinning rate balance identity
`(expAlgoLambdaBar b c z : ℝ) * g (some ℓ) = ln (1 + z ^ N ℓ)` for exponentially bounded counting
sequences. -/
theorem expAlgo_rate_mul_iterPMF_some (N : A → ℕ) {b c z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n)
    (hc : 0 ≤ c) (hz0 : 0 < z) (hcz : c * z < 1) (ℓ : A) :
    (expAlgoLambdaBar b c z : ℝ) * expAlgoIterPMF N b c z (some ℓ) = Real.log (1 + z ^ N ℓ) := by
  have hb : 0 ≤ b := by simpa using le_trans (Nat.cast_nonneg _) (hbound 0)
  have han_pos : 0 < (combCountingSeq N (N ℓ) : ℝ) :=
    Nat.cast_pos.mpr (combCountingSeq_pos_of_finite N hfin ℓ)
  have hbc_pos : 0 < b * c ^ N ℓ := lt_of_lt_of_le han_pos (hbound (N ℓ))
  rw [expAlgoIterPMF_def, thinnedIterPMF_some, expAlgoLambdaBar_coe hb hcz,
    geometricMeasure_geomParam_real_singleton (mul_nonneg hc hz0.le) hcz,
    expAlgoAcceptProb_def, mul_pow]
  field_simp [han_pos.ne', left_ne_zero_of_mul hbc_pos.ne', right_ne_zero_of_mul hbc_pos.ne',
    (by linarith : 1 - c * z ≠ 0), (pow_pos hz0 (N ℓ)).ne']

/-- Under `a_n ≤ b * c ^ n` with `0 ≤ c`, `0 < z`, and `c * z < 1`, any occupancy realization of
the exponential thinned proposal with `M ~ Poiss(b / (1 - c * z))` outputs `γ : Finset A` with
Boltzmann probability `powersetBoltzmannPMF N z γ`. -/
theorem IsOccupancyModel.prob_thinnedOutputFinset_expAlgo {M : Ω → ℕ} {Y : ℕ → Ω → Option A}
    {P : Measure Ω} (N : A → ℕ) {b c z : ℝ} (hfin : ∀ n, (combLevelSet N n).Finite)
    (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n) (hc : 0 ≤ c) (hz0 : 0 < z)
    (hcz : c * z < 1) (h : IsOccupancyModel M Y (expAlgoIterPMF N b c z) P)
    (hM : HasLaw M (poissonMeasure (expAlgoLambdaBar b c z)) P) (γ : Finset A) :
    P.real {ω | thinnedOutputFinset M Y ω = γ} = powersetBoltzmannPMF N z γ :=
  h.prob_thinnedOutputFinset_eq_powersetBoltzmannPMF N hz0.le hM
    (expAlgo_rate_mul_iterPMF_some N hfin hbound hc hz0 hcz) γ

/-- Canonical probability measure on `OccupancySpace (Option A)` realizing the exponential-growth
thinned Boltzmann sampler. -/
def expAlgoSampler (N : A → ℕ) {b c z : ℝ} (hfin : ∀ n, (combLevelSet N n).Finite)
    (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz0 : 0 ≤ z) :
    Measure (OccupancySpace (Option A)) :=
  thinnedSamplerMeasure N (geometricMeasure (geomParam (c * z))) (expAlgoLambdaBar b c z)
    (expAlgoAcceptProb N b c z) hfin (expAlgoAcceptProb_nonneg N hb hc hz0)
    (fun n ↦ expAlgoAcceptProb_le_one N hb hc hz0 (hbound n))
theorem expAlgoSampler_def (N : A → ℕ) {b c z : ℝ} (hfin : ∀ n, (combLevelSet N n).Finite)
    (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz0 : 0 ≤ z) :
    expAlgoSampler N hfin hbound hb hc hz0 =
      thinnedSamplerMeasure N (geometricMeasure (geomParam (c * z))) (expAlgoLambdaBar b c z)
        (expAlgoAcceptProb N b c z) hfin (expAlgoAcceptProb_nonneg N hb hc hz0)
        (fun n ↦ expAlgoAcceptProb_le_one N hb hc hz0 (hbound n)) := (rfl)

/-- `expAlgoSampler` is a probability measure on `OccupancySpace (Option A)`. -/
instance isProbabilityMeasure_expAlgoSampler (N : A → ℕ) {b c z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hz0 : 0 ≤ z) :
    IsProbabilityMeasure (expAlgoSampler N hfin hbound hb hc hz0) := by
  rw [expAlgoSampler_def]; infer_instance

/-- Under `expAlgoSampler`, the number of accepted loop iterations follows
`poissonMeasure (powersetLogGenFun N z).toNNReal`. -/
theorem hasLaw_acceptedCount_expAlgoSampler (N : A → ℕ) {b c z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hz0 : 0 < z) (hcz : c * z < 1) :
    HasLaw (thinnedAcceptedCount Prod.fst (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val))
      (poissonMeasure (powersetLogGenFun N z).toNNReal)
      (expAlgoSampler N hfin hbound hb hc hz0.le) :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _)
    |>.hasLaw_thinnedAcceptedCount_powersetLogGenFun N
      (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _)
      (expAlgo_rate_mul_iterPMF_some N hfin hbound hc hz0 hcz)

/-- Under `a_n ≤ b * c ^ n` with `0 ≤ b`, `0 ≤ c`, `0 < z`, and `c * z < 1`, `expAlgoSampler`
outputs each `γ : Finset A` with exact Boltzmann probability `powersetBoltzmannPMF N z γ`. -/
theorem prob_thinnedOutputFinset_expAlgoSampler (N : A → ℕ) {b c z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * c ^ n)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hz0 : 0 < z) (hcz : c * z < 1) (γ : Finset A) :
    (expAlgoSampler N hfin hbound hb hc hz0.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF N z γ :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _).prob_thinnedOutputFinset_expAlgo N hfin
    hbound hc hz0 hcz (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _) γ

private def finFunEquivBoolList (n : ℕ) :
    (Fin n → Bool) ≃ {w : List Bool // w.length = n} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1[i.1]'(w.2.symm ▸ i.2)
  left_inv f := by ext i; simp
  right_inv w := Subtype.ext (List.ext_getElem (by simp [w.2]) fun i _ _ ↦ by simp)

/-- Every level set of binary words `List Bool` graded by `List.length` is finite. -/
theorem finite_combLevelSet_boolList (n : ℕ) :
    (combLevelSet (List.length (α := Bool)) n).Finite := by
  rw [combLevelSet_def]
  exact Set.finite_coe_iff.mp (Finite.of_equiv (Fin n → Bool) (finFunEquivBoolList n))

/-- The counting sequence of binary words `List Bool` graded by `List.length` is `a_n = 2 ^ n`. -/
theorem combCountingSeq_boolList_eq_two_pow (n : ℕ) :
    combCountingSeq (List.length (α := Bool)) n = 2 ^ n := by
  have hF : _root_.Finite {w : List Bool // w.length = n} :=
    Finite.of_equiv (Fin n → Bool) (finFunEquivBoolList n)
  rw [combCountingSeq_def, combLevelSet_def, Set.ncard_def, ← ENat.card_coe_set_eq]
  change (ENat.card {w : List Bool // w.length = n}).toNat = 2 ^ n
  rw [ENat.card_eq_coe_natCard, ENat.toNat_natCast, Nat.card_congr (finFunEquivBoolList n).symm,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Concrete instantiation of `expAlgoSampler` (`b = 1`, `c = 2`) on binary words `List Bool`
for `0 < z` and `2 * z < 1`. -/
theorem prob_thinnedOutputFinset_boolList {z : ℝ} (hz0 : 0 < z) (hcz : 2 * z < 1)
    (γ : Finset (List Bool)) :
    (expAlgoSampler (List.length (α := Bool)) finite_combLevelSet_boolList (b := 1) (c := 2)
      (fun n ↦ by rw [combCountingSeq_boolList_eq_two_pow]; push_cast; linarith)
      zero_le_one zero_le_two hz0.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option (List Bool))) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF (List.length (α := Bool)) z γ :=
  prob_thinnedOutputFinset_expAlgoSampler _ _ _ zero_le_one zero_le_two hz0 hcz γ

end ExponentialCountingSeq

/-! ### Section 5: Linear growth bound `a_n ≤ b * n` and pointing `Geom_•(1 - z)` -/

section LinearCountingSeq

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- The probability mass weight `p_n = n * z ^ (n - 1) * (1 - z) ^ 2` of the pointed geometric
distribution `Geom_•(1 - z)` on `ℕ` (vanishing at `n = 0` and supported on `n ≥ 1`). -/
def geomPointedWeight (z : ℝ) (n : ℕ) : ℝ := (n : ℝ) * z ^ (n - 1) * (1 - z) ^ 2
theorem geomPointedWeight_def (z : ℝ) (n : ℕ) :
    geomPointedWeight z n = (n : ℝ) * z ^ (n - 1) * (1 - z) ^ 2 := (rfl)

@[simp]
theorem geomPointedWeight_zero (z : ℝ) : geomPointedWeight z 0 = 0 := by
  simp [geomPointedWeight_def]

@[simp]
theorem geomPointedWeight_succ (z : ℝ) (n : ℕ) :
    geomPointedWeight z (n + 1) = (n + 1 : ℝ) * z ^ n * (1 - z) ^ 2 := by
  simp [geomPointedWeight_def]

/-- For `0 ≤ z`, `geomPointedWeight z n ≥ 0`. -/
theorem geomPointedWeight_nonneg {z : ℝ} (hz0 : 0 ≤ z) (n : ℕ) : 0 ≤ geomPointedWeight z n :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hz0 (n - 1))) (sq_nonneg (1 - z))

/-- For `0 ≤ z < 1`, `HasSum (geomPointedWeight z) 1`. -/
theorem hasSum_geomPointedWeight {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (geomPointedWeight z) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, geomPointedWeight_zero, sub_zero, geomPointedWeight_succ]
  have hnorm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hz0]; exact hz1
  have hchoose := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_right ((1 - z) ^ 2)
  rw [div_mul_cancel₀ 1 (pow_ne_zero 2 (by linarith : 1 - z ≠ 0))] at hchoose
  convert hchoose using 1; funext n; rw [Nat.choose_one_right]; push_cast; ring

/-- For `0 ≤ z < 1`, `∑' n : ℕ, geomPointedWeight z n = 1`. -/
theorem tsum_geomPointedWeight {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑' n : ℕ, geomPointedWeight z n = 1 := (hasSum_geomPointedWeight hz0 hz1).tsum_eq

/-- The pointed geometric distribution `Geom_•(1 - z)` as a `PMF ℕ` for `0 ≤ z < 1`. -/
def geomPointedPMF (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) : PMF ℕ :=
  occupancyPMF (geomPointedWeight z) (geomPointedWeight_nonneg hz0)
    (hasSum_geomPointedWeight hz0 hz1)

@[simp]
theorem geomPointedPMF_apply (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    geomPointedPMF z hz0 hz1 n = ENNReal.ofReal (geomPointedWeight z n) :=
      occupancyPMF_apply _ _ _ n

/-- The pointed geometric probability measure `Geom_•(1 - z)` on `ℕ`, equal to
`(geomPointedPMF z).toMeasure` for `0 ≤ z < 1` and `Measure.dirac 1` outside `[0, 1)`. -/
def geomPointedMeasure (z : ℝ) : Measure ℕ :=
  if h : 0 ≤ z ∧ z < 1 then (geomPointedPMF z h.1 h.2).toMeasure else Measure.dirac 1

/-- `geomPointedMeasure z` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_geomPointedMeasure (z : ℝ) :
    IsProbabilityMeasure (geomPointedMeasure z) := by
  rw [geomPointedMeasure]; split_ifs <;> infer_instance

@[simp]
theorem geomPointedMeasure_real_singleton {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    (geomPointedMeasure z).real {n} = geomPointedWeight z n := by
  rw [measureReal_def, geomPointedMeasure]; split_ifs with h
  · rw [PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n), geomPointedPMF_apply,
      ENNReal.toReal_ofReal (geomPointedWeight_nonneg hz0 n)]
  · exact (h ⟨hz0, hz1⟩).elim

/-- For `0 ≤ z < 1`, `geomPointedMeasure z` equals the `+ 1` shift of
`TauCeti.Probability.negativeBinomialMeasure 2 (1 - z)`. -/
theorem geomPointedMeasure_eq_map_negativeBinomialMeasure {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    geomPointedMeasure z =
      (TauCeti.Probability.negativeBinomialMeasure 2 (1 - z)).map (· + 1) := by
  have hp : 0 < 1 - z := by linarith
  have hp1 : 1 - z ≤ 1 := by linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure 2 (1 - z)) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by norm_num) hp hp1
  refine Measure.ext_of_singleton fun n ↦ ?_
  cases n with
  | zero =>
    have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {0} = ∅ := by ext k; simp
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0), hpre, measure_empty,
      ← ENNReal.ofReal_toReal (measure_ne_top (geomPointedMeasure z) {0}), ← measureReal_def,
      geomPointedMeasure_real_singleton hz0 hz1 0, geomPointedWeight_zero, ENNReal.ofReal_zero]
  | succ k =>
    have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {k + 1} = {k} := by ext m; simp
    have hGk2 : Real.Gamma ((k : ℝ) + 2) = ((k + 1)! : ℝ) := by
      rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hrpow : (1 - z).rpow 2 = (1 - z) ^ 2 := by
      change (1 - z) ^ (2 : ℝ) = (1 - z) ^ 2; exact Real.rpow_two (1 - z)
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (k + 1)), hpre,
      ← ENNReal.ofReal_toReal (measure_ne_top (geomPointedMeasure z) {k + 1}),
      ← ENNReal.ofReal_toReal
        (measure_ne_top (TauCeti.Probability.negativeBinomialMeasure 2 (1 - z)) {k}),
      ← measureReal_def, ← measureReal_def, geomPointedMeasure_real_singleton hz0 hz1 (k + 1),
      geomPointedWeight_succ, TauCeti.Probability.negativeBinomialMeasure_real_singleton
        (by norm_num) hp hp1 k,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma (by norm_num : (2 : ℝ) ≠ 0) k]
    congr 1
    rw [hGk2, show Real.Gamma 2 = 1 by simp, mul_one, hrpow, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; ring

/-- For `0 ≤ z < 1`, `geomPointedMeasure z` equals the pushforward of the product measure
`Geom(1 - z) × Geom(1 - z)` under `p ↦ p.1 + p.2 + 1`. -/
theorem geomPointedMeasure_eq_map_add_geom {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    geomPointedMeasure z =
      ((geometricMeasure (geomParam z)).prod (geometricMeasure (geomParam z))).map
        (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1) := by
  let μ : Measure ℕ := geometricMeasure (geomParam z)
  refine Measure.ext_of_singleton fun n ↦ ?_
  cases n with
  | zero =>
    have hpre : (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1) ⁻¹' {0} = ∅ := by ext p; simp
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0), hpre, measure_empty,
      ← ENNReal.ofReal_toReal (measure_ne_top (geomPointedMeasure z) {0}), ← measureReal_def,
      geomPointedMeasure_real_singleton hz0 hz1 0, geomPointedWeight_zero, ENNReal.ofReal_zero]
  | succ k =>
    have hpre : (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1) ⁻¹' {k + 1} =
        ⋃ p ∈ Finset.antidiagonal k, ({p} : Set (ℕ × ℕ)) := by
      ext ⟨i, j⟩; simp [Finset.mem_antidiagonal]
    have hdisj : Set.Pairwise (Finset.antidiagonal k : Set (ℕ × ℕ))
        (fun p q ↦ Disjoint ({p} : Set (ℕ × ℕ)) {q}) := fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
    have hterm : ∀ p ∈ Finset.antidiagonal k, (μ.prod μ).real {p} = z ^ k * (1 - z) ^ 2 := by
      intro p hp
      have hsing : ({p} : Set (ℕ × ℕ)) = ({p.1} : Set ℕ) ×ˢ ({p.2} : Set ℕ) := by
        ext q; simp [Prod.ext_iff]
      rw [measureReal_def, hsing, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, geometricMeasure_geomParam_real_singleton hz0 hz1 p.1,
        geometricMeasure_geomParam_real_singleton hz0 hz1 p.2, mul_mul_mul_comm, ← pow_add,
        Finset.mem_antidiagonal.mp hp, ← sq]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (k + 1)), hpre,
      ← ENNReal.ofReal_toReal (measure_ne_top (geomPointedMeasure z) {k + 1}),
      ← ENNReal.ofReal_toReal (measure_ne_top (μ.prod μ) _), ← measureReal_def, ← measureReal_def,
      geomPointedMeasure_real_singleton hz0 hz1 (k + 1), geomPointedWeight_succ,
      measureReal_biUnion_finset hdisj (fun p _ ↦ measurableSet_singleton p),
      Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    congr 1; push_cast; ring

/-- If `X` and `Y` are independent `Geom(1 - z)` random variables (`0 ≤ z < 1`), then
`X + Y + 1` has law `geomPointedMeasure z` (`Geom_•(1 - z)`). -/
theorem hasLaw_add_add_one_geomPointedMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hX : HasLaw X (geometricMeasure (geomParam z)) P)
    (hY : HasLaw Y (geometricMeasure (geomParam z)) P) (hIndep : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω + 1) (geomPointedMeasure z) P := by
  have hmap : HasLaw (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1) (geomPointedMeasure z)
      ((geometricMeasure (geomParam z)).prod (geometricMeasure (geomParam z))) :=
    ⟨by fun_prop, (geomPointedMeasure_eq_map_add_geom hz0 hz1).symm⟩
  exact hmap.fun_comp ((indepFun_iff_hasLaw_prodMk_prod hX hY).mp hIndep)

/-- The upper Poisson parameter `λ_bar = b * z / (1 - z) ^ 2` for linearly bounded counting
sequences `a_n ≤ b * n`. -/
def linearAlgoLambdaBar (b z : ℝ) : ℝ≥0 := (b * z / (1 - z) ^ 2).toNNReal
theorem linearAlgoLambdaBar_def (b z : ℝ) :
    linearAlgoLambdaBar b z = (b * z / (1 - z) ^ 2).toNNReal := (rfl)

@[simp]
theorem linearAlgoLambdaBar_coe {b z : ℝ} (hb : 0 ≤ b) (hz0 : 0 ≤ z) :
    (linearAlgoLambdaBar b z : ℝ) = b * z / (1 - z) ^ 2 :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg hb hz0) (sq_nonneg (1 - z)))

/-- The Bernoulli acceptance probability `(a_n / (b * n)) * (ln (1 + z ^ n) / z ^ n)` at size `n`
for linearly bounded counting sequences `a_n ≤ b * n` (where `a_0 = 0` and `Geom_•(1 - z)` is
supported on `n ≥ 1`). -/
def linearAlgoAcceptProb (N : A → ℕ) (b z : ℝ) (n : ℕ) : ℝ :=
  ((combCountingSeq N n : ℝ) / (b * (n : ℝ))) * (Real.log (1 + z ^ n) / z ^ n)
theorem linearAlgoAcceptProb_def (N : A → ℕ) (b z : ℝ) (n : ℕ) :
    linearAlgoAcceptProb N b z n =
      ((combCountingSeq N n : ℝ) / (b * (n : ℝ))) * (Real.log (1 + z ^ n) / z ^ n) := (rfl)

/-- For `0 ≤ b` and `0 ≤ z`, `linearAlgoAcceptProb N b z n ≥ 0`. -/
theorem linearAlgoAcceptProb_nonneg (N : A → ℕ) {b z : ℝ} (hb : 0 ≤ b) (hz0 : 0 ≤ z) (n : ℕ) :
    0 ≤ linearAlgoAcceptProb N b z n :=
  acceptRatio_nonneg N (mul_nonneg hb (Nat.cast_nonneg n)) hz0 n

/-- For `0 ≤ b`, `0 ≤ z`, and `(combCountingSeq N n : ℝ) ≤ b * (n : ℝ)`,
`linearAlgoAcceptProb N b z n ≤ 1`. -/
theorem linearAlgoAcceptProb_le_one (N : A → ℕ) {b z : ℝ} (hb : 0 ≤ b) (hz0 : 0 ≤ z)
    {n : ℕ} (hbound : (combCountingSeq N n : ℝ) ≤ b * (n : ℝ)) :
    linearAlgoAcceptProb N b z n ≤ 1 :=
  acceptRatio_le_one N (mul_nonneg hb (Nat.cast_nonneg n)) hz0 hbound

private lemma hasSum_linear_bound {b z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ (b * (n : ℝ)) * z ^ n) (b * z / (1 - z) ^ 2) := by
  have hnorm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hz0]; exact hz1
  have hlin := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left b
  rw [mul_div_assoc'] at hlin; simpa only [mul_assoc] using hlin

/-- Under `(combCountingSeq N n : ℝ) ≤ b * (n : ℝ)` and `0 ≤ z < 1`,
`∑' ℓ : A, Real.log (1 + z ^ N ℓ)` is summable. -/
theorem summable_log_powerset_of_counting_le_linear (N : A → ℕ) {b z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n)
    (hz0 : 0 ≤ z) (hz1 : z < 1) : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) :=
  (summable_and_powersetLogGenFun_le_of_hasSum_bound N hfin hbound hz0
    (hasSum_linear_bound hz0 hz1)).1

/-- Under `(combCountingSeq N n : ℝ) ≤ b * (n : ℝ)` and `0 ≤ z < 1`,
`powersetLogGenFun N z ≤ (linearAlgoLambdaBar b z : ℝ)`. -/
theorem powersetLogGenFun_le_linearAlgoLambdaBar (N : A → ℕ) {b z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    powersetLogGenFun N z ≤ (linearAlgoLambdaBar b z : ℝ) := by
  have hb : 0 ≤ b := by simpa using le_trans (Nat.cast_nonneg _) (hbound 1)
  rw [linearAlgoLambdaBar_coe hb hz0]
  exact (summable_and_powersetLogGenFun_le_of_hasSum_bound N hfin hbound hz0
    (hasSum_linear_bound hz0 hz1)).2

/-- Single-iteration proposal distribution on `Option A` for linearly bounded counting
sequences. -/
def linearAlgoIterPMF (N : A → ℕ) (b z : ℝ) : Option A → ℝ :=
  thinnedIterPMF N (geomPointedMeasure z) (linearAlgoAcceptProb N b z)
theorem linearAlgoIterPMF_def (N : A → ℕ) (b z : ℝ) :
    linearAlgoIterPMF N b z =
      thinnedIterPMF N (geomPointedMeasure z) (linearAlgoAcceptProb N b z) := (rfl)

/-- Thinning rate balance identity `(linearAlgoLambdaBar b z : ℝ) * g (some ℓ) = ln (1 + z ^ N ℓ)`
for linearly bounded counting sequences. -/
theorem linearAlgo_rate_mul_iterPMF_some (N : A → ℕ) {b z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n)
    (hz0 : 0 < z) (hz1 : z < 1) (ℓ : A) :
    (linearAlgoLambdaBar b z : ℝ) * linearAlgoIterPMF N b z (some ℓ) =
      Real.log (1 + z ^ N ℓ) := by
  have hb : 0 ≤ b := by simpa using le_trans (Nat.cast_nonneg _) (hbound 1)
  have han_pos : 0 < (combCountingSeq N (N ℓ) : ℝ) :=
    Nat.cast_pos.mpr (combCountingSeq_pos_of_finite N hfin ℓ)
  have hbn_pos : 0 < b * (N ℓ : ℝ) := lt_of_lt_of_le han_pos (hbound (N ℓ))
  have hn_pos : 1 ≤ N ℓ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp (right_ne_zero_of_mul hbn_pos.ne'))
  have hpow : z ^ (N ℓ - 1) * z = z ^ N ℓ := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  rw [linearAlgoIterPMF_def, thinnedIterPMF_some, linearAlgoLambdaBar_coe hb hz0.le,
    geomPointedMeasure_real_singleton hz0.le hz1, geomPointedWeight_def, linearAlgoAcceptProb_def,
    ← hpow]
  field_simp [han_pos.ne', left_ne_zero_of_mul hbn_pos.ne', right_ne_zero_of_mul hbn_pos.ne',
    (by linarith : 1 - z ≠ 0), hz0.ne', (pow_pos hz0 (N ℓ - 1)).ne']

/-- Under `a_n ≤ b * n` and `0 < z < 1`, any occupancy realization of the linear thinned proposal
with `M ~ Poiss(b * z / (1 - z) ^ 2)` outputs `γ : Finset A` with Boltzmann probability
`powersetBoltzmannPMF N z γ`. -/
theorem IsOccupancyModel.prob_thinnedOutputFinset_linearAlgo {M : Ω → ℕ} {Y : ℕ → Ω → Option A}
    {P : Measure Ω} (N : A → ℕ) {b z : ℝ} (hfin : ∀ n, (combLevelSet N n).Finite)
    (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n) (hz0 : 0 < z) (hz1 : z < 1)
    (h : IsOccupancyModel M Y (linearAlgoIterPMF N b z) P)
    (hM : HasLaw M (poissonMeasure (linearAlgoLambdaBar b z)) P) (γ : Finset A) :
    P.real {ω | thinnedOutputFinset M Y ω = γ} = powersetBoltzmannPMF N z γ :=
  h.prob_thinnedOutputFinset_eq_powersetBoltzmannPMF N hz0.le hM
    (linearAlgo_rate_mul_iterPMF_some N hfin hbound hz0 hz1) γ

/-- Canonical probability measure on `OccupancySpace (Option A)` realizing the linear-growth
thinned Boltzmann sampler. -/
def linearAlgoSampler (N : A → ℕ) {b z : ℝ} (hfin : ∀ n, (combLevelSet N n).Finite)
    (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n) (hb : 0 ≤ b) (hz0 : 0 ≤ z) :
    Measure (OccupancySpace (Option A)) :=
  thinnedSamplerMeasure N (geomPointedMeasure z) (linearAlgoLambdaBar b z)
    (linearAlgoAcceptProb N b z) hfin (linearAlgoAcceptProb_nonneg N hb hz0)
    (fun n ↦ linearAlgoAcceptProb_le_one N hb hz0 (hbound n))
theorem linearAlgoSampler_def (N : A → ℕ) {b z : ℝ} (hfin : ∀ n, (combLevelSet N n).Finite)
    (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n) (hb : 0 ≤ b) (hz0 : 0 ≤ z) :
    linearAlgoSampler N hfin hbound hb hz0 =
      thinnedSamplerMeasure N (geomPointedMeasure z) (linearAlgoLambdaBar b z)
        (linearAlgoAcceptProb N b z) hfin (linearAlgoAcceptProb_nonneg N hb hz0)
        (fun n ↦ linearAlgoAcceptProb_le_one N hb hz0 (hbound n)) := (rfl)

/-- `linearAlgoSampler` is a probability measure on `OccupancySpace (Option A)`. -/
instance isProbabilityMeasure_linearAlgoSampler (N : A → ℕ) {b z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n)
    (hb : 0 ≤ b) (hz0 : 0 ≤ z) : IsProbabilityMeasure (linearAlgoSampler N hfin hbound hb hz0) := by
  rw [linearAlgoSampler_def]; infer_instance

/-- Under `linearAlgoSampler`, the number of accepted loop iterations follows
`poissonMeasure (powersetLogGenFun N z).toNNReal`. -/
theorem hasLaw_acceptedCount_linearAlgoSampler (N : A → ℕ) {b z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n)
    (hb : 0 ≤ b) (hz0 : 0 < z) (hz1 : z < 1) :
    HasLaw (thinnedAcceptedCount Prod.fst (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val))
      (poissonMeasure (powersetLogGenFun N z).toNNReal)
      (linearAlgoSampler N hfin hbound hb hz0.le) :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _)
    |>.hasLaw_thinnedAcceptedCount_powersetLogGenFun N
      (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _)
      (linearAlgo_rate_mul_iterPMF_some N hfin hbound hz0 hz1)

/-- Under `a_n ≤ b * n` with `0 ≤ b` and `0 < z < 1`, `linearAlgoSampler` outputs each
`γ : Finset A` with exact Boltzmann probability `powersetBoltzmannPMF N z γ`. -/
theorem prob_thinnedOutputFinset_linearAlgoSampler (N : A → ℕ) {b z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite) (hbound : ∀ n, (combCountingSeq N n : ℝ) ≤ b * n)
    (hb : 0 ≤ b) (hz0 : 0 < z) (hz1 : z < 1) (γ : Finset A) :
    (linearAlgoSampler N hfin hbound hb hz0.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF N z γ :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _).prob_thinnedOutputFinset_linearAlgo N hfin
    hbound hz0 hz1 (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _) γ

/-! #### Section 5, Example 10: Pointed powersets `PSet(ℕ_•)` -/

private def finEquivPointedNatFiber (n : ℕ) : Fin n ≃ {p : Σ m : ℕ, Fin m // p.1 = n} where
  toFun i := ⟨⟨n, i⟩, rfl⟩
  invFun p := p.2 ▸ p.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl

/-- Every level set of pointed positive integers `Σ m : ℕ, Fin m` (Example 10,
) graded by `Sigma.fst` is finite. -/
theorem finite_combLevelSet_pointedNat (n : ℕ) :
    (combLevelSet (Sigma.fst : (Σ m : ℕ, Fin m) → ℕ) n).Finite := by
  rw [combLevelSet_def]
  exact Set.finite_coe_iff.mp (Finite.of_equiv (Fin n) (finEquivPointedNatFiber n))

/-- The counting sequence of pointed positive integers `Σ m : ℕ, Fin m` (Example 10,
) graded by `Sigma.fst` is `a_n = n`. -/
theorem combCountingSeq_pointedNat_eq_self (n : ℕ) :
    combCountingSeq (Sigma.fst : (Σ m : ℕ, Fin m) → ℕ) n = n := by
  have hF : _root_.Finite {p : Σ m : ℕ, Fin m // p.1 = n} :=
    Finite.of_equiv (Fin n) (finEquivPointedNatFiber n)
  rw [combCountingSeq_def, combLevelSet_def, Set.ncard_def, ← ENat.card_coe_set_eq]
  change (ENat.card {p : Σ m : ℕ, Fin m // p.1 = n}).toNat = n
  rw [ENat.card_eq_coe_natCard, ENat.toNat_natCast,
    Nat.card_congr (finEquivPointedNatFiber n).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Concrete instantiation of `linearAlgoSampler` (`b = 1`) on pointed positive integers
`Σ m : ℕ, Fin m` (Example 10, ) for `0 < z < 1`. -/
theorem prob_thinnedOutputFinset_pointedNat {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (γ : Finset (Σ m : ℕ, Fin m)) :
    (linearAlgoSampler (Sigma.fst : (Σ m : ℕ, Fin m) → ℕ) finite_combLevelSet_pointedNat (b := 1)
      (fun n ↦ by rw [combCountingSeq_pointedNat_eq_self, one_mul]) zero_le_one hz0.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option (Σ m : ℕ, Fin m))) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF (Sigma.fst : (Σ m : ℕ, Fin m) → ℕ) z γ :=
  prob_thinnedOutputFinset_linearAlgoSampler _ _ _ zero_le_one hz0 hz1 γ

end LinearCountingSeq

/-! ### Section 5: Generic dominating-sequence sampling scheme -/

section DominatingSeq

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- Size-proposal mass `p_n = λ̄_n / λ̄` for a dominating sequence `λ̄_n` with sum `λ̄`. -/
def domSeqProposalWeight (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) (n : ℕ) : ℝ := lamBarSeq n / lamBar
theorem domSeqProposalWeight_def (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) (n : ℕ) :
    domSeqProposalWeight lamBarSeq lamBar n = lamBarSeq n / lamBar := (rfl)

/-- For `0 ≤ λ̄_n` and `0 ≤ λ̄`, `domSeqProposalWeight lamBarSeq lamBar n ≥ 0`. -/
theorem domSeqProposalWeight_nonneg {lamBarSeq : ℕ → ℝ} {lamBar : ℝ}
    (hnonneg : ∀ n, 0 ≤ lamBarSeq n) (hlam : 0 ≤ lamBar) (n : ℕ) :
    0 ≤ domSeqProposalWeight lamBarSeq lamBar n := div_nonneg (hnonneg n) hlam

/-- When `HasSum lamBarSeq lamBar` and `lamBar ≠ 0`, `domSeqProposalWeight` sums to `1`. -/
theorem hasSum_domSeqProposalWeight {lamBarSeq : ℕ → ℝ} {lamBar : ℝ}
    (hsum : HasSum lamBarSeq lamBar) (hlam : lamBar ≠ 0) :
    HasSum (domSeqProposalWeight lamBarSeq lamBar) 1 := by
  have h : HasSum (fun n ↦ lamBarSeq n / lamBar) (lamBar / lamBar) := hsum.div_const lamBar
  rwa [div_self hlam] at h

/-- Discrete size-proposal measure on `ℕ` with mass `λ̄_n / λ̄` when
`(∀ n, 0 ≤ λ̄_n) ∧ HasSum λ̄_n λ̄ ∧ 0 < λ̄`, and `Measure.dirac 0` otherwise. -/
def domSeqProposalMeasure (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) : Measure ℕ := by
  classical
  exact if h : (∀ n, 0 ≤ lamBarSeq n) ∧ HasSum lamBarSeq lamBar ∧ 0 < lamBar then
    (occupancyPMF (domSeqProposalWeight lamBarSeq lamBar) (domSeqProposalWeight_nonneg h.1 h.2.2.le)
      (hasSum_domSeqProposalWeight h.2.1 h.2.2.ne')).toMeasure
  else Measure.dirac 0

/-- `domSeqProposalMeasure lamBarSeq lamBar` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_domSeqProposalMeasure (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) :
    IsProbabilityMeasure (domSeqProposalMeasure lamBarSeq lamBar) := by
  rw [domSeqProposalMeasure]; split_ifs <;> infer_instance

@[simp]
theorem domSeqProposalMeasure_real_singleton {lamBarSeq : ℕ → ℝ} {lamBar : ℝ}
    (hnonneg : ∀ n, 0 ≤ lamBarSeq n) (hsum : HasSum lamBarSeq lamBar) (hlam : 0 < lamBar)
    (n : ℕ) : (domSeqProposalMeasure lamBarSeq lamBar).real {n} =
      domSeqProposalWeight lamBarSeq lamBar n := by
  rw [measureReal_def, domSeqProposalMeasure]; split_ifs with h
  · rw [PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n), occupancyPMF_apply,
      ENNReal.toReal_ofReal (domSeqProposalWeight_nonneg hnonneg hlam.le n)]
  · exact (h ⟨hnonneg, hsum, hlam⟩).elim

/-- Acceptance probability `λ_n / λ̄_n = (a_n * ln (1 + z ^ n)) / λ̄_n` at size `n`. -/
def domSeqAcceptProb (N : A → ℕ) (z : ℝ) (lamBarSeq : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((combCountingSeq N n : ℝ) * Real.log (1 + z ^ n)) / lamBarSeq n
theorem domSeqAcceptProb_def (N : A → ℕ) (z : ℝ) (lamBarSeq : ℕ → ℝ) (n : ℕ) :
    domSeqAcceptProb N z lamBarSeq n =
      ((combCountingSeq N n : ℝ) * Real.log (1 + z ^ n)) / lamBarSeq n := (rfl)

/-- For `0 ≤ z` and `0 ≤ λ̄_n`, `domSeqAcceptProb N z lamBarSeq n ≥ 0`. -/
theorem domSeqAcceptProb_nonneg (N : A → ℕ) {z : ℝ} {lamBarSeq : ℕ → ℝ} (hz0 : 0 ≤ z)
    (hnonneg : ∀ n, 0 ≤ lamBarSeq n) (n : ℕ) : 0 ≤ domSeqAcceptProb N z lamBarSeq n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [pow_nonneg hz0 n])))
    (hnonneg n)

/-- For `0 ≤ z` and `a_n * ln (1 + z ^ n) ≤ λ̄_n`, `domSeqAcceptProb N z lamBarSeq n ≤ 1`. -/
theorem domSeqAcceptProb_le_one (N : A → ℕ) {z : ℝ} {lamBarSeq : ℕ → ℝ} (hz0 : 0 ≤ z) {n : ℕ}
    (hdom : (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n) :
    domSeqAcceptProb N z lamBarSeq n ≤ 1 := by
  have hnum : 0 ≤ (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [pow_nonneg hz0 n]))
  rcases eq_or_lt_of_le (le_trans hnum hdom) with h0 | hpos
  · rw [domSeqAcceptProb_def, ← h0, div_zero]; exact zero_le_one
  · rw [domSeqAcceptProb_def]; exact (div_le_one hpos).mpr hdom

/-- Under `a_n * ln (1 + z ^ n) ≤ λ̄_n` (`0 ≤ z`, `HasSum λ̄_n λ̄`), `ln (1 + z ^ N ℓ)` is
summable. -/
theorem summable_log_powerset_of_domSeq (N : A → ℕ) {z : ℝ} {lamBarSeq : ℕ → ℝ} {lamBar : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n)
    (hsum : HasSum lamBarSeq lamBar) (hz0 : 0 ≤ z) :
    Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) := by
  have hw : ∀ n, 0 ≤ Real.log (1 + z ^ n) :=
    fun n ↦ Real.log_nonneg (by linarith [pow_nonneg hz0 n])
  exact (summable_comp_size_iff N hfin hw).mpr
    (Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hw n)) hdom hsum.summable)

/-- Under `a_n * ln (1 + z ^ n) ≤ λ̄_n` (`0 ≤ z`, `HasSum λ̄_n λ̄`),
`powersetLogGenFun N z ≤ λ̄`. -/
theorem powersetLogGenFun_le_of_domSeq (N : A → ℕ) {z : ℝ} {lamBarSeq : ℕ → ℝ} {lamBar : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n)
    (hsum : HasSum lamBarSeq lamBar) (hz0 : 0 ≤ z) : powersetLogGenFun N z ≤ lamBar := by
  have hw : ∀ n, 0 ≤ Real.log (1 + z ^ n) :=
    fun n ↦ Real.log_nonneg (by linarith [pow_nonneg hz0 n])
  have hsumA := summable_log_powerset_of_domSeq N hfin hdom hsum hz0
  rw [powersetLogGenFun_eq_tsum_combCountingSeq N hfin hsumA, ← hsum.tsum_eq]
  exact ((summable_comp_size_iff N hfin hw).mp hsumA).tsum_le_tsum hdom hsum.summable

/-- Single-iteration proposal distribution on `Option A` for the dominating-sequence scheme. -/
def domSeqIterPMF (N : A → ℕ) (z : ℝ) (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) : Option A → ℝ :=
  thinnedIterPMF N (domSeqProposalMeasure lamBarSeq lamBar) (domSeqAcceptProb N z lamBarSeq)
theorem domSeqIterPMF_def (N : A → ℕ) (z : ℝ) (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) :
    domSeqIterPMF N z lamBarSeq lamBar =
      thinnedIterPMF N (domSeqProposalMeasure lamBarSeq lamBar) (domSeqAcceptProb N z lamBarSeq) :=
  (rfl)

/-- Thinning balance `(lamBar.toNNReal : ℝ) * domSeqIterPMF N z lamBarSeq lamBar (some ℓ) =
ln (1 + z ^ N ℓ)`. -/
theorem domSeq_rate_mul_iterPMF_some (N : A → ℕ) {z : ℝ} {lamBarSeq : ℕ → ℝ} {lamBar : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n)
    (hsum : HasSum lamBarSeq lamBar) (hz0 : 0 < z) (ℓ : A) :
    (lamBar.toNNReal : ℝ) * domSeqIterPMF N z lamBarSeq lamBar (some ℓ) =
      Real.log (1 + z ^ N ℓ) := by
  have hnonneg : ∀ n, 0 ≤ lamBarSeq n := fun n ↦ le_trans
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [pow_nonneg hz0.le n]))) (hdom n)
  have han_pos : 0 < (combCountingSeq N (N ℓ) : ℝ) :=
    Nat.cast_pos.mpr (combCountingSeq_pos_of_finite N hfin ℓ)
  have hlbn_pos : 0 < lamBarSeq (N ℓ) :=
    lt_of_lt_of_le (mul_pos han_pos (Real.log_pos (by linarith [pow_pos hz0 (N ℓ)]))) (hdom (N ℓ))
  have hlam_pos : 0 < lamBar := lt_of_lt_of_le hlbn_pos
    ((hsum.summable.le_tsum (N ℓ) fun n _ ↦ hnonneg n).trans_eq hsum.tsum_eq)
  rw [domSeqIterPMF_def, thinnedIterPMF_some, Real.coe_toNNReal _ hlam_pos.le,
    domSeqProposalMeasure_real_singleton hnonneg hsum hlam_pos, domSeqProposalWeight_def,
    domSeqAcceptProb_def]
  field_simp [hlam_pos.ne', hlbn_pos.ne', han_pos.ne']

/-- Any occupancy realization of `domSeqIterPMF` with `M ~ Poiss(lamBar.toNNReal)` outputs `γ`
with Boltzmann probability `powersetBoltzmannPMF N z γ`. -/
theorem IsOccupancyModel.prob_thinnedOutputFinset_domSeq {M : Ω → ℕ} {Y : ℕ → Ω → Option A}
    {P : Measure Ω} (N : A → ℕ) {z : ℝ} {lamBarSeq : ℕ → ℝ} {lamBar : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n)
    (hsum : HasSum lamBarSeq lamBar) (hz0 : 0 < z)
    (h : IsOccupancyModel M Y (domSeqIterPMF N z lamBarSeq lamBar) P)
    (hM : HasLaw M (poissonMeasure lamBar.toNNReal) P) (γ : Finset A) :
    P.real {ω | thinnedOutputFinset M Y ω = γ} = powersetBoltzmannPMF N z γ :=
  h.prob_thinnedOutputFinset_eq_powersetBoltzmannPMF N hz0.le hM
    (domSeq_rate_mul_iterPMF_some N hfin hdom hsum hz0) γ

/-- Canonical probability measure on `OccupancySpace (Option A)` realizing the generic
dominating-sequence thinned Boltzmann sampler. -/
def domSeqSampler (N : A → ℕ) (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) {z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n) (hz0 : 0 ≤ z) :
    Measure (OccupancySpace (Option A)) :=
  thinnedSamplerMeasure N (domSeqProposalMeasure lamBarSeq lamBar) lamBar.toNNReal
    (domSeqAcceptProb N z lamBarSeq) hfin (domSeqAcceptProb_nonneg N hz0 fun n ↦ le_trans
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [pow_nonneg hz0 n]))) (hdom n))
    (fun n ↦ domSeqAcceptProb_le_one N hz0 (hdom n))
theorem domSeqSampler_def (N : A → ℕ) (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) {z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n) (hz0 : 0 ≤ z) :
    domSeqSampler N lamBarSeq lamBar hfin hdom hz0 =
      thinnedSamplerMeasure N (domSeqProposalMeasure lamBarSeq lamBar) lamBar.toNNReal
        (domSeqAcceptProb N z lamBarSeq) hfin (domSeqAcceptProb_nonneg N hz0 fun n ↦ le_trans
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [pow_nonneg hz0 n])))
          (hdom n)) (fun n ↦ domSeqAcceptProb_le_one N hz0 (hdom n)) := (rfl)

/-- `domSeqSampler` is a probability measure on `OccupancySpace (Option A)`. -/
instance isProbabilityMeasure_domSeqSampler (N : A → ℕ) (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) {z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n) (hz0 : 0 ≤ z) :
    IsProbabilityMeasure (domSeqSampler N lamBarSeq lamBar hfin hdom hz0) := by
  rw [domSeqSampler_def]; infer_instance

/-- Under `domSeqSampler`, accepted loop iterations follow
`poissonMeasure (powersetLogGenFun N z).toNNReal`. -/
theorem hasLaw_acceptedCount_domSeqSampler (N : A → ℕ) (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) {z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n)
    (hsum : HasSum lamBarSeq lamBar) (hz0 : 0 < z) :
    HasLaw (thinnedAcceptedCount Prod.fst (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val))
      (poissonMeasure (powersetLogGenFun N z).toNNReal)
      (domSeqSampler N lamBarSeq lamBar hfin hdom hz0.le) :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _)
    |>.hasLaw_thinnedAcceptedCount_powersetLogGenFun N
      (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _)
      (domSeq_rate_mul_iterPMF_some N hfin hdom hsum hz0)

/-- Under `a_n * ln (1 + z ^ n) ≤ λ̄_n` (`0 < z`, `HasSum λ̄_n λ̄`), `domSeqSampler` outputs
each `γ` with exact Boltzmann probability `powersetBoltzmannPMF N z γ`. -/
theorem prob_thinnedOutputFinset_domSeqSampler (N : A → ℕ) (lamBarSeq : ℕ → ℝ) (lamBar : ℝ) {z : ℝ}
    (hfin : ∀ n, (combLevelSet N n).Finite)
    (hdom : ∀ n, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ lamBarSeq n)
    (hsum : HasSum lamBarSeq lamBar) (hz0 : 0 < z) (γ : Finset A) :
    (domSeqSampler N lamBarSeq lamBar hfin hdom hz0.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF N z γ :=
  (isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _).prob_thinnedOutputFinset_domSeq N hfin
    hdom hsum hz0 (hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _) γ

end DominatingSeq

end Papers.arxiv_2601_09508

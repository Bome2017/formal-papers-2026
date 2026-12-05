module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.GeneratingFunction
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw

/-!
# Conditional Single-Attempt Laws under Discrete Memoryless Catastrophe

This module formalizes the base-task success probability, base PGF jet derivatives, shifted
geometric catastrophe law, and conditional successful-attempt and failed-attempt duration laws
under discrete-time memoryless catastrophe (`arXiv:2609.16566`, §§1.2, 2.1). Under standard Lean
axioms, we prove Bayes conditioning identities and derive the conditional single-attempt PGFs and
expected successful-attempt duration.

## Main declarations

* `Papers.arxiv_2609_16566.memSuccessProb` — single-attempt success probability `g(1 - q)`.
* `Papers.arxiv_2609_16566.memJet` — `k`-th derivative `g^{(k)}(1 - q)` of the base PGF.
* `Papers.arxiv_2609_16566.geom1Law` — shifted geometric catastrophe time law on `ℕ`.
* `Papers.arxiv_2609_16566.succAttemptLaw`, `failedAttemptLaw` — conditional single-attempt
  duration laws of successful and failed attempts, proved equal to conditional product laws.
* `Papers.arxiv_2609_16566.pgf_succAttemptLaw`, `pgf_failedAttemptLaw`,
  `integral_succAttemptLaw` — single-attempt PGFs and expected successful-attempt length.

## Source correspondence

* `arXiv:2609.16566`, §1.2, §2.1 Definition 2.1, `\label{eq:GA}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Base Task Law, Success Probability, and Jet Derivatives -/

/-- The single-attempt success probability `p = g(1 - q)` of a base completion law `π` on `ℕ`
under memoryless catastrophe with per-step catastrophe probability `q`. -/
def memSuccessProb (π : Measure ℕ) (q : ℝ) : ℝ :=
  pgf id π (1 - q)

/-- Unapplied defining equation for `memSuccessProb`. -/
theorem memSuccessProb_def :
    memSuccessProb = fun (π : Measure ℕ) (q : ℝ) ↦ pgf id π (1 - q) := by
  rfl

@[simp]
theorem memSuccessProb_apply (π : Measure ℕ) (q : ℝ) :
    memSuccessProb π q = pgf id π (1 - q) := by
  rfl

/-- The `k`-th jet derivative `D_k = g^{(k)}(1 - q)` of the base PGF at survival probability
`s = 1 - q`. -/
def memJet (π : Measure ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (pgf id π) (1 - q)

/-- Unapplied defining equation for `memJet`. -/
theorem memJet_def :
    memJet = fun (π : Measure ℕ) (q : ℝ) (k : ℕ) ↦ iteratedDeriv k (pgf id π) (1 - q) := by
  rfl

@[simp]
theorem memJet_apply (π : Measure ℕ) (q : ℝ) (k : ℕ) :
    memJet π q k = iteratedDeriv k (pgf id π) (1 - q) := by
  rfl

/-- The zeroth jet derivative coincides with the success probability `memSuccessProb`. -/
theorem memJet_zero (π : Measure ℕ) (q : ℝ) :
    memJet π q 0 = memSuccessProb π q := by
  simp

/-- Pushing forward an almost-everywhere positive integer-valued random variable gives a law on `ℕ`
with zero mass at `0`. -/
theorem map_singleton_zero_eq_zero_of_ae_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T₀ : Ω → ℕ} (hT₀ : AEMeasurable T₀ P) (hpos : ∀ᵐ ω ∂P, 1 ≤ T₀ ω) :
    (P.map T₀) {0} = 0 := by
  rw [Measure.map_apply_of_aemeasurable hT₀ (measurableSet_singleton 0)]
  rw [ae_iff] at hpos
  refine measure_mono_null (fun ω hω ↦ ?_) hpos
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
  simp [hω]

/-- Power-series expansion of `memSuccessProb π q` for `q ∈ (0, 1)`. -/
theorem memSuccessProb_eq_tsum (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memSuccessProb π q = ∑' k : ℕ, π.real {k} * (1 - q) ^ k := by
  have hs : |1 - q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rw [memSuccessProb_apply, pgf_eq_tsum π hs]

private lemma exists_pos_singleton_of_prob (π : Measure ℕ) [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) : ∃ k ≥ 1, 0 < π.real {k} := by
  by_contra! h
  have hzero : ∀ k : ℕ, π {k} = 0 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hπ0
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have heq : π.real {k} = 0 := le_antisymm (h k hk1) measureReal_nonneg
      exact (measureReal_eq_zero_iff (h := measure_ne_top π {k})).mp heq
  have huniv : π Set.univ = 0 := by
    have hcov : (Set.univ : Set ℕ) = ⋃ k : ℕ, ({k} : Set ℕ) := by ext k; simp
    rw [hcov, measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ measurableSet_singleton _)]
    simp [hzero]
  exact one_ne_zero ((measure_univ (μ := π)).symm.trans huniv)

/-- For every probability law `π` on positive integers and `q ∈ (0, 1)`, the single-attempt
success probability `memSuccessProb π q` is strictly positive. -/
theorem memSuccessProb_pos {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < memSuccessProb π q := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hs_abs : |1 - q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hsum := hasSum_pgf π hs_abs
  obtain ⟨k, _, hk_pos⟩ := exists_pos_singleton_of_prob π hπ0
  rw [memSuccessProb_apply, ← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (fun n ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs_pos.le n))
    k (mul_pos hk_pos (pow_pos hs_pos k))

/-- For every probability law `π` on positive integers and `q ∈ (0, 1)`, the success probability
satisfies `memSuccessProb π q ≤ 1 - q`. -/
theorem memSuccessProb_le_one_sub {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memSuccessProb π q ≤ 1 - q := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hs_le : 1 - q ≤ 1 := by linarith [hq.1]
  have hs_abs : |1 - q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], hs_le⟩
  have hsum_s := hasSum_pgf π hs_abs
  have hsum_1 : HasSum (fun n : ℕ ↦ (1 - q) * π.real {n}) (1 - q) := by
    have h1 := (hasSum_pgf π (t := 1) (by norm_num)).mul_left (1 - q)
    simpa [pgf_one] using h1
  rw [memSuccessProb_apply]
  refine hasSum_le (fun n ↦ ?_) hsum_s hsum_1
  rcases eq_or_ne n 0 with rfl | hn
  · simp [measureReal_def, hπ0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    calc
      π.real {m + 1} * (1 - q) ^ (m + 1)
          = (1 - q) * (π.real {m + 1} * (1 - q) ^ m) := by ring
      _ ≤ (1 - q) * (π.real {m + 1} * 1) := by
          gcongr
          exact pow_le_one₀ hs_pos.le hs_le
      _ = (1 - q) * π.real {m + 1} := by ring

/-- For every probability law `π` on positive integers and `q ∈ (0, 1)`, the single-attempt
success probability is strictly less than `1`. -/
theorem memSuccessProb_lt_one {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memSuccessProb π q < 1 :=
  (memSuccessProb_le_one_sub hπ0 hq).trans_lt (by linarith [hq.1])

/-- For every probability law `π` on positive integers and `q ∈ (0, 1)`,
`memSuccessProb π q ∈ (0, 1)`. -/
theorem memSuccessProb_mem_Ioo {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memSuccessProb π q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨memSuccessProb_pos hπ0 hq, memSuccessProb_lt_one hπ0 hq⟩

/-! ### Shifted-Geometric Catastrophes and Conditional Single-Attempt Laws -/

private lemma coe_projIcc_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := by
  rw [Set.coe_projIcc, min_eq_right hx.2.le, max_eq_right hx.1.le]

private lemma projIcc_ne_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Set.projIcc (0 : ℝ) 1 zero_le_one x ≠ 0 := by
  intro h
  have hc : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = 0 := by simp [h]
  linarith [coe_projIcc_of_mem_Ioo hx, hx.1]

/-- The shifted-geometric law `\mathrm{Geom}_1(q)` on `{1, 2, ...}` giving the step index at which
the first catastrophe occurs in an attempt under per-step catastrophe rate `q`. -/
def geom1Law (q : ℝ) : Measure ℕ :=
  (geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one q)).map (· + 1)

/-- Unapplied defining equation for `geom1Law`. -/
theorem geom1Law_def :
    geom1Law = fun q : ℝ ↦
      (geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one q)).map (· + 1) := by
  rfl

/-- Applied defining equation for `geom1Law`. -/
theorem geom1Law_apply_eq (q : ℝ) :
    geom1Law q = (geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one q)).map (· + 1) := by
  rfl

/-- `geom1Law q` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geom1Law (q : ℝ) : IsProbabilityMeasure (geom1Law q) :=
  ⟨by rw [geom1Law_apply_eq, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

@[simp]
theorem geom1Law_singleton_zero (q : ℝ) : geom1Law q {0} = 0 := by
  rw [geom1Law_apply_eq, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hempty : ((· + 1 : ℕ → ℕ) ⁻¹' {0}) = ∅ := by ext n; simp
  simp [hempty]

/-- Singleton probability mass of `geom1Law q` at `m + 1` for `q ∈ (0, 1)`. -/
theorem geom1Law_singleton_succ {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    geom1Law q {m + 1} = ENNReal.ofReal ((1 - q) ^ m * q) := by
  rw [geom1Law_apply_eq, Measure.map_apply (by fun_prop) (measurableSet_singleton (m + 1))]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' {m + 1}) = {m} := by ext n; simp
  rw [hpre, geometricMeasure_singleton (projIcc_ne_zero_of_mem_Ioo hq) m,
    coe_projIcc_of_mem_Ioo hq]

/-- Survival probability `(geom1Law q).real (Set.Ioi k) = (1 - q) ^ k` for `q ∈ (0, 1)`. -/
theorem geom1Law_real_Ioi {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (geom1Law q).real (Set.Ioi k) = (1 - q) ^ k := by
  rw [geom1Law_apply_eq, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' Set.Ioi k) = {m : ℕ | k ≤ m} := by
    ext m; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]; omega
  rw [hpre, geometricMeasure_real_Ici (projIcc_ne_zero_of_mem_Ioo hq) k,
    coe_projIcc_of_mem_Ioo hq]

private lemma tsum_pow_mul_measureReal_Ici_succ {π : Measure ℕ} [IsProbabilityMeasure π]
    {u : ℝ} (hu : |u| < 1) :
    (∑' j : ℕ, u ^ j * π.real (Set.Ici (j + 1))) = (1 - pgf id π u) / (1 - u) := by
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr (fun h ↦ by linarith [abs_lt.mp hu])
  let g : ℕ → ℕ → ℝ := fun j k ↦ (Set.Ici (j + 1)).indicator (fun _ ↦ u ^ j) k
  have hg_int_j : ∀ j : ℕ, ∫ k : ℕ, g j k ∂π = u ^ j * π.real (Set.Ici (j + 1)) := by
    intro j
    simp only [g, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
  have hg_meas : ∀ j : ℕ, AEStronglyMeasurable (g j) π := fun _ ↦ .of_discrete
  have hg_bound : (∑' j : ℕ, ∫⁻ k : ℕ, ‖g j k‖ₑ ∂π) ≠ ∞ := by
    have hle : ∀ j : ℕ, (∫⁻ k : ℕ, ‖g j k‖ₑ ∂π) ≤ ENNReal.ofReal (|u| ^ j) := by
      intro j
      calc
        (∫⁻ k : ℕ, ‖g j k‖ₑ ∂π)
            ≤ ∫⁻ _ : ℕ, ENNReal.ofReal (|u| ^ j) ∂π := by
              refine lintegral_mono fun k ↦ ?_
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [g, Set.indicator_apply]
              split_ifs <;> simp
        _ = ENNReal.ofReal (|u| ^ j) := by simp
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg (abs_nonneg u) j)
      (summable_geometric_of_lt_one (abs_nonneg u) hu)]
    exact ENNReal.ofReal_lt_top
  have hswap := integral_tsum hg_meas hg_bound
  have hpt : ∀ k : ℕ, (∑' j : ℕ, g j k) = (1 - u ^ k) / (1 - u) := by
    intro k
    have hfin : (∑' j : ℕ, g j k) = ∑ j ∈ Finset.range k, u ^ j := by
      rw [tsum_eq_sum (s := Finset.range k)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
        simp [g, Set.mem_Ici.mpr hjk]
      · intro j hj
        have hjk : ¬ j + 1 ≤ k := by simpa [Finset.mem_range] using hj
        simp [g, Set.mem_Ici, hjk]
    rw [hfin, geom_sum_eq (fun h ↦ hu1 (by linarith)), ← neg_div_neg_eq]
    ring
  calc
    (∑' j : ℕ, u ^ j * π.real (Set.Ici (j + 1)))
        = ∑' j : ℕ, ∫ k : ℕ, g j k ∂π := tsum_congr fun j ↦ (hg_int_j j).symm
    _ = ∫ k : ℕ, (∑' j : ℕ, g j k) ∂π := hswap.symm
    _ = ∫ k : ℕ, (1 - u ^ k) / (1 - u) ∂π := integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ k : ℕ, (1 - u ^ k) ∂π) / (1 - u) := integral_div (1 - u) _
    _ = (1 - pgf id π u) / (1 - u) := by
        have hint : Integrable (fun k : ℕ ↦ u ^ k) π :=
          integrable_pow_of_abs_le_one aemeasurable_id hu.le
        rw [integral_sub (integrable_const 1) hint]
        simp [pgf_def]

/-- Conditional duration law `succAttemptLaw π q` of a successful attempt (`T_0` conditioned on
`T_0 < τ`), supported on positive integers with mass `(1 - q) ^ k * π.real {k} / p` at `k ≥ 1`. -/
def succAttemptLaw (π : Measure ℕ) (q : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (if k = 0 then 0 else (1 - q) ^ k * π.real {k} / memSuccessProb π q) •
      Measure.dirac k

/-- Unapplied defining equation for `succAttemptLaw`. -/
theorem succAttemptLaw_def :
    succAttemptLaw = fun (π : Measure ℕ) (q : ℝ) ↦
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (if k = 0 then 0 else (1 - q) ^ k * π.real {k} / memSuccessProb π q) •
          Measure.dirac k := by
  rfl

/-- Conditional duration law `failedAttemptLaw π q` of a failed attempt (`τ` conditioned on
`τ ≤ T_0`), supported on positive integers with mass
`q * (1 - q) ^ (m - 1) * π.real (Set.Ici m) / (1 - p)` at `m ≥ 1`. -/
def failedAttemptLaw (π : Measure ℕ) (q : ℝ) : Measure ℕ :=
  Measure.sum fun m : ℕ ↦
    ENNReal.ofReal
      (if m = 0 then 0
        else q * (1 - q) ^ (m - 1) * π.real (Set.Ici m) / (1 - memSuccessProb π q)) •
      Measure.dirac m

/-- Unapplied defining equation for `failedAttemptLaw`. -/
theorem failedAttemptLaw_def :
    failedAttemptLaw = fun (π : Measure ℕ) (q : ℝ) ↦
      Measure.sum fun m : ℕ ↦
        ENNReal.ofReal
          (if m = 0 then 0
            else q * (1 - q) ^ (m - 1) * π.real (Set.Ici m) / (1 - memSuccessProb π q)) •
          Measure.dirac m := by
  rfl

@[simp]
theorem succAttemptLaw_singleton_zero (π : Measure ℕ) (q : ℝ) :
    succAttemptLaw π q {0} = 0 := by
  rw [succAttemptLaw, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

@[simp]
theorem failedAttemptLaw_singleton_zero (π : Measure ℕ) (q : ℝ) :
    failedAttemptLaw π q {0} = 0 := by
  rw [failedAttemptLaw, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0]
  · simp
  · intro m hm; simp [hm]

/-- Singleton evaluation of `succAttemptLaw π q` on `ℕ`. -/
theorem succAttemptLaw_singleton {π : Measure ℕ} (hπ0 : π {0} = 0) (q : ℝ) (k : ℕ) :
    succAttemptLaw π q {k} =
      ENNReal.ofReal ((1 - q) ^ k * π.real {k} / memSuccessProb π q) := by
  rw [succAttemptLaw, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [measureReal_def, hπ0]
    · simp [hk]
  · intro j hj; simp [hj]

/-- Real-valued singleton mass of `succAttemptLaw π q`. -/
@[simp]
theorem succAttemptLaw_real_singleton {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (succAttemptLaw π q).real {k} = (1 - q) ^ k * π.real {k} / memSuccessProb π q := by
  have hp : 0 < memSuccessProb π q := memSuccessProb_pos hπ0 hq
  have hs : 0 ≤ 1 - q := by linarith [hq.2]
  rw [measureReal_def, succAttemptLaw_singleton hπ0 q k, ENNReal.toReal_ofReal (by positivity)]

/-- Singleton evaluation of `failedAttemptLaw π q` at `m + 1`. -/
theorem failedAttemptLaw_singleton_succ (π : Measure ℕ) (q : ℝ) (m : ℕ) :
    failedAttemptLaw π q {m + 1} =
      ENNReal.ofReal
        (q * (1 - q) ^ m * π.real (Set.Ici (m + 1)) / (1 - memSuccessProb π q)) := by
  rw [failedAttemptLaw, Measure.sum_apply _ (measurableSet_singleton (m + 1)),
    tsum_eq_single (m + 1)]
  · simp
  · intro j hj; simp [hj]

/-- Real-valued singleton mass of `failedAttemptLaw π q` at `m + 1`. -/
@[simp]
theorem failedAttemptLaw_real_singleton_succ {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    (failedAttemptLaw π q).real {m + 1} =
      q * (1 - q) ^ m * π.real (Set.Ici (m + 1)) / (1 - memSuccessProb π q) := by
  have hp1 : 0 < 1 - memSuccessProb π q := sub_pos.mpr (memSuccessProb_lt_one hπ0 hq)
  have hs : 0 ≤ 1 - q := by linarith [hq.2]
  have hq0 : 0 ≤ q := hq.1.le
  rw [measureReal_def, failedAttemptLaw_singleton_succ, ENNReal.toReal_ofReal (by positivity)]

/-- Real-valued singleton mass of `failedAttemptLaw π q` at any `m ≥ 1`. -/
theorem failedAttemptLaw_real_singleton_of_pos {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    (failedAttemptLaw π q).real {m} =
      q * (1 - q) ^ (m - 1) * π.real (Set.Ici m) / (1 - memSuccessProb π q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact failedAttemptLaw_real_singleton_succ hπ0 hq k

/-- `succAttemptLaw π q` is a probability measure whenever `π` is a positive-integer probability
law and `q ∈ (0, 1)`. -/
theorem isProbabilityMeasure_succAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (succAttemptLaw π q) := by
  constructor
  have hp : 0 < memSuccessProb π q := memSuccessProb_pos hπ0 hq
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hs_abs : |1 - q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hsum : HasSum (fun k : ℕ ↦ (1 - q) ^ k * π.real {k} / memSuccessProb π q) 1 := by
    have h1 := (hasSum_pgf π hs_abs).div_const (memSuccessProb π q)
    rw [← memSuccessProb_apply, div_self hp.ne'] at h1
    exact h1.congr_fun fun k ↦ by ring
  rw [succAttemptLaw, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (if k = 0 then 0 else (1 - q) ^ k * π.real {k} / memSuccessProb π q) •
        Measure.dirac k) Set.univ =
      ENNReal.ofReal ((1 - q) ^ k * π.real {k} / memSuccessProb π q) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [measureReal_def, hπ0]
    · simp [hk]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-- `failedAttemptLaw π q` is a probability measure whenever `π` is a positive-integer probability
law and `q ∈ (0, 1)`. -/
theorem isProbabilityMeasure_failedAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (failedAttemptLaw π q) := by
  constructor
  have hp1 : 0 < 1 - memSuccessProb π q := sub_pos.mpr (memSuccessProb_lt_one hπ0 hq)
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hq0 : 0 ≤ q := hq.1.le
  have hs_lt : |1 - q| < 1 := abs_lt.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  let g : ℕ → ℝ := fun m ↦
    if m = 0 then 0
    else q * (1 - q) ^ (m - 1) * π.real (Set.Ici m) / (1 - memSuccessProb π q)
  have hg_nonneg : ∀ m, 0 ≤ g m := by
    intro m; simp only [g]; split_ifs
    · exact le_rfl
    · positivity
  have hg_succ : Summable fun j : ℕ ↦ g (j + 1) := by
    refine ((summable_geometric_of_lt_one hs_pos.le (by linarith [hq.1])).mul_left
      (q / (1 - memSuccessProb π q))).of_nonneg_of_le (fun j ↦ hg_nonneg (j + 1)) (fun j ↦ ?_)
    simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hle : π.real (Set.Ici (j + 1)) ≤ 1 := measureReal_le_one
    have hq_pow : 0 ≤ q * (1 - q) ^ j := by positivity
    calc
      q * (1 - q) ^ j * π.real (Set.Ici (j + 1)) / (1 - memSuccessProb π q)
          ≤ q * (1 - q) ^ j * 1 / (1 - memSuccessProb π q) := by gcongr
      _ = q / (1 - memSuccessProb π q) * (1 - q) ^ j := by ring
  have hg_summable : Summable g := (summable_nat_add_iff 1).mp hg_succ
  have hg_tsum : (∑' m : ℕ, g m) = 1 := by
    rw [hg_summable.tsum_eq_zero_add]
    have h0 : g 0 = 0 := by simp [g]
    have hsh : (∑' j : ℕ, g (j + 1)) =
        (q / (1 - memSuccessProb π q)) * ∑' j : ℕ, (1 - q) ^ j * π.real (Set.Ici (j + 1)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ by simp [g]; ring
    rw [h0, zero_add, hsh, tsum_pow_mul_measureReal_Ici_succ hs_lt, ← memSuccessProb_apply]
    have hq_ne : q ≠ 0 := hq.1.ne'
    have h1s : 1 - (1 - q) = q := by ring
    rw [h1s]
    field_simp [hp1.ne', hq_ne]
  have hterm : ∀ m : ℕ,
      (ENNReal.ofReal (g m) • Measure.dirac m) Set.univ = ENNReal.ofReal (g m) := fun m ↦ by
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ m), smul_eq_mul, mul_one]
  rw [failedAttemptLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summable, hg_tsum, ENNReal.ofReal_one]

/-- Single-attempt success event probability `(π.prod (geom1Law q)) {x | x.1 < x.2} = p`. -/
theorem prod_geom1Law_lt {π : Measure ℕ} [IsProbabilityMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (π.prod (geom1Law q)) {x : ℕ × ℕ | x.1 < x.2} = ENNReal.ofReal (memSuccessProb π q) := by
  let _ : IsProbabilityMeasure (geom1Law q) := isProbabilityMeasure_geom1Law q
  have hcov : {x : ℕ × ℕ | x.1 < x.2} = ⋃ k : ℕ, ({k} ×ˢ Set.Ioi k) := by
    ext ⟨a, b⟩; simp [Set.mem_Ioi]
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint ({i} ×ˢ Set.Ioi i) ({j} ×ˢ Set.Ioi j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hij ?_
    rcases Set.mem_prod.mp hx₁ with ⟨hi, _⟩
    rcases Set.mem_prod.mp hx₂ with ⟨hj, _⟩
    exact (Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)
  rw [hcov, measure_iUnion hdisj (fun k ↦ (measurableSet_singleton k).prod measurableSet_Ioi)]
  have hs_pos : 0 ≤ 1 - q := by linarith [hq.2]
  have hs_abs : |1 - q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hsum := hasSum_pgf π hs_abs
  have hterm : ∀ k : ℕ, (π.prod (geom1Law q)) ({k} ×ˢ Set.Ioi k) =
      ENNReal.ofReal (π.real {k} * (1 - q) ^ k) := by
    intro k
    rw [Measure.prod_prod, ENNReal.ofReal_mul measureReal_nonneg,
      ← geom1Law_real_Ioi hq k, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top π {k}),
      ENNReal.ofReal_toReal (measure_ne_top (geom1Law q) _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ← memSuccessProb_apply]

/-- Single-attempt failure event probability `(π.prod (geom1Law q)) {x | x.2 ≤ x.1} = 1 - p`. -/
theorem prod_geom1Law_le {π : Measure ℕ} [IsProbabilityMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (π.prod (geom1Law q)) {x : ℕ × ℕ | x.2 ≤ x.1} =
      ENNReal.ofReal (1 - memSuccessProb π q) := by
  let _ : IsProbabilityMeasure (geom1Law q) := isProbabilityMeasure_geom1Law q
  have hp_nonneg : 0 ≤ memSuccessProb π q := by
    rw [memSuccessProb_eq_tsum π hq]
    exact tsum_nonneg fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg (by linarith [hq.2]) k)
  have hcompl : {x : ℕ × ℕ | x.2 ≤ x.1} = {x : ℕ × ℕ | x.1 < x.2}ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub .of_discrete,
    prod_geom1Law_lt hq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp_nonneg]

/-- Bayes' rule identification: `succAttemptLaw π q` is the exact conditional law of `T_0` given
`T_0 < τ` under `(T_0, τ) ~ π.prod (geom1Law q)`. -/
theorem succAttemptLaw_eq_cond_map {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (ProbabilityTheory.cond (π.prod (geom1Law q)) {x : ℕ × ℕ | x.1 < x.2}).map Prod.fst =
      succAttemptLaw π q := by
  let _ : IsProbabilityMeasure (geom1Law q) := isProbabilityMeasure_geom1Law q
  have hp : 0 < memSuccessProb π q := memSuccessProb_pos hπ0 hq
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton k),
    ProbabilityTheory.cond_apply .of_discrete, prod_geom1Law_lt hq, succAttemptLaw_singleton hπ0]
  have hinter : ({x : ℕ × ℕ | x.1 < x.2} ∩ Prod.fst ⁻¹' {k}) = ({k} ×ˢ Set.Ioi k) := by
    ext ⟨a, b⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_prod, Set.mem_Ioi]
    constructor
    · rintro ⟨hab, rfl⟩; exact ⟨rfl, hab⟩
    · rintro ⟨rfl, hkb⟩; exact ⟨hkb, rfl⟩
  have hk_eq : π {k} = ENNReal.ofReal (π.real {k}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top π {k})]
  have hg_eq : geom1Law q (Set.Ioi k) = ENNReal.ofReal ((1 - q) ^ k) := by
    rw [← geom1Law_real_Ioi hq k, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (geom1Law q) _)]
  rw [hinter, Measure.prod_prod, hk_eq, hg_eq, ← ENNReal.ofReal_mul measureReal_nonneg,
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  congr 1
  ring

/-- Bayes' rule identification: `failedAttemptLaw π q` is the exact conditional law of `τ` given
`τ ≤ T_0` under `(T_0, τ) ~ π.prod (geom1Law q)`. -/
theorem failedAttemptLaw_eq_cond_map {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (ProbabilityTheory.cond (π.prod (geom1Law q)) {x : ℕ × ℕ | x.2 ≤ x.1}).map Prod.snd =
      failedAttemptLaw π q := by
  let _ : IsProbabilityMeasure (geom1Law q) := isProbabilityMeasure_geom1Law q
  have hp1 : 0 < 1 - memSuccessProb π q := sub_pos.mpr (memSuccessProb_lt_one hπ0 hq)
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton m),
    ProbabilityTheory.cond_apply .of_discrete, prod_geom1Law_le hq]
  rcases eq_or_ne m 0 with rfl | hm
  · have hinter0 : ({x : ℕ × ℕ | x.2 ≤ x.1} ∩ Prod.snd ⁻¹' {0}) ⊆ (Set.univ ×ˢ {0}) := by
      rintro ⟨a, b⟩ ⟨_, hb⟩; exact ⟨trivial, hb⟩
    have hzero : (π.prod (geom1Law q)) ({x : ℕ × ℕ | x.2 ≤ x.1} ∩ Prod.snd ⁻¹' {0}) = 0 :=
      measure_mono_null hinter0 (by rw [Measure.prod_prod, geom1Law_singleton_zero, mul_zero])
    rw [hzero, mul_zero, failedAttemptLaw_singleton_zero]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [failedAttemptLaw_singleton_succ]
    have hinter : ({x : ℕ × ℕ | x.2 ≤ x.1} ∩ Prod.snd ⁻¹' {j + 1}) =
        (Set.Ici (j + 1) ×ˢ {j + 1}) := by
      ext ⟨a, b⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_prod, Set.mem_Ici]
      constructor
      · rintro ⟨hba, rfl⟩; exact ⟨hba, rfl⟩
      · rintro ⟨hja, rfl⟩; exact ⟨hja, rfl⟩
    have hpi_eq : π (Set.Ici (j + 1)) = ENNReal.ofReal (π.real (Set.Ici (j + 1))) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top π _)]
    rw [hinter, Measure.prod_prod, hpi_eq, geom1Law_singleton_succ hq j,
      ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_inv_of_pos hp1,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hp1.le)]
    congr 1
    ring

/-! ### Conditional Single-Attempt Probability-Generating Functions -/

/-- Integrability of `k ↦ w ^ k` under `succAttemptLaw π q` on `|w * (1 - q)| ≤ 1`. -/
theorem integrable_pow_succAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : |w * (1 - q)| ≤ 1) :
    Integrable (fun k : ℕ ↦ w ^ k) (succAttemptLaw π q) := by
  let _ : IsProbabilityMeasure (succAttemptLaw π q) := isProbabilityMeasure_succAttemptLaw hπ0 hq
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hsum : Summable (fun k : ℕ ↦ (succAttemptLaw π q).real {k} * |w| ^ k) := by
    have h1 := (hasSum_pgf π (abs_le.mpr ⟨by linarith [abs_nonneg (w * (1 - q))], hw⟩)).summable
    have h2 := h1.div_const (memSuccessProb π q)
    refine h2.congr fun k ↦ ?_
    rw [succAttemptLaw_real_singleton hπ0 hq k, abs_mul, abs_of_pos hs, mul_pow]
    ring
  refine ⟨.of_discrete, ?_⟩
  rw [hasFiniteIntegral_def]
  have hl : (∫⁻ k : ℕ, ‖w ^ k‖ₑ ∂succAttemptLaw π q) =
      ∑' k : ℕ, ENNReal.ofReal ((succAttemptLaw π q).real {k} * |w| ^ k) := by
    rw [lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    have hk_eq : succAttemptLaw π q {k} = ENNReal.ofReal ((succAttemptLaw π q).real {k}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (succAttemptLaw π q) {k})]
    rw [← ofReal_norm, Real.norm_eq_abs, abs_pow, hk_eq,
      ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg w) k), mul_comm]
  rw [hl, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg (abs_nonneg w) k)) hsum]
  exact ENNReal.ofReal_lt_top

/-- Single-attempt successful-duration PGF formula `G_B(w) = g(w * (1 - q)) / p` valid on the
closed disk `|w * (1 - q)| ≤ 1`. -/
theorem pgf_succAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : |w * (1 - q)| ≤ 1) :
    pgf id (succAttemptLaw π q) w = pgf id π (w * (1 - q)) / memSuccessProb π q := by
  have hsum_B := hasSum_pgf_of_integrable (succAttemptLaw π q)
    (integrable_pow_succAttemptLaw hπ0 hq hw)
  have hsum_pi := (hasSum_pgf π hw).div_const (memSuccessProb π q)
  refine hsum_B.unique (hsum_pi.congr_fun fun k ↦ ?_)
  rw [succAttemptLaw_real_singleton hπ0 hq k, mul_pow]
  ring

/-- Specialization of `pgf_succAttemptLaw` to `w ∈ [-1, 1]`. -/
theorem pgf_succAttemptLaw_of_mem_Icc {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (succAttemptLaw π q) w = pgf id π (w * (1 - q)) / memSuccessProb π q := by
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hw1 : |w| ≤ 1 := abs_le.mpr hw
  exact pgf_succAttemptLaw hπ0 hq (by rw [abs_mul, abs_of_pos hs]; nlinarith [hq.1])

/-- Integrability of `m ↦ w ^ m` under `failedAttemptLaw π q` on the open disk
`|w * (1 - q)| < 1`. -/
theorem integrable_pow_failedAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : |w * (1 - q)| < 1) :
    Integrable (fun m : ℕ ↦ w ^ m) (failedAttemptLaw π q) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  have hp1 : 0 < 1 - memSuccessProb π q := sub_pos.mpr (memSuccessProb_lt_one hπ0 hq)
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hq0 : 0 ≤ q := hq.1.le
  let f : ℕ → ℝ := fun m ↦ (failedAttemptLaw π q).real {m} * |w| ^ m
  have hf_succ : Summable fun j : ℕ ↦ f (j + 1) := by
    refine ((summable_geometric_of_lt_one (abs_nonneg _) hw).mul_left
      (q * |w| / (1 - memSuccessProb π q))).of_nonneg_of_le
      (fun j ↦ mul_nonneg measureReal_nonneg (pow_nonneg (abs_nonneg w) _)) (fun j ↦ ?_)
    simp only [f, failedAttemptLaw_real_singleton_succ hπ0 hq j]
    have hle : π.real (Set.Ici (j + 1)) ≤ 1 := measureReal_le_one
    rw [abs_mul, abs_of_pos hs]
    calc
      q * (1 - q) ^ j * π.real (Set.Ici (j + 1)) / (1 - memSuccessProb π q) * |w| ^ (j + 1)
          = (q * |w| / (1 - memSuccessProb π q)) * (|w| * (1 - q)) ^ j *
              π.real (Set.Ici (j + 1)) := by rw [mul_pow]; ring
      _ ≤ (q * |w| / (1 - memSuccessProb π q)) * (|w| * (1 - q)) ^ j * 1 := by gcongr
      _ = q * |w| / (1 - memSuccessProb π q) * (|w| * (1 - q)) ^ j := by ring
  have hf_sum : Summable f := (summable_nat_add_iff 1).mp hf_succ
  refine ⟨.of_discrete, ?_⟩
  rw [hasFiniteIntegral_def]
  have hl : (∫⁻ m : ℕ, ‖w ^ m‖ₑ ∂failedAttemptLaw π q) =
      ∑' m : ℕ, ENNReal.ofReal (f m) := by
    rw [lintegral_countable']
    refine tsum_congr fun m ↦ ?_
    have hm_eq : failedAttemptLaw π q {m} =
        ENNReal.ofReal ((failedAttemptLaw π q).real {m}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (failedAttemptLaw π q) {m})]
    rw [← ofReal_norm, Real.norm_eq_abs, abs_pow, hm_eq,
      ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg w) m), mul_comm]
  rw [hl, ← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg measureReal_nonneg (pow_nonneg (abs_nonneg w) m)) hf_sum]
  exact ENNReal.ofReal_lt_top

/-- Single-attempt failed-duration PGF formula
`G_A(w) = q * w * (1 - g(w * (1 - q))) / ((1 - p) * (1 - w * (1 - q)))` valid on the open disk
`|w * (1 - q)| < 1`. -/
theorem pgf_failedAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : |w * (1 - q)| < 1) :
    pgf id (failedAttemptLaw π q) w =
      q * w * (1 - pgf id π (w * (1 - q))) /
        ((1 - memSuccessProb π q) * (1 - w * (1 - q))) := by
  have hsum_A := hasSum_pgf_of_integrable (failedAttemptLaw π q)
    (integrable_pow_failedAttemptLaw hπ0 hq hw)
  rw [← hsum_A.tsum_eq, hsum_A.summable.tsum_eq_zero_add]
  have h0 : (failedAttemptLaw π q).real {0} * w ^ 0 = 0 := by
    simp [measureReal_def]
  have hsh : (∑' j : ℕ, (failedAttemptLaw π q).real {j + 1} * w ^ (j + 1)) =
      (q * w / (1 - memSuccessProb π q)) *
        ∑' j : ℕ, (w * (1 - q)) ^ j * π.real (Set.Ici (j + 1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by
      rw [failedAttemptLaw_real_singleton_succ hπ0 hq j, mul_pow]
      ring
  rw [h0, zero_add, hsh, tsum_pow_mul_measureReal_Ici_succ hw, div_mul_div_comm]

/-- Specialization of `pgf_failedAttemptLaw` to `w ∈ [-1, 1]`. -/
theorem pgf_failedAttemptLaw_of_mem_Icc {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (failedAttemptLaw π q) w =
      q * w * (1 - pgf id π (w * (1 - q))) /
        ((1 - memSuccessProb π q) * (1 - w * (1 - q))) := by
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hw1 : |w| ≤ 1 := abs_le.mpr hw
  exact pgf_failedAttemptLaw hπ0 hq (by rw [abs_mul, abs_of_pos hs]; nlinarith [hq.1])

/-- Expected successful-attempt duration `E[B] = (1 - q) * D_1 / p`. -/
theorem integral_succAttemptLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ n : ℕ, (n : ℝ) ∂(succAttemptLaw π q) =
      (1 - q) * memJet π q 1 / memSuccessProb π q := by
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hlog : 0 < Real.log (1 / (1 - q)) :=
    Real.log_pos (by rw [lt_div_iff₀ hs]; linarith [hq.1])
  have hδ : 0 < Real.log (1 / (1 - q)) / 2 := half_pos hlog
  have hexp_le : |Real.exp (Real.log (1 / (1 - q)) / 2) * (1 - q)| ≤ 1 := by
    rw [abs_of_pos (mul_pos (Real.exp_pos _) hs)]
    have hlt : Real.exp (Real.log (1 / (1 - q)) / 2) < Real.exp (Real.log (1 / (1 - q))) :=
      Real.exp_lt_exp.mpr (half_lt_self hlog)
    rw [Real.exp_log (div_pos one_pos hs)] at hlt
    exact ((lt_div_iff₀ hs).mp hlt).le
  have hExp : Integrable (fun k : ℕ ↦ Real.exp (Real.log (1 / (1 - q)) / 2 * (k : ℝ)))
      (succAttemptLaw π q) := by
    refine (integrable_pow_succAttemptLaw hπ0 hq hexp_le).congr
      (Filter.Eventually.of_forall fun k ↦ ?_)
    change Real.exp (Real.log (1 / (1 - q)) / 2) ^ k =
      Real.exp (Real.log (1 / (1 - q)) / 2 * (k : ℝ))
    rw [← Real.exp_nat_mul, mul_comm]
  have hderiv := iteratedDeriv_pgf_one hδ hExp 1
  simp only [Nat.descFactorial_one] at hderiv
  rw [← hderiv, iteratedDeriv_one]
  have heq : pgf id (succAttemptLaw π q) =ᶠ[𝓝 (1 : ℝ)]
      fun w ↦ pgf id π (w * (1 - q)) / memSuccessProb π q := by
    have hopen : IsOpen {w : ℝ | |w * (1 - q)| < 1} :=
      isOpen_lt (continuous_id.mul continuous_const).abs continuous_const
    have hmem : (1 : ℝ) ∈ {w : ℝ | |w * (1 - q)| < 1} := by
      simp [abs_of_pos hs, hq.1]
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact pgf_succAttemptLaw hπ0 hq hw.le
  rw [heq.deriv_eq]
  have hg_diff : DifferentiableAt ℝ (pgf id π) (1 - q) :=
    (analyticOnNhd_pgf π _ ⟨by linarith [hq.2], by linarith [hq.1]⟩).differentiableAt
  have hcomp : HasDerivAt (fun w : ℝ ↦ pgf id π (w * (1 - q)) / memSuccessProb π q)
      ((1 - q) * deriv (pgf id π) (1 - q) / memSuccessProb π q) 1 := by
    have hlin : HasDerivAt (fun w : ℝ ↦ w * (1 - q)) (1 - q) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (1 - q)
    have h1 := hg_diff.hasDerivAt
    rw [← one_mul (1 - q)] at h1
    simpa [mul_comm] using (h1.comp (1 : ℝ) hlin).div_const (memSuccessProb π q)
  rw [hcomp.deriv, memJet_apply, iteratedDeriv_one]


end Papers.arxiv_2609_16566

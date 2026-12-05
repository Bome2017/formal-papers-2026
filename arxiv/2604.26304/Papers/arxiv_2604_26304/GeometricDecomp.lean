module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola and Oscar Peralta,
   "Optimization-Free Concentrated Matrix-Exponentials", arXiv:2604.26304 (v1),
   https://arxiv.org/abs/2604.26304. Original paper copyright (c) 2026 Maria Laura Battagliola
   and Oscar Peralta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2604_26304.Params

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Geometric Cell Decomposition of PF-CME Distributions

This module formalizes the geometric cell decomposition of the PF-CME probability measure
`pfMeasure m` into the independent sum `Y_m + K_m h_m` of a base-cell random variable `Y_m`
supported on `[0, h_m)` and a geometric random variable `K_m ~ Geom(1 - q_m)` on `ℕ`, together
with the exact mean and variance decompositions and the shifted base-cell moment integrals
`A_m`, `N_{1,m}`, and `N_{2,m}`.

## Main declarations

* `pfBaseCellDensity`, `pfBaseCellMeasure`, `isProbabilityMeasure_pfBaseCellMeasure`: normalized
  base-cell density `g_m` supported on `[0, h_m)` and its induced probability measure `Y_m`.
* `pfDensity_add_nat_mul_pfPeriod`, `integral_pfDensity_cell`, `integral_pfDensity_baseCell`:
  periodic geometric decay across modulation cells `[k h_m, (k + 1) h_m)` and exact cell masses
  `(1 - q_m) q_m^k`.
* `pfGeomSuccessProb`, `pfDecompJointMeasure`, `indepFun_fst_snd_pfDecompJointMeasure`,
  `map_fst_pfDecompJointMeasure`, `map_snd_pfDecompJointMeasure`,
  `map_add_mul_pfPeriod_pfDecompJointMeasure`: independent coupling `(Y_m, K_m)` on `ℝ × ℕ`
  recovering `pfMeasure m` as the law of `Y_m + K_m h_m`.
* `memLp_id_pfBaseCellMeasure`, `memLp_id_pfMeasure`, `integral_id_pfMeasure_eq`,
  `variance_id_pfMeasure_eq`: finite second moments and exact mean and variance decompositions
  for `pfMeasure m`.
* `pfBaseNormIntegral`, `pfBaseFirstMomentIntegral`, `pfBaseSecondMomentIntegral`,
  `pfBaseNormIntegral_pos`, `integral_id_pfBaseCellMeasure_sub_one`,
  `variance_id_pfBaseCellMeasure_eq`: shifted base-cell moment integrals `A_m`, `N_{1,m}`,
  `N_{2,m}` under `x = ω_m (u - 1)` and exact formulas for `𝔼[Y_m] - 1` and `Var(Y_m)`.

## Source correspondence

`arXiv:2604.26304v1` (`CME_arxiv_FINAL.tex`):

* `\label{lem:geom}` — `pfBaseCellDensity`, `pfBaseCellMeasure`, `pfGeomSuccessProb`,
  `pfDecompJointMeasure`, `indepFun_fst_snd_pfDecompJointMeasure`,
  `map_fst_pfDecompJointMeasure`, `map_snd_pfDecompJointMeasure`,
  `map_add_mul_pfPeriod_pfDecompJointMeasure`, `integral_id_pfMeasure_eq`.
* `\label{eq:var_decomp}` — `variance_id_pfMeasure_eq`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_26304

/-! ### 1. Base-Cell Density and Measure -/

/-- Normalized base-cell density `g_m(u) = (C_m / (1 - q_m)) exp(-u) W_m(ω_m (u - 1))` on
`[0, h_m)` and `0` outside. -/
noncomputable def pfBaseCellDensity (m : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ico (0 : ℝ) (pfPeriod m) then
    pfNormConst m / (1 - pfGeomParam m) * pfDensityUnnorm m u
  else 0

/-- Definitional formula for `pfBaseCellDensity`. -/
theorem pfBaseCellDensity_def (m : ℕ) (u : ℝ) :
    pfBaseCellDensity m u =
      if u ∈ Set.Ico (0 : ℝ) (pfPeriod m) then
        pfNormConst m / (1 - pfGeomParam m) * pfDensityUnnorm m u
      else 0 := rfl

/-- Evaluation of `pfBaseCellDensity m` inside `[0, h_m)`. -/
@[simp] theorem pfBaseCellDensity_of_mem_Ico {m : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) (pfPeriod m)) :
    pfBaseCellDensity m u = pfNormConst m / (1 - pfGeomParam m) * pfDensityUnnorm m u := by
  simp [pfBaseCellDensity, hu]

/-- Evaluation of `pfBaseCellDensity m` outside `[0, h_m)`. -/
@[simp] theorem pfBaseCellDensity_of_notMem_Ico {m : ℕ} {u : ℝ}
    (hu : u ∉ Set.Ico (0 : ℝ) (pfPeriod m)) :
    pfBaseCellDensity m u = 0 := by
  simp [pfBaseCellDensity, hu]

/-- Relation `pfBaseCellDensity m u = pfDensity m u / (1 - pfGeomParam m)` inside `[0, h_m)`. -/
theorem pfBaseCellDensity_eq_pfDensity_div_of_mem_Ico {m : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) (pfPeriod m)) :
    pfBaseCellDensity m u = pfDensity m u / (1 - pfGeomParam m) := by
  rw [pfBaseCellDensity_of_mem_Ico hu, pfDensity_of_nonneg hu.1]
  ring

/-- Pointwise nonnegativity `0 ≤ pfBaseCellDensity m u` for `2 ≤ m`. -/
theorem pfBaseCellDensity_nonneg {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    0 ≤ pfBaseCellDensity m u := by
  by_cases hu : u ∈ Set.Ico (0 : ℝ) (pfPeriod m)
  · rw [pfBaseCellDensity_of_mem_Ico hu]
    have hden : 0 < 1 - pfGeomParam m := sub_pos.mpr (pfGeomParam_lt_one hm)
    exact mul_nonneg (div_nonneg (pfNormConst_pos (by omega)).le hden.le)
      (pfDensityUnnorm_nonneg (by omega) u)
  · rw [pfBaseCellDensity_of_notMem_Ico hu]

/-- Measurability of `pfBaseCellDensity m`. -/
@[fun_prop] theorem measurable_pfBaseCellDensity (m : ℕ) : Measurable (pfBaseCellDensity m) :=
  Measurable.ite measurableSet_Ico
    ((continuous_pfDensityUnnorm m).measurable.const_mul _) measurable_const

/-- Integrability of `pfBaseCellDensity m` on `ℝ` for `2 ≤ m`. -/
theorem integrable_pfBaseCellDensity {m : ℕ} (hm : 2 ≤ m) :
    Integrable (pfBaseCellDensity m) volume := by
  have hint :
      Integrable ((Set.Ico (0 : ℝ) (pfPeriod m)).indicator
        (fun u : ℝ ↦ pfDensity m u / (1 - pfGeomParam m))) volume :=
    ((integrable_pfDensity (by omega)).div_const (1 - pfGeomParam m)).indicator measurableSet_Ico
  refine hint.congr (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Ico (0 : ℝ) (pfPeriod m)
  · rw [Set.indicator_of_mem hu, pfBaseCellDensity_eq_pfDensity_div_of_mem_Ico hu]
  · simp [hu]

/-- The base-cell probability distribution `Y_m` on `ℝ` supported on `[0, h_m)`. -/
noncomputable def pfBaseCellMeasure (m : ℕ) : Measure ℝ :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (pfBaseCellDensity m u))

/-- Definitional formula for `pfBaseCellMeasure`. -/
theorem pfBaseCellMeasure_def (m : ℕ) :
    pfBaseCellMeasure m =
      volume.withDensity (fun u ↦ ENNReal.ofReal (pfBaseCellDensity m u)) := rfl

/-! ### 2. Periodic Cell-Splitting Identities -/

/-- Exact geometric decay `f_m(k h_m + u) = q_m^k f_m(u)` for `2 ≤ m`, `k : ℕ`, and `0 ≤ u`. -/
theorem pfDensity_add_nat_mul_pfPeriod {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    pfDensity m ((k : ℝ) * pfPeriod m + u) = (pfGeomParam m) ^ k * pfDensity m u := by
  have hper_nonneg : 0 ≤ (k : ℝ) * pfPeriod m :=
    mul_nonneg (Nat.cast_nonneg k) (pfPeriod_pos hm).le
  rw [pfDensity_of_nonneg (add_nonneg hper_nonneg hu), pfDensity_of_nonneg hu,
    pfDensityUnnorm_def, pfDensityUnnorm_def]
  have hexp :
      Real.exp (-((k : ℝ) * pfPeriod m + u)) = (pfGeomParam m) ^ k * Real.exp (-u) := by
    rw [pfGeomParam_def, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have harg :
      pfFreq m * (((k : ℝ) * pfPeriod m + u) - 1) =
        pfFreq m * (u - 1) + 2 * Real.pi * (k : ℤ) := by
    calc
      pfFreq m * (((k : ℝ) * pfPeriod m + u) - 1) =
          pfFreq m * (u - 1) + (pfFreq m * pfPeriod m) * (k : ℝ) := by ring
      _ = pfFreq m * (u - 1) + 2 * Real.pi * (k : ℤ) := by
          rw [pfFreq_mul_pfPeriod hm]
          push_cast
          ring
  rw [hexp, harg, poweredFejerKernel_add_two_pi_int_mul]
  ring

private lemma setIntegral_pfDensity_cell_eq_mul_baseCell {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∫ t in Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m), pfDensity m t =
      (pfGeomParam m) ^ k * ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m u := by
  have hper_pos : 0 < pfPeriod m := pfPeriod_pos hm
  have hcell_le : (k : ℝ) * pfPeriod m ≤ ((k + 1 : ℕ) : ℝ) * pfPeriod m := by
    push_cast
    nlinarith
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcell_le]
  have hshift :
      ∫ u in (0 : ℝ)..(pfPeriod m), pfDensity m (1 * u + (k : ℝ) * pfPeriod m) =
        (1 : ℝ)⁻¹ •
          ∫ t in (1 * 0 + (k : ℝ) * pfPeriod m)..(1 * pfPeriod m + (k : ℝ) * pfPeriod m),
            pfDensity m t :=
    intervalIntegral.integral_comp_mul_add (fun u ↦ pfDensity m u) one_ne_zero
      ((k : ℝ) * pfPeriod m)
  have hend :
      1 * pfPeriod m + (k : ℝ) * pfPeriod m = ((k + 1 : ℕ) : ℝ) * pfPeriod m := by
    push_cast
    ring
  rw [inv_one, one_smul, mul_zero, zero_add, hend] at hshift
  rw [← hshift, intervalIntegral.integral_of_le hper_pos.le,
    ← MeasureTheory.integral_Ico_eq_integral_Ioc]
  have hcongr :
      ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m (1 * u + (k : ℝ) * pfPeriod m) =
        ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), (pfGeomParam m) ^ k * pfDensity m u := by
    refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
    rw [one_mul, add_comm]
    exact pfDensity_add_nat_mul_pfPeriod hm k hu.1
  rw [hcongr, integral_const_mul]

private lemma iUnion_pfPeriod_Ico_eq_Ici {m : ℕ} (hm : 2 ≤ m) :
    (⋃ k : ℕ, Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m)) =
      Set.Ici (0 : ℝ) := by
  have hper_pos : 0 < pfPeriod m := pfPeriod_pos hm
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨k, hk, _⟩
    exact le_trans (mul_nonneg (Nat.cast_nonneg k) hper_pos.le) hk
  · intro ht
    refine ⟨Nat.floor (t / pfPeriod m), ?_, ?_⟩
    · exact (le_div_iff₀ hper_pos).mp (Nat.floor_le (div_nonneg ht hper_pos.le))
    · push_cast
      exact (div_lt_iff₀ hper_pos).mp (Nat.lt_floor_add_one (t / pfPeriod m))

private lemma pairwise_disjoint_pfPeriod_Ico (m : ℕ) :
    Pairwise (Disjoint on fun k : ℕ ↦
      Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m)) := by
  intro i j hij
  change Disjoint (Set.Ico ((i : ℝ) * pfPeriod m) (((i + 1 : ℕ) : ℝ) * pfPeriod m))
    (Set.Ico ((j : ℝ) * pfPeriod m) (((j + 1 : ℕ) : ℝ) * pfPeriod m))
  rw [Set.disjoint_left]
  intro t hti htj
  have hper_pos : 0 < pfPeriod m := by
    have hlt : (i : ℝ) * pfPeriod m < ((i + 1 : ℕ) : ℝ) * pfPeriod m :=
      lt_of_le_of_lt hti.1 hti.2
    push_cast at hlt
    linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi1 : i + 1 ≤ j := Nat.succ_le_of_lt hlt
    have hle : ((i + 1 : ℕ) : ℝ) * pfPeriod m ≤ (j : ℝ) * pfPeriod m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi1) hper_pos.le
    linarith [hti.2, htj.1]
  · have hj1 : j + 1 ≤ i := Nat.succ_le_of_lt hgt
    have hle : ((j + 1 : ℕ) : ℝ) * pfPeriod m ≤ (i : ℝ) * pfPeriod m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) hper_pos.le
    linarith [htj.2, hti.1]

/-- Base-cell mass `∫ u in [0, h_m), f_m(u) du = 1 - q_m` for `2 ≤ m`. -/
theorem integral_pfDensity_baseCell {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m u = 1 - pfGeomParam m := by
  have hsum_cells :
      (1 : ℝ) =
        (∑' k : ℕ, (pfGeomParam m) ^ k) *
          ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m u := by
    calc
      (1 : ℝ) = ∫ t in Set.Ioi (0 : ℝ), pfDensity m t := (integral_pfDensity_Ioi (by omega)).symm
      _ = ∫ t in Set.Ici (0 : ℝ), pfDensity m t :=
          (MeasureTheory.integral_Ici_eq_integral_Ioi).symm
      _ = ∫ t in ⋃ k : ℕ,
            Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m), pfDensity m t := by
          rw [iUnion_pfPeriod_Ico_eq_Ici hm]
      _ = ∑' k : ℕ,
            ∫ t in Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m),
              pfDensity m t :=
          MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ico)
            (pairwise_disjoint_pfPeriod_Ico m) (integrable_pfDensity (by omega)).integrableOn
      _ = ∑' k : ℕ,
            (pfGeomParam m) ^ k * ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m u := by
          refine tsum_congr fun k ↦ setIntegral_pfDensity_cell_eq_mul_baseCell hm k
      _ = (∑' k : ℕ, (pfGeomParam m) ^ k) *
            ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m u := tsum_mul_right
  rw [tsum_geometric_of_lt_one (pfGeomParam_pos m).le (pfGeomParam_lt_one hm)] at hsum_cells
  have hne : 1 - pfGeomParam m ≠ 0 := (sub_pos.mpr (pfGeomParam_lt_one hm)).ne'
  calc
    ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m u =
        (1 - pfGeomParam m) *
          ((1 - pfGeomParam m)⁻¹ * ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensity m u) := by
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ = (1 - pfGeomParam m) * 1 := by rw [← hsum_cells]
    _ = 1 - pfGeomParam m := mul_one _

/-- Cell mass `∫ t in [k h_m, (k + 1) h_m), f_m(t) dt = (1 - q_m) q_m^k` for `2 ≤ m`. -/
theorem integral_pfDensity_cell {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∫ t in Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m), pfDensity m t =
      (1 - pfGeomParam m) * (pfGeomParam m) ^ k := by
  rw [setIntegral_pfDensity_cell_eq_mul_baseCell hm k, integral_pfDensity_baseCell hm, mul_comm]

/-- Total integral `∫ u, pfBaseCellDensity m u = 1` for `2 ≤ m`. -/
theorem integral_pfBaseCellDensity {m : ℕ} (hm : 2 ≤ m) :
    ∫ u : ℝ, pfBaseCellDensity m u = 1 := by
  have hden : 0 < 1 - pfGeomParam m := sub_pos.mpr (pfGeomParam_lt_one hm)
  have hind :
      pfBaseCellDensity m =
        (Set.Ico (0 : ℝ) (pfPeriod m)).indicator
          (fun u ↦ (1 - pfGeomParam m)⁻¹ * pfDensity m u) := by
    ext u
    by_cases hu : u ∈ Set.Ico (0 : ℝ) (pfPeriod m)
    · rw [Set.indicator_of_mem hu, pfBaseCellDensity_eq_pfDensity_div_of_mem_Ico hu, div_eq_inv_mul]
    · simp [hu]
  rw [hind, integral_indicator measurableSet_Ico, integral_const_mul,
    integral_pfDensity_baseCell hm, inv_mul_cancel₀ hden.ne']

/-- `pfBaseCellMeasure m` is a probability measure on `ℝ` for every `2 ≤ m`. -/
theorem isProbabilityMeasure_pfBaseCellMeasure {m : ℕ} (hm : 2 ≤ m) :
    IsProbabilityMeasure (pfBaseCellMeasure m) where
  measure_univ := by
    rw [pfBaseCellMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pfBaseCellDensity hm)
        (Eventually.of_forall (pfBaseCellDensity_nonneg hm)),
      integral_pfBaseCellDensity hm, ENNReal.ofReal_one]

/-! ### 3. Exact Geometric Distributional Decomposition -/

/-- Geometric success probability `p_m = 1 - q_m ∈ [0, 1]` for `2 ≤ m`. -/
noncomputable def pfGeomSuccessProb {m : ℕ} (hm : 2 ≤ m) : unitInterval :=
  ⟨1 - pfGeomParam m,
    ⟨by linarith [pfGeomParam_lt_one hm], by linarith [pfGeomParam_pos m]⟩⟩

/-- Coercion `(pfGeomSuccessProb hm : ℝ) = 1 - pfGeomParam m`. -/
@[simp] theorem coe_pfGeomSuccessProb {m : ℕ} (hm : 2 ≤ m) :
    (pfGeomSuccessProb hm : ℝ) = 1 - pfGeomParam m := rfl

/-- Failure probability `1 - (pfGeomSuccessProb hm : ℝ) = pfGeomParam m`. -/
theorem one_sub_coe_pfGeomSuccessProb {m : ℕ} (hm : 2 ≤ m) :
    1 - (pfGeomSuccessProb hm : ℝ) = pfGeomParam m := by
  simp [pfGeomSuccessProb]

/-- Nonvanishing of `pfGeomSuccessProb hm` for `2 ≤ m`. -/
theorem pfGeomSuccessProb_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    pfGeomSuccessProb hm ≠ 0 := by
  intro h0
  have hval : (pfGeomSuccessProb hm : ℝ) = 0 := congrArg Subtype.val h0
  linarith [coe_pfGeomSuccessProb hm, pfGeomParam_lt_one hm]

/-- Independent product law of `(Y_m, K_m)` on `ℝ × ℕ` for `2 ≤ m`. -/
noncomputable def pfDecompJointMeasure {m : ℕ} (hm : 2 ≤ m) : Measure (ℝ × ℕ) :=
  (pfBaseCellMeasure m).prod (ProbabilityTheory.geometricMeasure (pfGeomSuccessProb hm))

/-- `pfDecompJointMeasure hm` is a probability measure on `ℝ × ℕ`. -/
theorem isProbabilityMeasure_pfDecompJointMeasure {m : ℕ} (hm : 2 ≤ m) :
    IsProbabilityMeasure (pfDecompJointMeasure hm) := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  unfold pfDecompJointMeasure
  infer_instance

/-- Under `pfDecompJointMeasure hm`, the base-cell coordinate `Y_m` and cell index `K_m` are
independent. -/
theorem indepFun_fst_snd_pfDecompJointMeasure {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℕ → ℝ) Prod.snd (pfDecompJointMeasure hm) := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  exact ProbabilityTheory.indepFun_prod measurable_id measurable_id

/-- First marginal of `pfDecompJointMeasure hm` is `pfBaseCellMeasure m`. -/
theorem map_fst_pfDecompJointMeasure {m : ℕ} (hm : 2 ≤ m) :
    (pfDecompJointMeasure hm).map Prod.fst = pfBaseCellMeasure m := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  simp [pfDecompJointMeasure]

/-- Second marginal of `pfDecompJointMeasure hm` is `geometricMeasure (pfGeomSuccessProb hm)`. -/
theorem map_snd_pfDecompJointMeasure {m : ℕ} (hm : 2 ≤ m) :
    (pfDecompJointMeasure hm).map Prod.snd =
      ProbabilityTheory.geometricMeasure (pfGeomSuccessProb hm) := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  simp [pfDecompJointMeasure]

private lemma lintegral_baseCell_cell_term {m : ℕ} (hm : 2 ≤ m) {s : Set ℝ}
    (hs : MeasurableSet s) (k : ℕ) :
    ENNReal.ofReal ((pfGeomParam m) ^ k * (1 - pfGeomParam m)) *
        pfBaseCellMeasure m {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s} =
      ∫⁻ t in Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m) ∩ s,
        ENNReal.ofReal (pfDensity m t) := by
  have hden_pos : 0 < 1 - pfGeomParam m := sub_pos.mpr (pfGeomParam_lt_one hm)
  have hmeas_pre : MeasurableSet {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s} :=
    hs.preimage (by fun_prop)
  rw [pfBaseCellMeasure_def, withDensity_apply _ hmeas_pre,
    ← lintegral_const_mul _ (Measurable.ennreal_ofReal (measurable_pfBaseCellDensity m))]
  have hsupp :
      ∫⁻ u in {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s},
          ENNReal.ofReal ((pfGeomParam m) ^ k * (1 - pfGeomParam m)) *
            ENNReal.ofReal (pfBaseCellDensity m u) =
        ∫⁻ u in Set.Ico (0 : ℝ) (pfPeriod m) ∩ {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s},
          ENNReal.ofReal (pfDensity m ((k : ℝ) * pfPeriod m + u)) := by
    rw [← lintegral_indicator hmeas_pre,
      ← lintegral_indicator (measurableSet_Ico.inter hmeas_pre)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hmem : u ∈ Set.Ico (0 : ℝ) (pfPeriod m) ∩ {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s}
    · have hmem1 : u ∈ {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s} := hmem.2
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem1,
        pfBaseCellDensity_eq_pfDensity_div_of_mem_Ico hmem.1]
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (pfGeomParam_pos m).le k) hden_pos.le),
        pfDensity_add_nat_mul_pfPeriod hm k hmem.1.1]
      congr 1
      field_simp [hden_pos.ne']
    · by_cases hmem2 : u ∈ {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s}
      · have hnotIco : u ∉ Set.Ico (0 : ℝ) (pfPeriod m) := fun hIco ↦ hmem ⟨hIco, hmem2⟩
        simp [hmem, hmem2, pfBaseCellDensity_of_notMem_Ico hnotIco]
      · simp [hmem, hmem2]
  rw [hsupp]
  have hpre_cell :
      (fun u : ℝ ↦ (k : ℝ) * pfPeriod m + u) ⁻¹'
          (Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m) ∩ s) =
        Set.Ico (0 : ℝ) (pfPeriod m) ∩ {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq]
    push_cast
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      simpa [add_comm] using h3
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      simpa [add_comm] using h3
  rw [← hpre_cell,
    (measurePreserving_add_left volume ((k : ℝ) * pfPeriod m)).setLIntegral_comp_preimage
      (measurableSet_Ico.inter hs)
      (Measurable.ennreal_ofReal (measurable_pfDensity m))]

/-- Exact distributional identity `Y_m + K_m h_m =^d X_m` (`\label{lem:geom}`) for `2 ≤ m`. -/
theorem map_add_mul_pfPeriod_pfDecompJointMeasure {m : ℕ} (hm : 2 ≤ m) :
    (pfDecompJointMeasure hm).map (fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) =
      pfMeasure m := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  ext s hs
  have hφ : Measurable (fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) := by fun_prop
  rw [Measure.map_apply hφ hs, pfDecompJointMeasure, Measure.prod_apply (hs.preimage hφ),
    ProbabilityTheory.geometricMeasure_eq (pfGeomSuccessProb_ne_zero hm)]
  have hsum :
      ∫⁻ x : ℝ,
          (Measure.sum fun n : ℕ ↦
            ENNReal.ofReal ((1 - (pfGeomSuccessProb hm : ℝ)) ^ n * (pfGeomSuccessProb hm : ℝ)) •
              Measure.dirac n)
            (Prod.mk x ⁻¹' ((fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) ⁻¹' s))
          ∂pfBaseCellMeasure m =
        ∑' k : ℕ,
          ∫⁻ t in Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m) ∩ s,
            ENNReal.ofReal (pfDensity m t) := by
    have hpre_meas :
        ∀ x : ℝ,
          MeasurableSet (Prod.mk x ⁻¹'
            ((fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) ⁻¹' s)) :=
      fun x ↦ (hs.preimage hφ).preimage measurable_prodMk_left
    simp_rw [Measure.sum_apply _ (hpre_meas _), smul_apply, smul_eq_mul]
    rw [lintegral_tsum (fun k ↦
      ((measurable_measure_prodMk_left (hs.preimage hφ)).const_mul _).aemeasurable)]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left (hs.preimage hφ))]
    have hdir :
        ∫⁻ x : ℝ,
            (Measure.dirac k)
              (Prod.mk x ⁻¹' ((fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) ⁻¹' s))
            ∂pfBaseCellMeasure m =
          pfBaseCellMeasure m {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s} := by
      have hset :
          (fun x : ℝ ↦
              (Measure.dirac k)
                (Prod.mk x ⁻¹' ((fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) ⁻¹' s))) =
            ({u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s}).indicator 1 := by
        ext x
        by_cases hx : x + (k : ℝ) * pfPeriod m ∈ s <;> simp [hx]
      rw [hset, lintegral_indicator (s := {u : ℝ | u + (k : ℝ) * pfPeriod m ∈ s})
          (hs.preimage (by fun_prop)) (1 : ℝ → ℝ≥0∞)]
      simp
    rw [hdir]
    simpa only [one_sub_coe_pfGeomSuccessProb hm, coe_pfGeomSuccessProb hm, sub_sub_cancel] using
      lintegral_baseCell_cell_term hm hs k
  rw [hsum]
  have hdisj :
      Pairwise (Disjoint on fun k : ℕ ↦
        Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m) ∩ s) :=
    fun i j hij ↦ (pairwise_disjoint_pfPeriod_Ico m hij).mono
      Set.inter_subset_left Set.inter_subset_left
  have hunion :
      (⋃ k : ℕ, Set.Ico ((k : ℝ) * pfPeriod m) (((k + 1 : ℕ) : ℝ) * pfPeriod m) ∩ s) =
        Set.Ici (0 : ℝ) ∩ s := by
    rw [← Set.iUnion_inter, iUnion_pfPeriod_Ico_eq_Ici hm]
  rw [← MeasureTheory.lintegral_iUnion (fun _ ↦ measurableSet_Ico.inter hs) hdisj,
    hunion, pfMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator (measurableSet_Ici.inter hs)]
  refine lintegral_congr fun t ↦ ?_
  by_cases hts : t ∈ s
  · by_cases ht0 : 0 ≤ t
    · have hmem : t ∈ Set.Ici (0 : ℝ) ∩ s := ⟨ht0, hts⟩
      simp [hmem, hts]
    · have hnot : t ∉ Set.Ici (0 : ℝ) ∩ s := fun h ↦ ht0 h.1
      simp [hnot, hts, pfDensity_of_neg (not_le.mp ht0)]
  · have hnot : t ∉ Set.Ici (0 : ℝ) ∩ s := fun h ↦ hts h.2
    simp [hnot, hts]

/-! ### 4. Mean and Variance Decompositions -/

/-- The base-cell distribution `pfBaseCellMeasure m` has finite second moment (`MemLp id 2`). -/
theorem memLp_id_pfBaseCellMeasure {m : ℕ} (hm : 2 ≤ m) :
    MemLp (id : ℝ → ℝ) 2 (pfBaseCellMeasure m) := by
  let instBase : IsProbabilityMeasure (pfBaseCellMeasure m) :=
    isProbabilityMeasure_pfBaseCellMeasure hm
  refine memLp_of_bounded (a := 0) (b := pfPeriod m) ?_ aestronglyMeasurable_id 2
  rw [ae_iff]
  have hsub : {u : ℝ | ¬ (u : ℝ) ∈ Set.Icc (0 : ℝ) (pfPeriod m)} ⊆
      (Set.Ico (0 : ℝ) (pfPeriod m))ᶜ :=
    fun u hu hIco ↦ hu (Set.Ico_subset_Icc_self hIco)
  refine measure_mono_null hsub ?_
  rw [pfBaseCellMeasure_def, withDensity_apply _ measurableSet_Ico.compl,
    setLIntegral_eq_zero_iff measurableSet_Ico.compl
      (Measurable.ennreal_ofReal (measurable_pfBaseCellDensity m))]
  exact Eventually.of_forall fun u hu ↦ by simp [pfBaseCellDensity_of_notMem_Ico hu]

private lemma memLp_cast_mul_pfPeriod_geometricMeasure {m : ℕ} (hm : 2 ≤ m) :
    MemLp (fun k : ℕ ↦ (k : ℝ) * pfPeriod m) 2
      (ProbabilityTheory.geometricMeasure (pfGeomSuccessProb hm)) := by
  let p := pfGeomSuccessProb hm
  have hp_ne : p ≠ 0 := pfGeomSuccessProb_ne_zero hm
  have hnb :
      MemLp (id : ℝ → ℝ) 2 ((ProbabilityTheory.geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp_ne]
    exact TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  have hcast : MemLp (Nat.cast : ℕ → ℝ) 2 (ProbabilityTheory.geometricMeasure p) :=
    (MeasurableEmbedding.natCast (α := ℝ)).memLp_map_measure_iff.mp hnb
  exact hcast.mul_const (pfPeriod m)

/-- The PF-CME distribution `pfMeasure m` has finite second moment (`MemLp id 2`) for `2 ≤ m`. -/
theorem memLp_id_pfMeasure {m : ℕ} (hm : 2 ≤ m) :
    MemLp (id : ℝ → ℝ) 2 (pfMeasure m) := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  have hX : MemLp (fun z : ℝ × ℕ ↦ z.1) 2 (pfDecompJointMeasure hm) :=
    (memLp_id_pfBaseCellMeasure hm).comp_fst _
  have hZ : MemLp (fun z : ℝ × ℕ ↦ (z.2 : ℝ) * pfPeriod m) 2 (pfDecompJointMeasure hm) :=
    (memLp_cast_mul_pfPeriod_geometricMeasure hm).comp_snd _
  have hsum : MemLp (fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) 2
      (pfDecompJointMeasure hm) := hX.add hZ
  rw [← map_add_mul_pfPeriod_pfDecompJointMeasure hm]
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr hsum

/-- Exact mean decomposition `𝔼[X_m] = 𝔼[Y_m] + h_m q_m / (1 - q_m)` for `2 ≤ m`. -/
theorem integral_id_pfMeasure_eq {m : ℕ} (hm : 2 ≤ m) :
    ∫ x, x ∂(pfMeasure m) =
      (∫ y, y ∂(pfBaseCellMeasure m)) + pfPeriod m * pfGeomParam m / (1 - pfGeomParam m) := by
  let instBase : IsProbabilityMeasure (pfBaseCellMeasure m) :=
    isProbabilityMeasure_pfBaseCellMeasure hm
  let instJoint : IsProbabilityMeasure (pfDecompJointMeasure hm) :=
    isProbabilityMeasure_pfDecompJointMeasure hm
  have hX : Integrable (fun z : ℝ × ℕ ↦ z.1) (pfDecompJointMeasure hm) :=
    ((memLp_id_pfBaseCellMeasure hm).comp_fst _).integrable one_le_two
  have hZ : Integrable (fun z : ℝ × ℕ ↦ (z.2 : ℝ) * pfPeriod m) (pfDecompJointMeasure hm) :=
    ((memLp_cast_mul_pfPeriod_geometricMeasure hm).comp_snd _).integrable one_le_two
  rw [← map_add_mul_pfPeriod_pfDecompJointMeasure hm,
    integral_map (by fun_prop) (by fun_prop),
    integral_add hX hZ]
  have h1 : ∫ z : ℝ × ℕ, z.1 ∂(pfDecompJointMeasure hm) = ∫ y, y ∂(pfBaseCellMeasure m) := by
    rw [← map_fst_pfDecompJointMeasure hm,
      integral_map (φ := Prod.fst) (by fun_prop) (by fun_prop)]
  have h2 :
      ∫ z : ℝ × ℕ, (z.2 : ℝ) * pfPeriod m ∂(pfDecompJointMeasure hm) =
        pfPeriod m * pfGeomParam m / (1 - pfGeomParam m) := by
    have hmap_snd :
        ∫ z : ℝ × ℕ, (z.2 : ℝ) * pfPeriod m ∂(pfDecompJointMeasure hm) =
          ∫ k : ℕ, (k : ℝ) * pfPeriod m ∂((pfDecompJointMeasure hm).map Prod.snd) :=
      (integral_map (φ := Prod.snd) (f := fun k : ℕ ↦ (k : ℝ) * pfPeriod m)
        (by fun_prop) (by fun_prop)).symm
    rw [hmap_snd, map_snd_pfDecompJointMeasure hm, integral_mul_const]
    have hcast :
        ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.geometricMeasure (pfGeomSuccessProb hm)) =
          ∫ x, x ∂((ProbabilityTheory.geometricMeasure (pfGeomSuccessProb hm)).map
            (Nat.cast : ℕ → ℝ)) := by
      rw [integral_map (φ := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)]
    rw [hcast, TauCeti.Probability.integral_id_map_cast_geometricMeasure,
      one_sub_coe_pfGeomSuccessProb hm, coe_pfGeomSuccessProb hm]
    ring
  rw [h1, h2]

/-- Exact variance decomposition `Var(X_m) = Var(Y_m) + h_m^2 q_m / (1 - q_m)^2`
(`\label{eq:var_decomp}`) for `2 ≤ m`. -/
theorem variance_id_pfMeasure_eq {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.variance id (pfMeasure m) =
      ProbabilityTheory.variance id (pfBaseCellMeasure m) +
        (pfPeriod m) ^ 2 * pfGeomParam m / (1 - pfGeomParam m) ^ 2 := by
  let instBase : IsProbabilityMeasure (pfBaseCellMeasure m) :=
    isProbabilityMeasure_pfBaseCellMeasure hm
  let instJoint : IsProbabilityMeasure (pfDecompJointMeasure hm) :=
    isProbabilityMeasure_pfDecompJointMeasure hm
  let μ : Measure ℝ := pfBaseCellMeasure m
  let ν : Measure ℕ := ProbabilityTheory.geometricMeasure (pfGeomSuccessProb hm)
  have hmp_sum :
      MeasurePreserving (fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m)
        (μ.prod ν) (pfMeasure m) :=
    ⟨by fun_prop, map_add_mul_pfPeriod_pfDecompJointMeasure hm⟩
  have hmp_cast :
      MeasurePreserving (Nat.cast : ℕ → ℝ) ν (ν.map (Nat.cast : ℕ → ℝ)) :=
    ⟨by fun_prop, rfl⟩
  have hcast :
      ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) ν =
        ProbabilityTheory.variance id (ν.map (Nat.cast : ℕ → ℝ)) := by
    simpa [Function.comp_def] using hmp_cast.variance_fun_comp aestronglyMeasurable_id.aemeasurable
  have hX_mem : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_pfBaseCellMeasure hm
  have hY_mem : MemLp (fun k : ℕ ↦ (k : ℝ) * pfPeriod m) 2 ν :=
    memLp_cast_mul_pfPeriod_geometricMeasure hm
  have hadd_prod :
      ProbabilityTheory.variance (fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m) (μ.prod ν) =
        ProbabilityTheory.variance id μ +
          ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ) * pfPeriod m) ν :=
    ProbabilityTheory.variance_add_prod (X := (id : ℝ → ℝ))
      (Y := fun k : ℕ ↦ (k : ℝ) * pfPeriod m) (μ := μ) (ν := ν) hX_mem hY_mem
  calc
    ProbabilityTheory.variance id (pfMeasure m) =
        ProbabilityTheory.variance (fun z : ℝ × ℕ ↦ z.1 + (z.2 : ℝ) * pfPeriod m)
          (μ.prod ν) := by
      simpa [Function.comp_def] using
        (hmp_sum.variance_fun_comp aestronglyMeasurable_id.aemeasurable).symm
    _ = ProbabilityTheory.variance id μ +
          ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ) * pfPeriod m) ν := hadd_prod
    _ = ProbabilityTheory.variance id μ +
          ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) ν * (pfPeriod m) ^ 2 := by
      rw [ProbabilityTheory.variance_mul_const]
    _ = ProbabilityTheory.variance id μ +
          (pfPeriod m) ^ 2 * pfGeomParam m / (1 - pfGeomParam m) ^ 2 := by
      rw [hcast, TauCeti.Probability.variance_id_map_cast_geometricMeasure,
        one_sub_coe_pfGeomSuccessProb hm, coe_pfGeomSuccessProb hm]
      ring

/-! ### 5. Shifted Base-Cell Moment Integrals -/

/-- Shifted unnormalized base-cell normalization integral `A_m`. -/
noncomputable def pfBaseNormIntegral (m : ℕ) : ℝ :=
  (Real.exp (-1) / pfFreq m) *
    ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
      Real.exp (-x / pfFreq m) * poweredFejerKernel m x

/-- Shifted unnormalized base-cell first centered moment integral `N_{1,m}`. -/
noncomputable def pfBaseFirstMomentIntegral (m : ℕ) : ℝ :=
  (Real.exp (-1) / (pfFreq m) ^ 2) *
    ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
      x * Real.exp (-x / pfFreq m) * poweredFejerKernel m x

/-- Shifted unnormalized base-cell second centered moment integral `N_{2,m}`. -/
noncomputable def pfBaseSecondMomentIntegral (m : ℕ) : ℝ :=
  (Real.exp (-1) / (pfFreq m) ^ 3) *
    ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
      x ^ 2 * Real.exp (-x / pfFreq m) * poweredFejerKernel m x

private lemma setIntegral_sub_one_pow_mul_pfDensityUnnorm {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), (u - 1) ^ j * pfDensityUnnorm m u =
      (Real.exp (-1) / (pfFreq m) ^ (j + 1)) *
        ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
          x ^ j * Real.exp (-x / pfFreq m) * poweredFejerKernel m x := by
  have hfreq_pos : 0 < pfFreq m := pfFreq_pos hm
  have hper_pos : 0 < pfPeriod m := pfPeriod_pos hm
  have hfreq_per : pfFreq m * pfPeriod m = 2 * Real.pi := pfFreq_mul_pfPeriod hm
  have hlow : (pfFreq m)⁻¹ * (-pfFreq m) + 1 = 0 := by
    field_simp [hfreq_pos.ne']
    ring
  have hhigh : (pfFreq m)⁻¹ * (2 * Real.pi - pfFreq m) + 1 = pfPeriod m := by
    rw [← hfreq_per]
    field_simp [hfreq_pos.ne']
    ring
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hper_pos.le]
  have hcov :
      ∫ x in (-pfFreq m)..(2 * Real.pi - pfFreq m),
          (((pfFreq m)⁻¹ * x + 1) - 1) ^ j * pfDensityUnnorm m ((pfFreq m)⁻¹ * x + 1) =
        ((pfFreq m)⁻¹)⁻¹ •
          ∫ u in ((pfFreq m)⁻¹ * (-pfFreq m) + 1)..((pfFreq m)⁻¹ * (2 * Real.pi - pfFreq m) + 1),
            (u - 1) ^ j * pfDensityUnnorm m u :=
    intervalIntegral.integral_comp_mul_add
      (fun u ↦ (u - 1) ^ j * pfDensityUnnorm m u) (inv_ne_zero hfreq_pos.ne') 1
  rw [hlow, hhigh, inv_inv, smul_eq_mul] at hcov
  have hinterval_le : -pfFreq m ≤ 2 * Real.pi - pfFreq m := by linarith [Real.pi_pos]
  calc
    ∫ u in (0 : ℝ)..(pfPeriod m), (u - 1) ^ j * pfDensityUnnorm m u =
        (pfFreq m)⁻¹ *
          ∫ x in (-pfFreq m)..(2 * Real.pi - pfFreq m),
            (((pfFreq m)⁻¹ * x + 1) - 1) ^ j * pfDensityUnnorm m ((pfFreq m)⁻¹ * x + 1) := by
      rw [hcov, ← mul_assoc, inv_mul_cancel₀ hfreq_pos.ne', one_mul]
    _ = (pfFreq m)⁻¹ *
          ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
            (((pfFreq m)⁻¹ * x + 1) - 1) ^ j * pfDensityUnnorm m ((pfFreq m)⁻¹ * x + 1) := by
      rw [intervalIntegral.integral_of_le hinterval_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = (pfFreq m)⁻¹ *
          ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
            (Real.exp (-1) / (pfFreq m) ^ j) *
              (x ^ j * Real.exp (-x / pfFreq m) * poweredFejerKernel m x) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [pfDensityUnnorm_def]
      have harg : pfFreq m * (((pfFreq m)⁻¹ * x + 1) - 1) = x := by
        field_simp [hfreq_pos.ne']
        ring
      have hexp :
          Real.exp (-((pfFreq m)⁻¹ * x + 1)) = Real.exp (-1) * Real.exp (-x / pfFreq m) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hfreq_pos.ne']
        ring
      have hpow : (((pfFreq m)⁻¹ * x + 1) - 1) ^ j = x ^ j / (pfFreq m) ^ j := by
        have hsub : ((pfFreq m)⁻¹ * x + 1) - 1 = x / pfFreq m := by
          field_simp [hfreq_pos.ne']
          ring
        rw [hsub, div_pow]
      rw [harg, hexp, hpow]
      ring
    _ = (Real.exp (-1) / (pfFreq m) ^ (j + 1)) *
          ∫ x in Set.Ioo (-pfFreq m) (2 * Real.pi - pfFreq m),
            x ^ j * Real.exp (-x / pfFreq m) * poweredFejerKernel m x := by
      rw [integral_const_mul, pow_succ]
      ring

private lemma setIntegral_pfDensityUnnorm_baseCell {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), pfDensityUnnorm m u = pfBaseNormIntegral m := by
  simpa [pfBaseNormIntegral] using setIntegral_sub_one_pow_mul_pfDensityUnnorm hm 0

private lemma setIntegral_sub_one_mul_pfDensityUnnorm_baseCell {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), (u - 1) * pfDensityUnnorm m u =
      pfBaseFirstMomentIntegral m := by
  simpa [pfBaseFirstMomentIntegral] using setIntegral_sub_one_pow_mul_pfDensityUnnorm hm 1

private lemma setIntegral_sub_one_sq_mul_pfDensityUnnorm_baseCell {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in Set.Ico (0 : ℝ) (pfPeriod m), (u - 1) ^ 2 * pfDensityUnnorm m u =
      pfBaseSecondMomentIntegral m := by
  simpa [pfBaseSecondMomentIntegral] using setIntegral_sub_one_pow_mul_pfDensityUnnorm hm 2

private lemma pfNormConst_mul_pfBaseNormIntegral {m : ℕ} (hm : 2 ≤ m) :
    pfNormConst m * pfBaseNormIntegral m = 1 - pfGeomParam m := by
  rw [← setIntegral_pfDensityUnnorm_baseCell hm, ← integral_const_mul,
    ← integral_pfDensity_baseCell hm]
  refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
  exact (pfDensity_of_nonneg hu.1).symm

/-- Strict positivity `0 < pfBaseNormIntegral m` for `2 ≤ m`. -/
theorem pfBaseNormIntegral_pos {m : ℕ} (hm : 2 ≤ m) : 0 < pfBaseNormIntegral m := by
  have hprod : 0 < pfNormConst m * pfBaseNormIntegral m := by
    rw [pfNormConst_mul_pfBaseNormIntegral hm]
    exact sub_pos.mpr (pfGeomParam_lt_one hm)
  exact pos_of_mul_pos_right hprod (pfNormConst_pos (by omega)).le

private lemma integral_sub_one_pow_pfBaseCellMeasure {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    ∫ y, (y - 1) ^ j ∂(pfBaseCellMeasure m) =
      (∫ u in Set.Ico (0 : ℝ) (pfPeriod m), (u - 1) ^ j * pfDensityUnnorm m u) /
        pfBaseNormIntegral m := by
  rw [pfBaseCellMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal (measurable_pfBaseCellDensity m))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      ∫ u, (ENNReal.ofReal (pfBaseCellDensity m u)).toReal • (u - 1) ^ j =
        ∫ u, (Set.Ico (0 : ℝ) (pfPeriod m)).indicator
          (fun u ↦ (pfNormConst m / (1 - pfGeomParam m)) *
            ((u - 1) ^ j * pfDensityUnnorm m u)) u := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [ENNReal.toReal_ofReal (pfBaseCellDensity_nonneg hm u), smul_eq_mul]
    by_cases hu : u ∈ Set.Ico (0 : ℝ) (pfPeriod m)
    · simp only [hu, pfBaseCellDensity_of_mem_Ico, Set.indicator_of_mem]
      ring
    · simp [hu]
  rw [hcongr, integral_indicator measurableSet_Ico, integral_const_mul,
    ← pfNormConst_mul_pfBaseNormIntegral hm]
  have hnorm_ne : pfNormConst m ≠ 0 := (pfNormConst_pos (by omega)).ne'
  have hbase_ne : pfBaseNormIntegral m ≠ 0 := (pfBaseNormIntegral_pos hm).ne'
  field_simp [hnorm_ne, hbase_ne]

/-- Centered first moment identity `𝔼[Y_m] - 1 = N_{1,m} / A_m` for `2 ≤ m`. -/
theorem integral_id_pfBaseCellMeasure_sub_one {m : ℕ} (hm : 2 ≤ m) :
    ∫ y, y ∂(pfBaseCellMeasure m) - 1 =
      pfBaseFirstMomentIntegral m / pfBaseNormIntegral m := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  have hint : Integrable (fun y : ℝ ↦ y) (pfBaseCellMeasure m) :=
    (memLp_id_pfBaseCellMeasure hm).integrable one_le_two
  have hsub : ∫ y, y ∂(pfBaseCellMeasure m) - 1 = ∫ y, (y - 1) ∂(pfBaseCellMeasure m) := by
    rw [integral_sub hint (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  rw [hsub]
  simpa [setIntegral_sub_one_mul_pfDensityUnnorm_baseCell hm] using
    integral_sub_one_pow_pfBaseCellMeasure hm 1

/-- Exact base-cell variance formula `Var(Y_m) = N_{2,m} / A_m - (N_{1,m} / A_m)^2` for `2 ≤ m`. -/
theorem variance_id_pfBaseCellMeasure_eq {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.variance id (pfBaseCellMeasure m) =
      pfBaseSecondMomentIntegral m / pfBaseNormIntegral m -
        (pfBaseFirstMomentIntegral m / pfBaseNormIntegral m) ^ 2 := by
  have := isProbabilityMeasure_pfBaseCellMeasure hm
  have hmem := memLp_id_pfBaseCellMeasure hm
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable]
  simp only [id_eq]
  set c : ℝ := ∫ y, y ∂(pfBaseCellMeasure m)
  have hc1 : c - 1 = pfBaseFirstMomentIntegral m / pfBaseNormIntegral m :=
    integral_id_pfBaseCellMeasure_sub_one hm
  have hint : Integrable (fun y : ℝ ↦ y) (pfBaseCellMeasure m) :=
    hmem.integrable one_le_two
  have h1 : ∫ y, (y - 1) ∂(pfBaseCellMeasure m) = c - 1 := by
    rw [integral_sub hint (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, one_smul]
  have h2 : ∫ y, (y - 1) ^ 2 ∂(pfBaseCellMeasure m) =
      pfBaseSecondMomentIntegral m / pfBaseNormIntegral m := by
    simpa [setIntegral_sub_one_sq_mul_pfDensityUnnorm_baseCell hm] using
      integral_sub_one_pow_pfBaseCellMeasure hm 2
  have hint2 : Integrable (fun y : ℝ ↦ (y - 1) ^ 2) (pfBaseCellMeasure m) := by
    simpa using (hmem.sub (memLp_const (1 : ℝ))).integrable_sq
  have hint1 : Integrable (fun y : ℝ ↦ 2 * (c - 1) * (y - 1)) (pfBaseCellMeasure m) :=
    (hint.sub (integrable_const (1 : ℝ))).const_mul (2 * (c - 1))
  have hexp :
      ∫ y, (y - c) ^ 2 ∂(pfBaseCellMeasure m) =
        ∫ y, ((y - 1) ^ 2 - 2 * (c - 1) * (y - 1) + (c - 1) ^ 2) ∂(pfBaseCellMeasure m) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hexp,
    integral_add (f := fun y : ℝ ↦ (y - 1) ^ 2 - 2 * (c - 1) * (y - 1))
      (g := fun _ : ℝ ↦ (c - 1) ^ 2) (hint2.sub hint1) (integrable_const ((c - 1) ^ 2)),
    integral_sub (f := fun y : ℝ ↦ (y - 1) ^ 2) (g := fun y : ℝ ↦ 2 * (c - 1) * (y - 1))
      hint2 hint1,
    integral_const_mul, integral_const, probReal_univ, one_smul, h2, h1, hc1]
  ring

end Papers.arxiv_2604_26304

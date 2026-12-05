module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "The HyperFrog
   Cryptosystem: High-Genus Voxel Topology as a Trapdoor for Post-Quantum KEMs",
   arXiv:2603.23505, https://arxiv.org/abs/2603.23505, DOI:
   https://doi.org/10.5281/zenodo.18502099. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.CenteredBinomial
public import CslibFrontier.Probability.Product
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_23505.VoxelGraph

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Centered Binomial Noise, Exact Variance Accounting, and Decoding Tail Bounds

This module formalizes the probabilistic correctness analysis in Section 8 of
Victor Duarte Melo's preprint `arXiv:2603.23505` (HyperFrog v36.0):

* the centered binomial distribution `CBD_η` via `Cslib.ProbComp.sampleCenteredBinomial`
  and its finite-carrier realization `BoundedNoise η` (for `η = 4`, support `[-4, 4]`),
* exact moments `𝔼[CBD_η] = 0` and `Var(CBD_η) = η / 2` (hence `Var(CBD_4) = 2`),
* the bit-decoding total noise `η_j = ∑_{i ∈ I_j} e_i + e₂^{(j)} - ⟨e₁^{(j)}, s⟩`,
* exact variance decomposition `Var(η_j) = 64 · 2 + 2 + 2048 · 2 = 4226` and
  standard deviation bounds `65.0 < √4226 < 65.01`,
* the deterministic worst-case bound `|η_j| ≤ 8452 < 16384 = q / 4` under `CBD_4`,
  which yields exact zero bit-decoding failure probability,
* general Chebyshev and McDiarmid/Hoeffding bounded-differences tail bounds together
  with the union bound over `k = 256` encapsulated message bits.

## Main definitions

* `Papers.arxiv_2603_23505.BoundedNoise`: integers `z` satisfying `|z| ≤ η`.
* `Papers.arxiv_2603_23505.sampleBoundedCBD`, `cbdPMF`: finite-carrier `CBD_η` sampler.
* `Papers.arxiv_2603_23505.totalNoise`, `NoiseIdx`, `totalNoiseOn`: single-bit noise term `η_j`.

## Main results

* `Papers.arxiv_2603_23505.mean_sampleCenteredBinomial`: `𝔼[CBD_η] = 0`.
* `Papers.arxiv_2603_23505.variance_sampleCenteredBinomial`: `Var(CBD_η) = η / 2`.
* `Papers.arxiv_2603_23505.variance_cbd4`: `Var(CBD_4) = 2`.
* `Papers.arxiv_2603_23505.natAbs_totalNoise_hyperfrog_lt_quarter_q`:
  `|η_j| ≤ 8452 < 16384 = q / 4` deterministically for `CBD_4`.
* `Papers.arxiv_2603_23505.variance_totalNoise_hyperfrog`: `Var(η_j) = 4226`.
* `Papers.arxiv_2603_23505.stdDev_totalNoise_hyperfrog_bounds`: `65.0 < √4226 < 65.01`.
* `Papers.arxiv_2603_23505.chebyshev_totalNoise_hyperfrog`: Chebyshev tail bound.
* `Papers.arxiv_2603_23505.boundedDiff_tail_totalNoise`: McDiarmid/Hoeffding tail bound.
* `Papers.arxiv_2603_23505.bitErrorProb_cbd4_eq_zero`: exact `0` bit error under `CBD_4`.
* `Papers.arxiv_2603_23505.union_bound_kbits`: union bound over `k` encapsulated bits.
-/

public section

namespace Papers.arxiv_2603_23505

open Cslib Cslib.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Finite-Carrier Centered Binomial Noise `BoundedNoise η` -/

/-- Integers bounded in absolute value by `η`, forming the finite support carrier of `CBD_η`. -/
@[ext]
structure BoundedNoise (η : ℕ) where
  /-- The underlying integer noise value. -/
  val : ℤ
  /-- Magnitude bound `|val| ≤ η`. -/
  natAbs_le : val.natAbs ≤ η
  deriving DecidableEq

/-- Explicit equivalence `BoundedNoise η ≃ Fin (2 * η + 1)` shifting `[-η, η]` to `[0, 2η]`. -/
def boundedNoiseEquivFin (η : ℕ) : BoundedNoise η ≃ Fin (2 * η + 1) where
  toFun x := ⟨(x.val + (η : ℤ)).toNat, by have h := x.natAbs_le; omega⟩
  invFun i := ⟨(i.val : ℤ) - (η : ℤ), by have h := i.isLt; omega⟩
  left_inv x := by
    ext
    have h := x.natAbs_le
    simp only
    omega
  right_inv i := by
    ext
    have h := i.isLt
    simp only
    omega

/-- Computable `Fintype` instance on `BoundedNoise η`. -/
instance instFintypeBoundedNoise (η : ℕ) : Fintype (BoundedNoise η) :=
  Fintype.ofEquiv (Fin (2 * η + 1)) (boundedNoiseEquivFin η).symm

/-- `0` is a canonical inhabitant of `BoundedNoise η`. -/
instance instInhabitedBoundedNoise (η : ℕ) : Inhabited (BoundedNoise η) :=
  ⟨⟨0, by simp⟩⟩

/-- Every `BoundedNoise η` has cardinality `2 * η + 1`. -/
theorem card_boundedNoise (η : ℕ) : Fintype.card (BoundedNoise η) = 2 * η + 1 := by
  rw [Fintype.card_congr (boundedNoiseEquivFin η), Fintype.card_fin]

/-- Finite-carrier centered binomial sampler `CBD_η` drawing `2η` fair bits and returning
the difference of true counts in `BoundedNoise η` (`main.tex:218, 238`). -/
noncomputable def sampleBoundedCBD (η : ℕ) : ProbComp (BoundedNoise η) :=
  (fun bits : List Bool ↦
    ⟨((bits.take η).count true : ℤ) - ((bits.drop η).take η).count true, by
      have h1 : (bits.take η).count true ≤ η :=
        (List.count_le_length).trans (List.length_take_le η bits)
      have h2 : ((bits.drop η).take η).count true ≤ η :=
        (List.count_le_length).trans (List.length_take_le η (bits.drop η))
      omega⟩) <$> BitString.sampleList (2 * η)

/-- The `PMF` of `sampleBoundedCBD η`. -/
noncomputable def cbdPMF (η : ℕ) : PMF (BoundedNoise η) :=
  ProbComp.eval (sampleBoundedCBD η)

/-- Mapping `BoundedNoise.val` over `cbdPMF η` recovers `Cslib.ProbComp.sampleCenteredBinomial η`
exactly. -/
theorem map_val_cbdPMF (η : ℕ) :
    (cbdPMF η).map BoundedNoise.val = ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η) := by
  rw [cbdPMF, sampleBoundedCBD, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp,
    Cslib.ProbComp.eval_sampleCenteredBinomial_eq_map]
  ext z
  simp only [PMF.map_apply, Function.comp_def]
  refine tsum_congr fun bits ↦ ?_
  by_cases hlen : bits.length = 2 * η
  · have hdrop : (bits.drop η).take η = bits.drop η := by
      rw [List.take_of_length_le]
      simp [hlen]
      omega
    simp [hdrop]
  · have hzero : BitString.uniformList (2 * η) bits = 0 := by
      have hnot : bits ∉ (BitString.uniformList (2 * η)).support := by
        rw [BitString.mem_support_uniformList_iff]
        exact hlen
      rwa [PMF.mem_support_iff, not_not] at hnot
    simp [hzero]

/-- Every element of `BoundedNoise η` lies in the support of `cbdPMF η`. -/
theorem mem_support_cbdPMF (η : ℕ) (x : BoundedNoise η) : x ∈ (cbdPMF η).support := by
  have hval : x.val ∈ ((cbdPMF η).map BoundedNoise.val).support := by
    rw [map_val_cbdPMF, Cslib.ProbComp.mem_support_sampleCenteredBinomial_iff]
    exact x.natAbs_le
  rcases (PMF.mem_support_map_iff _ _ _).mp hval with ⟨y, hy, hyx⟩
  have hxy : y = x := BoundedNoise.ext hyx
  rwa [← hxy]

/-! ### Exact Mean and Variance of `Cslib.ProbComp.sampleCenteredBinomial η` -/

/-- Independent sum decomposition: `CBD_{η+1} = CBD_η + CBD_1`. -/
private theorem eval_sampleCenteredBinomial_succ (η : ℕ) :
    ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial (η + 1)) =
      (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).bind fun x ↦
        (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).map fun y ↦ x + y := by
  rw [Cslib.ProbComp.eval_sampleCenteredBinomial (η + 1),
    Cslib.ProbComp.eval_sampleCenteredBinomial η,
    Cslib.ProbComp.eval_sampleCenteredBinomial 1]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, BitString.uniformList_succ,
    BitString.uniformList_zero, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.pure_bind,
    PMF.pure_map, Function.comp_def, List.count_cons, List.count_nil, beq_iff_eq,
    Nat.cast_add]
  -- Reorder the four independent uniform draws `(b₁, p', b₂, n')` to `(p', n', b₁, b₂)`
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (BitString.uniformList η)]
  refine congrArg (PMF.bind (BitString.uniformList η)) (funext fun p' ↦ ?_)
  conv_lhs =>
    arg 2; ext b₁
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (BitString.uniformList η)]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (BitString.uniformList η)]
  refine congrArg (PMF.bind (BitString.uniformList η)) (funext fun n' ↦ ?_)
  refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b₁ ↦ ?_)
  refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b₂ ↦ ?_)
  congr 1
  cases b₁ <;> cases b₂ <;> simp <;> ring

/-- Every `CBD_η` has bounded `L²` norm (since its support lies in `[-η, η]`). -/
theorem memLp_sampleCenteredBinomial (η : ℕ) :
    MemLp (fun z : ℤ ↦ (z : ℝ)) 2
      (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (η : ℝ) ?_
  have hae : ∀ᵐ z ∂(ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure,
      z.natAbs ≤ η := by
    rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_zero_iff _ .of_discrete, Set.disjoint_left]
    intro z hz hnot
    exact hnot ((Cslib.ProbComp.mem_support_sampleCenteredBinomial_iff η z).mp hz)
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast hz

/-- `CBD_1` has mean `0`. -/
private theorem mean_cbd1 :
    ∫ z : ℤ, (z : ℝ) ∂(ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).toMeasure = 0 := by
  have hneg := Cslib.ProbComp.map_neg_eval_sampleCenteredBinomial 1
  have hmeas :
      ((ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).toMeasure).map Neg.neg =
        (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_neg, hneg]
  have hint :
      ∫ z : ℤ, (z : ℝ) ∂(ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).toMeasure =
      ∫ z : ℤ, (-z : ℝ) ∂(ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).toMeasure := by
    conv_lhs => rw [← hmeas]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp
  rw [integral_neg] at hint
  linarith

/-- Exact probabilities of `CBD_1` at `1`, `-1`, `0`, and elsewhere. -/
private theorem eval_cbd1_apply (z : ℤ) :
    ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1) z =
      if z = 0 then (1 / 2 : ℝ≥0∞)
      else if z = 1 ∨ z = -1 then (1 / 4 : ℝ≥0∞)
      else 0 := by
  rw [Cslib.ProbComp.eval_sampleCenteredBinomial 1]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, BitString.uniformList_succ,
    BitString.uniformList_zero, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_apply, PMF.pure_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [tsum_fintype, Fintype.sum_bool, List.count_cons, List.count_nil, beq_iff_eq,
    ↓reduceIte, zero_add, Nat.cast_one, sub_self]
  have h22 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 1 / 4 := by
    have h4 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
    rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), h4, one_div]
  have hhalf : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 1 + (2 : ℝ≥0∞)⁻¹ * 0) +
      (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 0 + (2 : ℝ≥0∞)⁻¹ * 1) = 1 / 2 := by
    rw [mul_one, mul_zero, add_zero, zero_add, ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, one_div]
  have hquarter : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 0 + (2 : ℝ≥0∞)⁻¹ * 1) +
      (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 0 + (2 : ℝ≥0∞)⁻¹ * 0) = 1 / 4 := by
    simp only [mul_zero, mul_one, zero_add, add_zero, h22]
  have hquarter' : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 0 + (2 : ℝ≥0∞)⁻¹ * 0) +
      (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 1 + (2 : ℝ≥0∞)⁻¹ * 0) = 1 / 4 := by
    simp only [mul_zero, mul_one, zero_add, add_zero, h22]
  by_cases h0 : z = 0
  · subst h0
    simp only [↓reduceIte]
    exact hhalf
  · by_cases h1 : z = 1
    · subst h1
      simp only [h0, ↓reduceIte, show (1 : ℤ) ≠ -1 by omega, true_or]
      exact hquarter
    · by_cases hm1 : z = -1
      · subst hm1
        simp only [h0, h1, ↓reduceIte, or_true]
        exact hquarter'
      · simp [h0, h1, hm1]

/-- `CBD_1` has exact variance `1 / 2`. -/
private theorem variance_cbd1 :
    ProbabilityTheory.variance (fun z : ℤ ↦ (z : ℝ))
      (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).toMeasure = 1 / 2 := by
  rw [ProbabilityTheory.variance_of_integral_eq_zero (by fun_prop) mean_cbd1,
    PMF.integral_eq_tsum _ _ ((memLp_sampleCenteredBinomial 1).integrable_sq)]
  rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, show (0 : ℤ) ≠ 1 by omega,
      or_self, not_false_eq_true, eval_cbd1_apply, ↓reduceIte, or_true, true_or, smul_eq_mul]
    norm_num
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp [eval_cbd1_apply, hz.1, hz.2.1, hz.2.2]

/-- Every centered binomial distribution `CBD_η` has exact mean `0` (`main.tex:218, 238`). -/
theorem mean_sampleCenteredBinomial (η : ℕ) :
    ∫ z : ℤ, (z : ℝ) ∂(ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure = 0 := by
  have hneg := Cslib.ProbComp.map_neg_eval_sampleCenteredBinomial η
  have hmeas :
      ((ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure).map Neg.neg =
        (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_neg, hneg]
  have hint :
      ∫ z : ℤ, (z : ℝ) ∂(ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure =
      ∫ z : ℤ, (-z : ℝ) ∂(ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure := by
    conv_lhs => rw [← hmeas]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp
  rw [integral_neg] at hint
  linarith

/-- Every centered binomial distribution `CBD_η` has exact variance `η / 2`
(`main.tex:218, 238`). -/
theorem variance_sampleCenteredBinomial (η : ℕ) :
    ProbabilityTheory.variance (fun z : ℤ ↦ (z : ℝ))
      (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η)).toMeasure = (η : ℝ) / 2 := by
  induction η with
  | zero =>
    rw [Cslib.ProbComp.sampleCenteredBinomial_zero, ProbComp.eval_pure, PMF.toMeasure_pure,
      ProbabilityTheory.variance_dirac]
    simp
  | succ k ih =>
    have hmeas :
        (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial (k + 1))).toMeasure =
          ((ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial k)).toMeasure.prod
            (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).toMeasure).map
              (fun p : ℤ × ℤ ↦ p.1 + p.2) := by
      have hbind :
          ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial (k + 1)) =
            ((ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial k)).bind fun x ↦
              (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial 1)).map fun y ↦
                (x, y)).map (fun p : ℤ × ℤ ↦ p.1 + p.2) := by
        rw [eval_sampleCenteredBinomial_succ, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
        rw [PMF.map_comp]
        rfl
      rw [hbind, ← PMF.toMeasure_map _ _ (by fun_prop), Cslib.Probability.PMF.toMeasure_bind_pair]
    rw [hmeas, ProbabilityTheory.variance_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun z : ℤ ↦ (z : ℝ)) ∘ fun p : ℤ × ℤ ↦ p.1 + p.2) =
        fun p : ℤ × ℤ ↦ (p.1 : ℝ) + (p.2 : ℝ) := by
      funext p
      simp
    rw [hcomp, ProbabilityTheory.variance_add_prod (memLp_sampleCenteredBinomial k)
      (memLp_sampleCenteredBinomial 1), ih, variance_cbd1]
    push_cast
    ring

/-- HyperFrog's centered binomial noise `CBD_4` has exact scalar variance `2`
(`main.tex:218, 238`). -/
theorem variance_cbd4 :
    ProbabilityTheory.variance (fun z : ℤ ↦ (z : ℝ))
      (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial cbdParam)).toMeasure = 2 := by
  rw [variance_sampleCenteredBinomial]
  norm_num

/-- Finite-sum expectation identity for `cbdPMF η`: `∑ x, (cbdPMF η x).toReal * x.val = 0`. -/
theorem sum_cbdPMF_val (η : ℕ) :
    ∑ x : BoundedNoise η, (cbdPMF η x).toReal * (x.val : ℝ) = 0 := by
  have htsum :
      ∑' z : ℤ,
        (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η) z).toReal * (z : ℝ) = 0 := by
    have hint := mean_sampleCenteredBinomial η
    rw [PMF.integral_eq_tsum _ _ ((memLp_sampleCenteredBinomial η).integrable one_le_two)] at hint
    simpa only [smul_eq_mul] using hint
  have hsum_img :
      ∑ z ∈ (Finset.univ : Finset (BoundedNoise η)).image BoundedNoise.val,
        (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η) z).toReal * (z : ℝ) = 0 := by
    rw [tsum_eq_sum (s := (Finset.univ : Finset (BoundedNoise η)).image BoundedNoise.val)] at htsum
    · exact htsum
    · intro z hz
      have hzero : ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η) z = 0 := by
        by_contra hne
        have hmem : z.natAbs ≤ η :=
          (Cslib.ProbComp.mem_support_sampleCenteredBinomial_iff η z).mp
            ((PMF.mem_support_iff _ _).mpr hne)
        exact hz (Finset.mem_image.mpr ⟨⟨z, hmem⟩, Finset.mem_univ _, rfl⟩)
      simp [hzero]
  have hsum :
      ∑ x : BoundedNoise η,
        (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial η) x.val).toReal * (x.val : ℝ) =
        0 := by
    rw [Finset.sum_image (by intro a _ b _ h; exact BoundedNoise.ext h)] at hsum_img
    exact hsum_img
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← map_val_cbdPMF, PMF.map_apply]
  congr 2
  symm
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [show x.val ≠ y.val from fun h ↦ hy (BoundedNoise.ext h.symm)]

/-! ### Bit-Decoding Total Noise `η_j` and Deterministic Bound (`main.tex:236–242, 251`) -/

/-- Total bit-decoding noise `η_j = ∑_{i ∈ I} e_i + e₂ - ⟨e₁, s⟩` for a binary secret
`s : Fin N → Bool` and row subset `I ⊆ Fin M` (`main.tex:238, 251`). -/
def totalNoise {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    (e : Fin M → ℤ) (e₁ : Fin N → ℤ) (e₂ : ℤ) : ℤ :=
  (∑ i ∈ I, e i) + e₂ - ∑ r : Fin N, if s r then e₁ r else 0

/-- Modular reduction of `totalNoise` into `ZMod q`. -/
theorem totalNoise_cast_zmod {N M q : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    (e : Fin M → ℤ) (e₁ : Fin N → ℤ) (e₂ : ℤ) :
    (totalNoise I s e e₁ e₂ : ZMod q) =
      (∑ i ∈ I, (e i : ZMod q)) + (e₂ : ZMod q) -
        ∑ r : Fin N, if s r then (e₁ r : ZMod q) else 0 := by
  rw [totalNoise, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases s r <;> simp

/-- Exact value of `totalNoise` when every noise coordinate takes the same integer value `c`. -/
theorem totalNoise_const {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool) (c : ℤ) :
    totalNoise I s (fun _ ↦ c) (fun _ ↦ c) c =
      ((I.card : ℤ) + 1 - (hammingWeight s : ℤ)) * c := by
  rw [totalNoise, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← hammingWeight_eq_card_filter]
  ring

/-- Deterministic worst-case magnitude bound on `totalNoise` when every noise coordinate is
bounded in magnitude by `η`. -/
theorem natAbs_totalNoise_le {N M η : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    (e : Fin M → ℤ) (e₁ : Fin N → ℤ) (e₂ : ℤ)
    (he : ∀ i ∈ I, (e i).natAbs ≤ η) (he₁ : ∀ r, (e₁ r).natAbs ≤ η) (he₂ : e₂.natAbs ≤ η) :
    (totalNoise I s e e₁ e₂).natAbs ≤ (I.card + 1 + hammingWeight s) * η := by
  have h1 : (∑ i ∈ I, e i).natAbs ≤ I.card * η := by
    calc
      (∑ i ∈ I, e i).natAbs ≤ ∑ i ∈ I, (e i).natAbs := Int.natAbs_sum_le I e
      _ ≤ ∑ _i ∈ I, η := Finset.sum_le_sum fun i hi ↦ he i hi
      _ = I.card * η := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : (∑ r : Fin N, if s r then e₁ r else 0).natAbs ≤ hammingWeight s * η := by
    rw [← Finset.sum_filter, hammingWeight_eq_card_filter]
    calc
      (∑ r ∈ Finset.univ.filter fun r ↦ s r = true, e₁ r).natAbs
          ≤ ∑ r ∈ Finset.univ.filter fun r ↦ s r = true, (e₁ r).natAbs :=
            Int.natAbs_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.filter fun r ↦ s r = true, η :=
            Finset.sum_le_sum fun r _ ↦ he₁ r
      _ = (Finset.univ.filter fun r ↦ s r = true).card * η := by
            rw [Finset.sum_const, smul_eq_mul]
  rw [totalNoise]
  have htri :
      ((∑ i ∈ I, e i) + e₂ - ∑ r : Fin N, if s r then e₁ r else 0).natAbs ≤
        (∑ i ∈ I, e i).natAbs + e₂.natAbs +
          (∑ r : Fin N, if s r then e₁ r else 0).natAbs := by
    have ha := Int.natAbs_sub_le ((∑ i ∈ I, e i) + e₂) (∑ r : Fin N, if s r then e₁ r else 0)
    have hb := Int.natAbs_add_le (∑ i ∈ I, e i) e₂
    omega
  calc
    ((∑ i ∈ I, e i) + e₂ - ∑ r : Fin N, if s r then e₁ r else 0).natAbs
        ≤ (∑ i ∈ I, e i).natAbs + e₂.natAbs +
            (∑ r : Fin N, if s r then e₁ r else 0).natAbs := htri
    _ ≤ I.card * η + η + hammingWeight s * η := by omega
    _ = (I.card + 1 + hammingWeight s) * η := by ring

/-- At HyperFrog parameters (`|I| = 64`, `wt(s) = 2048`, `η = 4`), every `CBD_4` noise
realization satisfies `|η_j| ≤ 8452`. -/
theorem natAbs_totalNoise_hyperfrog_le (I : Finset (Fin paramM)) (s : Fin paramN → Bool)
    (e : Fin paramM → ℤ) (e₁ : Fin paramN → ℤ) (e₂ : ℤ)
    (hI : I.card = rowSubsetWeight) (hs : hammingWeight s = formalWeight)
    (he : ∀ i ∈ I, (e i).natAbs ≤ cbdParam)
    (he₁ : ∀ r, (e₁ r).natAbs ≤ cbdParam)
    (he₂ : e₂.natAbs ≤ cbdParam) :
    (totalNoise I s e e₁ e₂).natAbs ≤ 8452 := by
  have h := natAbs_totalNoise_le I s e e₁ e₂ he he₁ he₂
  rw [hI, hs] at h
  change (totalNoise I s e e₁ e₂).natAbs ≤ (64 + 1 + 2048) * 4 at h
  omega

/-- Deterministic zero-error threshold margin: at HyperFrog parameters (`q = 65536`,
`q / 4 = 16384`), every `CBD_4` realization satisfies `|η_j| ≤ 8452 < 16384 = q / 4`
(`main.tex:236, 240–242`). -/
theorem natAbs_totalNoise_hyperfrog_lt_quarter_q (I : Finset (Fin paramM))
    (s : Fin paramN → Bool) (e : Fin paramM → ℤ) (e₁ : Fin paramN → ℤ) (e₂ : ℤ)
    (hI : I.card = rowSubsetWeight) (hs : hammingWeight s = formalWeight)
    (he : ∀ i ∈ I, (e i).natAbs ≤ cbdParam)
    (he₁ : ∀ r, (e₁ r).natAbs ≤ cbdParam)
    (he₂ : e₂.natAbs ≤ cbdParam) :
    (totalNoise I s e e₁ e₂).natAbs < paramQ / 4 := by
  have h := natAbs_totalNoise_hyperfrog_le I s e e₁ e₂ hI hs he he₁ he₂
  change (totalNoise I s e e₁ e₂).natAbs < 65536 / 4
  omega

/-! ### Independent Noise Product Space, Exact Variance `4226`, and Tail Bounds -/

/-- Index type for all independent scalar noise draws entering a single bit's noise term `η_j`:
public-key noise `e : Fin M → ℤ`, vector noise `e₁ : Fin N → ℤ`, and scalar noise `e₂ : ℤ`. -/
abbrev NoiseIdx (N M : ℕ) : Type := Fin M ⊕ Fin N ⊕ Unit

/-- Signed coefficient of each noise coordinate in `η_j = ∑_{i ∈ I} e_i + e₂ - ⟨e₁, s⟩`. -/
def noiseCoeff {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool) : NoiseIdx N M → ℝ
  | .inl i => if i ∈ I then 1 else 0
  | .inr (.inl r) => if s r then -1 else 0
  | .inr (.inr ()) => 1

/-- Total bit-decoding noise viewed as a function on the joint coordinate space
`NoiseIdx N M → ℤ`. -/
def totalNoiseOn {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    (ω : NoiseIdx N M → ℤ) : ℤ :=
  totalNoise I s (fun i ↦ ω (.inl i)) (fun r ↦ ω (.inr (.inl r))) (ω (.inr (.inr ())))

/-- Real-valued linear-combination expansion of `totalNoiseOn`. -/
theorem totalNoiseOn_real_eq_sum {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    (ω : NoiseIdx N M → ℤ) :
    (totalNoiseOn I s ω : ℝ) = ∑ idx : NoiseIdx N M, noiseCoeff I s idx * (ω idx : ℝ) := by
  rw [totalNoiseOn, totalNoise]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, noiseCoeff, Int.cast_sub, Int.cast_add,
    Int.cast_sum, one_mul]
  have h1 : (∑ i : Fin M, (if i ∈ I then (1 : ℝ) else 0) * (ω (.inl i) : ℝ)) =
      ∑ i ∈ I, (ω (.inl i) : ℝ) := by
    have hf : Finset.univ.filter (fun i : Fin M ↦ i ∈ I) = I := by
      ext i
      simp
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, hf]
  have h2 : (∑ r : Fin N, (if s r = true then (-1 : ℝ) else 0) * (ω (.inr (.inl r)) : ℝ)) =
      -∑ r : Fin N, ((if s r = true then ω (.inr (.inl r)) else 0 : ℤ) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases s r <;> simp
  rw [h1, h2]
  ring

/-- Sum of squared coefficients equals `|I| + 1 + wt(s)`. -/
theorem sum_sq_noiseCoeff {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool) :
    ∑ idx : NoiseIdx N M, (noiseCoeff I s idx) ^ 2 =
      ((I.card + 1 + hammingWeight s : ℕ) : ℝ) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, noiseCoeff]
  have h1 : (∑ i : Fin M, (if i ∈ I then (1 : ℝ) else 0) ^ 2) = (I.card : ℝ) := by
    have : ∀ i : Fin M, (if i ∈ I then (1 : ℝ) else 0) ^ 2 = if i ∈ I then 1 else 0 := fun i ↦ by
      split_ifs <;> norm_num
    simp_rw [this]
    rw [Finset.sum_boole]
    have hf : Finset.univ.filter (fun i : Fin M ↦ i ∈ I) = I := by
      ext i
      simp
    rw [hf]
  have h2 : (∑ r : Fin N, (if s r = true then (-1 : ℝ) else 0) ^ 2) = (hammingWeight s : ℝ) := by
    have : ∀ r : Fin N, (if s r = true then (-1 : ℝ) else 0) ^ 2 = if s r = true then 1 else 0 :=
      fun r ↦ by split_ifs <;> norm_num
    simp_rw [this]
    rw [Finset.sum_boole, hammingWeight_eq_card_filter]
  rw [h1, h2]
  push_cast
  ring

/-- Exact variance formula for `totalNoiseOn` under any i.i.d. probability measure `ν` on `ℤ`
with finite second moment (`main.tex:240, 252`). -/
theorem variance_totalNoiseOn {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : MemLp (fun z : ℤ ↦ (z : ℝ)) 2 ν) :
    ProbabilityTheory.variance (fun ω : NoiseIdx N M → ℤ ↦ (totalNoiseOn I s ω : ℝ))
        (Measure.pi fun _ : NoiseIdx N M ↦ ν) =
      ((I.card + 1 + hammingWeight s : ℕ) : ℝ) *
        ProbabilityTheory.variance (fun z : ℤ ↦ (z : ℝ)) ν := by
  have hfun : (fun ω : NoiseIdx N M → ℤ ↦ (totalNoiseOn I s ω : ℝ)) =
      ∑ idx : NoiseIdx N M, fun ω : NoiseIdx N M → ℤ ↦ noiseCoeff I s idx * (ω idx : ℝ) := by
    funext ω
    rw [totalNoiseOn_real_eq_sum, Finset.sum_apply]
  rw [hfun, ProbabilityTheory.variance_sum_pi (fun idx ↦ hν.const_mul (noiseCoeff I s idx))]
  simp_rw [ProbabilityTheory.variance_const_mul]
  rw [← Finset.sum_mul, sum_sq_noiseCoeff]

/-- Exact mean `0` for `totalNoiseOn` under any i.i.d. zero-mean integrable measure `ν` on `ℤ`. -/
theorem mean_totalNoiseOn {N M : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun z : ℤ ↦ (z : ℝ)) ν)
    (hν_zero : ∫ z : ℤ, (z : ℝ) ∂ν = 0) :
    ∫ ω : NoiseIdx N M → ℤ, (totalNoiseOn I s ω : ℝ)
        ∂(Measure.pi fun _ : NoiseIdx N M ↦ ν) = 0 := by
  simp_rw [totalNoiseOn_real_eq_sum]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [integral_const_mul]
    have hmp : MeasurePreserving (Function.eval idx)
        (Measure.pi fun _ : NoiseIdx N M ↦ ν) ν :=
      MeasureTheory.measurePreserving_eval (fun _ : NoiseIdx N M ↦ ν) idx
    have heval :
        ∫ ω : NoiseIdx N M → ℤ, (ω idx : ℝ) ∂(Measure.pi fun _ : NoiseIdx N M ↦ ν) =
          ∫ z : ℤ, (z : ℝ) ∂((Measure.pi fun _ : NoiseIdx N M ↦ ν).map (Function.eval idx)) :=
      (integral_map (measurable_pi_apply idx).aemeasurable (by fun_prop)).symm
    rw [heval, hmp.map_eq, hν_zero, mul_zero]
  · intro idx _
    have hmp : MeasurePreserving (Function.eval idx)
        (Measure.pi fun _ : NoiseIdx N M ↦ ν) ν :=
      MeasureTheory.measurePreserving_eval (fun _ : NoiseIdx N M ↦ ν) idx
    exact (hmp.integrable_comp_of_integrable hν_int).const_mul _

/-- Exact HyperFrog noise variance (`main.tex:240, 252`):
`Var(η_j) = 64 · 2 + 2 + 2048 · 2 = 4226` for `|I| = 64`, `wt(s) = 2048`, and `CBD_4`. -/
theorem variance_totalNoise_hyperfrog (I : Finset (Fin paramM)) (s : Fin paramN → Bool)
    (hI : I.card = rowSubsetWeight) (hs : hammingWeight s = formalWeight) :
    ProbabilityTheory.variance (fun ω : NoiseIdx paramN paramM → ℤ ↦ (totalNoiseOn I s ω : ℝ))
        (Measure.pi fun _ : NoiseIdx paramN paramM ↦
          (ProbComp.eval (Cslib.ProbComp.sampleCenteredBinomial cbdParam)).toMeasure) = 4226 := by
  rw [variance_totalNoiseOn I s _ (memLp_sampleCenteredBinomial cbdParam), variance_cbd4, hI, hs]
  norm_num

/-- Standard deviation bounds (`main.tex:240, 253`): `65.0 < √4226 < 65.01` (`SD(η_j) ≈ 65.0`). -/
theorem stdDev_totalNoise_hyperfrog_bounds :
    (65.0 : ℝ) < Real.sqrt 4226 ∧ Real.sqrt 4226 < (65.01 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Chebyshev tail bound for HyperFrog bit-decoding noise under any i.i.d. zero-mean noise law
of variance `2` (`main.tex:240–242`): `Pr[|η_j| ≥ t] ≤ 4226 / t²`. -/
theorem chebyshev_totalNoise_hyperfrog (I : Finset (Fin paramM)) (s : Fin paramN → Bool)
    (hI : I.card = rowSubsetWeight) (hs : hammingWeight s = formalWeight)
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : MemLp (fun z : ℤ ↦ (z : ℝ)) 2 ν)
    (hmean : ∫ z : ℤ, (z : ℝ) ∂ν = 0)
    (hvar : ProbabilityTheory.variance (fun z : ℤ ↦ (z : ℝ)) ν = 2)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : NoiseIdx paramN paramM ↦ ν)
        {ω | t ≤ |(totalNoiseOn I s ω : ℝ)|} ≤ ENNReal.ofReal (4226 / t ^ 2) := by
  have hmem : MemLp (fun ω : NoiseIdx paramN paramM → ℤ ↦ (totalNoiseOn I s ω : ℝ)) 2
      (Measure.pi fun _ : NoiseIdx paramN paramM ↦ ν) := by
    have hfun : (fun ω : NoiseIdx paramN paramM → ℤ ↦ (totalNoiseOn I s ω : ℝ)) =
        fun ω ↦ ∑ idx : NoiseIdx paramN paramM, noiseCoeff I s idx * (ω idx : ℝ) := by
      funext ω
      exact totalNoiseOn_real_eq_sum I s ω
    rw [hfun]
    refine MeasureTheory.memLp_finsetSum Finset.univ fun idx _ ↦ ?_
    have hmp : MeasurePreserving (Function.eval idx)
        (Measure.pi fun _ : NoiseIdx paramN paramM ↦ ν) ν :=
      MeasureTheory.measurePreserving_eval (fun _ : NoiseIdx paramN paramM ↦ ν) idx
    exact (hν.comp_measurePreserving hmp).const_mul _
  have hzero :
      ∫ ω : NoiseIdx paramN paramM → ℤ, (totalNoiseOn I s ω : ℝ)
        ∂(Measure.pi fun _ : NoiseIdx paramN paramM ↦ ν) = 0 :=
    mean_totalNoiseOn I s ν (hν.integrable one_le_two) hmean
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem ht
  simp only [hzero, sub_zero] at hcheb
  rw [variance_totalNoiseOn I s ν hν, hI, hs, hvar] at hcheb
  have h4226 : ((rowSubsetWeight + 1 + formalWeight : ℕ) : ℝ) * 2 = 4226 := by norm_num
  rwa [h4226] at hcheb

/-- Bounded-differences / McDiarmid–Hoeffding tail bound on `totalNoiseOn` over i.i.d. `CBD_η`
coordinates (`main.tex:242`), directly reusing `Cslib.Probability.HasBoundedDifferences`. -/
theorem boundedDiff_tail_totalNoise {N M η : ℕ} (I : Finset (Fin M)) (s : Fin N → Bool)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Cslib.Probability.PMF.pi fun _ : NoiseIdx N M ↦ cbdPMF η).toOuterMeasure
        {ω | t ≤ |(totalNoiseOn I s (fun idx ↦ (ω idx).val) : ℝ)|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * ((I.card + 1 + hammingWeight s : ℕ) : ℝ) * (η : ℝ) ^ 2)) := by
  let f : (NoiseIdx N M → BoundedNoise η) → ℝ :=
    fun ω ↦ ∑ idx : NoiseIdx N M, noiseCoeff I s idx * ((ω idx).val : ℝ)
  let c : NoiseIdx N M → ℝ := fun idx ↦ |noiseCoeff I s idx| * (2 * (η : ℝ))
  have hf_bdd : Cslib.Probability.HasBoundedDifferences f c := by
    refine Cslib.Probability.hasBoundedDifferences_sum (ι := NoiseIdx N M)
      (score := fun idx (a : BoundedNoise η) ↦ noiseCoeff I s idx * (a.val : ℝ)) fun idx a b ↦ ?_
    rw [← mul_sub, abs_mul]
    dsimp only [c]
    gcongr
    have ha : |(a.val : ℝ)| ≤ (η : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast a.natAbs_le
    have hb : |(b.val : ℝ)| ≤ (η : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast b.natAbs_le
    calc
      |(a.val : ℝ) - (b.val : ℝ)| ≤ |(a.val : ℝ)| + |(b.val : ℝ)| := abs_sub _ _
      _ ≤ (η : ℝ) + (η : ℝ) := add_le_add ha hb
      _ = 2 * (η : ℝ) := by ring
  have hmean :
      ∑ ω : NoiseIdx N M → BoundedNoise η,
        (Cslib.Probability.PMF.pi (fun _ : NoiseIdx N M ↦ cbdPMF η) ω).toReal * f ω = 0 := by
    dsimp only [f]
    rw [Cslib.Probability.PMF.sum_pi_mul_sum
      (score := fun idx (a : BoundedNoise η) ↦ noiseCoeff I s idx * (a.val : ℝ))]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have : ∀ a : BoundedNoise η,
        (cbdPMF η a).toReal * (noiseCoeff I s idx * (a.val : ℝ)) =
          noiseCoeff I s idx * ((cbdPMF η a).toReal * (a.val : ℝ)) := fun a ↦ by ring
    simp_rw [this, ← Finset.mul_sum, sum_cbdPMF_val, mul_zero]
  have hcsq :
      ∑ idx : NoiseIdx N M, c idx ^ 2 =
        4 * ((I.card + 1 + hammingWeight s : ℕ) : ℝ) * (η : ℝ) ^ 2 := by
    have : ∀ idx : NoiseIdx N M, c idx ^ 2 = (noiseCoeff I s idx) ^ 2 * (4 * (η : ℝ) ^ 2) := by
      intro idx
      dsimp only [c]
      rw [mul_pow, sq_abs]
      ring
    simp_rw [this, ← Finset.sum_mul, sum_sq_noiseCoeff]
    ring
  have htail := hf_bdd.pi_abs_sub_mean_ge (fun _ : NoiseIdx N M ↦ cbdPMF η) ht
  simp only [hmean, sub_zero] at htail
  have hset : {ω : NoiseIdx N M → BoundedNoise η |
      t ≤ |(totalNoiseOn I s (fun idx ↦ (ω idx).val) : ℝ)|} = {ω | t ≤ |f ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, totalNoiseOn_real_eq_sum, f]
  rw [hset]
  refine htail.trans (le_of_eq ?_)
  rw [hcsq]
  congr 2
  ring

/-- Exact zero bit-decoding error probability at HyperFrog parameters under `CBD_4`
(`main.tex:236, 240–242`). -/
theorem bitErrorProb_cbd4_eq_zero (I : Finset (Fin paramM)) (s : Fin paramN → Bool)
    (hI : I.card = rowSubsetWeight) (hs : hammingWeight s = formalWeight) :
    (Cslib.Probability.PMF.pi fun _ : NoiseIdx paramN paramM ↦ cbdPMF cbdParam).toOuterMeasure
      {ω | (paramQ / 4 : ℝ) ≤ |(totalNoiseOn I s (fun idx ↦ (ω idx).val) : ℝ)|} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro ω _ hge
  change (paramQ / 4 : ℝ) ≤ |(totalNoiseOn I s (fun idx ↦ (ω idx).val) : ℝ)| at hge
  have hlt := natAbs_totalNoise_hyperfrog_lt_quarter_q I s
    (fun i ↦ (ω (.inl i)).val) (fun r ↦ (ω (.inr (.inl r))).val) (ω (.inr (.inr ()))).val
    hI hs (fun i _ ↦ (ω (.inl i)).natAbs_le) (fun r ↦ (ω (.inr (.inl r))).natAbs_le)
    (ω (.inr (.inr ()))).natAbs_le
  have hltR : |(totalNoiseOn I s (fun idx ↦ (ω idx).val) : ℝ)| < (paramQ / 4 : ℝ) := by
    rw [totalNoiseOn, ← Int.cast_abs, Int.abs_eq_natAbs]
    have hlt' : (((totalNoise I s (fun i ↦ (ω (.inl i)).val)
        (fun r ↦ (ω (.inr (.inl r))).val) (ω (.inr (.inr ()))).val).natAbs : ℤ) : ℝ) <
        (16384 : ℝ) := by
      exact_mod_cast hlt
    have hq4 : (paramQ / 4 : ℝ) = 16384 := by norm_num
    linarith
  linarith

/-- Union bound over `k` encapsulated bits (`main.tex:242`): if each bit decoding failure
event `E j` has probability at most `p`, the probability that any bit fails is at most `k * p`. -/
theorem union_bound_kbits {Ω : Type*} (μ : OuterMeasure Ω) {k : ℕ}
    (E : Fin k → Set Ω) {p : ℝ≥0∞} (hE : ∀ j, μ (E j) ≤ p) :
    μ (⋃ j : Fin k, E j) ≤ (k : ℝ≥0∞) * p := by
  calc
    μ (⋃ j : Fin k, E j) ≤ ∑' j : Fin k, μ (E j) := measure_iUnion_le E
    _ = ∑ j : Fin k, μ (E j) := tsum_fintype _
    _ ≤ ∑ _j : Fin k, p := Finset.sum_le_sum fun j _ ↦ hE j
    _ = (k : ℝ≥0∞) * p := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- HyperFrog 256-bit union bound specialization (`main.tex:242`). -/
theorem union_bound_hyperfrog_256bits {Ω : Type*} (μ : OuterMeasure Ω)
    (E : Fin paramKBits → Set Ω) {p : ℝ≥0∞} (hE : ∀ j, μ (E j) ≤ p) :
    μ (⋃ j : Fin paramKBits, E j) ≤ 256 * p := by
  simpa using union_bound_kbits μ E hE

end Papers.arxiv_2603_23505

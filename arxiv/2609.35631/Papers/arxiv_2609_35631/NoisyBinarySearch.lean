module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# One-Dimensional Hard Family and Adaptive Noisy Binary Search Lower Bound

Rescaled 1D noisy binary search hard family, its monotonicity, Lipschitz, variance, and noise
properties, adaptive matrix-entry query lower bound, and two-entry oracle reduction.

## Main declarations

- `Papers.arxiv_2609_35631.signVal`, `hardCoordLaw`, `fairBoolLaw`, `hardSampleLaw`,
  `fairSampleLaw`: biased and fair Bernoulli coordinate and product laws.
- `Papers.arxiv_2609_35631.hardSampleOp`, `hardMeanOp`, `hardZero`, `hardTau`, `hardInterval`,
  `roundToInterval`: piecewise-linear stochastic/mean operators, unique zero, threshold, intervals.
- `Papers.arxiv_2609_35631.AdaptiveMatrixAlgo`, `matrixLaw`, `matrixRefLaw`, `matrixTranscript`,
  `adaptiveMatrixAlgo_query_lower_bound`: adaptive matrix model and $\Omega(M^2 \log M)$ bound.
- `Papers.arxiv_2609_35631.AdaptiveRealOracleAlgo`, `oracleTranscript`, `oracleOutput`,
  `adaptiveRealOracleAlgo_query_lower_bound`, `hard_residual_query_lower_bound`: two-entry oracle
  simulation and expected squared residual lower bound.

## Source correspondence

Corresponds to `appendices/acceleration_barrier_proof.tex`
(`\label{lb:sec:family}`, `\label{lb:lem:parameters}`, `\label{lb:sec:reduction}`,
`\label{lb:lem:adaptive-nbs}`, `\label{lb:eq:foster-lower-bound}`, `\label{lb:sec:identify}`,
`\label{lb:lem:hard-lower-bound}`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_35631

/-! ### 1. Biased Bernoulli Coordinates and Product Laws -/

/-- Signed Rademacher encoding of a Boolean outcome: `true ↦ 1`, `false ↦ -1`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1
theorem signVal_def (b : Bool) : signVal b = if b then 1 else -1 := rfl
@[simp, grind =] theorem signVal_true : signVal true = 1 := rfl
@[simp, grind =] theorem signVal_false : signVal false = -1 := rfl
@[simp, grind =] theorem abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> norm_num
@[simp, grind =] theorem signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num
@[fun_prop] theorem measurable_signVal : Measurable signVal := Measurable.of_discrete

/-- Bias magnitude $a_M = 1 / (8M)$ for the Bernoulli coordinates. -/
noncomputable def hardBias (M : ℕ) : ℝ := 1 / (8 * (M : ℝ))
lemma hardBias_pos {M : ℕ} (hM : 0 < M) : 0 < hardBias M := by unfold hardBias; positivity
lemma hardBias_le_one_eighth {M : ℕ} (hM : 0 < M) : hardBias M ≤ 1 / 8 := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold hardBias; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Probability of `true` (`+1`) for coordinate `i` under hidden index `j`. -/
noncomputable def hardCoordProbTrue (M : ℕ) (j : Fin M) (i : Fin (M + 1)) : ℝ :=
  if i.1 ≤ j.1 then 1 / 2 - hardBias M else 1 / 2 + hardBias M
lemma hardCoordProbTrue_bounds {M : ℕ} (j : Fin M) (i : Fin (M + 1)) :
    3 / 8 ≤ hardCoordProbTrue M j i ∧ hardCoordProbTrue M j i ≤ 5 / 8 := by
  have := hardBias_le_one_eighth j.pos; have := hardBias_pos j.pos
  unfold hardCoordProbTrue; split_ifs <;> constructor <;> linarith

/-- Biased Bernoulli probability measure on `Bool` for coordinate `i` under hidden index `j`. -/
noncomputable def hardCoordLaw (M : ℕ) (j : Fin M) (i : Fin (M + 1)) : Measure Bool :=
  ENNReal.ofReal (hardCoordProbTrue M j i) • Measure.dirac true +
    ENNReal.ofReal (1 - hardCoordProbTrue M j i) • Measure.dirac false
/-- Fair Bernoulli probability measure on `Bool` with parameter `1 / 2`. -/
noncomputable def fairBoolLaw : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
@[simp] theorem hardCoordLaw_singleton_true (M : ℕ) (j : Fin M) (i : Fin (M + 1)) :
    hardCoordLaw M j i {true} = ENNReal.ofReal (hardCoordProbTrue M j i) := by simp [hardCoordLaw]
@[simp] theorem hardCoordLaw_singleton_false (M : ℕ) (j : Fin M) (i : Fin (M + 1)) :
    hardCoordLaw M j i {false} = ENNReal.ofReal (1 - hardCoordProbTrue M j i) := by
  simp [hardCoordLaw]
@[simp] theorem fairBoolLaw_singleton (b : Bool) :
    fairBoolLaw {b} = ENNReal.ofReal (1 / 2) := by cases b <;> simp [fairBoolLaw]
theorem hardCoordLaw_real_singleton_true (M : ℕ) (j : Fin M) (i : Fin (M + 1)) :
    (hardCoordLaw M j i).real {true} = hardCoordProbTrue M j i := by
  rw [Measure.real, hardCoordLaw_singleton_true,
    ENNReal.toReal_ofReal (by linarith [(hardCoordProbTrue_bounds j i).1])]
theorem hardCoordLaw_real_singleton_false (M : ℕ) (j : Fin M) (i : Fin (M + 1)) :
    (hardCoordLaw M j i).real {false} = 1 - hardCoordProbTrue M j i := by
  rw [Measure.real, hardCoordLaw_singleton_false,
    ENNReal.toReal_ofReal (by linarith [(hardCoordProbTrue_bounds j i).2])]
theorem fairBoolLaw_real_singleton (b : Bool) : fairBoolLaw.real {b} = 1 / 2 := by
  rw [Measure.real, fairBoolLaw_singleton, ENNReal.toReal_ofReal (by norm_num)]
instance instIsProbabilityMeasure_hardCoordLaw (M : ℕ) (j : Fin M) (i : Fin (M + 1)) :
    IsProbabilityMeasure (hardCoordLaw M j i) := ⟨by
  obtain ⟨_, _⟩ := hardCoordProbTrue_bounds j i
  simp only [hardCoordLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; norm_num⟩
instance instIsProbabilityMeasure_fairBoolLaw : IsProbabilityMeasure fairBoolLaw := ⟨by
  simp only [fairBoolLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

/-- Product law on `Fin (M + 1) → Bool` of a single stochastic realization under hidden `j`. -/
noncomputable def hardSampleLaw (M : ℕ) (j : Fin M) : Measure (Fin (M + 1) → Bool) :=
  Measure.pi (hardCoordLaw M j)
/-- Fair symmetric product law on `Fin (M + 1) → Bool` used as KL reference measure. -/
noncomputable def fairSampleLaw (M : ℕ) : Measure (Fin (M + 1) → Bool) :=
  Measure.pi (fun _ : Fin (M + 1) ↦ fairBoolLaw)
instance instIsProbabilityMeasure_hardSampleLaw (M : ℕ) (j : Fin M) :
    IsProbabilityMeasure (hardSampleLaw M j) := by unfold hardSampleLaw; infer_instance
instance instIsProbabilityMeasure_fairSampleLaw (M : ℕ) :
    IsProbabilityMeasure (fairSampleLaw M) := by unfold fairSampleLaw; infer_instance
theorem integral_signVal_hardCoordLaw (M : ℕ) (j : Fin M) (i : Fin (M + 1)) :
    ∫ b, signVal b ∂(hardCoordLaw M j i) =
      if i.1 ≤ j.1 then -(1 / (4 * (M : ℝ))) else 1 / (4 * (M : ℝ)) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul, hardCoordLaw_real_singleton_true,
    hardCoordLaw_real_singleton_false, signVal_true, signVal_false, mul_one, mul_neg]
  unfold hardCoordProbTrue hardBias; split_ifs <;> ring
theorem integral_signVal_hardSampleLaw (M : ℕ) (j : Fin M) (i : Fin (M + 1)) :
    ∫ z, signVal (z i) ∂(hardSampleLaw M j) =
      if i.1 ≤ j.1 then -(1 / (4 * (M : ℝ))) else 1 / (4 * (M : ℝ)) := by
  unfold hardSampleLaw
  rw [← integral_signVal_hardCoordLaw M j i,
    ← (MeasureTheory.measurePreserving_eval (hardCoordLaw M j) i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable measurable_signVal.aestronglyMeasurable]

/-! ### 2. 1D Piecewise-Linear Stochastic and Mean Operators -/

/-- Clamped scaled coordinate $t(x) = \max(0, \min(M, M x)) \in [0, M]$. -/
def clampGrid (M : ℕ) (x : ℝ) : ℝ := max 0 (min (M : ℝ) ((M : ℝ) * x))
/-- Left grid cell index $\min(M - 1, \lfloor t(x) \rfloor_+) \in \{0, \dots, M - 1\}$. -/
noncomputable def gridCell (M : ℕ) (x : ℝ) : ℕ := min (M - 1) ⌊clampGrid M x⌋₊
/-- First grid coordinate index needed to evaluate `hardSampleOp M z x`. -/
noncomputable def hardIdx₁ (M : ℕ) (x : ℝ) : Fin (M + 1) :=
  ⟨gridCell M x, by have h1 : gridCell M x ≤ M - 1 := Nat.min_le_left _ _; omega⟩
/-- Second grid coordinate index needed to evaluate `hardSampleOp M z x`. -/
noncomputable def hardIdx₂ (M : ℕ) (x : ℝ) : Fin (M + 1) :=
  if hM : 1 ≤ M then
    ⟨gridCell M x + 1, by have h1 : gridCell M x ≤ M - 1 := Nat.min_le_left _ _; omega⟩
  else 0
/-- Evaluates the piecewise-linear hard operator at `x` from the two grid Boolean outcomes. -/
noncomputable def hardSampleFromBits (M : ℕ) (x : ℝ) (b₁ b₂ : Bool) : ℝ :=
  if M = 0 then 0 else let t := clampGrid M x; let i := gridCell M x
    (((i : ℝ) + 1 - t) * signVal b₁ + (t - (i : ℝ)) * signVal b₂) / (M : ℝ)
/-- Sampled 1D piecewise-linear stochastic operator $F_Z(x)$. -/
noncomputable def hardSampleOp (M : ℕ) (z : Fin (M + 1) → Bool) (x : ℝ) : ℝ :=
  hardSampleFromBits M x (z (hardIdx₁ M x)) (z (hardIdx₂ M x))
theorem hardSampleOp_def (M : ℕ) (z : Fin (M + 1) → Bool) (x : ℝ) :
    hardSampleOp M z x = hardSampleFromBits M x (z (hardIdx₁ M x)) (z (hardIdx₂ M x)) := rfl
theorem hardSampleOp_eq_of_eq_idx {M : ℕ} {z₁ z₂ : Fin (M + 1) → Bool} {x : ℝ}
    (h₁ : z₁ (hardIdx₁ M x) = z₂ (hardIdx₁ M x)) (h₂ : z₁ (hardIdx₂ M x) = z₂ (hardIdx₂ M x)) :
    hardSampleOp M z₁ x = hardSampleOp M z₂ x := by simp only [hardSampleOp, h₁, h₂]
private lemma gridCell_bounds {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    (gridCell M x : ℝ) ≤ clampGrid M x ∧ clampGrid M x ≤ (gridCell M x : ℝ) + 1 := by
  have ht0 : 0 ≤ clampGrid M x := le_max_left _ _
  have htM : clampGrid M x ≤ (M : ℝ) := max_le (Nat.cast_nonneg M) (min_le_left _ _)
  by_cases hfl : ⌊clampGrid M x⌋₊ ≤ M - 1
  · rw [show gridCell M x = ⌊clampGrid M x⌋₊ from min_eq_right hfl]
    exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one _).le⟩
  · have ht_eq : clampGrid M x = (M : ℝ) := le_antisymm htM
      ((by exact_mod_cast (by omega : M ≤ ⌊clampGrid M x⌋₊) : (M : ℝ) ≤ _).trans (Nat.floor_le ht0))
    rw [show gridCell M x = M - 1 from min_eq_left (by omega), ht_eq, Nat.cast_sub hM, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩
@[fun_prop] theorem measurable_clampGrid (M : ℕ) : Measurable (clampGrid M) :=
  Measurable.max measurable_const
    (Measurable.min measurable_const (measurable_const.mul measurable_id))
@[fun_prop] theorem measurable_gridCell (M : ℕ) : Measurable (gridCell M) :=
  Measurable.min measurable_const (Nat.measurable_floor.comp (measurable_clampGrid M))
@[fun_prop] theorem measurable_hardIdx₁ (M : ℕ) : Measurable (hardIdx₁ M) := by
  let f : ℕ → Fin (M + 1) := fun k ↦ ⟨min k M, by omega⟩
  rw [show hardIdx₁ M = f ∘ gridCell M from by
    ext x; simp only [f, hardIdx₁, Function.comp_apply]
    have h1 : gridCell M x ≤ M - 1 := Nat.min_le_left _ _; omega]
  exact (measurable_of_countable f).comp (measurable_gridCell M)
@[fun_prop] theorem measurable_hardIdx₂ (M : ℕ) : Measurable (hardIdx₂ M) := by
  let f : ℕ → Fin (M + 1) := fun k ↦ if 1 ≤ M then ⟨min (k + 1) M, by omega⟩ else 0
  rw [show hardIdx₂ M = f ∘ gridCell M from by
    ext x; unfold hardIdx₂; dsimp [f]; split_ifs
    · simp only; have h1 : gridCell M x ≤ M - 1 := Nat.min_le_left _ _; omega
    · rfl]
  exact (measurable_of_countable f).comp (measurable_gridCell M)
@[fun_prop] theorem measurable_hardSampleFromBits (M : ℕ) (b₁ b₂ : Bool) :
    Measurable fun x ↦ hardSampleFromBits M x b₁ b₂ := by
  unfold hardSampleFromBits; split_ifs
  · exact measurable_const
  · have : Measurable fun x ↦ (gridCell M x : ℝ) :=
      (measurable_of_countable Nat.cast).comp (measurable_gridCell M)
    fun_prop
theorem hardSampleOp_of_nonpos {M : ℕ} (hM : 1 ≤ M) (z : Fin (M + 1) → Bool)
    {x : ℝ} (hx : x ≤ 0) : hardSampleOp M z x = signVal (z 0) / (M : ℝ) := by
  have hMx : (M : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) hx
  have ht : clampGrid M x = 0 := by
    unfold clampGrid; rw [min_eq_right (hMx.trans (Nat.cast_nonneg M)), max_eq_left hMx]
  have hi : gridCell M x = 0 := by unfold gridCell; simp [ht]
  unfold hardSampleOp hardSampleFromBits
  rw [ite_eq_right (by omega), show hardIdx₁ M x = 0 from Fin.ext hi]; simp [ht, hi]
theorem hardSampleOp_of_one_le {M : ℕ} (hM : 1 ≤ M) (z : Fin (M + 1) → Bool)
    {x : ℝ} (hx : 1 ≤ x) : hardSampleOp M z x = signVal (z (Fin.last M)) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : clampGrid M x = (M : ℝ) := by
    unfold clampGrid; rw [min_eq_left (le_mul_of_one_le_right hMpos.le hx), max_eq_right hMpos.le]
  have hi : gridCell M x = M - 1 := by unfold gridCell; simp [ht, Nat.floor_natCast]
  have hi₂ : hardIdx₂ M x = Fin.last M := by
    unfold hardIdx₂; rw [dite_eq_left hM]; ext; simp [hi]; omega
  unfold hardSampleOp hardSampleFromBits; rw [ite_eq_right (by omega), hi₂]
  have hcast : ((gridCell M x : ℝ) + 1) = (M : ℝ) := by rw [hi, Nat.cast_sub hM, Nat.cast_one]; ring
  simp only [ht, hcast, sub_self, zero_mul, zero_add]
  rw [show (M : ℝ) - (gridCell M x : ℝ) = 1 by linarith, one_mul]
theorem hardSampleOp_mem_Icc_grid {M : ℕ} (z : Fin (M + 1) → Bool) (k : Fin M)
    {x : ℝ} (hx : x ∈ Set.Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M)) :
    hardSampleOp M z x = (((k : ℝ) + 1 - (M : ℝ) * x) * signVal (z k.castSucc) +
      ((M : ℝ) * x - k) * signVal (z k.succ)) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast k.pos
  have hk1 : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast k.isLt
  have hlo : (k : ℝ) ≤ (M : ℝ) * x := (div_le_iff₀' hMpos).1 hx.1
  have hhi : (M : ℝ) * x ≤ (k : ℝ) + 1 := (le_div_iff₀' hMpos).1 hx.2
  have ht : clampGrid M x = (M : ℝ) * x := by
    unfold clampGrid
    rw [min_eq_right (hhi.trans hk1), max_eq_right (le_trans (Nat.cast_nonneg k.1) hlo)]
  unfold hardSampleOp hardSampleFromBits; rw [ite_eq_right k.pos.ne']
  rcases hhi.lt_or_eq with hlt | heq
  · have hfl : ⌊(M : ℝ) * x⌋₊ = k.1 :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k.1) hlo)).2 ⟨hlo, hlt⟩
    have hi : gridCell M x = k.1 := by unfold gridCell; rw [ht, hfl]; exact min_eq_right (by omega)
    have hi₂ : hardIdx₂ M x = k.succ := by
      unfold hardIdx₂; rw [dite_eq_left (Nat.succ_le_of_lt k.pos)]; exact Fin.ext (by simp [hi])
    rw [show hardIdx₁ M x = k.castSucc from Fin.ext hi, hi₂]; simp only [ht, hi]
  · have hfl : ⌊(M : ℝ) * x⌋₊ = k.1 + 1 := by
      rw [show (M : ℝ) * x = ((k.1 + 1 : ℕ) : ℝ) by push_cast; exact heq, Nat.floor_natCast]
    rcases lt_or_ge (k.1 + 1) M with hklt | hkge
    · have hi : gridCell M x = k.1 + 1 := by
        unfold gridCell; rw [ht, hfl]; exact min_eq_right (by omega)
      rw [show hardIdx₁ M x = k.succ from Fin.ext hi]; simp only [ht, hi]; rw [heq]; push_cast; ring
    · have hi : gridCell M x = k.1 := by
        unfold gridCell; rw [ht, hfl, min_eq_left (by omega)]; omega
      have hi₂ : hardIdx₂ M x = k.succ := by
        unfold hardIdx₂; rw [dite_eq_left (Nat.succ_le_of_lt k.pos)]; exact Fin.ext (by simp [hi])
      rw [show hardIdx₁ M x = k.castSucc from Fin.ext hi, hi₂]; simp only [ht, hi]
theorem abs_hardSampleOp_le {M : ℕ} (hM : 1 ≤ M) (z : Fin (M + 1) → Bool) (x : ℝ) :
    |hardSampleOp M z x| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hlo, hhi⟩ := gridCell_bounds hM x
  unfold hardSampleOp hardSampleFromBits; rw [ite_eq_right (by omega), abs_div, abs_of_pos hMpos]
  refine div_le_div_of_nonneg_right ?_ hMpos.le; set t := clampGrid M x; set i := (gridCell M x : ℝ)
  calc |((i + 1 - t) * signVal (z (hardIdx₁ M x)) + (t - i) * signVal (z (hardIdx₂ M x)))|
      ≤ |(i + 1 - t) * signVal (z (hardIdx₁ M x))| + |(t - i) * signVal (z (hardIdx₂ M x))| :=
        abs_add_le _ _
    _ = 1 := by
        rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
private lemma piecewise_lipschitz_Icc_grid {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ} {K : ℝ}
    (hgrid : ∀ k : Fin M, ∀ x ∈ Set.Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M),
      ∀ y ∈ Set.Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M), |f x - f y| ≤ K * |x - y|) :
    ∀ n ≤ M, ∀ x y, 0 ≤ x → x ≤ y → y ≤ (n : ℝ) / M → |f x - f y| ≤ K * (y - x) := by
  intro n hn; induction n with
  | zero =>
    intro x y hx0 hxy hy0; rw [Nat.cast_zero, zero_div] at hy0
    rw [show x = y by linarith, sub_self, abs_zero, sub_self, mul_zero]
  | succ n ih =>
    intro x y hx0 hxy hy; have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    rcases le_or_gt y ((n : ℝ) / M) with hyn | hny
    · exact ih (Nat.le_of_succ_le hn) x y hx0 hxy hyn
    · let kn : Fin M := ⟨n, hn⟩
      have hymem : y ∈ Set.Icc ((kn : ℝ) / M) (((kn : ℝ) + 1) / M) :=
        ⟨hny.le, by push_cast at hy; exact hy⟩
      rcases le_or_gt ((n : ℝ) / M) x with hnx | hxn
      · have h := hgrid kn x ⟨hnx, hxy.trans hymem.2⟩ y hymem
        rwa [abs_of_nonpos (sub_nonpos.2 hxy), neg_sub] at h
      · have h1 := ih (Nat.le_of_succ_le hn) x ((n : ℝ) / M) hx0 hxn.le le_rfl
        have h2 := hgrid kn ((n : ℝ) / M)
          ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hMpos.le⟩ y hymem
        rw [abs_of_nonpos (sub_nonpos.2 hny.le), neg_sub] at h2
        calc |f x - f y| = |(f x - f ((n : ℝ) / M)) + (f ((n : ℝ) / M) - f y)| := by ring_nf
          _ ≤ |f x - f ((n : ℝ) / M)| + |f ((n : ℝ) / M) - f y| := abs_add_le _ _
          _ ≤ K * (y - x) := by linarith
/-- Every sample path `hardSampleOp M z` is `2`-Lipschitz on `ℝ`. -/
theorem abs_hardSampleOp_sub_le (M : ℕ) (z : Fin (M + 1) → Bool) (x y : ℝ) :
    |hardSampleOp M z x - hardSampleOp M z y| ≤ 2 * |x - y| := by
  by_cases hM0 : M = 0
  · subst hM0; simp [hardSampleOp, hardSampleFromBits]
  have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0; have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hgrid : ∀ k : Fin M, ∀ u ∈ Set.Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M),
      ∀ v ∈ Set.Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M),
      |hardSampleOp M z u - hardSampleOp M z v| ≤ 2 * |u - v| := fun k u hu v hv ↦ by
    rw [hardSampleOp_mem_Icc_grid z k hu, hardSampleOp_mem_Icc_grid z k hv,
      show (((k : ℝ) + 1 - M * u) * signVal (z k.castSucc) + (M * u - k) * signVal (z k.succ)) /
        M - (((k : ℝ) + 1 - M * v) * signVal (z k.castSucc) + (M * v - k) * signVal (z k.succ)) /
        M = (signVal (z k.succ) - signVal (z k.castSucc)) * (u - v) by
        field_simp [hMpos.ne']; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans_eq (by rw [abs_signVal, abs_signVal]; norm_num)) (abs_nonneg _)
  have hclamp : ∀ w : ℝ, hardSampleOp M z w = hardSampleOp M z (max 0 (min 1 w)) := fun w ↦ by
    rcases le_or_gt w 0 with hw0 | hw0
    · rw [min_eq_right (hw0.trans zero_le_one), max_eq_left hw0,
        hardSampleOp_of_nonpos hM z hw0, hardSampleOp_of_nonpos hM z le_rfl]
    · rcases le_or_gt 1 w with hw1 | hw1
      · rw [min_eq_left hw1, max_eq_right zero_le_one,
          hardSampleOp_of_one_le hM z hw1, hardSampleOp_of_one_le hM z le_rfl]
      · rw [min_eq_right hw1.le, max_eq_right hw0.le]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  let x' := max (0 : ℝ) (min 1 x); let y' := max (0 : ℝ) (min 1 y)
  have hdiff : y' - x' ≤ y - x := by
    dsimp [x', y']; simp only [max_def, min_def]; split_ifs <;> linarith
  rw [hclamp x, hclamp y, abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
  exact (piecewise_lipschitz_Icc_grid hM hgrid M le_rfl x' y' (le_max_left _ _)
    (max_le_max_left 0 (min_le_min_left 1 hxy))
    ((max_le zero_le_one (min_le_left _ _)).trans_eq (div_self hMpos.ne').symm)).trans
      (mul_le_mul_of_nonneg_left hdiff (by norm_num))
theorem lipschitzWith_hardSampleOp (M : ℕ) (z : Fin (M + 1) → Bool) :
    LipschitzWith 2 (hardSampleOp M z) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [Real.dist_eq] using abs_hardSampleOp_sub_le M z x y
@[fun_prop] theorem measurable_uncurry_hardSampleOp (M : ℕ) :
    Measurable (Function.uncurry (hardSampleOp M)) :=
  measurable_from_prod_countable_right fun z ↦
    (lipschitzWith_hardSampleOp M z).continuous.measurable

/-- Mean 1D monotone Lipschitz operator $F_j = \mathbb{E}_j[F_Z]$. -/
noncomputable def hardMeanOp (M : ℕ) (j : Fin M) (x : ℝ) : ℝ :=
  max (-(1 / (4 * (M : ℝ) ^ 2)))
    (min (1 / (4 * (M : ℝ) ^ 2)) ((x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ))))
theorem hardMeanOp_def (M : ℕ) (j : Fin M) (x : ℝ) :
    hardMeanOp M j x = max (-(1 / (4 * (M : ℝ) ^ 2)))
      (min (1 / (4 * (M : ℝ) ^ 2)) ((x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)))) := rfl
theorem abs_hardMeanOp_le {M : ℕ} (j : Fin M) (x : ℝ) :
    |hardMeanOp M j x| ≤ 1 / (4 * (M : ℝ) ^ 2) := by
  have ha : 0 ≤ 1 / (4 * (M : ℝ) ^ 2) := by positivity
  unfold hardMeanOp; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma hardMeanOp_lin_lo {M : ℕ} (j : Fin M) {x : ℝ} (hx : x ≤ (j : ℝ) / M) :
    (x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)) ≤ -(1 / (4 * (M : ℝ) ^ 2)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  rw [div_le_iff₀ (by positivity)]
  linarith [show ((j : ℝ) + 1 / 2) / M = (j : ℝ) / M + 1 / (2 * (M : ℝ)) by ring,
    show -(1 / (4 * (M : ℝ) ^ 2)) * (2 * (M : ℝ)) = -(1 / (2 * (M : ℝ))) by
      field_simp [hMpos.ne']; ring]
private lemma hardMeanOp_lin_hi {M : ℕ} (j : Fin M) {x : ℝ} (hx : ((j : ℝ) + 1) / M ≤ x) :
    1 / (4 * (M : ℝ) ^ 2) ≤ (x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  rw [le_div_iff₀ (by positivity)]
  linarith [show ((j : ℝ) + 1 / 2) / M + 1 / (2 * (M : ℝ)) = ((j : ℝ) + 1) / M by ring,
    show 1 / (4 * (M : ℝ) ^ 2) * (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) by
      field_simp [hMpos.ne']; ring]
theorem hardMeanOp_of_le {M : ℕ} (j : Fin M) {x : ℝ} (hx : x ≤ (j : ℝ) / M) :
    hardMeanOp M j x = -(1 / (4 * (M : ℝ) ^ 2)) := by
  have ha : 0 ≤ 1 / (4 * (M : ℝ) ^ 2) := by positivity
  have hlin := hardMeanOp_lin_lo j hx; unfold hardMeanOp
  rw [min_eq_right (by linarith), max_eq_left hlin]
theorem hardMeanOp_of_ge {M : ℕ} (j : Fin M) {x : ℝ} (hx : ((j : ℝ) + 1) / M ≤ x) :
    hardMeanOp M j x = 1 / (4 * (M : ℝ) ^ 2) := by
  have ha : 0 ≤ 1 / (4 * (M : ℝ) ^ 2) := by positivity
  have hlin := hardMeanOp_lin_hi j hx; unfold hardMeanOp
  rw [min_eq_left hlin, max_eq_right (by linarith)]
theorem hardMeanOp_mem_Icc {M : ℕ} (j : Fin M)
    {x : ℝ} (hx : x ∈ Set.Icc ((j : ℝ) / M) (((j : ℝ) + 1) / M)) :
    hardMeanOp M j x = (x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  have hlo : -(1 / (4 * (M : ℝ) ^ 2)) ≤ (x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hx.1, show (j : ℝ) / M = ((j : ℝ) + 1 / 2) / M - 1 / (2 * (M : ℝ)) by ring,
      show -(1 / (4 * (M : ℝ) ^ 2)) * (2 * (M : ℝ)) = -(1 / (2 * (M : ℝ))) by
        field_simp [hMpos.ne']; ring]
  have hhi : (x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)) ≤ 1 / (4 * (M : ℝ) ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hx.2, show ((j : ℝ) + 1) / M = ((j : ℝ) + 1 / 2) / M + 1 / (2 * (M : ℝ)) by ring,
      show 1 / (4 * (M : ℝ) ^ 2) * (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) by
        field_simp [hMpos.ne']; ring]
  unfold hardMeanOp; rw [min_eq_right hhi, max_eq_right hlo]
/-- Unbiasedness: $\mathbb{E}_j[F_Z(x)] = F_j(x)$ for every `M`, `j : Fin M`, and `x : ℝ`. -/
theorem integral_hardSampleOp (M : ℕ) (j : Fin M) (x : ℝ) :
    ∫ z, hardSampleOp M z x ∂(hardSampleLaw M j) = hardMeanOp M j x := by
  have hM : 1 ≤ M := j.pos; have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hint : ∀ i : Fin (M + 1), Integrable (fun z : Fin (M + 1) → Bool ↦ signVal (z i))
      (hardSampleLaw M j) := fun _ ↦ Integrable.of_finite
  rcases le_or_gt x 0 with hx0 | hx0
  · simp_rw [hardSampleOp_of_nonpos hM _ hx0]; rw [integral_div, integral_signVal_hardSampleLaw,
      ite_eq_left (by simp only [Fin.val_zero, Nat.zero_le]),
      hardMeanOp_of_le j (hx0.trans (div_nonneg (Nat.cast_nonneg _) hMpos.le))]; ring
  · rcases le_or_gt 1 x with hx1 | hx1
    · simp_rw [hardSampleOp_of_one_le hM _ hx1]; rw [integral_div, integral_signVal_hardSampleLaw,
        ite_eq_right (by simp only [Fin.val_last]; omega : ¬ (Fin.last M).1 ≤ j.1),
        hardMeanOp_of_ge j (le_trans ((div_le_one hMpos).2 (by exact_mod_cast j.isLt)) hx1)]; ring
    · let k : Fin M := ⟨⌊(M : ℝ) * x⌋₊,
        (Nat.floor_lt (mul_nonneg hMpos.le hx0.le)).2 ((mul_lt_iff_lt_one_right hMpos).2 hx1)⟩
      have hkx : x ∈ Set.Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M) :=
        ⟨(div_le_iff₀' hMpos).2 (Nat.floor_le (mul_nonneg hMpos.le hx0.le)),
          (le_div_iff₀' hMpos).2 (Nat.lt_floor_add_one ((M : ℝ) * x)).le⟩
      simp_rw [hardSampleOp_mem_Icc_grid _ k hkx]
      rw [integral_div, integral_add ((hint _).const_mul _) ((hint _).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_signVal_hardSampleLaw, integral_signVal_hardSampleLaw]
      rcases lt_trichotomy k.1 j.1 with hlt | heq | hgt
      · rw [ite_eq_left (Nat.le_of_lt hlt : (k.castSucc : Fin (M + 1)).1 ≤ j.1),
          ite_eq_left (by simp; omega : (k.succ : Fin (M + 1)).1 ≤ j.1), hardMeanOp_of_le j
            (hkx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hMpos.le))]
        field_simp [hMpos.ne']; ring
      · have hkxj : x ∈ Set.Icc ((j : ℝ) / M) (((j : ℝ) + 1) / M) := by
          have hk_eq : k = j := Fin.ext heq; rwa [← hk_eq]
        rw [ite_eq_left (by simp [heq] : (k.castSucc : Fin (M + 1)).1 ≤ j.1),
          ite_eq_right (by simp [heq] : ¬ (k.succ : Fin (M + 1)).1 ≤ j.1),
          hardMeanOp_mem_Icc j hkxj, heq]; field_simp [hMpos.ne']; ring
      · rw [ite_eq_right (by simp; omega : ¬ (k.castSucc : Fin (M + 1)).1 ≤ j.1),
          ite_eq_right (by simp; omega : ¬ (k.succ : Fin (M + 1)).1 ≤ j.1), hardMeanOp_of_ge j
            ((div_le_div_of_nonneg_right (by exact_mod_cast hgt) hMpos.le).trans hkx.1)]
        field_simp [hMpos.ne']; ring
theorem monotone_hardMeanOp (M : ℕ) (j : Fin M) : Monotone (hardMeanOp M j) := fun _ _ hxy ↦ by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  exact max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (by positivity)))
theorem hardMeanOp_sub_mul_sub_nonneg (M : ℕ) (j : Fin M) (x y : ℝ) :
    0 ≤ (hardMeanOp M j x - hardMeanOp M j y) * (x - y) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (monotone_hardMeanOp M j hxy))
      (sub_nonpos.2 hxy)
  · exact mul_nonneg (sub_nonneg.2 (monotone_hardMeanOp M j hyx)) (sub_nonneg.2 hyx)
theorem inner_hardMeanOp_sub_nonneg (M : ℕ) (j : Fin M) (x y : ℝ) :
    0 ≤ ⟪hardMeanOp M j x - hardMeanOp M j y, x - y⟫_ℝ := by
  rw [RCLike.inner_apply', conj_trivial]; exact hardMeanOp_sub_mul_sub_nonneg M j x y
private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.2 (max_le (by linarith [le_max_left c v, abs_nonneg (u - v)])
      (by linarith [le_max_right c v, le_abs_self (u - v)])),
    sub_le_iff_le_add.2 (max_le (by linarith [le_max_left c u, abs_nonneg (u - v)])
      (by linarith [le_max_right c u, neg_le_abs (u - v)]))⟩
private lemma abs_min_sub_min_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  rw [abs_sub_le_iff]; constructor
  · linarith [le_min (by linarith [min_le_left c u, abs_nonneg (u - v)] : min c u - |u - v| ≤ c)
      (by linarith [min_le_right c u, le_abs_self (u - v)] : min c u - |u - v| ≤ v)]
  · linarith [le_min (by linarith [min_le_left c v, abs_nonneg (u - v)] : min c v - |u - v| ≤ c)
      (by linarith [min_le_right c v, neg_le_abs (u - v)] : min c v - |u - v| ≤ u)]
theorem abs_hardMeanOp_sub_le (M : ℕ) (j : Fin M) (x y : ℝ) :
    |hardMeanOp M j x - hardMeanOp M j y| ≤ (1 / (2 * (M : ℝ))) * |x - y| := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  calc |hardMeanOp M j x - hardMeanOp M j y|
      ≤ |min (1 / (4 * (M : ℝ) ^ 2)) ((x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ))) -
          min (1 / (4 * (M : ℝ) ^ 2)) ((y - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)))| :=
        abs_max_sub_max_le _ _ _
    _ ≤ |(x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ)) -
          (y - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ))| := abs_min_sub_min_le _ _ _
    _ = (1 / (2 * (M : ℝ))) * |x - y| := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * (M : ℝ)),
          show x - ((j : ℝ) + 1 / 2) / (M : ℝ) - (y - ((j : ℝ) + 1 / 2) / (M : ℝ)) = x - y by ring,
          one_div, inv_mul_eq_div]
theorem lipschitzWith_hardMeanOp (M : ℕ) (j : Fin M) :
    LipschitzWith (1 / (2 * (M : ℝ))).toNNReal (hardMeanOp M j) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (2 * (M : ℝ)))] using
    abs_hardMeanOp_sub_le M j x y
/-- Unique zero $x_j^\star = (j + 1/2) / M$ of `hardMeanOp M j`. -/
noncomputable def hardZero (M : ℕ) (j : Fin M) : ℝ := ((j : ℝ) + 1 / 2) / (M : ℝ)
theorem hardZero_def (M : ℕ) (j : Fin M) : hardZero M j = ((j : ℝ) + 1 / 2) / (M : ℝ) := rfl
theorem hardMeanOp_eq_zero_iff (M : ℕ) (j : Fin M) (x : ℝ) :
    hardMeanOp M j x = 0 ↔ x = hardZero M j := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  have ha_pos : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
  unfold hardMeanOp hardZero; constructor
  · intro hx
    have hmin : min (1 / (4 * (M : ℝ) ^ 2)) ((x - ((j : ℝ) + 1 / 2) / M) / (2 * M)) = 0 := by
      rcases le_total (-(1 / (4 * (M : ℝ) ^ 2)))
          (min (1 / (4 * (M : ℝ) ^ 2)) ((x - ((j : ℝ) + 1 / 2) / M) / (2 * M))) with h | h
      · rwa [max_eq_right h] at hx
      · rw [max_eq_left h] at hx; linarith
    have hq : (x - ((j : ℝ) + 1 / 2) / M) / (2 * M) = 0 := by
      rcases le_total (1 / (4 * (M : ℝ) ^ 2)) ((x - ((j : ℝ) + 1 / 2) / M) / (2 * M)) with h | h
      · rw [min_eq_left h] at hmin; linarith
      · rwa [min_eq_right h] at hmin
    have := (div_eq_zero_iff.1 hq).resolve_right (by positivity); linarith
  · rintro rfl; simp
theorem abs_zero_sub_hardZero_le_one (M : ℕ) (j : Fin M) : |0 - hardZero M j| ≤ 1 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  have hj1 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
  unfold hardZero; rw [zero_sub, abs_neg, abs_of_pos (by positivity), div_le_one hMpos]; linarith
/-- Variance bound $\mathbb{E}_j[(F_Z(x) - F_j(x))^2] \le 1 / M^2$. -/
theorem integral_sq_sub_hardMeanOp_le (M : ℕ) (j : Fin M) (x : ℝ) :
    ∫ z, (hardSampleOp M z x - hardMeanOp M j x) ^ 2 ∂(hardSampleLaw M j) ≤ 1 / (M : ℝ) ^ 2 := by
  have hM : 1 ≤ M := j.pos; have hmean := integral_hardSampleOp M j x
  set f : (Fin (M + 1) → Bool) → ℝ := fun z ↦ hardSampleOp M z x; set c : ℝ := hardMeanOp M j x
  have h1 : Integrable (fun z ↦ f z ^ 2) (hardSampleLaw M j) := Integrable.of_finite
  have h2 : Integrable (fun z ↦ 2 * c * f z) (hardSampleLaw M j) := Integrable.of_finite
  have h3 : Integrable (fun _ : Fin (M + 1) → Bool ↦ c ^ 2) (hardSampleLaw M j) :=
    Integrable.of_finite
  rw [show (fun z ↦ (f z - c) ^ 2) = fun z ↦ (f z ^ 2 - 2 * c * f z) + c ^ 2 by ext z; ring,
    integral_add (f := fun z ↦ f z ^ 2 - 2 * c * f z) (g := fun _ ↦ c ^ 2) (h1.sub h2) h3,
    integral_sub (f := fun z ↦ f z ^ 2) (g := fun z ↦ 2 * c * f z) h1 h2,
    integral_const_mul, hmean, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsq : ∫ z, f z ^ 2 ∂(hardSampleLaw M j) ≤ 1 / (M : ℝ) ^ 2 := by
    calc ∫ z, f z ^ 2 ∂(hardSampleLaw M j)
        ≤ ∫ _ : Fin (M + 1) → Bool, (1 / (M : ℝ) ^ 2) ∂(hardSampleLaw M j) := by
          refine integral_mono h1 Integrable.of_finite fun z ↦ ?_
          calc f z ^ 2 = |f z| ^ 2 := (sq_abs _).symm
            _ ≤ (1 / (M : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_hardSampleOp_le hM z x) 2
            _ = 1 / (M : ℝ) ^ 2 := by ring
      _ = 1 / (M : ℝ) ^ 2 := by simp
  nlinarith [sq_nonneg c]
theorem abs_hardNoise_sub_le (M : ℕ) (j : Fin M) (z : Fin (M + 1) → Bool) (x y : ℝ) :
    |(hardSampleOp M z x - hardMeanOp M j x) - (hardSampleOp M z y - hardMeanOp M j y)| ≤
      3 * |x - y| := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast j.pos
  have h3 : 1 / (2 * (M : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc |(hardSampleOp M z x - hardMeanOp M j x) - (hardSampleOp M z y - hardMeanOp M j y)|
      = |(hardSampleOp M z x - hardSampleOp M z y) - (hardMeanOp M j x - hardMeanOp M j y)| := by
        ring_nf
    _ ≤ |hardSampleOp M z x - hardSampleOp M z y| + |hardMeanOp M j x - hardMeanOp M j y| :=
        abs_sub _ _
    _ ≤ 2 * |x - y| + (1 / (2 * (M : ℝ))) * |x - y| :=
        add_le_add (abs_hardSampleOp_sub_le M z x y) (abs_hardMeanOp_sub_le M j x y)
    _ ≤ 3 * |x - y| := by nlinarith [abs_nonneg (x - y)]
/-- Mean-square Lipschitz noise bound ($L_\Delta = 3$). -/
theorem integral_sq_hardNoise_sub_le (M : ℕ) (j : Fin M) (x y : ℝ) :
    ∫ z, ((hardSampleOp M z x - hardMeanOp M j x) -
        (hardSampleOp M z y - hardMeanOp M j y)) ^ 2 ∂(hardSampleLaw M j) ≤ 9 * |x - y| ^ 2 := by
  calc ∫ z, ((hardSampleOp M z x - hardMeanOp M j x) -
        (hardSampleOp M z y - hardMeanOp M j y)) ^ 2 ∂(hardSampleLaw M j)
      ≤ ∫ _ : Fin (M + 1) → Bool, (9 * |x - y| ^ 2) ∂(hardSampleLaw M j) := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_
        calc _ = |(hardSampleOp M z x - hardMeanOp M j x) -
              (hardSampleOp M z y - hardMeanOp M j y)| ^ 2 := (sq_abs _).symm
          _ ≤ (3 * |x - y|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_hardNoise_sub_le M j z x y) 2
          _ = 9 * |x - y| ^ 2 := by ring
    _ = 9 * |x - y| ^ 2 := by simp
/-- Identification residual threshold $\tau_M = 1 / (8 M^2)$. -/
noncomputable def hardTau (M : ℕ) : ℝ := 1 / (8 * (M : ℝ) ^ 2)
/-- Identification interval $I_j = [(j + 1/4)/M, (j + 3/4)/M]$. -/
noncomputable def hardInterval (M : ℕ) (j : Fin M) : Set ℝ :=
  Set.Icc (((j : ℝ) + 1 / 4) / (M : ℝ)) (((j : ℝ) + 3 / 4) / (M : ℝ))
theorem abs_hardMeanOp_le_hardTau_iff (M : ℕ) (j : Fin M) (x : ℝ) :
    |hardMeanOp M j x| ≤ hardTau M ↔ x ∈ hardInterval M j := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  have ha_pos : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
  have htau_lt : hardTau M < 1 / (4 * (M : ℝ) ^ 2) := by
    unfold hardTau; exact div_lt_div_of_pos_left one_pos (by positivity) (by nlinarith)
  have h2M : 0 < 2 * (M : ℝ) := by positivity
  have hlin_iff :
      |(x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ))| ≤ hardTau M ↔ x ∈ hardInterval M j := by
    rw [abs_div, abs_of_pos h2M, div_le_iff₀ h2M, abs_le,
      show hardTau M * (2 * (M : ℝ)) = 1 / (4 * (M : ℝ)) by
        unfold hardTau; field_simp [hMpos.ne']; ring]
    simp only [hardInterval, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith [show
      ((j : ℝ) + 1 / 2) / M - 1 / (4 * (M : ℝ)) = ((j : ℝ) + 1 / 4) / M from by ring,
      show ((j : ℝ) + 1 / 2) / M + 1 / (4 * (M : ℝ)) = ((j : ℝ) + 3 / 4) / M from by ring]
  rw [← hlin_iff]; unfold hardMeanOp; set u := (x - ((j : ℝ) + 1 / 2) / (M : ℝ)) / (2 * (M : ℝ))
  rcases le_or_gt u (-(1 / (4 * (M : ℝ) ^ 2))) with hu1 | hu1
  · rw [min_eq_right (hu1.trans (by linarith)), max_eq_left hu1, abs_neg, abs_of_pos ha_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by exfalso; rw [abs_le] at h; linarith [h.1]⟩
  · rcases le_or_gt (1 / (4 * (M : ℝ) ^ 2)) u with hu2 | hu2
    · rw [min_eq_left hu2, max_eq_right (by linarith), abs_of_pos ha_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by exfalso; rw [abs_le] at h; linarith [h.2]⟩
    · rw [min_eq_right hu2.le, max_eq_right hu1.le]
theorem pairwiseDisjoint_hardInterval (M : ℕ) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (hardInterval M) := fun j₁ _ j₂ _ hne ↦ by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j₁.pos
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    linarith [hx₁.2, hx₂.1,
      div_lt_div_of_pos_right (by linarith : (j₁ : ℝ) + 3 / 4 < (j₂ : ℝ) + 1 / 4) hMpos]
  · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    linarith [hx₂.2, hx₁.1,
      div_lt_div_of_pos_right (by linarith : (j₂ : ℝ) + 3 / 4 < (j₁ : ℝ) + 1 / 4) hMpos]
/-- Deterministic rounding from `ℝ` to `Fin M` sending `hardInterval M j` to `j`. -/
noncomputable def roundToInterval (M : ℕ) (hM : 0 < M) (x : ℝ) : Fin M :=
  let k := Int.toNat ⌊(M : ℝ) * x⌋; if hk : k < M then ⟨k, hk⟩ else ⟨0, hM⟩
theorem roundToInterval_eq_of_mem_hardInterval {M : ℕ} (hM : 0 < M) {j : Fin M} {x : ℝ}
    (hx : x ∈ hardInterval M j) : roundToInterval M hM x = j := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ⌊(M : ℝ) * x⌋ = (j.1 : ℤ) := Int.floor_eq_iff.2 ⟨by
    exact_mod_cast (by linarith [(div_le_iff₀' hMpos).1 hx.1] : (j : ℝ) ≤ (M : ℝ) * x),
    by exact_mod_cast (by linarith [(le_div_iff₀' hMpos).1 hx.2] : (M : ℝ) * x < (j : ℝ) + 1)⟩
  unfold roundToInterval; simp only [hfl, Int.toNat_natCast, j.isLt, ↓reduceDIte, Fin.eta]
@[fun_prop] theorem measurable_roundToInterval (M : ℕ) (hM : 0 < M) :
    Measurable (roundToInterval M hM) := by
  let f : ℤ → Fin M := fun z ↦ if hk : z.toNat < M then ⟨z.toNat, hk⟩ else ⟨0, hM⟩
  exact (measurable_of_countable f).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))

/-! ### 3. Infinite Matrix Laws and Adaptive Matrix Algorithms -/

/-- Infinite array of i.i.d. rows in `{false, true} ^ (M + 1)`. -/
abbrev MatrixSpace (M : ℕ) : Type := ℕ → (Fin (M + 1) → Bool)
/-- Infinite-row product probability law under hidden index `j : Fin M`. -/
noncomputable def matrixLaw (M : ℕ) (j : Fin M) : Measure (MatrixSpace M) :=
  Measure.infinitePi (fun _ : ℕ ↦ hardSampleLaw M j)
/-- Fair reference infinite-row product probability law. -/
noncomputable def matrixRefLaw (M : ℕ) : Measure (MatrixSpace M) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairSampleLaw M)
instance instIsProbabilityMeasure_matrixLaw (M : ℕ) (j : Fin M) :
    IsProbabilityMeasure (matrixLaw M j) := by unfold matrixLaw; infer_instance
instance instIsProbabilityMeasure_matrixRefLaw (M : ℕ) :
    IsProbabilityMeasure (matrixRefLaw M) := by unfold matrixRefLaw; infer_instance
private lemma infinitePi_prod_cell_eq {M : ℕ} {μ : Fin (M + 1) → Measure Bool}
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset (ℕ × Fin (M + 1)))
    (v : ℕ × Fin (M + 1) → Bool) :
    (Measure.infinitePi (fun _ : ℕ ↦ Measure.pi μ))
      {Z : MatrixSpace M | ∀ p ∈ S, Z p.1 p.2 = v p} = ∏ p ∈ S, μ p.2 {v p} := by
  simp_rw [← Measure.infinitePi_eq_pi μ]
  have hind := ProbabilityTheory.iIndepFun_uncurry_infinitePi' (ι := ℕ) (κ := Fin (M + 1))
    (fun _ ↦ μ) (fun _ _ ↦ measurable_id)
  rw [show {Z : MatrixSpace M | ∀ p ∈ S, Z p.1 p.2 = v p} =
      ⋂ p ∈ S, (fun Z : MatrixSpace M ↦ Z p.1 p.2) ⁻¹' {v p} by ext Z; simp]
  have hs : ∀ p ∈ S, MeasurableSet[MeasurableSpace.comap
      (fun Z : MatrixSpace M ↦ id (Z p.1 p.2)) inferInstance]
      ((fun Z : MatrixSpace M ↦ Z p.1 p.2) ⁻¹' {v p}) := fun p _ ↦
    ⟨{v p}, measurableSet_singleton _, rfl⟩
  rw [hind.meas_biInter hs]; refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hev : (fun Z : MatrixSpace M ↦ Z p.1 p.2) ⁻¹' {v p} =
      (fun Z : MatrixSpace M ↦ Z p.1) ⁻¹' ((fun f : Fin (M + 1) → Bool ↦ f p.2) ⁻¹' {v p}) := rfl
  rw [hev, ← Measure.map_apply (measurable_pi_apply p.1)
    ((measurable_pi_apply p.2) (measurableSet_singleton _)), Measure.infinitePi_map_eval,
    ← Measure.map_apply (measurable_pi_apply p.2) (measurableSet_singleton _),
    Measure.infinitePi_map_eval]

/-- Adaptive `q`-query randomized matrix-entry algorithm with internal randomness space `R`. -/
structure AdaptiveMatrixAlgo (M q : ℕ) (R : Type*) [MeasurableSpace R] where
  /-- Adaptive row-column query selector at step `t` given randomness and prior Boolean replies. -/
  query : ∀ t : Fin q, R → (Fin t.1 → Bool) → ℕ × Fin (M + 1)
  measurable_query : ∀ (t : Fin q) (y : Fin t.1 → Bool), Measurable fun r ↦ query t r y
  /-- Final hidden-index estimator in `Fin M` given randomness and full transcript. -/
  estimate : R → (Fin q → Bool) → Fin M
  measurable_estimate : ∀ y, Measurable fun r ↦ estimate r y
/-- Prefix truncation of a transcript from length `s` to `t ≤ s`. -/
def takePrefix {s t : ℕ} (ht : t ≤ s) (y : Fin s → Bool) : Fin t → Bool :=
  fun u ↦ y ⟨u.1, lt_of_lt_of_le u.2 ht⟩
/-- Execute an `AdaptiveMatrixAlgo` for `t ≤ q` steps on randomness `r` and matrix `Z`. -/
def matrixTranscript {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (Z : MatrixSpace M) :
    ∀ t : ℕ, t ≤ q → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | t + 1, ht => let hist := matrixTranscript alg r Z t (Nat.le_of_succ_le ht)
    let coord := alg.query ⟨t, ht⟩ r hist; Fin.snoc hist (Z coord.1 coord.2)
/-- Final index estimate $\widehat{J} \in \mathrm{Fin}\,M$ produced after `q` queries. -/
def runEstimate {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (Z : MatrixSpace M) : Fin M :=
  alg.estimate r (matrixTranscript alg r Z q le_rfl)
lemma measurable_matrixTranscript {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) :
    ∀ (t : ℕ) (ht : t ≤ q),
      Measurable fun p : R × MatrixSpace M ↦ matrixTranscript alg p.1 p.2 t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_matrixTranscript alg t (Nat.le_of_succ_le ht); let t' : Fin q := ⟨t, ht⟩
    have hcoord : Measurable fun p : R × MatrixSpace M ↦
        alg.query t' p.1 (matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht)) := by
      refine measurable_to_countable' fun c ↦ ?_
      rw [show (fun p : R × MatrixSpace M ↦ alg.query t' p.1
            (matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht))) ⁻¹' {c} =
          ⋃ y : Fin t → Bool, (({r : R | alg.query t' r y = c} ×ˢ Set.univ) ∩
            {p : R × MatrixSpace M |
              matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht) = y}) by ext ⟨r, Z⟩; simp [t']]
      exact MeasurableSet.iUnion fun y ↦ MeasurableSet.inter
        (((alg.measurable_query t' y) (measurableSet_singleton c)).prod MeasurableSet.univ)
        (ih (measurableSet_singleton y))
    have hbit : Measurable fun p : R × MatrixSpace M ↦
        p.2 (alg.query t' p.1 (matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht))).1
          (alg.query t' p.1 (matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht))).2 := by
      refine measurable_to_countable' fun b ↦ ?_
      rw [show (fun p : R × MatrixSpace M ↦
            p.2 (alg.query t' p.1 (matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht))).1
              (alg.query t' p.1
                (matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht))).2) ⁻¹' {b} =
          ⋃ c : ℕ × Fin (M + 1), ({p : R × MatrixSpace M | alg.query t' p.1
              (matrixTranscript alg p.1 p.2 t (Nat.le_of_succ_le ht)) = c} ∩
            (Set.univ ×ˢ {Z : MatrixSpace M | Z c.1 c.2 = b})) by ext ⟨r, Z⟩; simp]
      refine MeasurableSet.iUnion fun c ↦
        MeasurableSet.inter (hcoord (measurableSet_singleton c)) ?_
      have hc1 : Measurable fun Z : MatrixSpace M ↦ Z c.1 := measurable_pi_apply c.1
      exact MeasurableSet.univ.prod
        (((measurable_pi_apply c.2).comp hc1) (measurableSet_singleton b))
    refine measurable_pi_iff.2 fun i ↦ ?_; cases i using Fin.lastCases with
    | last => simpa [matrixTranscript, t'] using hbit
    | cast u =>
      simp only [matrixTranscript, Fin.snoc_castSucc]; exact (measurable_pi_apply u).comp ih
lemma measurable_matrixTranscript_fix {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (t : ℕ) (ht : t ≤ q) :
    Measurable fun Z : MatrixSpace M ↦ matrixTranscript alg r Z t ht :=
  (measurable_matrixTranscript alg t ht).comp measurable_prodMk_left
lemma measurable_runEstimate {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) :
    Measurable fun p : R × MatrixSpace M ↦ runEstimate alg p.1 p.2 := by
  refine measurable_to_countable' fun j ↦ ?_
  rw [show (fun p : R × MatrixSpace M ↦ runEstimate alg p.1 p.2) ⁻¹' {j} =
      ⋃ y : Fin q → Bool, (({r : R | alg.estimate r y = j} ×ˢ Set.univ) ∩
        {p : R × MatrixSpace M | matrixTranscript alg p.1 p.2 q le_rfl = y}) by
    ext ⟨r, Z⟩; simp [runEstimate]]
  exact MeasurableSet.iUnion fun y ↦ MeasurableSet.inter
    (((alg.measurable_estimate y) (measurableSet_singleton j)).prod MeasurableSet.univ)
    (measurable_matrixTranscript alg q le_rfl (measurableSet_singleton y))
/-- Cell queried at step `u : Fin t` along a fixed partial transcript `h : Fin t → Bool`. -/
def cellAlong {M q : ℕ} {R : Type*} [MeasurableSpace R] (alg : AdaptiveMatrixAlgo M q R)
    (r : R) (t : ℕ) (ht : t ≤ q) (h : Fin t → Bool) (u : Fin t) : ℕ × Fin (M + 1) :=
  alg.query ⟨u.1, lt_of_lt_of_le u.2 ht⟩ r (takePrefix u.2.le h)
private lemma snoc_lt {n : ℕ} {α : Type*} (f : Fin n → α) (a : α)
    (k : Fin (n + 1)) (hk : k.1 < n) : Fin.snoc (α := fun _ ↦ α) f a k = f ⟨k.1, hk⟩ := by
  cases k using Fin.lastCases with
  | last => exact absurd hk (by simp)
  | cast v => simp only [Fin.snoc_castSucc, Fin.val_castSucc]
private lemma takePrefix_matrixTranscript {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (Z : MatrixSpace M) :
    ∀ (s t : ℕ) (hts : t ≤ s) (hsq : s ≤ q),
      takePrefix hts (matrixTranscript alg r Z s hsq) =
        matrixTranscript alg r Z t (hts.trans hsq)
  | 0, 0, _, _ => Subsingleton.elim _ _
  | s + 1, t, hts, hsq => by
    rcases lt_or_eq_of_le hts with hlt | rfl
    · have hts' : t ≤ s := Nat.le_of_lt_succ hlt; ext u
      have hs1 : takePrefix hts (matrixTranscript alg r Z (s + 1) hsq) u =
          takePrefix hts' (matrixTranscript alg r Z s (Nat.le_of_succ_le hsq)) u :=
        snoc_lt _ _ _ (lt_of_lt_of_le u.2 hts')
      rw [hs1, takePrefix_matrixTranscript alg r Z s t hts' (Nat.le_of_succ_le hsq)]
    · ext u; rfl
private lemma matrixTranscript_eq_iff {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (Z : MatrixSpace M) :
    ∀ (t : ℕ) (ht : t ≤ q) (h : Fin t → Bool), matrixTranscript alg r Z t ht = h ↔
      ∀ u : Fin t, Z (cellAlong alg r t ht h u).1 (cellAlong alg r t ht h u).2 = h u
  | 0, _, h => by simp [Subsingleton.elim _ h]
  | t + 1, ht, h => by
    have hcell_cast : ∀ v : Fin t, cellAlong alg r (t + 1) ht h v.castSucc =
        cellAlong alg r t (Nat.le_of_succ_le ht) (Fin.init h) v := fun v ↦ by
      simp only [cellAlong, Fin.val_castSucc]; congr 1
    have hcell_last : cellAlong alg r (t + 1) ht h (Fin.last t) =
        alg.query ⟨t, ht⟩ r (Fin.init h) := by simp only [cellAlong, Fin.val_last]; congr 1
    constructor
    · intro heq u
      have hinit : matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = Fin.init h := by
        simpa [matrixTranscript] using congr_arg Fin.init heq
      have ih := (matrixTranscript_eq_iff alg r Z t (Nat.le_of_succ_le ht) (Fin.init h)).1 hinit
      cases u using Fin.lastCases with
      | last =>
        have hlast := congr_fun heq (Fin.last t)
        simp only [matrixTranscript, Fin.snoc_last] at hlast; rw [hcell_last, ← hinit]; exact hlast
      | cast v => rw [hcell_cast v]; exact ih v
    · intro hall
      have ih : matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = Fin.init h :=
        (matrixTranscript_eq_iff alg r Z t (Nat.le_of_succ_le ht) (Fin.init h)).2 fun v ↦ by
          rw [← hcell_cast v]; exact hall v.castSucc
      have hlast : Z (alg.query ⟨t, ht⟩ r (matrixTranscript alg r Z t (Nat.le_of_succ_le ht))).1
          (alg.query ⟨t, ht⟩ r (matrixTranscript alg r Z t (Nat.le_of_succ_le ht))).2 =
          h (Fin.last t) := by rw [ih, ← hcell_last]; exact hall (Fin.last t)
      ext u; cases u using Fin.lastCases with
      | last => simpa [matrixTranscript] using hlast
      | cast v => simp only [matrixTranscript, Fin.snoc_castSucc, ih]; rfl
private lemma cellAlong_snoc_cast {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (t : ℕ) (ht : t + 1 ≤ q)
    (h : Fin t → Bool) (b : Bool) (u : Fin t) :
    cellAlong alg r (t + 1) ht (Fin.snoc h b) u.castSucc =
      cellAlong alg r t (Nat.le_of_succ_le ht) h u := by
  simp only [cellAlong, Fin.val_castSucc]; congr 1; ext v; exact snoc_lt h b _ (lt_trans v.2 u.2)
private lemma cellAlong_snoc_last {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (t : ℕ) (ht : t + 1 ≤ q)
    (h : Fin t → Bool) (b : Bool) :
    cellAlong alg r (t + 1) ht (Fin.snoc h b) (Fin.last t) = alg.query ⟨t, ht⟩ r h := by
  simp only [cellAlong, Fin.val_last]; congr 1; ext v; exact snoc_lt h b _ v.2
private lemma pi_transcript_snoc_of_mem {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (t : ℕ) (ht : t + 1 ≤ q) (h : Fin t → Bool) {u : Fin t}
    (hu : cellAlong alg r t (Nat.le_of_succ_le ht) h u = alg.query ⟨t, ht⟩ r h) (b : Bool) :
    {Z : MatrixSpace M | matrixTranscript alg r Z (t + 1) ht = Fin.snoc h b} =
      if b = h u then {Z : MatrixSpace M | matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = h}
      else ∅ := by
  ext Z; simp only [Set.mem_ofPred_eq, matrixTranscript_eq_iff]; split_ifs with hb
  · exact ⟨fun hall v ↦ by simpa [cellAlong_snoc_cast] using hall v.castSucc, fun hall v ↦ by
      cases v using Fin.lastCases with
      | last => rw [cellAlong_snoc_last, ← hu, Fin.snoc_last, hb]; exact hall u
      | cast w => simpa [cellAlong_snoc_cast] using hall w⟩
  · simp only [Set.mem_empty_iff_false, iff_false]
    intro hall; have h1 := hall u.castSucc; have h2 := hall (Fin.last t)
    rw [cellAlong_snoc_cast, Fin.snoc_castSucc, hu] at h1
    rw [cellAlong_snoc_last, Fin.snoc_last] at h2; exact hb (h2.symm.trans h1)
private lemma pi_transcript_snoc_of_not_mem {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (t : ℕ) (ht : t + 1 ≤ q)
    (h : Fin t → Bool) (μ : Fin (M + 1) → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (hfresh : ∀ u : Fin t, cellAlong alg r t (Nat.le_of_succ_le ht) h u ≠ alg.query ⟨t, ht⟩ r h)
    (b : Bool) :
    (Measure.infinitePi (fun _ : ℕ ↦ Measure.pi μ))
      {Z : MatrixSpace M | matrixTranscript alg r Z (t + 1) ht = Fin.snoc h b} =
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.pi μ))
        {Z : MatrixSpace M | matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = h} *
        μ (alg.query ⟨t, ht⟩ r h).2 {b} := by
  classical
  set c := alg.query ⟨t, ht⟩ r h
  let f : Fin t → ℕ × Fin (M + 1) := cellAlong alg r t (Nat.le_of_succ_le ht) h
  by_cases hcons : ∀ u₁ u₂ : Fin t, f u₁ = f u₂ → h u₁ = h u₂
  · let S : Finset (ℕ × Fin (M + 1)) := Finset.univ.image f
    have hcS : c ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hfresh
    let v : ℕ × Fin (M + 1) → Bool := fun p ↦
      if hp : ∃ u : Fin t, f u = p then h hp.choose else false
    have hv : ∀ u : Fin t, v (f u) = h u := fun u ↦ by
      dsimp only [v]; split_ifs with hp
      · exact hcons _ _ hp.choose_spec
      · exact absurd ⟨u, rfl⟩ hp
    have hE : {Z : MatrixSpace M | matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = h} =
        {Z : MatrixSpace M | ∀ p ∈ S, Z p.1 p.2 = v p} := by
      ext Z; simp only [Set.mem_ofPred_eq, matrixTranscript_eq_iff]
      exact ⟨fun hall p hp ↦ by
          rcases Finset.mem_image.1 hp with ⟨u, _, rfl⟩; rw [hv u]; exact hall u,
        fun hall u ↦ by
          rw [← hv u]; exact hall (f u) (Finset.mem_image_of_mem f (Finset.mem_univ u))⟩
    have hEF : {Z : MatrixSpace M | matrixTranscript alg r Z (t + 1) ht = Fin.snoc h b} =
        {Z : MatrixSpace M | ∀ p ∈ insert c S, Z p.1 p.2 = Function.update v c b p} := by
      ext Z; simp only [Set.mem_ofPred_eq, matrixTranscript_eq_iff]; constructor
      · intro hall p hp; rcases Finset.mem_insert.1 hp with rfl | hpS
        · simpa [cellAlong_snoc_last] using hall (Fin.last t)
        · rcases Finset.mem_image.1 hpS with ⟨u, _, rfl⟩
          rw [Function.update_of_ne (hfresh u), hv u]
          simpa [cellAlong_snoc_cast] using hall u.castSucc
      · intro hall w; cases w using Fin.lastCases with
        | last => simpa [cellAlong_snoc_last] using hall c (Finset.mem_insert_self _ _)
        | cast u =>
          have h1 := hall (f u)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ u)))
          rw [Function.update_of_ne (hfresh u), hv u] at h1; simpa [cellAlong_snoc_cast] using h1
    rw [hE, hEF, infinitePi_prod_cell_eq, infinitePi_prod_cell_eq, Finset.prod_insert hcS,
      Finset.prod_congr rfl fun p hp ↦
        by rw [Function.update_of_ne (fun hpc ↦ hcS (by rw [hpc] at hp; exact hp))],
      Function.update_self, mul_comm]
  · push Not at hcons; rcases hcons with ⟨u₁, u₂, heq, hne⟩
    have heq' : cellAlong alg r t (Nat.le_of_succ_le ht) h u₁ =
        cellAlong alg r t (Nat.le_of_succ_le ht) h u₂ := heq
    rw [show {Z : MatrixSpace M | matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = h} = ∅ by
        ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          matrixTranscript_eq_iff]
        intro hall; exact hne ((hall u₁).symm.trans (by rw [heq']; exact hall u₂)),
      show {Z : MatrixSpace M | matrixTranscript alg r Z (t + 1) ht = Fin.snoc h b} = ∅ by
        ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          matrixTranscript_eq_iff]
        intro hall; have h1 := hall u₁.castSucc; have h2 := hall u₂.castSucc
        rw [cellAlong_snoc_cast, Fin.snoc_castSucc] at h1 h2
        exact hne (h1.symm.trans (by rw [heq']; exact h2)),
      measure_empty, zero_mul]
private lemma kl_bernoulli_bias_le {M : ℕ} (j : Fin M) (i : Fin (M + 1)) :
    ∑ b : Bool, (hardCoordLaw M j i).real {b} *
        Real.log ((hardCoordLaw M j i).real {b} / fairBoolLaw.real {b}) ≤
      1 / (4 * (M : ℝ) ^ 2) := by
  have hM : 0 < M := j.pos; have ha_pos := hardBias_pos hM; have ha_le := hardBias_le_one_eighth hM
  have hlog1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - 2 * hardBias M)
  have hlog2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * hardBias M)
  have hle_a2 : 4 * hardBias M ^ 2 ≤ 1 / (4 * (M : ℝ) ^ 2) := by
    unfold hardBias; have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    rw [show 4 * (1 / (8 * (M : ℝ))) ^ 2 = 1 / (16 * (M : ℝ) ^ 2) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  simp only [Fintype.sum_bool, hardCoordLaw_real_singleton_true, hardCoordLaw_real_singleton_false,
    fairBoolLaw_real_singleton, hardCoordProbTrue]
  split_ifs
  · rw [show (1 / 2 - hardBias M) / (1 / 2) = 1 - 2 * hardBias M by ring,
      show (1 - (1 / 2 - hardBias M)) / (1 / 2) = 1 + 2 * hardBias M by ring]
    linarith [mul_le_mul_of_nonneg_left hlog1 (by linarith : 0 ≤ 1 / 2 - hardBias M),
      mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 1 - (1 / 2 - hardBias M))]
  · rw [show (1 / 2 + hardBias M) / (1 / 2) = 1 + 2 * hardBias M by ring,
      show (1 - (1 / 2 + hardBias M)) / (1 / 2) = 1 - 2 * hardBias M by ring]
    linarith [mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 1 / 2 + hardBias M),
      mul_le_mul_of_nonneg_left hlog1 (by linarith : 0 ≤ 1 - (1 / 2 + hardBias M))]
private lemma klDiv_fintype_eq_ofReal_sum_of_ac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h_ac : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal (∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) := by
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun x hx ↦ h_ac x
      (measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hx)) hs)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (μ := μ) Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp only [smul_eq_mul]
  by_cases hμx : μ.real {x} = 0
  · simp [hμx]
  · have hνx : ν {x} ≠ 0 := fun h0 ↦ hμx (by rw [Measure.real, h_ac x h0, ENNReal.toReal_zero])
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν x hνx (measure_ne_top ν _)]
private lemma map_transcript_singleton {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (μ : Measure (MatrixSpace M)) (alg : AdaptiveMatrixAlgo M q R) (r : R)
    (t : ℕ) (ht : t ≤ q) (h : Fin t → Bool) :
    (μ.map (fun Z ↦ matrixTranscript alg r Z t ht)) {h} =
      μ {Z | matrixTranscript alg r Z t ht = h} := by
  rw [Measure.map_apply (measurable_matrixTranscript_fix alg r t ht) (measurableSet_singleton _)]
  rfl
private lemma transcript_ac {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (j : Fin M) :
    ∀ (t : ℕ) (ht : t ≤ q) (h : Fin t → Bool),
      ((matrixRefLaw M).map (fun Z ↦ matrixTranscript alg r Z t ht)) {h} = 0 →
      ((matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z t ht)) {h} = 0
  | 0, _, h, hQ0 => by
    have huniv : ({h} : Set (Fin 0 → Bool)) = Set.univ :=
      Set.eq_univ_iff_forall.2 fun _ ↦ Subsingleton.elim _ _
    exact absurd (by rw [huniv, measure_univ] :
      ((matrixRefLaw M).map (fun Z ↦ matrixTranscript alg r Z 0 (Nat.zero_le q))) {h} = 1)
      (by simp [hQ0])
  | t + 1, ht, h', hQ0 => by
    rw [← Fin.snoc_init_self h'] at hQ0 ⊢; set h := Fin.init h'; set b := h' (Fin.last t)
    rw [map_transcript_singleton] at hQ0 ⊢
    have ih : (matrixRefLaw M) {Z | matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = h} = 0 →
        (matrixLaw M j) {Z | matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = h} = 0 := by
      have ih0 := transcript_ac alg r j t (Nat.le_of_succ_le ht) h
      rwa [map_transcript_singleton, map_transcript_singleton] at ih0
    by_cases hmem :
        ∃ u : Fin t, cellAlong alg r t (Nat.le_of_succ_le ht) h u = alg.query ⟨t, ht⟩ r h
    · obtain ⟨u, hu⟩ := hmem
      rw [pi_transcript_snoc_of_mem alg r t ht h hu b] at hQ0 ⊢; split_ifs with hb
      · rw [ite_eq_left hb] at hQ0; exact ih hQ0
      · simp
    · push Not at hmem
      have hQ_snoc := pi_transcript_snoc_of_not_mem alg r t ht h (fun _ ↦ fairBoolLaw) hmem b
      have hP_snoc := pi_transcript_snoc_of_not_mem alg r t ht h (hardCoordLaw M j) hmem b
      change (Measure.infinitePi (fun _ ↦ Measure.pi (fun _ ↦ fairBoolLaw)))
        {Z | matrixTranscript alg r Z (t + 1) ht = Fin.snoc h b} = 0 at hQ0; rw [hQ_snoc] at hQ0
      have hQt0 :
          (matrixRefLaw M) {Z | matrixTranscript alg r Z t (Nat.le_of_succ_le ht) = h} = 0 :=
        (mul_eq_zero.1 hQ0).resolve_right (by rw [fairBoolLaw_singleton]; simp)
      change (Measure.infinitePi (fun _ ↦ Measure.pi (hardCoordLaw M j)))
        {Z | matrixTranscript alg r Z (t + 1) ht = Fin.snoc h b} = 0
      rw [hP_snoc]; exact mul_eq_zero_of_left (ih hQt0) _
private lemma transcript_kl_bound {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (j : Fin M) :
    ∀ (t : ℕ) (ht : t ≤ q),
      (∑ h : Fin t → Bool,
        ((matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z t ht)).real {h} *
        Real.log (((matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z t ht)).real {h} /
          ((matrixRefLaw M).map (fun Z ↦ matrixTranscript alg r Z t ht)).real {h})) ≤
        (t : ℝ) / (4 * (M : ℝ) ^ 2)
  | 0, _ => by
    have huniv : ({Fin.elim0} : Set (Fin 0 → Bool)) = Set.univ :=
      Set.eq_univ_iff_forall.2 fun _ ↦ Subsingleton.elim _ _
    have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by rw [Finset.univ_unique]; rfl
    simp only [Nat.cast_zero, zero_div, h1, Finset.sum_singleton]
    rw [huniv, probReal_univ, probReal_univ, div_self one_ne_zero, Real.log_one, mul_zero]
  | t + 1, ht => by
    have ih := transcript_kl_bound alg r j t (Nat.le_of_succ_le ht)
    set P := (matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z (t + 1) ht)
    set Q := (matrixRefLaw M).map (fun Z ↦ matrixTranscript alg r Z (t + 1) ht)
    set Pt := (matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z t (Nat.le_of_succ_le ht))
    set Qt := (matrixRefLaw M).map (fun Z ↦ matrixTranscript alg r Z t (Nat.le_of_succ_le ht))
    have hmPt := measurable_matrixTranscript_fix alg r t (Nat.le_of_succ_le ht)
    set e : (Bool × (Fin t → Bool)) ≃ (Fin (t + 1) → Bool) := Fin.snocEquiv (fun _ ↦ Bool)
    rw [← Fintype.sum_equiv e (fun p : Bool × (Fin t → Bool) ↦ P.real {Fin.snoc p.2 p.1} *
        Real.log (P.real {Fin.snoc p.2 p.1} / Q.real {Fin.snoc p.2 p.1}))
        (fun h ↦ P.real {h} * Real.log (P.real {h} / Q.real {h}))
        (fun _ ↦ by simp [e]), Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ h : Fin t → Bool, (∑ b : Bool, P.real {Fin.snoc h b} *
          Real.log (P.real {Fin.snoc h b} / Q.real {Fin.snoc h b})) ≤
          Pt.real {h} * Real.log (Pt.real {h} / Qt.real {h}) +
            Pt.real {h} * (1 / (4 * (M : ℝ) ^ 2)) := by
      intro h; by_cases hmem :
          ∃ u : Fin t, cellAlong alg r t (Nat.le_of_succ_le ht) h u = alg.query ⟨t, ht⟩ r h
      · obtain ⟨u, hu⟩ := hmem
        rw [show ∀ g : Bool → ℝ, (∑ b : Bool, g b) = g (h u) + g (!(h u)) from fun g ↦ by
          cases h u <;> simp [add_comm]]
        have h1P : P.real {Fin.snoc h (h u)} = Pt.real {h} := by
          dsimp only [P, Pt]
          rw [Measure.real, Measure.real, map_transcript_singleton, map_transcript_singleton,
            pi_transcript_snoc_of_mem alg r t ht h hu (h u), ite_eq_left rfl]
        have h1Q : Q.real {Fin.snoc h (h u)} = Qt.real {h} := by
          dsimp only [Q, Qt]
          rw [Measure.real, Measure.real, map_transcript_singleton, map_transcript_singleton,
            pi_transcript_snoc_of_mem alg r t ht h hu (h u), ite_eq_left rfl]
        have h2P : P.real {Fin.snoc h (!(h u))} = 0 := by
          dsimp only [P]
          rw [Measure.real, map_transcript_singleton,
            pi_transcript_snoc_of_mem alg r t ht h hu (!(h u)),
            ite_eq_right (by cases h u <;> simp), measure_empty, ENNReal.toReal_zero]
        rw [h1P, h1Q, h2P, zero_mul, add_zero]
        linarith [mul_nonneg (measureReal_nonneg (μ := Pt) (s := {h}))
          (by positivity : 0 ≤ 1 / (4 * (M : ℝ) ^ 2))]
      · push Not at hmem; set i := (alg.query ⟨t, ht⟩ r h).2
        have hPp : ∀ b, P.real {Fin.snoc h b} =
            Pt.real {h} * (hardCoordLaw M j i).real {b} := fun b ↦ by
          dsimp only [P, Pt]
          rw [Measure.real, Measure.real, map_transcript_singleton, map_transcript_singleton,
            matrixLaw, hardSampleLaw, pi_transcript_snoc_of_not_mem alg r t ht h _ hmem b,
            ENNReal.toReal_mul]; rfl
        have hQp : ∀ b, Q.real {Fin.snoc h b} = Qt.real {h} * fairBoolLaw.real {b} := fun b ↦ by
          dsimp only [Q, Qt]
          rw [Measure.real, Measure.real, map_transcript_singleton, map_transcript_singleton,
            matrixRefLaw, fairSampleLaw, pi_transcript_snoc_of_not_mem alg r t ht h _ hmem b,
            ENNReal.toReal_mul]; rfl
        simp_rw [hPp, hQp]; by_cases hPt0 : Pt.real {h} = 0
        · simp [hPt0]
        · have hPt_pos : 0 < Pt.real {h} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hPt0)
          have hQt_pos : 0 < Qt.real {h} := by
            refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hPt0 ?_
            have hQ0 : Qt {h} = 0 :=
              ((ENNReal.toReal_eq_zero_iff (Qt {h})).1 h0.symm).resolve_right (measure_ne_top _ _)
            have hP0 : Pt {h} = 0 := transcript_ac alg r j t (Nat.le_of_succ_le ht) h hQ0
            simp [Measure.real, hP0]
          have hterm : ∀ b : Bool, (Pt.real {h} * (hardCoordLaw M j i).real {b}) *
                Real.log ((Pt.real {h} * (hardCoordLaw M j i).real {b}) /
                  (Qt.real {h} * fairBoolLaw.real {b})) =
              (Pt.real {h} * Real.log (Pt.real {h} / Qt.real {h})) * (hardCoordLaw M j i).real {b} +
              Pt.real {h} * ((hardCoordLaw M j i).real {b} *
                Real.log ((hardCoordLaw M j i).real {b} / fairBoolLaw.real {b})) := fun b ↦ by
            have hp_pos : 0 < (hardCoordLaw M j i).real {b} := by
              cases b
              · rw [hardCoordLaw_real_singleton_false]; linarith [(hardCoordProbTrue_bounds j i).2]
              · rw [hardCoordLaw_real_singleton_true]; linarith [(hardCoordProbTrue_bounds j i).1]
            have hq_pos : 0 < fairBoolLaw.real {b} := by rw [fairBoolLaw_real_singleton]; norm_num
            rw [show (Pt.real {h} * (hardCoordLaw M j i).real {b}) /
                  (Qt.real {h} * fairBoolLaw.real {b}) =
                (Pt.real {h} / Qt.real {h}) * ((hardCoordLaw M j i).real {b} / fairBoolLaw.real {b})
                by ring,
              Real.log_mul (div_pos hPt_pos hQt_pos).ne' (div_pos hp_pos hq_pos).ne']; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsum1 : ∑ b : Bool, (hardCoordLaw M j i).real {b} = 1 := by
            simp [hardCoordLaw_real_singleton_true, hardCoordLaw_real_singleton_false]
          rw [hsum1, mul_one]; gcongr; exact kl_bernoulli_bias_le j i
    have hprob1 : ∑ h : Fin t → Bool, Pt.real {h} = 1 := by
      have : IsProbabilityMeasure Pt := (Measure.isProbabilityMeasure_map_iff hmPt.aemeasurable).2
        (instIsProbabilityMeasure_matrixLaw M j)
      simp
    exact (calc ∑ h : Fin t → Bool, ∑ b : Bool,
          P.real {Fin.snoc h b} * Real.log (P.real {Fin.snoc h b} / Q.real {Fin.snoc h b})
        ≤ ∑ h : Fin t → Bool, (Pt.real {h} * Real.log (Pt.real {h} / Qt.real {h}) +
            Pt.real {h} * (1 / (4 * (M : ℝ) ^ 2))) := Finset.sum_le_sum fun h _ ↦ hstep h
      _ = (∑ h : Fin t → Bool, Pt.real {h} * Real.log (Pt.real {h} / Qt.real {h})) +
            1 / (4 * (M : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hprob1, one_mul]
      _ ≤ ((t : ℝ) + 1) / (4 * (M : ℝ) ^ 2) := by
          linarith [show ((t : ℝ) + 1) / (4 * (M : ℝ) ^ 2) =
            (t : ℝ) / (4 * (M : ℝ) ^ 2) + 1 / (4 * (M : ℝ) ^ 2) by ring]).trans_eq
      (by push_cast; rfl)
/-- KL divergence bound on the `q`-step transcript distribution. -/
theorem klDiv_map_matrixTranscript_le {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (j : Fin M) :
    klDiv ((matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z q le_rfl))
        ((matrixRefLaw M).map (fun Z ↦ matrixTranscript alg r Z q le_rfl)) ≤
      ENNReal.ofReal ((q : ℝ) / (4 * (M : ℝ) ^ 2)) := by
  have hm := measurable_matrixTranscript_fix alg r q le_rfl
  have := (Measure.isProbabilityMeasure_map_iff (μ := matrixLaw M j) hm.aemeasurable).2
    inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := matrixRefLaw M) hm.aemeasurable).2
    inferInstance
  rw [klDiv_fintype_eq_ofReal_sum_of_ac _ _ (transcript_ac alg r j q le_rfl)]
  exact ENNReal.ofReal_le_ofReal (transcript_kl_bound alg r j q le_rfl)
private lemma matrix_fano_pointwise {M q : ℕ} (hM : 16 ≤ M) {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) :
    ((∑ j : Fin M, ((matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z q le_rfl)).real
        {y | alg.estimate r y = j}) / (M : ℝ)) * Real.log (M : ℝ) - Real.log 2 ≤
      (q : ℝ) / (4 * (M : ℝ) ^ 2) := by
  let Q : Fin M → Measure (Fin q → Bool) :=
    fun j ↦ (matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z q le_rfl)
  let ν : Measure (Fin q → Bool) := (matrixRefLaw M).map (fun Z ↦ matrixTranscript alg r Z q le_rfl)
  let A : Fin M → Set (Fin q → Bool) := fun j ↦ {y | alg.estimate r y = j}
  have hm := measurable_matrixTranscript_fix alg r q le_rfl
  have hQ : ∀ j ∈ (Finset.univ : Finset (Fin M)), IsProbabilityMeasure (Q j) := fun j _ ↦
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint A :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hfano := InformationTheory.avg_measureReal_mul_log_sub_log_two_le_avg_klDiv
    (I := (Finset.univ : Finset (Fin M))) (by simpa using (by omega : 2 ≤ M))
    hdisj (fun _ _ ↦ MeasurableSet.of_discrete) hQ ν
    (fun j _ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_map_matrixTranscript_le alg r j))
  simp only [Finset.card_univ, Fintype.card_fin] at hfano
  have havg : (∑ j : Fin M, (klDiv (Q j) ν).toReal) / (M : ℝ) ≤ (q : ℝ) / (4 * (M : ℝ) ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    calc ∑ j : Fin M, (klDiv (Q j) ν).toReal
        ≤ ∑ _j : Fin M, (q : ℝ) / (4 * (M : ℝ) ^ 2) := Finset.sum_le_sum fun j _ ↦
          ENNReal.toReal_le_of_le_ofReal (by positivity) (klDiv_map_matrixTranscript_le alg r j)
      _ = (q : ℝ) / (4 * (M : ℝ) ^ 2) * (M : ℝ) := by simp [mul_comm]
  exact hfano.trans havg
/-- Adaptive noisy binary search lower bound (average-case identification). -/
theorem adaptiveMatrixAlgo_query_lower_bound_avg {M q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveMatrixAlgo M q R)
    (hacc : 3 / 4 ≤ (∑ j : Fin M, (μR.prod (matrixLaw M j)).real
      {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j}) / (M : ℝ)) :
    2 * (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (q : ℝ) := by
  have hm_est : ∀ j : Fin M, MeasurableSet {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j} :=
    fun j ↦ (measurable_runEstimate alg) (measurableSet_singleton j)
  let g : Fin M → R → ℝ := fun j r ↦
    ((matrixLaw M j).map (fun Z ↦ matrixTranscript alg r Z q le_rfl)).real
      {y | alg.estimate r y = j}
  have hfubini : ∀ j : Fin M,
      (μR.prod (matrixLaw M j)).real {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j} =
        ∫ r, g j r ∂μR := fun j ↦ by
    rw [Measure.real, Measure.prod_apply (hm_est j),
      ← integral_toReal (measurable_measure_prodMk_left (hm_est j)).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only [g, Measure.real]
    rw [Measure.map_apply (measurable_matrixTranscript_fix alg r q le_rfl)
      MeasurableSet.of_discrete]; rfl
  have hg_int : ∀ j : Fin M, Integrable (g j) μR := fun j ↦ by
    have heq : (fun r ↦ ((matrixLaw M j) (Prod.mk r ⁻¹'
          {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j})).toReal) = g j := by
      ext r; dsimp only [g, Measure.real]
      rw [Measure.map_apply (measurable_matrixTranscript_fix alg r q le_rfl)
        MeasurableSet.of_discrete]; rfl
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun r ↦ ?_)
    · exact heq ▸ (measurable_measure_prodMk_left (hm_est j)).ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      have := (Measure.isProbabilityMeasure_map_iff
        (measurable_matrixTranscript_fix alg r q le_rfl).aemeasurable).2
        (instIsProbabilityMeasure_matrixLaw M j)
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsum_int :
      ((∑ j : Fin M, (μR.prod (matrixLaw M j)).real
          {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j}) / (M : ℝ)) * Real.log (M : ℝ) -
          Real.log 2 ≤ (q : ℝ) / (4 * (M : ℝ) ^ 2) := by
    have h_eq : ((∑ j : Fin M, (μR.prod (matrixLaw M j)).real
            {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j}) / (M : ℝ)) * Real.log (M : ℝ) -
            Real.log 2 =
          ∫ r, (((∑ j : Fin M, g j r) / (M : ℝ)) * Real.log (M : ℝ) - Real.log 2) ∂μR := by
      simp_rw [hfubini]
      rw [integral_sub (((integrable_finsetSum _ fun j _ ↦ hg_int j).div_const _).mul_const _)
        (integrable_const _)]
      simp [integral_div, integral_mul_const, integral_finsetSum _ fun j _ ↦ hg_int j]
    rw [h_eq]
    calc ∫ r, (((∑ j : Fin M, g j r) / (M : ℝ)) * Real.log (M : ℝ) - Real.log 2) ∂μR
        ≤ ∫ _r : R, ((q : ℝ) / (4 * (M : ℝ) ^ 2)) ∂μR := by
          refine integral_mono ?_ (integrable_const _) (fun r ↦ matrix_fano_pointwise hM alg r)
          exact ((Integrable.div_const (integrable_finsetSum _ fun j _ ↦ hg_int j) _).mul_const
            _).sub (integrable_const _)
      _ = (q : ℝ) / (4 * (M : ℝ) ^ 2) := by simp
  have hM16 : (16 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog2 : Real.log 2 ≤ (1 / 4 : ℝ) * Real.log (M : ℝ) := by
    have h := Real.log_le_log (by positivity) (by linarith : (2 : ℝ) ^ 4 ≤ (M : ℝ))
    rw [Real.log_pow] at h; norm_num at h; linarith
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
  have hlow : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ (q : ℝ) / (4 * (M : ℝ) ^ 2) := by
    calc (1 / 2 : ℝ) * Real.log (M : ℝ) =
          (3 / 4 : ℝ) * Real.log (M : ℝ) - (1 / 4 : ℝ) * Real.log (M : ℝ) := by ring
      _ ≤ (3 / 4 : ℝ) * Real.log (M : ℝ) - Real.log 2 := by linarith
      _ ≤ ((∑ j : Fin M, (μR.prod (matrixLaw M j)).real
            {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j}) / (M : ℝ)) *
            Real.log (M : ℝ) - Real.log 2 := by gcongr
      _ ≤ (q : ℝ) / (4 * (M : ℝ) ^ 2) := hsum_int
  rw [le_div_iff₀ (by positivity)] at hlow; linarith
/-- Worst-case identification corollary: if `P_j(hatJ = j) ≥ 3/4` for every `j : Fin M`
(`16 ≤ M`), then `2 * M ^ 2 * log M ≤ q`. -/
theorem adaptiveMatrixAlgo_query_lower_bound {M q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveMatrixAlgo M q R)
    (hacc : ∀ j : Fin M, 3 / 4 ≤ (μR.prod (matrixLaw M j)).real
      {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j}) :
    2 * (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (q : ℝ) := by
  refine adaptiveMatrixAlgo_query_lower_bound_avg hM μR alg ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < M)]
  calc (3 / 4 : ℝ) * (M : ℝ) = ∑ _j : Fin M, (3 / 4 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ j : Fin M, (μR.prod (matrixLaw M j)).real
          {p : R × MatrixSpace M | runEstimate alg p.1 p.2 = j} :=
        Finset.sum_le_sum fun j _ ↦ hacc j

/-! ### 4. Adaptive Real-Oracle Reduction and Residual Lower Bound -/

/-- Adaptive `Q`-query randomized stochastic-oracle algorithm on `ℝ` with output in `Ω`. -/
structure AdaptiveRealOracleAlgo (Q : ℕ) (R Ω : Type*)
    [MeasurableSpace R] [MeasurableSpace Ω] where
  /-- Adaptive sample-index and scalar query-point selector at step `t`. -/
  query : ∀ t : Fin Q, R → (Fin t.1 → ℝ) → ℕ × ℝ
  measurable_query : ∀ t : Fin Q, Measurable fun p : R × (Fin t.1 → ℝ) ↦ query t p.1 p.2
  /-- Final estimator in `Ω` given randomness and all `Q` scalar oracle replies. -/
  estimate : R → (Fin Q → ℝ) → Ω
  measurable_estimate : Measurable fun p : R × (Fin Q → ℝ) ↦ estimate p.1 p.2

/-- Map the final output of an `AdaptiveRealOracleAlgo` through a measurable function. -/
def AdaptiveRealOracleAlgo.mapOutput {Q : ℕ} {R Ω Ω' : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (f : Ω → Ω') (hf : Measurable f) (alg : AdaptiveRealOracleAlgo Q R Ω) :
    AdaptiveRealOracleAlgo Q R Ω' where
  query := alg.query; measurable_query := alg.measurable_query
  estimate r obs := f (alg.estimate r obs); measurable_estimate := hf.comp alg.measurable_estimate

/-- Execute an `AdaptiveRealOracleAlgo` for `t ≤ Q` steps against `Z : MatrixSpace M`. -/
noncomputable def oracleTranscript (M : ℕ) {Q : ℕ} {R Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω]
    (alg : AdaptiveRealOracleAlgo Q R Ω) (r : R) (Z : MatrixSpace M) :
    ∀ t : ℕ, t ≤ Q → (Fin t → ℝ)
  | 0, _ => Fin.elim0
  | t + 1, ht => let hist := oracleTranscript M alg r Z t (Nat.le_of_succ_le ht)
    let q := alg.query ⟨t, ht⟩ r hist; Fin.snoc hist (hardSampleOp M (Z q.1) q.2)

/-- Final output of `alg` after `Q` adaptive queries to the 1D hard family. -/
noncomputable def oracleOutput (M : ℕ) {Q : ℕ} {R Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω]
    (alg : AdaptiveRealOracleAlgo Q R Ω) (r : R) (Z : MatrixSpace M) : Ω :=
  alg.estimate r (oracleTranscript M alg r Z Q le_rfl)

lemma oracleTranscript_mapOutput (M : ℕ) {Q : ℕ} {R Ω Ω' : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (f : Ω → Ω') (hf : Measurable f) (alg : AdaptiveRealOracleAlgo Q R Ω)
    (r : R) (Z : MatrixSpace M) : ∀ (t : ℕ) (ht : t ≤ Q),
      oracleTranscript M (alg.mapOutput f hf) r Z t ht = oracleTranscript M alg r Z t ht
  | 0, _ => rfl
  | t + 1, ht => by
    rw [oracleTranscript, oracleTranscript, oracleTranscript_mapOutput M f hf alg r Z t
      (Nat.le_of_succ_le ht)]; rfl

@[simp] theorem oracleOutput_mapOutput (M : ℕ) {Q : ℕ} {R Ω Ω' : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (f : Ω → Ω') (hf : Measurable f) (alg : AdaptiveRealOracleAlgo Q R Ω)
    (r : R) (Z : MatrixSpace M) :
    oracleOutput M (alg.mapOutput f hf) r Z = f (oracleOutput M alg r Z) := by
  unfold oracleOutput; rw [oracleTranscript_mapOutput]; rfl

private lemma measurable_hardSampleOp_comp {α : Type*} [MeasurableSpace α] (M : ℕ)
    {f : α → Fin (M + 1) → Bool} {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ hardSampleOp M (f a) (g a) := by
  have hbit : ∀ idx : α → Fin (M + 1), Measurable idx →
      Measurable fun a ↦ f a (idx a) := fun idx hidx ↦ by
    refine measurable_to_countable' fun b ↦ ?_
    rw [show (fun a ↦ f a (idx a)) ⁻¹' {b} =
        ⋃ i : Fin (M + 1), idx ⁻¹' {i} ∩ (fun a ↦ f a i) ⁻¹' {b} by ext a; simp]
    exact MeasurableSet.iUnion fun i ↦ (hidx (measurableSet_singleton i)).inter
      (((measurable_pi_apply i).comp hf) (measurableSet_singleton b))
  have hb1 := hbit _ ((measurable_hardIdx₁ M).comp hg)
  have hb2 := hbit _ ((measurable_hardIdx₂ M).comp hg)
  intro s hs
  have hpre : (fun a ↦ hardSampleOp M (f a) (g a)) ⁻¹' s = ⋃ (b₁ : Bool) (b₂ : Bool),
      ((fun a ↦ f a (hardIdx₁ M (g a))) ⁻¹' {b₁} ∩ (fun a ↦ f a (hardIdx₂ M (g a))) ⁻¹' {b₂}) ∩
        (fun a ↦ hardSampleFromBits M (g a) b₁ b₂) ⁻¹' s := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      hardSampleOp]
    exact ⟨fun ha ↦ ⟨_, _, ⟨rfl, rfl⟩, ha⟩, by rintro ⟨_, _, ⟨rfl, rfl⟩, ha⟩; exact ha⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun b₁ ↦ MeasurableSet.iUnion fun b₂ ↦
    ((hb1 (measurableSet_singleton b₁)).inter (hb2 (measurableSet_singleton b₂))).inter
      (((measurable_hardSampleFromBits M b₁ b₂).comp hg) hs)

lemma measurable_oracleTranscript (M : ℕ) {Q : ℕ} {R Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω] (alg : AdaptiveRealOracleAlgo Q R Ω) :
    ∀ (t : ℕ) (ht : t ≤ Q),
      Measurable fun p : R × MatrixSpace M ↦ oracleTranscript M alg p.1 p.2 t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_oracleTranscript M alg t (Nat.le_of_succ_le ht); let t' : Fin Q := ⟨t, ht⟩
    have hq := (alg.measurable_query t').comp (measurable_fst.prodMk ih)
    have hsel : Measurable fun p : R × MatrixSpace M ↦
        p.2 (alg.query t' p.1 (oracleTranscript M alg p.1 p.2 t (Nat.le_of_succ_le ht))).1 := by
      refine measurable_pi_iff.2 fun i ↦ measurable_to_countable' fun b ↦ ?_
      rw [show (fun p : R × MatrixSpace M ↦ p.2 (alg.query t' p.1
            (oracleTranscript M alg p.1 p.2 t (Nat.le_of_succ_le ht))).1 i) ⁻¹' {b} =
          ⋃ s : ℕ, ({p : R × MatrixSpace M | (alg.query t' p.1
            (oracleTranscript M alg p.1 p.2 t (Nat.le_of_succ_le ht))).1 = s} ∩
            (Set.univ ×ˢ {Z : MatrixSpace M | Z s i = b})) by ext ⟨r, Z⟩; simp]
      refine MeasurableSet.iUnion fun s ↦ MeasurableSet.inter
        ((measurable_fst.comp hq) (measurableSet_singleton s)) ?_
      have hs : Measurable fun Z : MatrixSpace M ↦ Z s := measurable_pi_apply s
      exact MeasurableSet.univ.prod (((measurable_pi_apply i).comp hs) (measurableSet_singleton b))
    have hval := measurable_hardSampleOp_comp M hsel (measurable_snd.comp hq)
    refine measurable_pi_iff.2 fun i ↦ ?_; cases i using Fin.lastCases with
    | last =>
      have hlast : (fun p : R × MatrixSpace M ↦ oracleTranscript M alg p.1 p.2 (t + 1) ht
          (Fin.last t)) = fun p ↦ hardSampleOp M
            (p.2 (alg.query t' p.1 (oracleTranscript M alg p.1 p.2 t (Nat.le_of_succ_le ht))).1)
            (alg.query t' p.1 (oracleTranscript M alg p.1 p.2 t (Nat.le_of_succ_le ht))).2 := by
        ext p; simp [oracleTranscript, t']
      rw [hlast]; exact hval
    | cast u =>
      simp only [oracleTranscript, Fin.snoc_castSucc]; exact (measurable_pi_apply u).comp ih

lemma measurable_oracleOutput (M : ℕ) {Q : ℕ} {R Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω] (alg : AdaptiveRealOracleAlgo Q R Ω) :
    Measurable fun p : R × MatrixSpace M ↦ oracleOutput M alg p.1 p.2 :=
  alg.measurable_estimate.comp (measurable_fst.prodMk (measurable_oracleTranscript M alg Q le_rfl))

/-- Reconstruct the first `u ≤ Q` real oracle responses from `2 * u` Boolean matrix entries. -/
noncomputable def simOracleObs (M : ℕ) {Q : ℕ} {R Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω] (alg : AdaptiveRealOracleAlgo Q R Ω) (r : R) :
    ∀ (u : ℕ), u ≤ Q → (Fin (2 * u) → Bool) → (Fin u → ℝ)
  | 0, _, _ => Fin.elim0
  | u + 1, hu, y =>
    let obs := simOracleObs M alg r u (Nat.le_of_succ_le hu) (takePrefix (by omega) y)
    let q := alg.query ⟨u, hu⟩ r obs
    Fin.snoc obs (hardSampleFromBits M q.2 (y ⟨2 * u, by omega⟩) (y ⟨2 * u + 1, by omega⟩))

lemma measurable_simOracleObs (M : ℕ) {Q : ℕ} {R Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Ω] (alg : AdaptiveRealOracleAlgo Q R Ω) :
    ∀ (u : ℕ) (hu : u ≤ Q) (y : Fin (2 * u) → Bool),
      Measurable fun r : R ↦ simOracleObs M alg r u hu y
  | 0, _, _ => measurable_const
  | u + 1, hu, y => by
    have ih := measurable_simOracleObs M alg u (Nat.le_of_succ_le hu) (takePrefix (by omega) y)
    let u' : Fin Q := ⟨u, hu⟩; have hq := (alg.measurable_query u').comp (measurable_id.prodMk ih)
    have hval := (measurable_hardSampleFromBits M (y ⟨2 * u, by omega⟩)
      (y ⟨2 * u + 1, by omega⟩)).comp (measurable_snd.comp hq)
    refine measurable_pi_iff.2 fun i ↦ ?_; cases i using Fin.lastCases with
    | last => simp only [simOracleObs, Fin.snoc_last]; exact hval
    | cast v => simp only [simOracleObs, Fin.snoc_castSucc]; exact (measurable_pi_apply v).comp ih

/-- Query issued at matrix step `t` in the two-entry simulation of `alg`. -/
noncomputable def simQuery (M Q : ℕ) {R Ω : Type*} [MeasurableSpace R]
    [MeasurableSpace Ω] (alg : AdaptiveRealOracleAlgo Q R Ω) (t : Fin (2 * Q)) (r : R)
    (y : Fin t.1 → Bool) : ℕ × ℝ :=
  have ht : t.1 < 2 * Q := t.isLt
  alg.query ⟨t.1 / 2, by omega⟩ r
    (simOracleObs M alg r (t.1 / 2) (by omega) (takePrefix (Nat.mul_div_le t.1 2) y))

lemma measurable_simQuery (M Q : ℕ) {R Ω : Type*} [MeasurableSpace R]
    [MeasurableSpace Ω] (alg : AdaptiveRealOracleAlgo Q R Ω) (t : Fin (2 * Q))
    (y : Fin t.1 → Bool) : Measurable fun r ↦ simQuery M Q alg t r y := by
  have ht : t.1 < 2 * Q := t.isLt
  exact (alg.measurable_query ⟨t.1 / 2, by omega⟩).comp (measurable_id.prodMk
    (measurable_simOracleObs M alg (t.1 / 2) (by omega) (takePrefix (Nat.mul_div_le t.1 2) y)))

/-- Simulates any `Q`-query real-oracle algorithm `alg : AdaptiveRealOracleAlgo Q R (Fin M)` using
`2 * Q` adaptive matrix-entry queries. -/
noncomputable def simulateByMatrixAlgo (M Q : ℕ) {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveRealOracleAlgo Q R (Fin M)) : AdaptiveMatrixAlgo M (2 * Q) R where
  query t r y := let q := simQuery M Q alg t r y
    if t.1 % 2 = 0 then (q.1, hardIdx₁ M q.2) else (q.1, hardIdx₂ M q.2)
  measurable_query t y := by
    have hq := measurable_simQuery M Q alg t y; dsimp only; split_ifs
    · exact (measurable_fst.comp hq).prodMk ((measurable_hardIdx₁ M).comp (measurable_snd.comp hq))
    · exact (measurable_fst.comp hq).prodMk ((measurable_hardIdx₂ M).comp (measurable_snd.comp hq))
  estimate r y := alg.estimate r (simOracleObs M alg r Q le_rfl y)
  measurable_estimate y :=
    alg.measurable_estimate.comp (measurable_id.prodMk (measurable_simOracleObs M alg Q le_rfl y))

private lemma simOracleObs_congr (M Q : ℕ) {R Ω : Type*} [MeasurableSpace R]
    [MeasurableSpace Ω] (alg : AdaptiveRealOracleAlgo Q R Ω) (r : R)
    {u₁ u₂ : ℕ} (hu₁ : u₁ ≤ Q) (hu₂ : u₂ ≤ Q) (hueq : u₁ = u₂)
    {y₁ : Fin (2 * u₁) → Bool} {y₂ : Fin (2 * u₂) → Bool} (hy : HEq y₁ y₂) :
    HEq (simOracleObs M alg r u₁ hu₁ y₁) (simOracleObs M alg r u₂ hu₂ y₂) := by
  subst hueq; cases eq_of_heq hy; rfl
private lemma alg_query_congr {Q : ℕ} {R Ω : Type*} [MeasurableSpace R] [MeasurableSpace Ω]
    (alg : AdaptiveRealOracleAlgo Q R Ω) (r : R) {t₁ t₂ : Fin Q} (ht : t₁ = t₂)
    {o₁ : Fin t₁.1 → ℝ} {o₂ : Fin t₂.1 → ℝ} (ho : HEq o₁ o₂) :
    alg.query t₁ r o₁ = alg.query t₂ r o₂ := by subst ht; cases eq_of_heq ho; rfl
private lemma matrixTranscript_heq {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (Z : MatrixSpace M) {a b : ℕ} (ha : a ≤ q)
    (hb : b ≤ q) (hab : a = b) :
    HEq (matrixTranscript alg r Z a ha) (matrixTranscript alg r Z b hb) := by subst hab; rfl
private lemma matrixTranscript_succ_last {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (Z : MatrixSpace M) (t : ℕ) (ht : t + 1 ≤ q) :
    matrixTranscript alg r Z (t + 1) ht (Fin.last t) =
      Z (alg.query ⟨t, ht⟩ r (matrixTranscript alg r Z t (Nat.le_of_succ_le ht))).1
        (alg.query ⟨t, ht⟩ r (matrixTranscript alg r Z t (Nat.le_of_succ_le ht))).2 := by
  simp [matrixTranscript]
private lemma matrixTranscript_succ_cast {M q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveMatrixAlgo M q R) (r : R) (Z : MatrixSpace M) (t : ℕ) (ht : t + 1 ≤ q)
    (u : Fin t) :
    matrixTranscript alg r Z (t + 1) ht u.castSucc =
      matrixTranscript alg r Z t (Nat.le_of_succ_le ht) u := by simp [matrixTranscript]
private lemma simulateByMatrixAlgo_query (M Q : ℕ) {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveRealOracleAlgo Q R (Fin M)) (t : Fin (2 * Q)) (r : R) (y : Fin t.1 → Bool) :
    (simulateByMatrixAlgo M Q alg).query t r y = let q := simQuery M Q alg t r y
      if t.1 % 2 = 0 then (q.1, hardIdx₁ M q.2) else (q.1, hardIdx₂ M q.2) := rfl

private lemma simOracleObs_matrixTranscript (M Q : ℕ) {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveRealOracleAlgo Q R (Fin M)) (r : R) (Z : MatrixSpace M) :
    ∀ (u : ℕ) (hu : u ≤ Q),
      simOracleObs M alg r u hu
          (matrixTranscript (simulateByMatrixAlgo M Q alg) r Z (2 * u) (by omega)) =
        oracleTranscript M alg r Z u hu
  | 0, _ => Subsingleton.elim _ _
  | u + 1, hu => by
    set sim := simulateByMatrixAlgo M Q alg
    have ih := simOracleObs_matrixTranscript M Q alg r Z u (Nat.le_of_succ_le hu)
    have hpref0 := takePrefix_matrixTranscript sim r Z (2 * (u + 1)) (2 * u) (by omega) (by omega)
    have hobs : simOracleObs M alg r u (Nat.le_of_succ_le hu)
        (takePrefix (by omega : 2 * u ≤ 2 * (u + 1))
          (matrixTranscript sim r Z (2 * (u + 1)) (by omega))) =
        oracleTranscript M alg r Z u (Nat.le_of_succ_le hu) := by rw [hpref0, ih]
    have hquery_step : ∀ (k : ℕ) (hk : k < 2 * Q) (hkd : k / 2 = u),
        simQuery M Q alg ⟨k, hk⟩ r (matrixTranscript sim r Z k hk.le) =
          alg.query ⟨u, hu⟩ r (oracleTranscript M alg r Z u (Nat.le_of_succ_le hu)) := by
      intro k hk hkd; have hu' : (⟨k / 2, by omega⟩ : Fin Q) = ⟨u, hu⟩ := Fin.ext hkd
      have hy : HEq (takePrefix (Nat.mul_div_le k 2) (matrixTranscript sim r Z k hk.le))
          (matrixTranscript sim r Z (2 * u) (by omega)) := by
        rw [takePrefix_matrixTranscript sim r Z k (2 * (k / 2)) (Nat.mul_div_le k 2) hk.le]
        exact matrixTranscript_heq sim r Z _ _ (by rw [hkd])
      exact alg_query_congr alg r hu'
        ((simOracleObs_congr M Q alg r (by omega) (Nat.le_of_succ_le hu) hkd hy).trans
          (heq_of_eq ih))
    have hb1 : matrixTranscript sim r Z (2 * (u + 1)) (by omega) ⟨2 * u, by omega⟩ =
        Z (alg.query ⟨u, hu⟩ r (oracleTranscript M alg r Z u (Nat.le_of_succ_le hu))).1
          (hardIdx₁ M
            (alg.query ⟨u, hu⟩ r (oracleTranscript M alg r Z u (Nat.le_of_succ_le hu))).2) := by
      change matrixTranscript sim r Z (2 * u + 1 + 1) (by omega)
          (Fin.castSucc (Fin.last (2 * u))) = _
      rw [matrixTranscript_succ_cast, matrixTranscript_succ_last, simulateByMatrixAlgo_query]
      dsimp only
      rw [ite_eq_left (by omega : (2 * u) % 2 = 0), hquery_step (2 * u) (by omega) (by omega)]
    have hb2 : matrixTranscript sim r Z (2 * (u + 1)) (by omega) ⟨2 * u + 1, by omega⟩ =
        Z (alg.query ⟨u, hu⟩ r (oracleTranscript M alg r Z u (Nat.le_of_succ_le hu))).1
          (hardIdx₂ M
            (alg.query ⟨u, hu⟩ r (oracleTranscript M alg r Z u (Nat.le_of_succ_le hu))).2) := by
      change matrixTranscript sim r Z (2 * u + 1 + 1) (by omega) (Fin.last (2 * u + 1)) = _
      rw [matrixTranscript_succ_last, simulateByMatrixAlgo_query]; dsimp only
      rw [ite_eq_right (by omega : (2 * u + 1) % 2 ≠ 0),
        hquery_step (2 * u + 1) (by omega) (by omega)]
    ext v; cases v using Fin.lastCases with
    | last => simp only [simOracleObs, oracleTranscript, Fin.snoc_last, hobs, hb1, hb2]; rfl
    | cast w => simp only [simOracleObs, oracleTranscript, Fin.snoc_castSucc, hobs]

/-- Pointwise agreement between `runEstimate (simulateByMatrixAlgo M Q alg)` and `oracleOutput`. -/
theorem runEstimate_simulateByMatrixAlgo (M Q : ℕ) {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveRealOracleAlgo Q R (Fin M)) (r : R) (Z : MatrixSpace M) :
    runEstimate (simulateByMatrixAlgo M Q alg) r Z = oracleOutput M alg r Z := by
  simp only [runEstimate, simulateByMatrixAlgo, oracleOutput]
  congr 1; exact simOracleObs_matrixTranscript M Q alg r Z Q le_rfl

/-- Adaptive stochastic-oracle lower bound (average-case identification). -/
theorem adaptiveRealOracleAlgo_query_lower_bound_avg {M Q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveRealOracleAlgo Q R (Fin M))
    (hacc : 3 / 4 ≤ (∑ j : Fin M, (μR.prod (matrixLaw M j)).real
      {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 = j}) / (M : ℝ)) :
    (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (Q : ℝ) := by
  have h2 := adaptiveMatrixAlgo_query_lower_bound_avg hM μR (simulateByMatrixAlgo M Q alg) (by
    simpa [runEstimate_simulateByMatrixAlgo] using hacc)
  push_cast at h2; linarith

/-- Worst-case identification corollary for adaptive stochastic-oracle queries. -/
theorem adaptiveRealOracleAlgo_query_lower_bound {M Q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveRealOracleAlgo Q R (Fin M))
    (hacc : ∀ j : Fin M, 3 / 4 ≤ (μR.prod (matrixLaw M j)).real
      {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 = j}) :
    (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (Q : ℝ) := by
  have h2 := adaptiveMatrixAlgo_query_lower_bound hM μR (simulateByMatrixAlgo M Q alg) (by
    intro j; simpa [runEstimate_simulateByMatrixAlgo] using hacc j)
  push_cast at h2; linarith

/-- Residual accuracy implies identification lower bound: for every `16 ≤ M`, any `Q`-query
adaptive randomized algorithm satisfying `E_j[|F_j(X)|^2] ≤ 1 / (256 * M^4)` for every `j : Fin M`
requires `M ^ 2 * log M ≤ Q` oracle queries. -/
theorem hard_residual_query_lower_bound {M Q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveRealOracleAlgo Q R ℝ)
    (hres : ∀ j : Fin M,
      ∫ p : R × MatrixSpace M, (hardMeanOp M j (oracleOutput M alg p.1 p.2)) ^ 2
        ∂(μR.prod (matrixLaw M j)) ≤ 1 / (256 * (M : ℝ) ^ 4)) :
    (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (Q : ℝ) := by
  have hMpos_nat : 0 < M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  let algIdx := alg.mapOutput (roundToInterval M hMpos_nat) (measurable_roundToInterval M hMpos_nat)
  refine adaptiveRealOracleAlgo_query_lower_bound hM μR algIdx fun j ↦ ?_
  have hint : Integrable
      (fun p : R × MatrixSpace M ↦ (hardMeanOp M j (oracleOutput M alg p.1 p.2)) ^ 2)
      (μR.prod (matrixLaw M j)) := by
    refine Integrable.of_bound ?_ ((1 / (4 * (M : ℝ) ^ 2)) ^ 2) (ae_of_all _ fun p ↦ ?_)
    · exact ((lipschitzWith_hardMeanOp M j).continuous.measurable.comp
        (measurable_oracleOutput M alg)).pow_const 2 |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_hardMeanOp_le j _) 2
  have htau2_pos : 0 < (hardTau M) ^ 2 := by unfold hardTau; positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    hint ((hardTau M) ^ 2)
  have hsub_out : {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 ∉ hardInterval M j} ⊆
      {p : R × MatrixSpace M |
        (hardTau M) ^ 2 ≤ (hardMeanOp M j (oracleOutput M alg p.1 p.2)) ^ 2} := by
    intro p hp; simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [← sq_abs (hardMeanOp M j (oracleOutput M alg p.1 p.2))]
    have hgt : hardTau M < |hardMeanOp M j (oracleOutput M alg p.1 p.2)| := by
      rw [← not_le, abs_hardMeanOp_le_hardTau_iff]; exact hp
    exact (sq_lt_sq' (by linarith [show 0 < hardTau M from by unfold hardTau; positivity]) hgt).le
  have hbad : (μR.prod (matrixLaw M j)).real
      {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 ∉ hardInterval M j} ≤ 1 / 4 := by
    have h1 : (hardTau M) ^ 2 * (μR.prod (matrixLaw M j)).real
        {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 ∉ hardInterval M j} ≤
        1 / (256 * (M : ℝ) ^ 4) := by
      calc _ ≤ (hardTau M) ^ 2 * (μR.prod (matrixLaw M j)).real {p : R × MatrixSpace M |
              (hardTau M) ^ 2 ≤ (hardMeanOp M j (oracleOutput M alg p.1 p.2)) ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub_out) htau2_pos.le
        _ ≤ ∫ p, (hardMeanOp M j (oracleOutput M alg p.1 p.2)) ^ 2
              ∂(μR.prod (matrixLaw M j)) := hmarkov
        _ ≤ 1 / (256 * (M : ℝ) ^ 4) := hres j
    rw [← le_div_iff₀' htau2_pos] at h1
    refine h1.trans_eq ?_; unfold hardTau; field_simp [hMpos.ne']; ring
  have hm_int : MeasurableSet
      {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 ∈ hardInterval M j} :=
    (measurable_oracleOutput M alg) measurableSet_Icc
  have hcompl := measureReal_compl (μ := μR.prod (matrixLaw M j)) hm_int
  rw [probReal_univ] at hcompl
  have hgood : 3 / 4 ≤ (μR.prod (matrixLaw M j)).real
      {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 ∈ hardInterval M j} := by
    have hbad' : (μR.prod (matrixLaw M j)).real
        {p : R × MatrixSpace M | oracleOutput M alg p.1 p.2 ∈ hardInterval M j}ᶜ ≤ 1 / 4 := by
      simpa [Set.compl_def] using hbad
    linarith
  refine hgood.trans (measureReal_mono fun p hp ↦ ?_)
  simpa [algIdx, oracleOutput_mapOutput] using roundToInterval_eq_of_mem_hardInterval hMpos_nat hp

end Papers.arxiv_2609_35631

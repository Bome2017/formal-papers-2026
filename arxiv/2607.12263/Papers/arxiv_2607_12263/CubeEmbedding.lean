module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.LowerOrthantVC
public import Papers.arxiv_2607_12263.SparseApproximation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Coordinatewise Cube Embedding and Main-Theorem Algebraic Bounds

Increasing homeomorphism $x \mapsto \frac{1}{2} + \frac{1}{\pi}\arctan x$ from $\mathbb{R}$ onto
$(0, 1) \subseteq [0, 1]$ and its inverse, applied coordinatewise to map arbitrary Borel
probability measures on $\mathbb{R}^d$ into $[0, 1]^d$ while preserving all lower orthants,
together with the universal constant and regime algebraic bounds for Theorem 1 of
Smirnov–Vershynin (`arXiv:2607.12263v1`).

## Main declarations

* `Papers.arxiv_2607_12263.realToUnit`, `Papers.arxiv_2607_12263.unitToReal`,
  `Papers.arxiv_2607_12263.vecToCube`, `Papers.arxiv_2607_12263.cubeToVec`:
  coordinatewise homeomorphism `ℝ^d → (0, 1)^d ⊆ unitCube d` and inverse.
* `Papers.arxiv_2607_12263.vecToCube_mem_lowerOrthant_iff`,
  `Papers.arxiv_2607_12263.map_vecToCube_real_lowerOrthant`,
  `Papers.arxiv_2607_12263.map_vecToCube_compl_unitCube`: lower-orthant preservation and
  cube-support properties of pushforward measures.
* `Papers.arxiv_2607_12263.mainTheoremConst`,
  `Papers.arxiv_2607_12263.small_budget_algebraic_bound`,
  `Papers.arxiv_2607_12263.large_budget_algebraic_bound`: universal constant and small/large
  budget algebraic inequalities.

## Source correspondence

* `main.tex`:
  Section 4, coordinatewise homeomorphism $\mathbb{R} \to (0, 1)$,
  and regime algebraic estimates in the proof of Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_12263

/-! ### 1. Increasing Homeomorphism `ℝ ≃ (0, 1)` and Coordinatewise Cube Embedding -/

section CubeHomeomorphism

/-- Increasing homeomorphism `ℝ → (0, 1) ⊆ [0, 1]` given by `x ↦ 1 / 2 + arctan x / π`. -/
@[expose] noncomputable def realToUnit (x : ℝ) : ℝ := 1 / 2 + Real.arctan x / Real.pi

/-- Definitional unfolding of `realToUnit`. -/
lemma realToUnit_def (x : ℝ) : realToUnit x = 1 / 2 + Real.arctan x / Real.pi := rfl

/-- `realToUnit` maps `ℝ` into the open unit interval `(0, 1)`. -/
theorem realToUnit_mem_Ioo (x : ℝ) : realToUnit x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : -(1 / 2 : ℝ) < Real.arctan x / Real.pi := by
    rw [lt_div_iff₀' hpi]
    have hlt := Real.neg_pi_div_two_lt_arctan x
    linarith [show Real.pi * -(1 / 2 : ℝ) = -(Real.pi / 2) by ring]
  have h2 : Real.arctan x / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]
    have hlt := Real.arctan_lt_pi_div_two x
    linarith [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring]
  rw [realToUnit_def, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- `realToUnit` is strictly increasing on `ℝ`. -/
theorem realToUnit_strictMono : StrictMono realToUnit := by
  intro x y hxy
  rw [realToUnit_def, realToUnit_def]
  exact add_lt_add_right
    (div_lt_div_of_pos_right (Real.arctan_strictMono hxy) Real.pi_pos) (1 / 2 : ℝ)

/-- Inverse map `(0, 1) → ℝ` given by `y ↦ tan (π * (y - 1 / 2))`. -/
@[expose] noncomputable def unitToReal (y : ℝ) : ℝ := Real.tan (Real.pi * (y - 1 / 2))

/-- Definitional unfolding of `unitToReal`. -/
lemma unitToReal_def (y : ℝ) : unitToReal y = Real.tan (Real.pi * (y - 1 / 2)) := rfl

/-- Left inverse identity `unitToReal (realToUnit x) = x` for all `x : ℝ`. -/
@[simp] theorem unitToReal_realToUnit (x : ℝ) : unitToReal (realToUnit x) = x := by
  rw [unitToReal_def, realToUnit_def]
  have harg : Real.pi * (1 / 2 + Real.arctan x / Real.pi - 1 / 2) = Real.arctan x := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [harg, Real.tan_arctan]

/-- Right inverse identity `realToUnit (unitToReal y) = y` for `y ∈ (0, 1)`. -/
theorem realToUnit_unitToReal {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    realToUnit (unitToReal y) = y := by
  rw [realToUnit_def, unitToReal_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : -(Real.pi / 2) < Real.pi * (y - 1 / 2) := by
    have : -(1 / 2 : ℝ) < y - 1 / 2 := by linarith [hy.1]
    nlinarith
  have h2 : Real.pi * (y - 1 / 2) < Real.pi / 2 := by
    have : y - 1 / 2 < 1 / 2 := by linarith [hy.2]
    nlinarith
  rw [Real.arctan_tan h1 h2]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi0]
  ring

/-- Coordinatewise homeomorphism embedding `Fin d → ℝ` into `(0, 1)^d ⊆ unitCube d`. -/
@[expose] noncomputable def vecToCube {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ realToUnit (x k)

/-- Definitional unfolding of `vecToCube`. -/
lemma vecToCube_def {d : ℕ} (x : Fin d → ℝ) : vecToCube x = fun k ↦ realToUnit (x k) := rfl

/-- `vecToCube x` always lies in `unitCube d`. -/
theorem vecToCube_mem_unitCube {d : ℕ} (x : Fin d → ℝ) : vecToCube x ∈ unitCube d :=
  mem_unitCube_iff.mpr fun k ↦ Set.Ioo_subset_Icc_self (realToUnit_mem_Ioo (x k))

/-- `vecToCube` is continuous. -/
theorem continuous_vecToCube {d : ℕ} : Continuous (vecToCube (d := d)) :=
  continuous_pi fun k ↦
    continuous_const.add ((Real.continuous_arctan.comp (continuous_apply k)).div_const _)

/-- `vecToCube` is Borel measurable. -/
theorem measurable_vecToCube {d : ℕ} : Measurable (vecToCube (d := d)) :=
  continuous_vecToCube.measurable

/-- Coordinatewise inverse map `unitCube d → (Fin d → ℝ)`. -/
@[expose] noncomputable def cubeToVec {d : ℕ} (z : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ unitToReal (z k)

/-- Definitional unfolding of `cubeToVec`. -/
lemma cubeToVec_def {d : ℕ} (z : Fin d → ℝ) : cubeToVec z = fun k ↦ unitToReal (z k) := rfl

/-- Left inverse identity `cubeToVec (vecToCube x) = x`. -/
@[simp] theorem cubeToVec_vecToCube {d : ℕ} (x : Fin d → ℝ) : cubeToVec (vecToCube x) = x := by
  ext k; exact unitToReal_realToUnit (x k)

/-- Right inverse identity `vecToCube (cubeToVec z) = z` on `(0, 1)^d`. -/
theorem vecToCube_cubeToVec {d : ℕ} {z : Fin d → ℝ} (hz : ∀ k : Fin d, z k ∈ Set.Ioo (0 : ℝ) 1) :
    vecToCube (cubeToVec z) = z := by
  ext k; exact realToUnit_unitToReal (hz k)

/-- Lower-orthant membership is preserved by `vecToCube`: `x ∈ piLowerOrthant t ↔
`vecToCube x ∈ piLowerOrthant (vecToCube t)`. -/
theorem vecToCube_mem_lowerOrthant_iff {d : ℕ} (x t : Fin d → ℝ) :
    vecToCube x ∈ piLowerOrthant (vecToCube t) ↔ x ∈ piLowerOrthant t := by
  simp only [mem_piLowerOrthant_iff, vecToCube_def]
  exact forall_congr' fun k ↦ realToUnit_strictMono.le_iff_le

/-- Pushing a Borel measure `μ` forward by `vecToCube` preserves lower-orthant probabilities:
`(μ.map vecToCube).real (piLowerOrthant (vecToCube t)) = μ.real (piLowerOrthant t)`. -/
theorem map_vecToCube_real_lowerOrthant {d : ℕ} (μ : Measure (Fin d → ℝ)) (t : Fin d → ℝ) :
    (μ.map vecToCube).real (piLowerOrthant (vecToCube t)) = μ.real (piLowerOrthant t) := by
  rw [measureReal_def, measureReal_def,
    Measure.map_apply measurable_vecToCube (measurableSet_piLowerOrthant (vecToCube t))]
  exact congrArg (fun s ↦ (μ s).toReal) (Set.ext fun x ↦ vecToCube_mem_lowerOrthant_iff x t)

/-- The pushforward measure `μ.map vecToCube` is supported on `unitCube d`. -/
theorem map_vecToCube_compl_unitCube {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    (μ.map vecToCube) (unitCube d)ᶜ = 0 := by
  rw [Measure.map_apply measurable_vecToCube (measurableSet_unitCube d).compl]
  have hemp : vecToCube ⁻¹' (unitCube d)ᶜ = ∅ := by
    ext x; simp [vecToCube_mem_unitCube x]
  rw [hemp, measure_empty]

end CubeHomeomorphism

/-! ### 2. Universal Constant and Elementary Numeric Inequalities -/

section ConstantsAndBounds

/-- Universal constant `C ≥ 1` in Theorem 1. -/
@[expose] noncomputable def mainTheoremConst : ℝ :=
  48 * max (max 1 vcDudleyConst) sparseApproxConst

/-- Definitional unfolding of `mainTheoremConst`. -/
lemma mainTheoremConst_def :
    mainTheoremConst = 48 * max (max 1 vcDudleyConst) sparseApproxConst := rfl

/-- `1 ≤ mainTheoremConst`. -/
lemma one_le_mainTheoremConst : (1 : ℝ) ≤ mainTheoremConst := by
  have h1 : (1 : ℝ) ≤ max (max 1 vcDudleyConst) sparseApproxConst :=
    (le_max_left _ _).trans (le_max_left _ _)
  rw [mainTheoremConst_def]; linarith

/-- `0 < mainTheoremConst`. -/
lemma mainTheoremConst_pos : (0 : ℝ) < mainTheoremConst :=
  lt_of_lt_of_le zero_lt_one one_le_mainTheoremConst

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) := by norm_num
    _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by norm_num) h1
    _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hexp_le : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
    rw [hprod] at hmul; linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp_le
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

lemma half_le_log_two_mul {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact half_le_log_two.trans (Real.log_le_log zero_lt_two (by linarith))

private lemma one_eighth_pow_le_log_rpow {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (1 / 8 : ℝ) ^ d ≤ (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := half_le_log_two_mul hn
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := by linarith
  have hexp_le : 3 * (d : ℝ) / 2 + 1 ≤ ((2 * d + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc (1 / 8 : ℝ) ^ d
      = ((1 / 2 : ℝ) ^ 3) ^ d := by norm_num
    _ = (1 / 2 : ℝ) ^ (3 * d) := by rw [← pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ (2 * d + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = ((1 / 2 : ℝ) ^ ((2 * d + 1 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ (1 / 2 : ℝ) ^ (3 * (d : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
    _ ≤ (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow (by norm_num) hlog_ge (by positivity)

lemma small_budget_algebraic_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {m : ℝ} (hm₀ : 0 < m) (hsmall : m / (3 * (n : ℝ)) ≤ 1 / Real.sqrt (n : ℝ)) :
    vcDudleyConst * Real.sqrt ((d : ℝ) / (n : ℝ)) ≤
      mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hm_le : m ≤ 3 * Real.sqrt (n : ℝ) := by
    have h1 := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ)) hsqn_pos).mp hsmall
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hsqrt_div : Real.sqrt ((d : ℝ) / (n : ℝ)) ≤ 3 * Real.sqrt (d : ℝ) / m := by
    rw [Real.sqrt_div (Nat.cast_nonneg d), div_le_div_iff₀ hsqn_pos hm₀]
    calc Real.sqrt (d : ℝ) * m
        ≤ Real.sqrt (d : ℝ) * (3 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_le (Real.sqrt_nonneg _)
      _ = 3 * Real.sqrt (d : ℝ) * Real.sqrt (n : ℝ) := by ring
  have hd_le_pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hsqrtd_le : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans hd_le_pow
  have hvc_le : vcDudleyConst ≤ (max 1 vcDudleyConst) ^ d :=
    (le_max_right 1 vcDudleyConst).trans
      ((pow_one _).symm.trans_le (pow_le_pow_right₀ (le_max_left 1 vcDudleyConst) hd))
  have hbase_le : 48 * max 1 vcDudleyConst ≤ mainTheoremConst :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hlog_lb := one_eighth_pow_le_log_rpow hd hn
  have hnum : 3 * vcDudleyConst * Real.sqrt (d : ℝ) ≤
      mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) := by
    calc 3 * vcDudleyConst * Real.sqrt (d : ℝ)
        ≤ 3 * (max 1 vcDudleyConst) ^ d * (2 : ℝ) ^ d := by
          have hvc_nn : 0 ≤ vcDudleyConst := vcDudleyConst_pos.le
          gcongr
      _ ≤ (6 : ℝ) ^ d * (max 1 vcDudleyConst) ^ d := by
          have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ d :=
            (pow_one (3 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd)
          have h6 : (3 : ℝ) ^ d * (2 : ℝ) ^ d = (6 : ℝ) ^ d := by rw [← mul_pow]; norm_num
          have hprod : 3 * (2 : ℝ) ^ d ≤ (6 : ℝ) ^ d := by
            rw [← h6]
            exact mul_le_mul_of_nonneg_right h3_le (by positivity)
          calc 3 * (max 1 vcDudleyConst) ^ d * (2 : ℝ) ^ d
              = (3 * (2 : ℝ) ^ d) * (max 1 vcDudleyConst) ^ d := by ring
            _ ≤ (6 : ℝ) ^ d * (max 1 vcDudleyConst) ^ d :=
                mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = ((48 * max 1 vcDudleyConst) * (1 / 8 : ℝ)) ^ d := by rw [← mul_pow]; ring_nf
      _ = (48 * max 1 vcDudleyConst) ^ d * (1 / 8 : ℝ) ^ d := mul_pow _ _ d
      _ ≤ mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) := by
          have hm_nn : 0 ≤ mainTheoremConst ^ d := pow_nonneg mainTheoremConst_pos.le d
          gcongr
  calc vcDudleyConst * Real.sqrt ((d : ℝ) / (n : ℝ))
      ≤ vcDudleyConst * (3 * Real.sqrt (d : ℝ) / m) :=
        mul_le_mul_of_nonneg_left hsqrt_div vcDudleyConst_pos.le
    _ = (3 * vcDudleyConst * Real.sqrt (d : ℝ)) / m := by ring
    _ ≤ mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m :=
        div_le_div_of_nonneg_right hnum hm₀.le

lemma large_budget_algebraic_bound {d n k : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hk_le : (k : ℝ) ≤ 4 * Real.log (2 * (n : ℝ)))
    (hN_ge : (n : ℝ) ^ 2 ≤ ((n * 2 ^ k : ℕ) : ℝ))
    {m : ℝ} (hm₀ : 0 < m) (hmn : m ≤ (n : ℝ)) :
    sparseApproxConst ^ d *
      (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
      ((k : ℝ) / (m / (3 * (n : ℝ))) + Real.log (2 * (n : ℝ))) +
    vcDudleyConst * Real.sqrt ((d : ℝ) / ((n * 2 ^ k : ℕ) : ℝ)) ≤
      mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := half_le_log_two_mul hn
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := by linarith
  have hterm1 :
      sparseApproxConst ^ d *
        (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
        ((k : ℝ) / (m / (3 * (n : ℝ))) + Real.log (2 * (n : ℝ))) ≤
      13 * sparseApproxConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by
    have hbr : (k : ℝ) / (m / (3 * (n : ℝ))) + Real.log (2 * (n : ℝ)) ≤
        13 * (n : ℝ) * Real.log (2 * (n : ℝ)) / m := by
      have hk_term : (k : ℝ) / (m / (3 * (n : ℝ))) ≤ 12 * (n : ℝ) * Real.log (2 * (n : ℝ)) / m := by
        rw [div_div_eq_mul_div, div_le_div_iff₀ hm₀ hm₀]
        calc (k : ℝ) * (3 * (n : ℝ)) * m
            ≤ (4 * Real.log (2 * (n : ℝ))) * (3 * (n : ℝ)) * m := by gcongr
          _ = 12 * (n : ℝ) * Real.log (2 * (n : ℝ)) * m := by ring
      have hl_term : Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * Real.log (2 * (n : ℝ)) / m := by
        rw [le_div_iff₀ hm₀]
        nlinarith
      calc (k : ℝ) / (m / (3 * (n : ℝ))) + Real.log (2 * (n : ℝ))
          ≤ 12 * (n : ℝ) * Real.log (2 * (n : ℝ)) / m + (n : ℝ) * Real.log (2 * (n : ℝ)) / m :=
            add_le_add hk_term hl_term
        _ = 13 * (n : ℝ) * Real.log (2 * (n : ℝ)) / m := by ring
    calc sparseApproxConst ^ d *
          (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
          ((k : ℝ) / (m / (3 * (n : ℝ))) + Real.log (2 * (n : ℝ)))
        ≤ sparseApproxConst ^ d *
            (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
            (13 * (n : ℝ) * Real.log (2 * (n : ℝ)) / m) := by
          have hsp_nn : 0 ≤ sparseApproxConst := sparseApproxConst_pos.le
          gcongr
      _ = 13 * sparseApproxConst ^ d *
            (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) * Real.log (2 * (n : ℝ))) / m := by
          field_simp [hn_pos.ne', hm₀.ne']
      _ = 13 * sparseApproxConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by
          rw [← Real.rpow_add_one hlog_pos.ne']
  have hterm2 :
      vcDudleyConst * Real.sqrt ((d : ℝ) / ((n * 2 ^ k : ℕ) : ℝ)) ≤
        (16 * max 1 vcDudleyConst) ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by
    have hN_pos : (0 : ℝ) < ((n * 2 ^ k : ℕ) : ℝ) := by positivity
    have hsqN_ge : (n : ℝ) ≤ Real.sqrt ((n * 2 ^ k : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq hn_pos.le]
      exact Real.sqrt_le_sqrt hN_ge
    have hd_le_pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    have hsqrtd_le : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans hd_le_pow
    have hsq_div : Real.sqrt ((d : ℝ) / ((n * 2 ^ k : ℕ) : ℝ)) ≤ (2 : ℝ) ^ d / m := by
      rw [Real.sqrt_div (Nat.cast_nonneg d)]
      calc Real.sqrt (d : ℝ) / Real.sqrt ((n * 2 ^ k : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ d / (n : ℝ) := div_le_div₀ (by positivity) hsqrtd_le hn_pos hsqN_ge
        _ ≤ (2 : ℝ) ^ d / m := div_le_div_of_nonneg_left (by positivity) hm₀ hmn
    have hvc_le : vcDudleyConst ≤ (max 1 vcDudleyConst) ^ d :=
      (le_max_right 1 vcDudleyConst).trans
        ((pow_one _).symm.trans_le (pow_le_pow_right₀ (le_max_left 1 vcDudleyConst) hd))
    have hlog_lb := one_eighth_pow_le_log_rpow hd hn
    calc vcDudleyConst * Real.sqrt ((d : ℝ) / ((n * 2 ^ k : ℕ) : ℝ))
        ≤ (max 1 vcDudleyConst) ^ d * ((2 : ℝ) ^ d / m) := by
          gcongr
      _ = ((16 * max 1 vcDudleyConst * (1 / 8 : ℝ)) ^ d) / m := by
          have h16 : 16 * max 1 vcDudleyConst * (1 / 8 : ℝ) = max 1 vcDudleyConst * 2 := by ring
          rw [h16, mul_pow]; ring
      _ = ((16 * max 1 vcDudleyConst) ^ d * (1 / 8 : ℝ) ^ d) / m := by rw [mul_pow]
      _ ≤ (16 * max 1 vcDudleyConst) ^ d *
            (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by
          gcongr
  have hconst_sum :
      13 * sparseApproxConst ^ d + (16 * max 1 vcDudleyConst) ^ d ≤ mainTheoremConst ^ d := by
    let M := max (max 1 vcDudleyConst) sparseApproxConst
    have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have h13 : (13 : ℝ) ≤ (13 : ℝ) ^ d :=
      (pow_one (13 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd)
    calc 13 * sparseApproxConst ^ d + (16 * max 1 vcDudleyConst) ^ d
        ≤ (13 : ℝ) ^ d * M ^ d + (16 : ℝ) ^ d * M ^ d := by
          rw [mul_pow]
          have hs_nn : 0 ≤ sparseApproxConst := sparseApproxConst_pos.le
          have hs_le : sparseApproxConst ≤ M := le_max_right _ _
          have hv_le : max 1 vcDudleyConst ≤ M := le_max_left _ _
          gcongr
      _ = ((13 : ℝ) ^ d + (16 : ℝ) ^ d) * M ^ d := by ring
      _ ≤ (48 : ℝ) ^ d * M ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) d)
          have h1 : (13 : ℝ) ^ d ≤ (24 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
          have h2 : (16 : ℝ) ^ d ≤ (24 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
          have h48 : (24 : ℝ) ^ d + (24 : ℝ) ^ d ≤ (48 : ℝ) ^ d := by
            have h24 : 2 * (24 : ℝ) ^ d ≤ (2 : ℝ) ^ d * (24 : ℝ) ^ d := by
              have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d :=
                (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd)
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 24) d]
            rw [← mul_pow] at h24
            norm_num at h24
            linarith
          linarith
      _ = mainTheoremConst ^ d := by rw [← mul_pow, mainTheoremConst_def]
  calc sparseApproxConst ^ d *
        (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
        ((k : ℝ) / (m / (3 * (n : ℝ))) + Real.log (2 * (n : ℝ))) +
      vcDudleyConst * Real.sqrt ((d : ℝ) / ((n * 2 ^ k : ℕ) : ℝ))
      ≤ 13 * sparseApproxConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m +
          (16 * max 1 vcDudleyConst) ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m :=
        add_le_add hterm1 hterm2
    _ = (13 * sparseApproxConst ^ d + (16 * max 1 vcDudleyConst) ^ d) *
          ((Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m) := by ring
    _ ≤ mainTheoremConst ^ d * ((Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m) := by
        have hpos : 0 ≤ (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by positivity
        exact mul_le_mul_of_nonneg_right hconst_sum hpos
    _ = mainTheoremConst ^ d * (Real.log (2 * (n : ℝ))) ^ (3 * (d : ℝ) / 2 + 1) / m := by ring

end ConstantsAndBounds


end Papers.arxiv_2607_12263

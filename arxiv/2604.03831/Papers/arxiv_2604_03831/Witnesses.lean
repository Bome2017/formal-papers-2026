module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2604_03831.Defs
public import Papers.arxiv_2604_03831.LowerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2604_03831.Counterexamples
import Papers.arxiv_2604_03831.MainTheorems

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses (`arXiv:2604.03831`)

Provides unconditional non-degenerate joint non-vacuity witnesses under standard Lean
axioms confirming that the standing and local hypotheses of the main algorithmic and lower-bound
theorems are simultaneously inhabited on intended-domain objects:

* `thm_main_nondegenerate_witness`: concrete `d = 6 > k = 2`, `m = 3` (`n = 6`), `ε = 1 / 2`,
  `σ = 1 / 1000` instance with distinct nonzero latent distances `1, 2, 3, 2, 2, 4` and both data
  halves of exact rank `2`, discharging every hypothesis of `thm_main` (and hence `thm_knn`,
  Corollary 2.8, Lemma 2.1, and Lemmas 2.4--2.7).
* `lower_bounds_nondegenerate_witness`: concrete `k = 10`, `ε = 1 / 2`, `σ = 1` instance
  discharging `lemma_k_impossibility` and `lemma_eps_impossibility`.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal Matrix

private def witnessMatrix : Matrix (Fin 6) (Fin (2 * 3 + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = 0 then (if i.1 = 0 then 1 else 0)
    else if j.1 = 1 then (if i.1 = 1 then 2 else 0)
    else if j.1 = 2 then (if i.1 = 0 then 3 else 0)
    else if j.1 = 3 then (if i.1 = 0 then 2 else 0)
    else if j.1 = 4 then (if i.1 = 1 then 2 else 0)
    else if j.1 = 5 then (if i.1 = 0 then 4 else 0)
    else 0

private theorem witnessMatrix_cols_mem (j : Fin (2 * 3 + 1)) :
    WithLp.toLp 2 (fun i ↦ witnessMatrix i j) ∈ coordSubspace 6 2 := by
  rw [mem_coordSubspace]
  intro i hi
  change witnessMatrix i j = 0
  simp only [witnessMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private theorem witnessMatrix_firstHalf_spec :
    (firstHalfData witnessMatrix).rank = 2 ∧
      (1 : ℝ) ≤ kthSingVal (firstHalfData witnessMatrix) 2 := by
  refine rank_eq_and_kthSingVal_ge_of_lower_bound (by omega) (by omega) zero_lt_one
    (firstHalfData witnessMatrix) (cols_mem_firstHalfData witnessMatrix_cols_mem) ?_
  intro u hu
  have hsq : ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (firstHalfData witnessMatrix)ᴴ u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hc0 : (Matrix.toEuclideanLin (firstHalfData witnessMatrix)ᴴ u).ofLp 0 = u.ofLp 0 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, firstHalfData_apply, witnessMatrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : Fin 6)]
      · simp
      · intro i _ hi; have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc1 : (Matrix.toEuclideanLin (firstHalfData witnessMatrix)ᴴ u).ofLp 1 = 2 * u.ofLp 1 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, firstHalfData_apply, witnessMatrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (1 : Fin 6)]
      · simp
      · intro i _ hi; have hne : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu' := mem_coordSubspace.mp hu
    have hu2 : u.ofLp 2 = 0 := hu' 2 (by decide)
    have hu3 : u.ofLp 3 = 0 := hu' 3 (by decide)
    have hu4 : u.ofLp 4 = 0 := hu' 4 (by decide)
    have hu5 : u.ofLp 5 = 0 := hu' 5 (by decide)
    rw [Fin.sum_univ_six, Fin.sum_univ_three, hc0, hc1, hu2, hu3, hu4, hu5]
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, abs_mul, mul_pow,
      sq_abs]
    nlinarith [sq_nonneg (u.ofLp 1),
      sq_nonneg ((Matrix.toEuclideanLin (firstHalfData witnessMatrix)ᴴ u).ofLp 2)]
  nlinarith [norm_nonneg u, norm_nonneg (Matrix.toEuclideanLin (firstHalfData witnessMatrix)ᴴ u)]

private theorem witnessMatrix_secondHalf_spec :
    (secondHalfData witnessMatrix).rank = 2 ∧
      (1 : ℝ) ≤ kthSingVal (secondHalfData witnessMatrix) 2 := by
  refine rank_eq_and_kthSingVal_ge_of_lower_bound (by omega) (by omega) zero_lt_one
    (secondHalfData witnessMatrix) (cols_mem_secondHalfData witnessMatrix_cols_mem) ?_
  intro u hu
  have hsq : ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (secondHalfData witnessMatrix)ᴴ u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hc0 : (Matrix.toEuclideanLin (secondHalfData witnessMatrix)ᴴ u).ofLp 0 =
        2 * u.ofLp 0 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, secondHalfData_apply, witnessMatrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : Fin 6)]
      · simp
      · intro i _ hi; have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc1 : (Matrix.toEuclideanLin (secondHalfData witnessMatrix)ᴴ u).ofLp 1 =
        2 * u.ofLp 1 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, secondHalfData_apply, witnessMatrix,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (1 : Fin 6)]
      · simp
      · intro i _ hi; have hne : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu' := mem_coordSubspace.mp hu
    have hu2 : u.ofLp 2 = 0 := hu' 2 (by decide)
    have hu3 : u.ofLp 3 = 0 := hu' 3 (by decide)
    have hu4 : u.ofLp 4 = 0 := hu' 4 (by decide)
    have hu5 : u.ofLp 5 = 0 := hu' 5 (by decide)
    rw [Fin.sum_univ_six, Fin.sum_univ_three, hc0, hc1, hu2, hu3, hu4, hu5]
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, abs_mul, mul_pow,
      sq_abs]
    nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1),
      sq_nonneg ((Matrix.toEuclideanLin (secondHalfData witnessMatrix)ᴴ u).ofLp 2)]
  nlinarith [norm_nonneg u, norm_nonneg (Matrix.toEuclideanLin (secondHalfData witnessMatrix)ᴴ u)]

/-- **Joint non-degenerate non-vacuity witness** for Theorem 1.1 (`thm_main`), Section 2.3 K-NN
(`thm_knn`), Corollary 2.8, Lemma 2.1, and Lemmas 2.4--2.7:
at `d = 6 > k = 2`, `m = 3` (`n = 6`), `ε = 1 / 2`, `σ = 1 / 1000`, with distinct nonzero latent
distances `1, 2, 3, 2, 2, 4` and both data halves of exact rank `2`, every hypothesis of
`thm_main` is jointly inhabited and the `(1 + ε)`-ANN guarantee fires with probability at least
`1 - 1 / 6`. -/
theorem thm_main_nondegenerate_witness :
    ∃ (d m k : ℕ) (hm : 0 < m) (hkm : k ≤ min d m) (ε σ : ℝ)
      (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ),
      2 ≤ m ∧ 2 ≤ k ∧ k < d ∧ 0 < ε ∧ 0 < σ ∧
      HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
        (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
      1 - 1 / ((2 * m : ℕ) : ℝ) ≤
        P.real {w | ∀ i : Fin (2 * m),
          ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) (svdNNS (B + C w) k hkm hm))‖ ≤
            (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖} := by
  let ε : ℝ := 1 / 2
  let σ : ℝ := 1 / 1000
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let P : Measure (Fin 6 × Fin (2 * 3 + 1) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 v
  let C : (Fin 6 × Fin (2 * 3 + 1) → ℝ) → Matrix (Fin 6) (Fin (2 * 3 + 1)) ℝ :=
    fun w ↦ Matrix.of fun i j ↦ w (i, j)
  have hC : HasLaw (fun w (p : Fin 6 × Fin (2 * 3 + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin 6 × Fin (2 * 3 + 1) ↦ gaussianReal 0 v) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨6, 3, 2, by omega, by omega, ε, σ, witnessMatrix, Fin 6 × Fin (2 * 3 + 1) → ℝ,
    inferInstance, P, C, by omega, by omega, by omega, by norm_num [ε], by norm_num [σ], hC, ?_⟩
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hε_le : ε ^ 2 - ε ≤ 4 := by norm_num [ε]
  have hlog6 : Real.log ((2 * 3 : ℕ) : ℝ) ≤ (2 : ℕ) := by
    have h6 : Real.log ((2 * 3 : ℕ) : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show ((2 * 3 : ℕ) : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hl3 : Real.log 3 ≤ 115 / 100 := by
      have h9 : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hdiv : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
      rw [Real.log_div (by norm_num) (by norm_num), h9, h8] at hdiv
      linarith [Real.log_two_lt_d9]
    rw [h6]; norm_num; linarith [Real.log_two_lt_d9, hl3]
  have hdist_ge1 : ∀ j : Fin (2 * 3),
      1 ≤ ‖Matrix.toEuclideanLin witnessMatrix (fullDiffVec (2 * 3) j)‖ := by
    intro j
    have hcoord : ∀ (r : Fin 6),
        |witnessMatrix r ⟨j.1, by omega⟩ - witnessMatrix r ⟨2 * 3, by omega⟩| ≤
          ‖Matrix.toEuclideanLin witnessMatrix (fullDiffVec (2 * 3) j)‖ := fun r ↦ by
      have hle := PiLp.norm_apply_le
        (Matrix.toEuclideanLin witnessMatrix (fullDiffVec (2 * 3) j)) r
      rw [Real.norm_eq_abs, toEuclideanLin_fullDiffVec] at hle
      exact hle
    rcases j with ⟨jv, hjv⟩
    interval_cases jv
    · have hv : |witnessMatrix 0 ⟨0, by omega⟩ - witnessMatrix 0 ⟨2 * 3, by omega⟩| = 1 := by
        simp [witnessMatrix]
      linarith [hcoord 0]
    · have hv : |witnessMatrix 1 ⟨1, by omega⟩ - witnessMatrix 1 ⟨2 * 3, by omega⟩| = 2 := by
        simp [witnessMatrix]
      linarith [hcoord 1]
    · have hv : |witnessMatrix 0 ⟨2, by omega⟩ - witnessMatrix 0 ⟨2 * 3, by omega⟩| = 3 := by
        simp [witnessMatrix]
      linarith [hcoord 0]
    · have hv : |witnessMatrix 0 ⟨3, by omega⟩ - witnessMatrix 0 ⟨2 * 3, by omega⟩| = 2 := by
        simp [witnessMatrix]
      linarith [hcoord 0]
    · have hv : |witnessMatrix 1 ⟨4, by omega⟩ - witnessMatrix 1 ⟨2 * 3, by omega⟩| = 2 := by
        simp [witnessMatrix]
      linarith [hcoord 1]
    · have hv : |witnessMatrix 0 ⟨5, by omega⟩ - witnessMatrix 0 ⟨2 * 3, by omega⟩| = 4 := by
        simp [witnessMatrix]
      linarith [hcoord 0]
  refine thm_main (by omega : 2 ≤ 3) (by omega : 6 ≤ 2 * 3) (by omega : 1 ≤ 2)
    (by omega : 2 ≤ min 6 3) hlog6 hε hε_le hσ (finrank_coordSubspace (by omega))
    witnessMatrix_cols_mem witnessMatrix_firstHalf_spec.1 witnessMatrix_secondHalf_spec.1 ?_ hC
  intro j
  have hmin_d : (1 : ℝ) ≤ min ‖Matrix.toEuclideanLin (firstHalf witnessMatrix) (diffVec 3 j)‖
      ‖Matrix.toEuclideanLin (secondHalf witnessMatrix) (diffVec 3 j)‖ := by
    rw [toEuclideanLin_firstHalf_diffVec, toEuclideanLin_secondHalf_diffVec]
    exact le_min (hdist_ge1 _) (hdist_ge1 _)
  have hmin_s : (1 : ℝ) ≤
      min (kthSingVal (firstHalfData witnessMatrix) 2)
        (kthSingVal (secondHalfData witnessMatrix) 2) :=
    le_min witnessMatrix_firstHalf_spec.2 witnessMatrix_secondHalf_spec.2
  have hlog_pos : 0 < Real.log ((2 * 3 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hlog6' : Real.log ((2 * 3 : ℕ) : ℝ) ≤ 2 := by simpa using hlog6
  refine le_min ?_ (le_min ?_ ?_)
  · have hden_pos : 0 < (((2 : ℕ) : ℝ) * Real.log ((2 * 3 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin_d (Real.sqrt_nonneg _)) hden_pos.le)
    rw [mul_one, le_div_iff₀ hden_pos]
    have hr4 : ((((2 : ℕ) : ℝ) * Real.log ((2 * 3 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
        ((2 : ℕ) : ℝ) * Real.log ((2 * 3 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h4 : (σ * (((2 : ℕ) : ℝ) * Real.log ((2 * 3 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤
        (√(ε / 240)) ^ (4 : ℕ) := by
      rw [mul_pow, hr4]
      have hsq : (√(ε / 240)) ^ (4 : ℕ) = (ε / 240) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hsq]
      have hnum : σ ^ 4 * 4 ≤ (ε / 240) ^ 2 := by dsimp only [σ, ε]; norm_num
      have hbd : ((2 : ℕ) : ℝ) * Real.log ((2 * 3 : ℕ) : ℝ) ≤ 4 := by
        rw [Nat.cast_ofNat]; linarith
      calc σ ^ 4 * (((2 : ℕ) : ℝ) * Real.log ((2 * 3 : ℕ) : ℝ))
          ≤ σ ^ 4 * 4 := mul_le_mul_of_nonneg_left hbd (pow_nonneg hσ.le 4)
        _ ≤ (ε / 240) ^ 2 := hnum
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) h4
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin_s hε.le) (by positivity))
    rw [mul_one, le_div_iff₀ (by positivity : 0 < 75 * √((2 * 3 : ℕ) : ℝ))]
    have hsq : √((2 * 3 : ℕ) : ℝ) ≤ 3 :=
      (Real.sqrt_le_sqrt (by norm_num : ((2 * 3 : ℕ) : ℝ) ≤ 3 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    calc σ * (75 * √((2 * 3 : ℕ) : ℝ))
        ≤ σ * (75 * 3) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq (by norm_num)) hσ.le
      _ ≤ ε := by norm_num [σ, ε]
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin_d hε.le) (by positivity))
    rw [mul_one, le_div_iff₀ (by positivity : 0 < 36 * √(Real.log ((2 * 3 : ℕ) : ℝ)))]
    have hsq : √(Real.log ((2 * 3 : ℕ) : ℝ)) ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith : Real.log ((2 * 3 : ℕ) : ℝ) ≤ 2 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    calc σ * (36 * √(Real.log ((2 * 3 : ℕ) : ℝ)))
        ≤ σ * (36 * 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq (by norm_num)) hσ.le
      _ ≤ ε := by norm_num [σ, ε]

/-- Non-degenerate joint witness for Section 3 lower bounds (`lemma_k_impossibility` and
`lemma_eps_impossibility`) at `k = 10`, `ε = 1 / 2`, `σ = 1`. -/
theorem lower_bounds_nondegenerate_witness :
    let v₁ : ℝ≥0 := ⟨1, zero_le_one⟩
    let v₂ : ℝ≥0 := ⟨1 + (10 : ℝ)⁻¹, by positivity⟩
    klDiv ((isoGaussian 10 v₁).prod (isoGaussian 10 v₂))
      ((isoGaussian 10 v₂).prod (isoGaussian 10 v₁)) ≤ ENNReal.ofReal (1 / 20) ∧
    tvDist (shiftedE1Gaussian 10 1 v₁) (shiftedE1Gaussian 10 (3 / 2) v₁) / 2 ≤ 1 / 4 := by
  have hk := (lemma_k_impossibility (k := 10) (by omega) zero_lt_one).2.1
  have hε :=
    (lemma_eps_impossibility (k := 10) (by omega) (ε := 1 / 2) (by norm_num) zero_lt_one).2.1
  refine ⟨?_, ?_⟩
  · have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = ⟨1, zero_le_one⟩ := by
      ext; norm_num
    have hv2 : (⟨(1 : ℝ) ^ 2 + ((10 : ℕ) : ℝ)⁻¹, by positivity⟩ : ℝ≥0) =
        ⟨1 + (10 : ℝ)⁻¹, by positivity⟩ := by
      ext; norm_num
    have hrhs : (1 : ℝ) / (2 * ((10 : ℕ) : ℝ) * 1 ^ 4) = 1 / 20 := by norm_num
    simpa only [hv1, hv2, hrhs] using hk
  · have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = ⟨1, zero_le_one⟩ := by
      ext; norm_num
    have hadd : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have hrhs : (1 / 2 : ℝ) / (2 * 1) = 1 / 4 := by norm_num
    simpa only [hv1, hadd, hrhs] using hε

end Papers.arxiv_2604_03831

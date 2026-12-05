module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.LaplaceEstimates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Counterexample Distribution Construction, Moments, and Peak Profile

This module formalizes Section 12.1 (`sec:construction`) and the peak/MGF setup of Section 12.2
(`ssec:the strict Laplace inequality`, up to `eq:peak-decomposition`) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`):

## Main declarations

* Construction & moments: `obstructionCenter` (`obstructionCenter_gap`,
  `obstructionCenter_sub_one_ge`), `obstructionOmega`, `remoteBlockWeight`, `remotePoint`,
  `remoteBlockSum`, `obstructionRemotePMF`, `obstructionR`, `obstructionV`, `obstructionPMF`,
  `obstructionMeasure`, `tsum_obstructionPMF`, `obstructionMeasure_neg_map`,
  `isProbabilityMeasure_obstructionMeasure`, `isLatticeLaw_obstructionMeasure`,
  `isMaximalLatticeSpan_obstructionMeasure`, `integral_id_obstructionMeasure`,
  `integral_sq_obstructionMeasure`, and `variance_id_obstructionMeasure`.
* Peak & MGF setup: `obstructionPeakG`, `peakGDeriv1`, `peakGDeriv2`,
  `hasDerivAt_obstructionPeakG`, `hasDerivAt_peakGDeriv1`, `strictAntiOn_obstructionPeakG`,
  `cosh_le_exp_abs`, `abs_sinh_le_exp_abs`, `obstructionPeakG_le_exp_quarter_add_one`,
  `integrable_exp_mul_obstructionMeasure`, `mgf_obstructionMeasure_eq`,
  `mgf_obstructionMeasure_neg`, `obstructionPsi`, and
  `exp_neg_half_sq_mul_mgf_obstructionMeasure_eq`.

## Source correspondence

* Section 12.1 (`sec:construction`, `eq:ce-remote-masses`, `eq:ce-central-masses`,
  lines 2673--2693) and Section 12.2 setup (`ssec:the strict Laplace inequality`, `eq:gt`,
  `eq:peak-decomposition`, lines 2696--2715) of `Renyi_CLT.tex`
  (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Construction of the Obstruction Distribution (`sec:construction`) -/

/-- Center `b_{j+1} = 10 * (j + 1)^2` of the `(j+1)`-th remote support block `R_{j+1}`. -/
def obstructionCenter (j : ℕ) : ℤ := 10 * ((j : ℤ) + 1) ^ 2

/-- Definitional unfolding of `obstructionCenter`. -/
theorem obstructionCenter_def (j : ℕ) : obstructionCenter j = 10 * ((j : ℤ) + 1) ^ 2 := rfl

/-- Weight parameter `ω_{j+1} = (j + 1) / (j + 2)` of the `(j+1)`-th remote block. -/
def obstructionOmega (j : ℕ) : ℝ := ((j : ℝ) + 1) / ((j : ℝ) + 2)

/-- Definitional unfolding of `obstructionOmega`. -/
theorem obstructionOmega_def (j : ℕ) : obstructionOmega j = ((j : ℝ) + 1) / ((j : ℝ) + 2) := rfl

/-- Strict positivity `0 < obstructionOmega j`. -/
theorem obstructionOmega_pos (j : ℕ) : 0 < obstructionOmega j := by
  rw [obstructionOmega_def]; positivity

/-- Strict upper bound `obstructionOmega j < 1`. -/
theorem obstructionOmega_lt_one (j : ℕ) : obstructionOmega j < 1 := by
  rw [obstructionOmega_def, div_lt_one (by positivity)]; linarith

/-- Limit `obstructionOmega j → 1` as `j → ∞`. -/
theorem tendsto_obstructionOmega_one : Tendsto obstructionOmega atTop (𝓝 1) := by
  have hfn : obstructionOmega = fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2) := by
    ext j; rw [obstructionOmega_def]; field_simp; ring
  rw [hfn]
  have hden : Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)

/-- Strict separation between consecutive remote support blocks. -/
theorem obstructionCenter_gap {a b : ℕ} (hab : a < b) :
    obstructionCenter a + 1 < obstructionCenter b - 1 := by
  rw [obstructionCenter_def, obstructionCenter_def]
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have habZ : (a : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast hab
  nlinarith

/-- Lower bound `9 ≤ obstructionCenter j - 1` for every `j : ℕ`. -/
theorem obstructionCenter_sub_one_ge (j : ℕ) : 9 ≤ obstructionCenter j - 1 := by
  rw [obstructionCenter_def]; have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j; nlinarith

/-- Weight contributed by the `(j+1)`-th remote block at integer `k`. -/
def remoteBlockWeight (j : ℕ) (k : ℤ) : ℝ :=
  if |k| = obstructionCenter j - 1 ∨ |k| = obstructionCenter j + 1 then
    (obstructionOmega j / 2) * Real.exp ((-(k : ℝ) ^ 2 + 1) / 2)
  else 0

/-- Definitional unfolding of `remoteBlockWeight`. -/
theorem remoteBlockWeight_def (j : ℕ) (k : ℤ) :
    remoteBlockWeight j k =
      if |k| = obstructionCenter j - 1 ∨ |k| = obstructionCenter j + 1 then
        (obstructionOmega j / 2) * Real.exp ((-(k : ℝ) ^ 2 + 1) / 2)
      else 0 := rfl

/-- Enumeration of the four support points `±(b_{j+1} ± 1)` in the `(j+1)`-th remote block. -/
def remotePoint : ℕ × Fin 4 → ℤ
  | (j, 0) => obstructionCenter j - 1
  | (j, 1) => obstructionCenter j + 1
  | (j, 2) => -(obstructionCenter j - 1)
  | (j, 3) => -(obstructionCenter j + 1)

/-- Evaluation of `remotePoint` at index `0`. -/
@[simp] theorem remotePoint_zero (j : ℕ) : remotePoint (j, 0) = obstructionCenter j - 1 := rfl
/-- Evaluation of `remotePoint` at index `1`. -/
@[simp] theorem remotePoint_one (j : ℕ) : remotePoint (j, 1) = obstructionCenter j + 1 := rfl
/-- Evaluation of `remotePoint` at index `2`. -/
@[simp] theorem remotePoint_two (j : ℕ) : remotePoint (j, 2) = -(obstructionCenter j - 1) := rfl
/-- Evaluation of `remotePoint` at index `3`. -/
@[simp] theorem remotePoint_three (j : ℕ) : remotePoint (j, 3) = -(obstructionCenter j + 1) := rfl

/-- Injectivity of the remote support enumeration `remotePoint`. -/
theorem remotePoint_injective : Function.Injective remotePoint := by
  intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have h1 := obstructionCenter_sub_one_ge j₁
  have h2 := obstructionCenter_sub_one_ge j₂
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> have := obstructionCenter_gap hlt <;>
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [remotePoint] at h <;> omega
  subst hj
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [remotePoint] at h ⊢ <;> omega

/-- Lower bound `obstructionCenter p.1 - 1 ≤ |remotePoint p|` on remote support points. -/
theorem abs_remotePoint_ge (p : ℕ × Fin 4) : obstructionCenter p.1 - 1 ≤ |remotePoint p| := by
  rcases p with ⟨j, i⟩; have hge := obstructionCenter_sub_one_ge j
  fin_cases i <;> simp only [remotePoint, abs_neg] <;> rw [abs_of_nonneg (by omega)] <;> omega

/-- Quadratic lower bound `81 + 360 * j ≤ (remotePoint (j, i))^2`. -/
theorem abs_remotePoint_sq_ge (j : ℕ) (i : Fin 4) :
    81 + 360 * (j : ℝ) ≤ (remotePoint (j, i) : ℝ) ^ 2 := by
  have h1 : (9 + 20 * (j : ℝ)) ≤ (obstructionCenter j - 1 : ℝ) := by
    rw [obstructionCenter_def]; push_cast; nlinarith
  have h2 : (obstructionCenter j - 1 : ℝ) ≤ |(remotePoint (j, i) : ℝ)| := by
    exact_mod_cast abs_remotePoint_ge (j, i)
  rw [← sq_abs (remotePoint (j, i) : ℝ)]
  have h4 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
  nlinarith

/-- Every remote support point `remotePoint p` is odd. -/
theorem odd_remotePoint (p : ℕ × Fin 4) : Odd (remotePoint p) := by
  rcases p with ⟨j, i⟩
  have hev : Even (obstructionCenter j) :=
    ⟨5 * ((j : ℤ) + 1) ^ 2, by rw [obstructionCenter_def]; ring⟩
  fin_cases i <;> simp only [remotePoint]
  · exact hev.sub_odd odd_one
  · exact hev.add_odd odd_one
  · exact (hev.sub_odd odd_one).neg
  · exact (hev.add_odd odd_one).neg

private lemma remoteBlockWeight_eq_zero_of_ne {j j₀ : ℕ} (hne : j ≠ j₀) (i : Fin 4) :
    remoteBlockWeight j (remotePoint (j₀, i)) = 0 := by
  have hge0 := obstructionCenter_sub_one_ge j; have hge1 := obstructionCenter_sub_one_ge j₀
  have habs : ¬ (|remotePoint (j₀, i)| = obstructionCenter j - 1 ∨
      |remotePoint (j₀, i)| = obstructionCenter j + 1) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> have := obstructionCenter_gap hlt <;>
      fin_cases i <;> simp only [remotePoint, abs_neg] <;> rw [abs_of_nonneg (by omega)] <;> omega
  simp [remoteBlockWeight_def, habs]

private lemma remoteBlockWeight_eq_zero_of_not_mem_range {k : ℤ}
    (hk : k ∉ Set.range remotePoint) (j : ℕ) : remoteBlockWeight j k = 0 := by
  by_contra hne; rw [remoteBlockWeight_def] at hne
  split_ifs at hne with hcond
  · apply hk; rcases hcond with h1 | h1 <;> rcases abs_choice k with hpos | hneg
    · exact ⟨(j, 0), by rw [remotePoint_zero, ← h1, hpos]⟩
    · exact ⟨(j, 2), by rw [remotePoint_two, ← h1, hneg, neg_neg]⟩
    · exact ⟨(j, 1), by rw [remotePoint_one, ← h1, hpos]⟩
    · exact ⟨(j, 3), by rw [remotePoint_three, ← h1, hneg, neg_neg]⟩
  · exact hne rfl

/-- Remote probability mass `p_k` for `k ∈ ℤ` (supported on `⋃_{j ≥ 1} {±(b_j - 1), ±(b_j + 1)}`).
-/
def obstructionRemotePMF (k : ℤ) : ℝ := ∑' j : ℕ, remoteBlockWeight j k

/-- Definitional unfolding of `obstructionRemotePMF`. -/
theorem obstructionRemotePMF_def (k : ℤ) :
    obstructionRemotePMF k = ∑' j : ℕ, remoteBlockWeight j k := rfl

/-- Explicit value of `obstructionRemotePMF` at a remote support point `remotePoint (j, i)`. -/
theorem obstructionRemotePMF_remotePoint (j : ℕ) (i : Fin 4) :
    obstructionRemotePMF (remotePoint (j, i)) =
      (obstructionOmega j / 2) * Real.exp ((-(remotePoint (j, i) : ℝ) ^ 2 + 1) / 2) := by
  rw [obstructionRemotePMF_def, tsum_eq_single j]
  · have hge := obstructionCenter_sub_one_ge j
    have hcond : |remotePoint (j, i)| = obstructionCenter j - 1 ∨
        |remotePoint (j, i)| = obstructionCenter j + 1 := by
      fin_cases i <;> simp only [remotePoint, abs_neg] <;> rw [abs_of_nonneg (by omega)] <;> omega
    simp [remoteBlockWeight_def, hcond]
  · intro j' hj'; exact remoteBlockWeight_eq_zero_of_ne hj' i

/-- Vanishing of `obstructionRemotePMF` outside the range of `remotePoint`. -/
theorem obstructionRemotePMF_eq_zero_of_not_mem_range {k : ℤ}
    (hk : k ∉ Set.range remotePoint) : obstructionRemotePMF k = 0 := by
  simp only [obstructionRemotePMF_def, remoteBlockWeight_eq_zero_of_not_mem_range hk, tsum_zero]

/-- Nonnegativity `0 ≤ obstructionRemotePMF k` for all `k : ℤ`. -/
theorem obstructionRemotePMF_nonneg (k : ℤ) : 0 ≤ obstructionRemotePMF k := by
  by_cases hk : k ∈ Set.range remotePoint
  · rcases hk with ⟨⟨j, i⟩, rfl⟩; rw [obstructionRemotePMF_remotePoint]
    exact mul_nonneg (div_nonneg (obstructionOmega_pos j).le two_pos.le) (Real.exp_pos _).le
  · rw [obstructionRemotePMF_eq_zero_of_not_mem_range hk]

private lemma obstructionRemotePMF_small (k : ℤ) (hk : k = 0 ∨ k = 1 ∨ k = -1) :
    obstructionRemotePMF k = 0 := by
  refine obstructionRemotePMF_eq_zero_of_not_mem_range ?_; rintro ⟨p, rfl⟩
  have h1 := abs_remotePoint_ge p; have h2 := obstructionCenter_sub_one_ge p.1
  rcases abs_choice (remotePoint p) with hpos | hneg <;> omega

/-- Even symmetry `obstructionRemotePMF (-k) = obstructionRemotePMF k`. -/
theorem obstructionRemotePMF_neg (k : ℤ) :
    obstructionRemotePMF (-k) = obstructionRemotePMF k := by
  simp [obstructionRemotePMF_def, remoteBlockWeight_def]

/-- Sum of `p_x • F x` over the `(j+1)`-th remote support block `R_{j+1}`. -/
def remoteBlockSum {E : Type*} [AddCommMonoid E] [Module ℝ E] (j : ℕ) (F : ℤ → E) : E :=
  (obstructionOmega j / 2) •
    (Real.exp ((-(obstructionCenter j - 1 : ℝ) ^ 2 + 1) / 2) •
        (F (obstructionCenter j - 1) + F (-(obstructionCenter j - 1))) +
      Real.exp ((-(obstructionCenter j + 1 : ℝ) ^ 2 + 1) / 2) •
        (F (obstructionCenter j + 1) + F (-(obstructionCenter j + 1))))

/-- Definitional unfolding of `remoteBlockSum`. -/
theorem remoteBlockSum_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (j : ℕ) (F : ℤ → E) :
    remoteBlockSum j F = (obstructionOmega j / 2) •
      (Real.exp ((-(obstructionCenter j - 1 : ℝ) ^ 2 + 1) / 2) •
          (F (obstructionCenter j - 1) + F (-(obstructionCenter j - 1))) +
        Real.exp ((-(obstructionCenter j + 1 : ℝ) ^ 2 + 1) / 2) •
          (F (obstructionCenter j + 1) + F (-(obstructionCenter j + 1)))) := rfl

/-- Expression of `remoteBlockSum j F` as the finite sum over `i : Fin 4` at `remotePoint`. -/
theorem remoteBlockSum_eq_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (j : ℕ) (F : ℤ → E) :
    remoteBlockSum j F =
      ∑ i : Fin 4, obstructionRemotePMF (remotePoint (j, i)) • F (remotePoint (j, i)) := by
  rw [Fin.sum_univ_four]; simp_rw [obstructionRemotePMF_remotePoint]
  simp only [remotePoint_zero, remotePoint_one, remotePoint_two, remotePoint_three,
    remoteBlockSum_def, smul_add, smul_smul, Int.cast_neg, neg_sq,
    Int.cast_sub, Int.cast_add, Int.cast_one]
  module

/-- Summability and block-series representation of `∑' k, obstructionRemotePMF k • G k` under a
block majorant `C`. -/
theorem summable_remote_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℤ → E} {C : ℕ → ℝ} (hC : Summable C)
    (hbound : ∀ j : ℕ, ∀ i : Fin 4,
      obstructionRemotePMF (remotePoint (j, i)) * ‖G (remotePoint (j, i))‖ ≤ C j) :
    Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖G k‖) ∧
      Summable (fun k : ℤ ↦ obstructionRemotePMF k • G k) ∧
      ∑' k : ℤ, obstructionRemotePMF k • G k = ∑' j : ℕ, remoteBlockSum j G := by
  have hprod_norm : Summable (fun p : ℕ × Fin 4 ↦
      obstructionRemotePMF (remotePoint p) * ‖G (remotePoint p)‖) := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (obstructionRemotePMF_nonneg _)
      (norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ mul_nonneg
      (obstructionRemotePMF_nonneg _) (norm_nonneg _)) (fun j ↦ ?_) (hC.mul_left 4)
    rw [tsum_fintype]
    calc ∑ i : Fin 4, obstructionRemotePMF (remotePoint (j, i)) * ‖G (remotePoint (j, i))‖
        ≤ ∑ _i : Fin 4, C j := Finset.sum_le_sum fun i _ ↦ hbound j i
      _ = 4 * C j := by simp
  have hsupp_norm : ∀ k ∉ Set.range remotePoint, obstructionRemotePMF k * ‖G k‖ = 0 :=
    fun k hk ↦ by rw [obstructionRemotePMF_eq_zero_of_not_mem_range hk, zero_mul]
  have hs_norm : Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖G k‖) :=
    (remotePoint_injective.summable_iff hsupp_norm).mp hprod_norm
  have hprod_vec : Summable (fun p : ℕ × Fin 4 ↦
      obstructionRemotePMF (remotePoint p) • G (remotePoint p)) :=
    Summable.of_norm (hprod_norm.congr fun p ↦ by
      rw [norm_smul, Real.norm_of_nonneg (obstructionRemotePMF_nonneg _)])
  have hsupp_vec : Function.support (fun k : ℤ ↦ obstructionRemotePMF k • G k) ⊆
      Set.range remotePoint := fun k hk ↦ by
    by_contra hnot; exact hk (by simp [obstructionRemotePMF_eq_zero_of_not_mem_range hnot])
  have hs_vec : Summable (fun k : ℤ ↦ obstructionRemotePMF k • G k) :=
    Summable.of_norm (hs_norm.congr fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (obstructionRemotePMF_nonneg _)])
  refine ⟨hs_norm, hs_vec, ?_⟩
  rw [← remotePoint_injective.tsum_eq hsupp_vec,
    hprod_vec.tsum_prod' (fun _ ↦ Summable.of_finite)]
  exact tsum_congr fun j ↦ by rw [tsum_fintype, remoteBlockSum_eq_sum]

/-- Remote total mass `r = ∑' x, p_x` over `x ∈ ℛ`. -/
def obstructionR : ℝ := ∑' k : ℤ, obstructionRemotePMF k

/-- Definitional unfolding of `obstructionR`. -/
theorem obstructionR_def : obstructionR = ∑' k : ℤ, obstructionRemotePMF k := rfl

/-- Remote second moment `v = ∑' x, x^2 * p_x` over `x ∈ ℛ`. -/
def obstructionV : ℝ := ∑' k : ℤ, (k : ℝ) ^ 2 * obstructionRemotePMF k

/-- Definitional unfolding of `obstructionV`. -/
theorem obstructionV_def : obstructionV = ∑' k : ℤ, (k : ℝ) ^ 2 * obstructionRemotePMF k := rfl

private lemma remote_sq_bound (j : ℕ) (i : Fin 4) :
    obstructionRemotePMF (remotePoint (j, i)) * (remotePoint (j, i) : ℝ) ^ 2 ≤
      (1 / 2) * Real.exp (-(79 / 4)) * (Real.exp (-90)) ^ j := by
  set y : ℝ := (remotePoint (j, i) : ℝ) ^ 2
  have h81 : 81 + 360 * (j : ℝ) ≤ y := abs_remotePoint_sq_ge j i
  have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ y / 4) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp
  norm_num [Nat.factorial] at hexp
  have hy_le : y ≤ Real.exp (y / 4) := by nlinarith
  have hsq_exp : y * Real.exp (-(y / 2)) ≤ Real.exp (-(y / 4)) := by
    rw [show -(y / 2) = -(y / 4) + -(y / 4) by ring, Real.exp_add, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans_eq (one_mul _)
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact hy_le
  rw [obstructionRemotePMF_remotePoint]
  have heq : Real.exp ((-y + 1) / 2) = Real.exp (1 / 2) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hω : obstructionOmega j / 2 ≤ 1 / 2 :=
    div_le_div_of_nonneg_right (obstructionOmega_lt_one j).le two_pos.le
  calc (obstructionOmega j / 2 * Real.exp ((-y + 1) / 2)) * y
      = (obstructionOmega j / 2) * Real.exp (1 / 2) * (y * Real.exp (-(y / 2))) := by
          rw [heq]; ring
    _ ≤ (1 / 2) * Real.exp (1 / 2) * Real.exp (-(y / 4)) := by gcongr
    _ ≤ (1 / 2) * Real.exp (1 / 2) * Real.exp (-((81 + 360 * (j : ℝ)) / 4)) := by gcongr
    _ = (1 / 2) * Real.exp (-(79 / 4)) * (Real.exp (-90)) ^ j := by
          rw [← Real.exp_nat_mul, mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ),
            ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Summability and block representation for the remote second moment `p_k * k^2`. -/
theorem summable_remote_sq :
    Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖(k : ℝ) ^ 2‖) ∧
      Summable (fun k : ℤ ↦ obstructionRemotePMF k * (k : ℝ) ^ 2) ∧
      ∑' k : ℤ, obstructionRemotePMF k * (k : ℝ) ^ 2 =
        ∑' j : ℕ, remoteBlockSum j (fun k ↦ (k : ℝ) ^ 2) :=
  summable_remote_of_bound ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-90 : ℝ) < 0))).mul_left _) fun j i ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using remote_sq_bound j i

/-- Summability of the remote point mass function `obstructionRemotePMF`. -/
theorem summable_obstructionRemotePMF : Summable obstructionRemotePMF :=
  summable_remote_sq.1.of_nonneg_of_le obstructionRemotePMF_nonneg fun k ↦ by
    by_cases hk : k ∈ Set.range remotePoint
    · rcases hk with ⟨⟨j, i⟩, rfl⟩
      have h1 : (1 : ℝ) ≤ ‖(remotePoint (j, i) : ℝ) ^ 2‖ := by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        linarith [abs_remotePoint_sq_ge j i, show (0 : ℝ) ≤ 360 * (j : ℝ) by positivity]
      exact (mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left h1 (obstructionRemotePMF_nonneg _))
    · rw [obstructionRemotePMF_eq_zero_of_not_mem_range hk]; positivity

/-- Strict positivity `0 < obstructionR`. -/
theorem obstructionR_pos : 0 < obstructionR := by
  rw [obstructionR_def]
  refine summable_obstructionRemotePMF.tsum_pos obstructionRemotePMF_nonneg 9 ?_
  have h9 : (9 : ℤ) = remotePoint (0, 0) := by simp [obstructionCenter_def]
  rw [h9, obstructionRemotePMF_remotePoint]
  exact mul_pos (div_pos (obstructionOmega_pos 0) two_pos) (Real.exp_pos _)

/-- Strict inequality `obstructionR < obstructionV`. -/
theorem obstructionR_lt_obstructionV : obstructionR < obstructionV := by
  have h81 : 81 * obstructionR ≤ obstructionV := by
    rw [obstructionR_def, obstructionV_def, ← tsum_mul_left]
    refine (summable_obstructionRemotePMF.mul_left 81).tsum_le_tsum (fun k ↦ ?_)
      (summable_remote_sq.2.1.congr fun k ↦ mul_comm _ _)
    by_cases hk : k ∈ Set.range remotePoint
    · rcases hk with ⟨⟨j, i⟩, rfl⟩
      have h81' : (81 : ℝ) ≤ (remotePoint (j, i) : ℝ) ^ 2 := by
        linarith [abs_remotePoint_sq_ge j i, show (0 : ℝ) ≤ 360 * (j : ℝ) by positivity]
      exact mul_le_mul_of_nonneg_right h81' (obstructionRemotePMF_nonneg _)
    · rw [obstructionRemotePMF_eq_zero_of_not_mem_range hk, mul_zero, mul_zero]
  linarith [obstructionR_pos]

/-- Explicit smallness bound `obstructionV < 1 / 100`. -/
theorem obstructionV_lt_inv_hundred : obstructionV < 1 / 100 := by
  have hV : obstructionV = ∑' k : ℤ, obstructionRemotePMF k * (k : ℝ) ^ 2 := by
    rw [obstructionV_def]; exact tsum_congr fun k ↦ mul_comm _ _
  have h1 : ∀ j : ℕ, ‖remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 2)‖ ≤
      2 * Real.exp (-(79 / 4)) * (Real.exp (-90)) ^ j := fun j ↦ by
    have hbeq : remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 2) = ∑ i : Fin 4,
        obstructionRemotePMF (remotePoint (j, i)) * (remotePoint (j, i) : ℝ) ^ 2 := by
      simpa only [smul_eq_mul] using remoteBlockSum_eq_sum j (fun k : ℤ ↦ (k : ℝ) ^ 2)
    rw [hbeq, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (obstructionRemotePMF_nonneg _) (sq_nonneg _))]
    calc ∑ i : Fin 4, obstructionRemotePMF (remotePoint (j, i)) * (remotePoint (j, i) : ℝ) ^ 2
        ≤ ∑ _i : Fin 4, (1 / 2) * Real.exp (-(79 / 4)) * (Real.exp (-90)) ^ j :=
            Finset.sum_le_sum fun i _ ↦ remote_sq_bound j i
      _ = 2 * Real.exp (-(79 / 4)) * (Real.exp (-90)) ^ j := by simp; ring
  have hgeom : Summable (fun j : ℕ ↦ 2 * Real.exp (-(79 / 4)) * (Real.exp (-90)) ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-90 : ℝ) < 0))).mul_left _
  have hV_le : obstructionV ≤ ∑' j : ℕ, 2 * Real.exp (-(79 / 4)) * (Real.exp (-90)) ^ j := by
    rw [hV, summable_remote_sq.2.2]
    exact (Summable.of_norm_bounded hgeom h1).tsum_le_tsum
      (fun j ↦ (le_abs_self _).trans (h1 j)) hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-90 : ℝ) < 0))] at hV_le
  have hexp90 : Real.exp (-90) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 90))
  have hexp79 : 400 < Real.exp (79 / 4) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 79 / 4) 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hs
    norm_num [Nat.factorial] at hs; linarith
  have hgeo_inv : (1 - Real.exp (-90))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hV_le2 : obstructionV ≤ 4 * Real.exp (-(79 / 4)) :=
    hV_le.trans ((mul_le_mul_of_nonneg_left hgeo_inv (by positivity)).trans_eq (by ring))
  have h400 : 4 * Real.exp (-(79 / 4)) < 1 / 100 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  linarith

/-- Strict upper bound `obstructionV < 1`. -/
theorem obstructionV_lt_one : obstructionV < 1 :=
  obstructionV_lt_inv_hundred.trans (by norm_num)

/-- Point mass function `p_k` of the obstruction distribution on `ℤ`. -/
def obstructionPMF (k : ℤ) : ℝ :=
  (if k = 0 then obstructionV - obstructionR else 0) +
    (if k = 1 ∨ k = -1 then (1 - obstructionV) / 2 else 0) +
    obstructionRemotePMF k

/-- Definitional unfolding of `obstructionPMF`. -/
theorem obstructionPMF_def (k : ℤ) :
    obstructionPMF k =
      (if k = 0 then obstructionV - obstructionR else 0) +
        (if k = 1 ∨ k = -1 then (1 - obstructionV) / 2 else 0) +
        obstructionRemotePMF k := rfl

/-- Central value `p_0 = v - r`. -/
@[simp] theorem obstructionPMF_zero : obstructionPMF 0 = obstructionV - obstructionR := by
  simp [obstructionPMF_def, obstructionRemotePMF_small 0 (Or.inl rfl)]

/-- Value `p_1 = (1 - v) / 2`. -/
@[simp] theorem obstructionPMF_one : obstructionPMF 1 = (1 - obstructionV) / 2 := by
  simp [obstructionPMF_def, obstructionRemotePMF_small 1 (Or.inr (Or.inl rfl))]

/-- Value `p_{-1} = (1 - v) / 2`. -/
theorem obstructionPMF_neg_one : obstructionPMF (-1) = (1 - obstructionV) / 2 := by
  simp [obstructionPMF_def, obstructionRemotePMF_small (-1) (Or.inr (Or.inr rfl))]

/-- Symmetry `p_{-k} = p_k` for all `k : ℤ`. -/
@[simp] theorem obstructionPMF_neg (k : ℤ) : obstructionPMF (-k) = obstructionPMF k := by
  simp only [obstructionPMF_def, obstructionRemotePMF_neg]
  have h0 : (-k = 0 ↔ k = 0) := neg_eq_zero
  have h1 : (-k = 1 ∨ -k = -1 ↔ k = 1 ∨ k = -1) := by omega
  rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]

/-- Nonnegativity `0 ≤ p_k` for all `k : ℤ`. -/
theorem obstructionPMF_nonneg (k : ℤ) : 0 ≤ obstructionPMF k := by
  rw [obstructionPMF_def]
  have h0 : 0 ≤ obstructionV - obstructionR := sub_nonneg.mpr obstructionR_lt_obstructionV.le
  have h1 : 0 ≤ (1 - obstructionV) / 2 :=
    div_nonneg (sub_nonneg.mpr obstructionV_lt_one.le) two_pos.le
  have hr : 0 ≤ obstructionRemotePMF k := obstructionRemotePMF_nonneg k
  split_ifs <;> linarith

/-- Strict positivity `0 < p_0`. -/
theorem obstructionPMF_zero_pos : 0 < obstructionPMF 0 := by
  rw [obstructionPMF_zero]; exact sub_pos.mpr obstructionR_lt_obstructionV

/-- Strict positivity `0 < p_1`. -/
theorem obstructionPMF_one_pos : 0 < obstructionPMF 1 := by
  rw [obstructionPMF_one]; exact div_pos (sub_pos.mpr obstructionV_lt_one) two_pos

/-- Remote point mass coincidence: `obstructionPMF` agrees with `obstructionRemotePMF` on
`remotePoint (j, i)`. -/
theorem obstructionPMF_remotePoint (j : ℕ) (i : Fin 4) :
    obstructionPMF (remotePoint (j, i)) = obstructionRemotePMF (remotePoint (j, i)) := by
  have h1 : obstructionCenter j - 1 ≤ |remotePoint (j, i)| := abs_remotePoint_ge (j, i)
  have h2 := obstructionCenter_sub_one_ge j
  rcases abs_choice (remotePoint (j, i)) with hpos | hneg <;>
    simp [obstructionPMF_def, show remotePoint (j, i) ≠ 0 by omega,
      show ¬ (remotePoint (j, i) = 1 ∨ remotePoint (j, i) = -1) by omega]

private lemma integrable_obstructionMeasure_of_remote {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E}
    (hf_rem : Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖f (k : ℝ)‖)) :
    Summable (fun k : ℤ ↦ obstructionPMF k * ‖f (k : ℝ)‖) := by
  have hc0 : Summable (fun k : ℤ ↦
      (if k = 0 then obstructionV - obstructionR else 0) * ‖f (k : ℝ)‖) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
  have hc1 : Summable (fun k : ℤ ↦
      (if k = 1 ∨ k = -1 then (1 - obstructionV) / 2 else 0) * ‖f (k : ℝ)‖) :=
    summable_of_ne_finset_zero (s := {1, -1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]
  exact ((hc0.add hc1).add hf_rem).congr fun k ↦ by rw [obstructionPMF_def]; ring

/-- Obstruction probability measure `μ = ∑_{k : ℤ} p_k δ_k` on `ℝ`. -/
def obstructionMeasure : Measure ℝ :=
  Measure.sum fun k : ℤ ↦ ENNReal.ofReal (obstructionPMF k) • Measure.dirac (k : ℝ)

/-- Definitional unfolding of `obstructionMeasure`. -/
theorem obstructionMeasure_def :
    obstructionMeasure =
      Measure.sum fun k : ℤ ↦ ENNReal.ofReal (obstructionPMF k) • Measure.dirac (k : ℝ) := rfl

private lemma integrable_obstructionMeasure {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E}
    (hf : Summable (fun k : ℤ ↦ obstructionPMF k * ‖f (k : ℝ)‖)) :
    Integrable f obstructionMeasure := by
  rw [obstructionMeasure_def]
  refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
  simpa only [ENNReal.toReal_ofReal (obstructionPMF_nonneg _)] using hf

/-- Decomposition of the Bochner integral against `obstructionMeasure` into central and remote
series terms. -/
theorem integral_obstructionMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf_rem : Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖f (k : ℝ)‖)) :
    ∫ x : ℝ, f x ∂obstructionMeasure =
      (obstructionV - obstructionR) • f 0 +
        ((1 - obstructionV) / 2) • (f 1 + f (-1)) +
        ∑' k : ℤ, obstructionRemotePMF k • f (k : ℝ) := by
  have hf := integrable_obstructionMeasure_of_remote hf_rem
  rw [obstructionMeasure_def, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top)
    (by simpa only [ENNReal.toReal_ofReal (obstructionPMF_nonneg _)] using hf)]
  simp only [ENNReal.toReal_ofReal (obstructionPMF_nonneg _)]
  have h0 : Summable (fun k : ℤ ↦
      (if k = 0 then obstructionV - obstructionR else 0) • f (k : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
  have h1 : Summable (fun k : ℤ ↦
      (if k = 1 ∨ k = -1 then (1 - obstructionV) / 2 else 0) • f (k : ℝ)) :=
    summable_of_ne_finset_zero (s := {1, -1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]
  have hr : Summable (fun k : ℤ ↦ obstructionRemotePMF k • f (k : ℝ)) :=
    Summable.of_norm (hf_rem.congr fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (obstructionRemotePMF_nonneg k)])
  have h_eq : (fun k : ℤ ↦ obstructionPMF k • f (k : ℝ)) = fun k : ℤ ↦
      (if k = 0 then obstructionV - obstructionR else 0) • f (k : ℝ) +
        (if k = 1 ∨ k = -1 then (1 - obstructionV) / 2 else 0) • f (k : ℝ) +
        obstructionRemotePMF k • f (k : ℝ) := funext fun k ↦ by
    rw [obstructionPMF_def, add_smul, add_smul]
  have ht0 : ∑' k : ℤ, (if k = 0 then obstructionV - obstructionR else 0) • f (k : ℝ) =
      (obstructionV - obstructionR) • f 0 := by rw [tsum_eq_single 0] <;> simp +contextual
  have ht1 : ∑' k : ℤ, (if k = 1 ∨ k = -1 then (1 - obstructionV) / 2 else 0) • f (k : ℝ) =
      ((1 - obstructionV) / 2) • (f 1 + f (-1)) := by
    rw [tsum_eq_sum (s := ({1, -1} : Finset ℤ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]]
    rw [Finset.sum_pair (by decide)]; simp [smul_add]
  rw [h_eq, (h0.add h1).tsum_add hr, h0.tsum_add h1, ht0, ht1]

/-- Total sum `∑' k : ℤ, obstructionPMF k = 1`. -/
theorem tsum_obstructionPMF : ∑' k : ℤ, obstructionPMF k = 1 := by
  have hr : Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖(1 : ℝ)‖) := by
    simpa using summable_obstructionRemotePMF
  have hint := integral_obstructionMeasure (E := ℝ) (f := fun _ : ℝ ↦ (1 : ℝ)) hr
  rw [obstructionMeasure_def, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top)
    (by simpa only [ENNReal.toReal_ofReal (obstructionPMF_nonneg _), norm_one, mul_one] using
      integrable_obstructionMeasure_of_remote (E := ℝ) (f := fun _ : ℝ ↦ (1 : ℝ)) hr)] at hint
  simp only [ENNReal.toReal_ofReal (obstructionPMF_nonneg _), smul_eq_mul, mul_one] at hint
  rw [hint, ← obstructionR_def]; ring

/-- Symmetry of `obstructionMeasure` under negation. -/
theorem obstructionMeasure_neg_map : obstructionMeasure.map Neg.neg = obstructionMeasure := by
  rw [obstructionMeasure_def, Measure.map_sum continuous_neg.aemeasurable]
  have hterm : ∀ k : ℤ,
      (ENNReal.ofReal (obstructionPMF k) • Measure.dirac (k : ℝ)).map Neg.neg =
        ENNReal.ofReal (obstructionPMF (-k)) • Measure.dirac ((-k : ℤ) : ℝ) := fun k ↦ by
    rw [Measure.map_smul _ continuous_neg.aemeasurable,
      Measure.map_dirac' continuous_neg.measurable, ← Int.cast_neg, obstructionPMF_neg]
  refine Measure.ext fun s hs ↦ ?_
  simp only [Measure.sum_apply _ hs, hterm]
  exact (Equiv.neg ℤ).tsum_eq
    (fun k ↦ (ENNReal.ofReal (obstructionPMF k) • Measure.dirac (k : ℝ)) s)

/-- `obstructionMeasure` is a probability measure. -/
theorem isProbabilityMeasure_obstructionMeasure : IsProbabilityMeasure obstructionMeasure := by
  refine ⟨?_⟩
  rw [obstructionMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hs : Summable obstructionPMF := by
    simpa using integrable_obstructionMeasure_of_remote (f := fun _ : ℝ ↦ (1 : ℝ))
      (by simpa using summable_obstructionRemotePMF)
  rw [← ENNReal.ofReal_tsum_of_nonneg obstructionPMF_nonneg hs, tsum_obstructionPMF,
    ENNReal.ofReal_one]

/-- `obstructionMeasure` is a lattice law with shift `0` and span `1`. -/
theorem isLatticeLaw_obstructionMeasure : IsLatticeLaw obstructionMeasure 0 1 := by
  rw [isLatticeLaw_iff]; refine ⟨zero_lt_one, ?_⟩
  let R : Set ℝ := Set.range fun k : ℤ ↦ (0 : ℝ) + (k : ℝ) * 1
  have hR_meas : MeasurableSet R := (Set.countable_range _).measurableSet
  rw [obstructionMeasure_def, Measure.sum_apply _ hR_meas.compl]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  simp [Measure.dirac_apply' _ hR_meas.compl, show (k : ℝ) ∈ R from ⟨k, by simp⟩]

/-- Singleton mass `obstructionMeasure {(k : ℝ)} = ENNReal.ofReal (obstructionPMF k)`. -/
theorem obstructionMeasure_singleton_int (k : ℤ) :
    obstructionMeasure {(k : ℝ)} = ENNReal.ofReal (obstructionPMF k) := by
  rw [obstructionMeasure_def, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single k]
  · simp [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  · intro m hm; simp [Measure.dirac_apply' _ (measurableSet_singleton _),
      Int.cast_injective.ne hm.symm]

/-- `obstructionMeasure` has maximal lattice span `1` (at shift `0`). -/
theorem isMaximalLatticeSpan_obstructionMeasure :
    IsMaximalLatticeSpan obstructionMeasure 0 1 := by
  refine isMaximalLatticeSpan_of_support_consecutive
    isLatticeLaw_obstructionMeasure (k₀ := 0) ?_ ?_
  · rw [show (0 : ℝ) + ((0 : ℤ) : ℝ) * 1 = ((0 : ℤ) : ℝ) by ring,
      obstructionMeasure_singleton_int 0, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact obstructionPMF_zero_pos
  · rw [show (0 : ℝ) + (((0 : ℤ) : ℝ) + 1) * 1 = ((1 : ℤ) : ℝ) by ring,
      obstructionMeasure_singleton_int 1, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact obstructionPMF_one_pos

/-- Zero mean `∫ x, x ∂obstructionMeasure = 0`. -/
theorem integral_id_obstructionMeasure : ∫ x : ℝ, x ∂obstructionMeasure = 0 := by
  have hrem_id : Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖(k : ℝ)‖) := by
    refine summable_remote_sq.1.of_nonneg_of_le
      (fun k ↦ mul_nonneg (obstructionRemotePMF_nonneg k) (norm_nonneg _))
      fun k ↦ mul_le_mul_of_nonneg_left ?_ (obstructionRemotePMF_nonneg k)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (k : ℝ)]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      nlinarith
  rw [integral_obstructionMeasure (f := fun x : ℝ ↦ x) hrem_id]
  have hodd : ∑' k : ℤ, obstructionRemotePMF k * (k : ℝ) = 0 := by
    have hflip := (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ obstructionRemotePMF k * (k : ℝ))
    simp only [Equiv.neg_apply] at hflip
    have hneg2 : ∑' k : ℤ, obstructionRemotePMF (-k) * ((-k : ℤ) : ℝ) =
        - ∑' k : ℤ, obstructionRemotePMF k * (k : ℝ) := by
      rw [← tsum_neg]; exact tsum_congr fun k ↦ by simp [obstructionRemotePMF_neg]
    linarith
  simp only [smul_eq_mul, mul_zero, zero_add, add_neg_cancel]; exact hodd

/-- Unit second moment `∫ x, x^2 ∂obstructionMeasure = 1`. -/
theorem integral_sq_obstructionMeasure : ∫ x : ℝ, x ^ 2 ∂obstructionMeasure = 1 := by
  rw [integral_obstructionMeasure (f := fun x : ℝ ↦ x ^ 2) summable_remote_sq.1]
  have hV : ∑' k : ℤ, obstructionRemotePMF k * (k : ℝ) ^ 2 = obstructionV := by
    rw [obstructionV_def]; exact tsum_congr fun k ↦ mul_comm _ _
  simp only [smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    one_pow, even_two, Even.neg_pow, zero_add]
  rw [hV]; ring

/-- Unit variance `Var[id; obstructionMeasure] = 1`. -/
theorem variance_id_obstructionMeasure : Var[id; obstructionMeasure] = 1 := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) obstructionMeasure :=
    integrable_obstructionMeasure (E := ℝ) (f := fun x : ℝ ↦ x ^ 2)
      (integrable_obstructionMeasure_of_remote (E := ℝ) (f := fun x : ℝ ↦ x ^ 2)
        summable_remote_sq.1)
  have hmem : MemLp id 2 obstructionMeasure :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr
      (by simpa only [id_eq] using hint_sq)
  rw [variance_eq_sub hmem]; simp_rw [Pi.pow_apply, id_eq]
  rw [integral_sq_obstructionMeasure, integral_id_obstructionMeasure, sq, mul_zero, sub_zero]

/-! ### 2. Peak Profile and MGF Setup (`ssec:the strict Laplace inequality`) -/

/-- Auxiliary peak profile `g(t) = exp(-(t^2 / 2)) * cosh t`. -/
def obstructionPeakG (t : ℝ) : ℝ := Real.exp (-(t ^ 2 / 2)) * Real.cosh t

/-- Definitional unfolding of `obstructionPeakG`. -/
theorem obstructionPeakG_def (t : ℝ) :
    obstructionPeakG t = Real.exp (-(t ^ 2 / 2)) * Real.cosh t := rfl

/-- Value at zero `obstructionPeakG 0 = 1`. -/
@[simp] theorem obstructionPeakG_zero : obstructionPeakG 0 = 1 := by simp [obstructionPeakG_def]
/-- Even symmetry `obstructionPeakG (-t) = obstructionPeakG t`. -/
@[simp] theorem obstructionPeakG_neg (t : ℝ) : obstructionPeakG (-t) = obstructionPeakG t := by
  simp [obstructionPeakG_def]

/-- Strict positivity `0 < obstructionPeakG t`. -/
theorem obstructionPeakG_pos (t : ℝ) : 0 < obstructionPeakG t :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos t)

/-- Pointwise lower bound `exp(-(t^2 / 2)) ≤ obstructionPeakG t`. -/
theorem exp_neg_half_sq_le_obstructionPeakG (t : ℝ) :
    Real.exp (-(t ^ 2 / 2)) ≤ obstructionPeakG t :=
  le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh t)

/-- Continuity of `obstructionPeakG`. -/
theorem continuous_obstructionPeakG : Continuous obstructionPeakG := by
  rw [funext obstructionPeakG_def]; fun_prop

/-- First derivative profile `g'(u) = exp(-(u^2 / 2)) * (sinh u - u * cosh u)`. -/
def peakGDeriv1 (u : ℝ) : ℝ :=
  Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)

/-- Definitional unfolding of `peakGDeriv1`. -/
theorem peakGDeriv1_def (u : ℝ) :
    peakGDeriv1 u = Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u) := rfl

/-- Value at zero `peakGDeriv1 0 = 0`. -/
@[simp] theorem peakGDeriv1_zero : peakGDeriv1 0 = 0 := by simp [peakGDeriv1_def]
/-- Continuity of `peakGDeriv1`. -/
theorem continuous_peakGDeriv1 : Continuous peakGDeriv1 := by
  rw [funext peakGDeriv1_def]; fun_prop

/-- Second derivative profile `g''(u) = exp(-(u^2 / 2)) * (u^2 * cosh u - 2 * u * sinh u)`. -/
def peakGDeriv2 (u : ℝ) : ℝ :=
  Real.exp (-(u ^ 2 / 2)) * (u ^ 2 * Real.cosh u - 2 * u * Real.sinh u)

/-- Definitional unfolding of `peakGDeriv2`. -/
theorem peakGDeriv2_def (u : ℝ) :
    peakGDeriv2 u =
      Real.exp (-(u ^ 2 / 2)) * (u ^ 2 * Real.cosh u - 2 * u * Real.sinh u) := rfl

/-- Value at zero `peakGDeriv2 0 = 0`. -/
@[simp] theorem peakGDeriv2_zero : peakGDeriv2 0 = 0 := by simp [peakGDeriv2_def]
/-- Continuity of `peakGDeriv2`. -/
theorem continuous_peakGDeriv2 : Continuous peakGDeriv2 := by
  rw [funext peakGDeriv2_def]; fun_prop

private lemma hasDerivAt_neg_half_sq_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-t) t := by
    convert (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).neg) using 1; ring
  exact hpoly.exp

/-- Exact derivative `HasDerivAt obstructionPeakG (peakGDeriv1 t) t`. -/
theorem hasDerivAt_obstructionPeakG (t : ℝ) :
    HasDerivAt obstructionPeakG (peakGDeriv1 t) t := by
  convert (hasDerivAt_neg_half_sq_exp t).mul (Real.hasDerivAt_cosh t) using 1
  · ext s; simp [obstructionPeakG_def]
  · simp [peakGDeriv1_def]; ring

/-- Exact second derivative `HasDerivAt peakGDeriv1 (peakGDeriv2 t) t`. -/
theorem hasDerivAt_peakGDeriv1 (t : ℝ) : HasDerivAt peakGDeriv1 (peakGDeriv2 t) t := by
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s * Real.cosh s) (-t * Real.sinh t) t := by
    convert (Real.hasDerivAt_sinh t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t))
      using 1
    · ext s; simp
    · simp
  convert (hasDerivAt_neg_half_sq_exp t).mul hd2 using 1
  · ext s; simp [peakGDeriv1_def]
  · simp [peakGDeriv2_def]; ring

/-- `obstructionPeakG` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_obstructionPeakG : StrictAntiOn obstructionPeakG (Set.Ici 0) := by
  let h : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := fun t ↦ by
    convert ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
      using 1
    · ext s; simp [h]
    · simp
  have hh_pos : ∀ t > 0, 0 < h t := fun t ht ↦ by
    have hm : StrictMonoOn h (Set.Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by fun_prop) fun x hx ↦ by
        have hx' : 0 < x := by rwa [interior_Ici] at hx
        rw [(hh_deriv x).deriv]
        exact mul_pos hx' (Real.sinh_pos_iff.mpr hx')
    simpa [h] using hm Set.self_mem_Ici (Set.mem_Ici.mpr ht.le) ht
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    continuous_obstructionPeakG.continuousOn fun x hx ↦ ?_
  have hx' : 0 < x := by rwa [interior_Ici] at hx
  rw [(hasDerivAt_obstructionPeakG x).deriv, peakGDeriv1_def]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [hh_pos x hx'])

/-- Pointwise bound `Real.cosh t ≤ Real.exp |t|`. -/
theorem cosh_le_exp_abs (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]

/-- Pointwise bound `|Real.sinh t| ≤ Real.exp |t|`. -/
theorem abs_sinh_le_exp_abs (t : ℝ) : |Real.sinh t| ≤ Real.exp |t| := by
  rw [Real.sinh_eq, abs_div, abs_two]
  have h1 : |Real.exp t - Real.exp (-t)| ≤ Real.exp t + Real.exp (-t) :=
    (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)])
  linarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]

/-- Global quadratic-tail bound `obstructionPeakG u ≤ exp(-(u^2 / 4) + 1)`. -/
theorem obstructionPeakG_le_exp_quarter_add_one (u : ℝ) :
    obstructionPeakG u ≤ Real.exp (-(u ^ 2 / 4) + 1) := by
  rw [obstructionPeakG_def]
  have hexp : Real.exp (-(u ^ 2 / 2)) * Real.exp |u| ≤ Real.exp (-(u ^ 2 / 4) + 1) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (|u| / 2 - 1) ^ 2 := sq_nonneg _; rw [← sq_abs u]; linarith
  exact (mul_le_mul_of_nonneg_left (cosh_le_exp_abs u) (Real.exp_pos _).le).trans hexp

/-- Summability and block-sum formula for `obstructionRemotePMF k * exp (t * k)`. -/
theorem summable_remote_exp_mul (t : ℝ) :
    Summable (fun k : ℤ ↦ obstructionRemotePMF k * ‖Real.exp (t * (k : ℝ))‖) ∧
      Summable (fun k : ℤ ↦ obstructionRemotePMF k * Real.exp (t * (k : ℝ))) ∧
      ∑' k : ℤ, obstructionRemotePMF k * Real.exp (t * (k : ℝ)) =
        ∑' j : ℕ, remoteBlockSum j (fun k ↦ Real.exp (t * (k : ℝ))) := by
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2) * Real.exp (1 / 2 + t ^ 2) * (Real.exp (-90)) ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-90 : ℝ) < 0))).mul_left _
  refine summable_remote_of_bound hgeom fun j i ↦ ?_
  set x : ℝ := (remotePoint (j, i) : ℝ)
  rw [obstructionRemotePMF_remotePoint, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h81 : 81 + 360 * (j : ℝ) ≤ x ^ 2 := abs_remotePoint_sq_ge j i
  have hmul_le : -(x ^ 2 / 2) + t * x ≤ -(x ^ 2 / 4) + t ^ 2 := by
    have hsq : 0 ≤ (|x| / 2 - |t|) ^ 2 := sq_nonneg _
    have hsq2 : t * x ≤ |t| * |x| := by simpa [abs_mul] using le_abs_self (t * x)
    rw [← sq_abs x, ← sq_abs t] at *; nlinarith
  have hω : obstructionOmega j / 2 ≤ 1 / 2 :=
    div_le_div_of_nonneg_right (obstructionOmega_lt_one j).le two_pos.le
  calc (obstructionOmega j / 2 * Real.exp ((-x ^ 2 + 1) / 2)) * Real.exp (t * x)
      = (obstructionOmega j / 2) * Real.exp (1 / 2 - x ^ 2 / 2 + t * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (1 / 2) * Real.exp (1 / 2 - x ^ 2 / 4 + t ^ 2) :=
          mul_le_mul hω (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
    _ ≤ (1 / 2) * Real.exp (1 / 2 - (81 + 360 * (j : ℝ)) / 4 + t ^ 2) := by gcongr
    _ ≤ (1 / 2) * Real.exp (1 / 2 + t ^ 2) * (Real.exp (-90)) ^ j := by
          rw [← Real.exp_nat_mul, mul_assoc (1 / 2 : ℝ), ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- `x ↦ exp (t * x)` is integrable against `obstructionMeasure` for all `t : ℝ`. -/
theorem integrable_exp_mul_obstructionMeasure (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) obstructionMeasure :=
  integrable_obstructionMeasure (E := ℝ) (f := fun x : ℝ ↦ Real.exp (t * x))
    (integrable_obstructionMeasure_of_remote (E := ℝ) (f := fun x : ℝ ↦ Real.exp (t * x))
      (summable_remote_exp_mul t).1)

/-- Block decomposition of `mgf id obstructionMeasure t`. -/
theorem mgf_obstructionMeasure_eq (t : ℝ) :
    mgf id obstructionMeasure t =
      (obstructionV - obstructionR) + (1 - obstructionV) * Real.cosh t +
        ∑' j : ℕ, remoteBlockSum j (fun k ↦ Real.exp (t * (k : ℝ))) := by
  simp only [mgf, id_eq]
  rw [integral_obstructionMeasure (E := ℝ) (f := fun x : ℝ ↦ Real.exp (t * x))
    (summable_remote_exp_mul t).1]
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one, mul_neg]
  rw [(summable_remote_exp_mul t).2.2, Real.cosh_eq]; ring

/-- Symmetry of the moment generating function `mgf id obstructionMeasure (-t) = ...`. -/
theorem mgf_obstructionMeasure_neg (t : ℝ) :
    mgf id obstructionMeasure (-t) = mgf id obstructionMeasure t := by
  rw [mgf, mgf]; nth_rw 1 [← obstructionMeasure_neg_map]
  rw [integral_map continuous_neg.aemeasurable
    (by fun_prop : Continuous (fun x : ℝ ↦ Real.exp ((-t) * id x))).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [id_eq, neg_mul, mul_neg, neg_neg])

/-- Normalized Laplace transform `ψ(t) = exp(-(t^2 / 2)) * mgf id obstructionMeasure t`. -/
def obstructionPsi (t : ℝ) : ℝ := Real.exp (-(t ^ 2 / 2)) * mgf id obstructionMeasure t

/-- Definitional unfolding of `obstructionPsi`. -/
theorem obstructionPsi_def (t : ℝ) :
    obstructionPsi t = Real.exp (-(t ^ 2 / 2)) * mgf id obstructionMeasure t := rfl

/-- Even symmetry `obstructionPsi (-t) = obstructionPsi t`. -/
theorem obstructionPsi_neg (t : ℝ) : obstructionPsi (-t) = obstructionPsi t := by
  simp [obstructionPsi_def, mgf_obstructionMeasure_neg]

/-- Strict positivity `0 < obstructionPsi t`. -/
theorem obstructionPsi_pos (t : ℝ) : 0 < obstructionPsi t := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  exact mul_pos (Real.exp_pos _) (mgf_pos (integrable_exp_mul_obstructionMeasure t))

private lemma exp_neg_half_sq_mul_remoteBlockSum (t : ℝ) (j : ℕ) :
    Real.exp (-(t ^ 2 / 2)) * remoteBlockSum j (fun k ↦ Real.exp (t * (k : ℝ))) =
      obstructionOmega j * (obstructionPeakG (t - obstructionCenter j) +
        obstructionPeakG (t + obstructionCenter j)) := by
  set b : ℝ := (obstructionCenter j : ℝ)
  have hpair : ∀ s : ℝ, Real.exp (-(s ^ 2 / 2)) *
      (Real.exp ((-(b - 1) ^ 2 + 1) / 2) * Real.exp (s * (b - 1)) +
        Real.exp ((-(b + 1) ^ 2 + 1) / 2) * Real.exp (s * (b + 1))) =
      2 * obstructionPeakG (s - b) := fun s ↦ by
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, obstructionPeakG_def, Real.cosh_eq]
    have e1 : -(s ^ 2 / 2) + (-(b - 1) ^ 2 + 1) / 2 + s * (b - 1) =
        -((s - b) ^ 2 / 2) - (s - b) := by ring
    have e2 : -(s ^ 2 / 2) + (-(b + 1) ^ 2 + 1) / 2 + s * (b + 1) =
        -((s - b) ^ 2 / 2) + (s - b) := by ring
    rw [e1, e2, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
  have hp := hpair t; have hn := hpair (-t); rw [neg_sq] at hn
  have hgn : obstructionPeakG (-t - b) = obstructionPeakG (t + b) := by
    rw [← obstructionPeakG_neg]; congr 1; ring
  have hsplit : ∀ A B x₁ x₂ y₁ y₂ : ℝ, Real.exp (-(t ^ 2 / 2)) * (A * (x₁ + x₂) + B * (y₁ + y₂)) =
      Real.exp (-(t ^ 2 / 2)) * (A * x₁ + B * y₁) +
        Real.exp (-(t ^ 2 / 2)) * (A * x₂ + B * y₂) := fun _ _ _ _ _ _ ↦ by ring
  rw [remoteBlockSum_def]
  simp only [smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg]
  rw [mul_left_comm (Real.exp (-(t ^ 2 / 2))) (obstructionOmega j / 2), hsplit,
    show t * -(b - 1) = (-t) * (b - 1) by ring, show t * -(b + 1) = (-t) * (b + 1) by ring,
    hp, hn, hgn]
  ring

/-- Peak decomposition identity for `exp(-(t^2 / 2)) * mgf id obstructionMeasure t`. -/
theorem exp_neg_half_sq_mul_mgf_obstructionMeasure_eq (t : ℝ) :
    Real.exp (-(t ^ 2 / 2)) * mgf id obstructionMeasure t =
      (1 - obstructionV) * obstructionPeakG t +
        (obstructionV - obstructionR) * Real.exp (-(t ^ 2 / 2)) +
        ∑' j : ℕ, obstructionOmega j *
          (obstructionPeakG (t - obstructionCenter j) +
            obstructionPeakG (t + obstructionCenter j)) := by
  rw [mgf_obstructionMeasure_eq, mul_add, mul_add, ← tsum_mul_left]
  simp_rw [exp_neg_half_sq_mul_remoteBlockSum]; rw [obstructionPeakG_def]; ring

end Papers.arxiv_2608_16144

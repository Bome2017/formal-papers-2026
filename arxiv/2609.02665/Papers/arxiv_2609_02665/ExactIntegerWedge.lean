module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02665.Defs
public import Papers.arxiv_2609_02665.ExactWedgeCoeffs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exact Inner Harmonic Polynomials and Crossovers for `α = π / n`

Formalization of Sections 2.3–2.4 of Grebenkov's study of survival in a partially reactive
planar wedge of opening angle `α`. Re-exports `Papers.arxiv_2609_02665.ExactWedgeCoeffs` and
establishes the harmonicity, polar Laplacian, Robin boundary verification, degree-`≤ n` polynomial
uniqueness, uniform far-field matching, explicit `n = 1, 2, 3` formulas, apex regularization, and
absorbing and Robin-corner crossovers for `u_n(ρ, φ)`.

## Main declarations

- `Papers.arxiv_2609_02665.exactInnerHarmonicComplex_eq_poly`,
  `Papers.arxiv_2609_02665.exactInnerHarmonicComplex_harmonicAt`,
  `Papers.arxiv_2609_02665.exactInnerHarmonicComplex_harmonicOnNhd`,
  `Papers.arxiv_2609_02665.exactInnerPoly_polarLaplacian`,
  `Papers.arxiv_2609_02665.exactInnerPoly_robinUpper`,
  `Papers.arxiv_2609_02665.eq_wedgeCoeff_of_cosinePoly_robinUpper`,
  `Papers.arxiv_2609_02665.exactInnerPoly_isInnerRobinSolution`,
  `Papers.arxiv_2609_02665.exactInnerPoly_uniform_farField`,
  `Papers.arxiv_2609_02665.tendsto_exactInnerPoly_div_rpow`:
  Harmonicity, inner Robin verification, degree-`≤ n` polynomial uniqueness, and uniform far-field
  matching `b_n = 1 / n!` for `u_n(ρ, φ)`.
- `Papers.arxiv_2609_02665.exactInnerPoly_one`,
  `Papers.arxiv_2609_02665.exactInnerPoly_two`,
  `Papers.arxiv_2609_02665.exactInnerPoly_three`,
  `Papers.arxiv_2609_02665.exactWedgePrefactor_one_apex`,
  `Papers.arxiv_2609_02665.exactWedgePrefactor_two_apex`,
  `Papers.arxiv_2609_02665.exactWedgePrefactor_three_apex`,
  `Papers.arxiv_2609_02665.tendsto_crossover_to_absorbing_general`,
  `Papers.arxiv_2609_02665.tendsto_crossover_to_absorbing`,
  `Papers.arxiv_2609_02665.tendsto_exactWedgePrefactor_robin_corner`,
  `Papers.arxiv_2609_02665.tendsto_exactWedgePrefactor_sub_apex_div`:
  Explicit half-plane (`n = 1`), quadrant (`n = 2`), and equilateral (`n = 3`) polynomials and
  both absorbing (`q r ≫ 1`) and Robin-corner (`q r ≪ 1`) crossovers.

## Source correspondence

- `wedge_v6.tex`, Sections 2.3–2.4 (lines 265–377) and Section 3
  apex regularization remark (lines 650–656).
-/

public section

namespace Papers.arxiv_2609_02665

open Complex Real Finset Filter Asymptotics
open scoped Topology Papers.arxiv_2609_02665

private lemma gamma_one_half_eq_sqrt_pi : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := by
  have h := absorbingAmplitude_one
  rw [absorbingAmplitude_def] at h
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  have h2 : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by norm_num
  have h3 : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, h2, h3, Real.rpow_one, Real.Gamma_add_one (by norm_num),
    Real.Gamma_nat_eq_factorial 1] at h
  simp only [Nat.factorial_one, Nat.cast_one, mul_one] at h
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_nonneg
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h' : Real.Gamma (1 / 2) / Real.pi = 1 / Real.sqrt Real.pi := by
    convert h using 1
    ring
  calc
    Real.Gamma (1 / 2) = Real.Gamma (1 / 2) / Real.pi * Real.pi := by field_simp
    _ = (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by rw [h', hsq]
    _ = Real.sqrt Real.pi := by field_simp

/-! ### 3. Exact Inner Harmonic Polynomial and Boundary Value Problem -/

/-- Polar evaluation of `exactInnerHarmonicComplex n` coincides with `exactInnerPoly n`. -/
theorem exactInnerHarmonicComplex_eq_poly (n : ℕ) (ρ φ : ℝ) :
    exactInnerHarmonicComplex n (polarPoint ρ φ) = exactInnerPoly n ρ φ := by
  rw [exactInnerHarmonicComplex_def, exactInnerPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow : (polarPoint ρ φ) ^ m = polarPoint (ρ ^ m) ((m : ℝ) * φ) := by
    rw [polarPoint_def, polarPoint_def, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [hpow, polarPoint_re, mul_assoc]

/-- `exactInnerHarmonicComplex n` is the real part of a complex polynomial and hence harmonic
everywhere on `ℂ`. -/
theorem exactInnerHarmonicComplex_harmonicAt (n : ℕ) (z : ℂ) :
    InnerProductSpace.HarmonicAt (exactInnerHarmonicComplex n) z := by
  let P : ℂ → ℂ := fun w ↦ ∑ m ∈ range (n + 1), (wedgeCoeff n m : ℂ) * w ^ m
  have hP_eq : (fun w ↦ (P w).re) = exactInnerHarmonicComplex n := by
    ext w
    rw [exactInnerHarmonicComplex_def]
    simp [P]
  have hP_ana : AnalyticAt ℂ P z := by
    refine Finset.analyticAt_fun_sum (range (n + 1)) fun m _ ↦ ?_
    exact analyticAt_const.mul (analyticAt_id.pow m)
  rw [← hP_eq]
  exact hP_ana.harmonicAt_re

/-- `exactInnerHarmonicComplex n` is harmonic on a neighborhood of every point of
`planarWedge α`. -/
theorem exactInnerHarmonicComplex_harmonicOnNhd (n : ℕ) (α : ℝ) :
    InnerProductSpace.HarmonicOnNhd (exactInnerHarmonicComplex n) (planarWedge α) :=
  fun z _ ↦ exactInnerHarmonicComplex_harmonicAt n z

private theorem hasDerivAt_cosinePoly_ang (n : ℕ) (d : ℕ → ℝ) (ρ φ : ℝ) :
    HasDerivAt (fun ψ ↦ ∑ m ∈ range (n + 1), d m * ρ ^ m * Real.cos ((m : ℝ) * ψ))
      (∑ m ∈ range (n + 1), d m * ρ ^ m * (-((m : ℝ) * Real.sin ((m : ℝ) * φ)))) φ := by
  have hfn :
      (fun ψ ↦ ∑ m ∈ range (n + 1), d m * ρ ^ m * Real.cos ((m : ℝ) * ψ)) =
        fun ψ ↦ ∑ m ∈ range (n + 1), (d m * ρ ^ m) * Real.cos ((m : ℝ) * ψ) := by
    ext ψ
    rfl
  rw [hfn]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hlin : HasDerivAt (fun ψ ↦ (m : ℝ) * ψ) (m : ℝ) φ := by
    simpa using (hasDerivAt_id φ).const_mul (m : ℝ)
  exact (hlin.cos.const_mul (d m * ρ ^ m)).congr_deriv (by ring)

private theorem hasDerivAt_exactInnerPoly_rad (n : ℕ) (ρ φ : ℝ) :
    HasDerivAt (fun r ↦ exactInnerPoly n r φ)
      (∑ m ∈ range (n + 1),
        wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * ((m : ℝ) * ρ ^ (m - 1))) ρ := by
  have hfn :
      (fun r ↦ exactInnerPoly n r φ) =
        fun r ↦ ∑ m ∈ range (n + 1), (wedgeCoeff n m * Real.cos ((m : ℝ) * φ)) * r ^ m := by
    ext r
    rw [exactInnerPoly_def]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfn]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  exact (hasDerivAt_pow m ρ).const_mul (wedgeCoeff n m * Real.cos ((m : ℝ) * φ))

private theorem deriv_exactInnerPoly_rad (n : ℕ) (ρ φ : ℝ) :
    deriv (fun r ↦ exactInnerPoly n r φ) ρ =
      ∑ m ∈ range (n + 1),
        wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * ((m : ℝ) * ρ ^ (m - 1)) :=
  (hasDerivAt_exactInnerPoly_rad n ρ φ).deriv

private theorem hasDerivAt_exactInnerPoly_rad2 (n : ℕ) (ρ φ : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ exactInnerPoly n s φ) r)
      (∑ m ∈ range (n + 1),
        wedgeCoeff n m * Real.cos ((m : ℝ) * φ) *
          ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * ρ ^ (m - 2)))) ρ := by
  have hfn :
      (fun r ↦ deriv (fun s ↦ exactInnerPoly n s φ) r) =
        fun r ↦ ∑ m ∈ range (n + 1),
          (wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (m : ℝ)) * r ^ (m - 1) := by
    ext r
    rw [deriv_exactInnerPoly_rad]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfn]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hsub : m - 1 - 1 = m - 2 := by omega
  have hd :=
    (hasDerivAt_pow (m - 1) ρ).const_mul (wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (m : ℝ))
  refine hd.congr_deriv ?_
  rw [hsub]
  ring

private theorem hasDerivAt_exactInnerPoly_ang (n : ℕ) (ρ φ : ℝ) :
    HasDerivAt (fun ψ ↦ exactInnerPoly n ρ ψ)
      (∑ m ∈ range (n + 1),
        wedgeCoeff n m * ρ ^ m * (-((m : ℝ) * Real.sin ((m : ℝ) * φ)))) φ := by
  have hfn :
      (fun ψ ↦ exactInnerPoly n ρ ψ) =
        fun ψ ↦ ∑ m ∈ range (n + 1), wedgeCoeff n m * ρ ^ m * Real.cos ((m : ℝ) * ψ) := by
    ext ψ
    rw [exactInnerPoly_def]
  rw [hfn]
  exact hasDerivAt_cosinePoly_ang n (wedgeCoeff n) ρ φ

private theorem deriv_exactInnerPoly_ang (n : ℕ) (ρ φ : ℝ) :
    deriv (fun ψ ↦ exactInnerPoly n ρ ψ) φ =
      ∑ m ∈ range (n + 1),
        wedgeCoeff n m * ρ ^ m * (-((m : ℝ) * Real.sin ((m : ℝ) * φ))) :=
  (hasDerivAt_exactInnerPoly_ang n ρ φ).deriv

private theorem hasDerivAt_exactInnerPoly_ang2 (n : ℕ) (ρ φ : ℝ) :
    HasDerivAt (fun ψ ↦ deriv (fun θ ↦ exactInnerPoly n ρ θ) ψ)
      (∑ m ∈ range (n + 1),
        wedgeCoeff n m * ρ ^ m * (-((m : ℝ) ^ 2 * Real.cos ((m : ℝ) * φ)))) φ := by
  have hfn :
      (fun ψ ↦ deriv (fun θ ↦ exactInnerPoly n ρ θ) ψ) =
        fun ψ ↦ ∑ m ∈ range (n + 1),
          (-(wedgeCoeff n m * ρ ^ m * (m : ℝ))) * Real.sin ((m : ℝ) * ψ) := by
    ext ψ
    rw [deriv_exactInnerPoly_ang]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfn]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hlin : HasDerivAt (fun ψ ↦ (m : ℝ) * ψ) (m : ℝ) φ := by
    simpa using (hasDerivAt_id φ).const_mul (m : ℝ)
  exact (hlin.sin.const_mul (-(wedgeCoeff n m * ρ ^ m * (m : ℝ)))).congr_deriv (by ring)

/-- The polynomial `exactInnerPoly n` satisfies `Δ u_n = 0` in polar coordinates for `ρ > 0`. -/
theorem exactInnerPoly_polarLaplacian (n : ℕ) {ρ φ : ℝ} (hρ : 0 < ρ) :
    polarLaplacian (exactInnerPoly n) ρ φ = 0 := by
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  rw [polarLaplacian_def, (hasDerivAt_exactInnerPoly_rad2 n ρ φ).deriv,
    deriv_exactInnerPoly_rad, (hasDerivAt_exactInnerPoly_ang2 n ρ φ).deriv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rcases m with _ | _ | k
  · simp
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_pow, one_mul, zero_add]
    field_simp
    ring
  · have hpow1 : ρ ^ (k + 2 - 1) = ρ ^ k * ρ := by
      have : k + 2 - 1 = k + 1 := by omega
      rw [this, pow_succ]
    have hpow2 : ρ ^ (k + 2) = ρ ^ k * ρ ^ 2 := by
      rw [pow_add]
    have hsub : k + 2 - 2 = k := by omega
    rw [hsub, hpow1, hpow2]
    push_cast
    field_simp
    ring

private lemma innerRobinUpper_cosinePoly_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    innerRobinUpper (fun r ψ ↦ ∑ m ∈ range (n + 1), d m * r ^ m * Real.cos ((m : ℝ) * ψ))
        (Real.pi / (n : ℝ)) ρ =
      ∑ m ∈ range n,
        (-((m + 1 : ℝ) * d (m + 1) * Real.sin ((m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)))) +
          d m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) * ρ ^ m := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  rw [innerRobinUpper_def, (hasDerivAt_cosinePoly_ang n d ρ (Real.pi / (n : ℝ) / 2)).deriv,
    Finset.sum_range_succ', Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have htop :
      d n * ρ ^ n * Real.cos ((n : ℝ) * (Real.pi / (n : ℝ) / 2)) = 0 := by
    have harg : (n : ℝ) * (Real.pi / (n : ℝ) / 2) = Real.pi / 2 := by field_simp
    rw [harg, Real.cos_pi_div_two]
    ring
  rw [htop, add_zero]
  simp only [Nat.cast_zero, zero_mul, Real.sin_zero, neg_zero, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have harg1 :
      ((m + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ) / 2) =
        (m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) := by
    push_cast
    field_simp
  have harg2 :
      (m : ℝ) * (Real.pi / (n : ℝ) / 2) = (m : ℝ) * Real.pi / (2 * (n : ℝ)) := by
    field_simp
  rw [harg1, harg2, pow_succ]
  push_cast
  field_simp

/-- Upper-ray inner Robin boundary condition `(1 / ρ) ∂_φ u_n(ρ, α / 2) + u_n(ρ, α / 2) = 0`
for `α = π / n` and `ρ > 0`. -/
theorem exactInnerPoly_robinUpper {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    innerRobinUpper (exactInnerPoly n) (Real.pi / (n : ℝ)) ρ = 0 := by
  have hfn :
      exactInnerPoly n = fun r ψ ↦
        ∑ m ∈ range (n + 1), wedgeCoeff n m * r ^ m * Real.cos ((m : ℝ) * ψ) := by
    ext r ψ
    rw [exactInnerPoly_def]
  rw [hfn, innerRobinUpper_cosinePoly_eq hn (wedgeCoeff n) hρ]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [wedgeCoeff_recurrence hn m, zero_mul]

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert b t hb ih =>
    have h1 : Continuous (f b) := hf b (Finset.mem_insert_self b t)
    have h2 : Continuous (fun x : ℝ ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun x : ℝ ↦ ∑ i ∈ insert b t, f i x) =
        fun x : ℝ ↦ f b x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert hb
    rw [hfn]
    exact h1.add h2

/-- Uniqueness of the degree-`≤ n` inner harmonic polynomial: if
`P(ρ, φ) = ∑_{m=0}^n d_m ρ^m cos(m φ)` satisfies `P(0, 0) = 1` and the upper Robin condition
`innerRobinUpper P (π / n) ρ = 0` for all `ρ > 0`, then `d m = wedgeCoeff n m` for every
`0 ≤ m ≤ n`. -/
theorem eq_wedgeCoeff_of_cosinePoly_robinUpper {n : ℕ} (hn : 1 ≤ n) {d : ℕ → ℝ}
    (h0 : (∑ m ∈ range (n + 1), d m * (0 : ℝ) ^ m * Real.cos ((m : ℝ) * 0)) = 1)
    (hrobin : ∀ ρ : ℝ, 0 < ρ →
      innerRobinUpper (fun r ψ ↦ ∑ m ∈ range (n + 1), d m * r ^ m * Real.cos ((m : ℝ) * ψ))
        (Real.pi / (n : ℝ)) ρ = 0) :
    ∀ m ≤ n, d m = wedgeCoeff n m := by
  let a : ℕ → ℝ := fun m ↦
    -((m + 1 : ℝ) * d (m + 1) * Real.sin ((m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)))) +
      d m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ)))
  have hpoly_zero : ∀ ρ : ℝ, 0 < ρ → ∑ m ∈ range n, a m * ρ ^ m = 0 := by
    intro ρ hρ
    have h := hrobin ρ hρ
    rwa [innerRobinUpper_cosinePoly_eq hn d hρ] at h
  have ha_zero : ∀ k ≤ n, ∀ m < k, a m = 0 := by
    intro k hk
    induction k with
    | zero =>
      intro m hm
      omega
    | succ j ih =>
      have hj_le : j ≤ n := le_of_lt hk
      have hprev : ∀ m < j, a m = 0 := ih hj_le
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmj
      · exact hprev m hlt
      · rw [hmj]
        have hlim_zero :
            Filter.Tendsto (fun ρ : ℝ ↦ (∑ i ∈ range n, a i * ρ ^ i) / ρ ^ j)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ρ hρ
          rw [hpoly_zero ρ hρ, zero_div]
        have hlim_aj : Filter.Tendsto (fun ρ : ℝ ↦ (∑ i ∈ range n, a i * ρ ^ i) / ρ ^ j)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (a j)) := by
          have hcont : Continuous fun ρ : ℝ ↦
              ∑ i ∈ Ico (j + 1) n, a i * ρ ^ (i - j) := by
            refine continuous_finset_sum_real (Ico (j + 1) n) fun i _ ↦ ?_
            exact continuous_const.mul (continuous_pow (i - j))
          have h0_tail : ∑ i ∈ Ico (j + 1) n, a i * (0 : ℝ) ^ (i - j) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
            rw [zero_pow (by omega : i - j ≠ 0), mul_zero]
          have htail : Filter.Tendsto
              (fun ρ : ℝ ↦ a j + ∑ i ∈ Ico (j + 1) n, a i * ρ ^ (i - j))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (a j)) := by
            have hc := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            rw [h0_tail] at hc
            simpa using hc.const_add (a j)
          refine htail.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ρ hρ
          have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
          have hsplit : range n = range (j + 1) ∪ Ico (j + 1) n := by
            ext i
            simp only [mem_range, mem_union, mem_Ico]
            omega
          have hdisj : Disjoint (range (j + 1)) (Ico (j + 1) n) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have h1 := Finset.mem_range.mp hi1
            have h2 := (Finset.mem_Ico.mp hi2).1
            omega
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ, add_div, add_div]
          have hlow : ∑ i ∈ range j, a i * ρ ^ i = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [hprev i (Finset.mem_range.mp hi), zero_mul]
          rw [hlow, zero_div, zero_add, mul_div_cancel_right₀ _ (pow_ne_zero j hρ_ne),
            Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : j ≤ i := le_of_lt (Finset.mem_Ico.mp hi).1
          have hpow_eq : ρ ^ i = ρ ^ (i - j) * ρ ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hij]
          rw [hpow_eq, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero j hρ_ne)]
        exact tendsto_nhds_unique hlim_aj hlim_zero
  have hd0 : d 0 = 1 := by
    rw [Finset.sum_range_succ'] at h0
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
      zero_add, pow_zero, Nat.cast_zero, Real.cos_zero, mul_one] at h0
    exact h0
  exact eq_wedgeCoeff_of_recurrence hn hd0 (ha_zero n le_rfl)

/-- Symmetry of `u_n(ρ, φ)` across the wedge bisector `φ = 0`. -/
theorem exactInnerPoly_symm (n : ℕ) (ρ φ : ℝ) :
    exactInnerPoly n ρ (-φ) = exactInnerPoly n ρ φ := by
  rw [exactInnerPoly_def, exactInnerPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcos : Real.cos ((m : ℝ) * -φ) = Real.cos ((m : ℝ) * φ) := by
    rw [mul_neg, Real.cos_neg]
  rw [hcos]

/-- Lower-ray inner Robin boundary condition `-(1 / ρ) ∂_φ u_n(ρ, -α / 2) + u_n(ρ, -α / 2) = 0`
for `α = π / n` and `ρ > 0`. -/
theorem exactInnerPoly_robinLower {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    innerRobinLower (exactInnerPoly n) (Real.pi / (n : ℝ)) ρ = 0 := by
  have hsymm_fn :
      (fun ψ ↦ exactInnerPoly n ρ (-ψ)) = fun ψ ↦ exactInnerPoly n ρ ψ :=
    funext (exactInnerPoly_symm n ρ)
  have hderiv_neg :
      deriv (fun ψ ↦ exactInnerPoly n ρ ψ) (-(Real.pi / (n : ℝ) / 2)) =
        -deriv (fun ψ ↦ exactInnerPoly n ρ ψ) (Real.pi / (n : ℝ) / 2) := by
    have hd : DifferentiableAt ℝ (fun ψ ↦ exactInnerPoly n ρ ψ) (-(Real.pi / (n : ℝ) / 2)) :=
      (hasDerivAt_exactInnerPoly_ang n ρ (-(Real.pi / (n : ℝ) / 2))).differentiableAt
    have hcomp :
        HasDerivAt (fun ψ ↦ exactInnerPoly n ρ (-ψ))
          (deriv (fun ψ ↦ exactInnerPoly n ρ ψ) (-(Real.pi / (n : ℝ) / 2)) * (-1))
          (Real.pi / (n : ℝ) / 2) :=
      (hd.hasDerivAt).comp (Real.pi / (n : ℝ) / 2) (hasDerivAt_neg _)
    rw [hsymm_fn] at hcomp
    linarith [hcomp.deriv]
  have hupper := exactInnerPoly_robinUpper hn hρ
  rw [innerRobinUpper_def] at hupper
  rw [innerRobinLower_def]
  have hneg_angle : -(Real.pi / (n : ℝ)) / 2 = -(Real.pi / (n : ℝ) / 2) := by ring
  rw [hneg_angle, hderiv_neg, exactInnerPoly_symm]
  linarith

/-- Apex normalization `u_n(0, φ) = 1`. -/
theorem exactInnerPoly_zero (n : ℕ) (φ : ℝ) : exactInnerPoly n 0 φ = 1 := by
  rw [exactInnerPoly_def, Finset.sum_range_succ']
  simp

/-- For every `n ≥ 1`, `exactInnerPoly n` solves the stationary inner Robin problem for
`α = π / n` (Eqs. (7)–(8) and (12)). -/
theorem exactInnerPoly_isInnerRobinSolution {n : ℕ} (hn : 1 ≤ n) :
    IsInnerRobinSolution (Real.pi / (n : ℝ)) (exactInnerPoly n) := by
  have hsmooth : ContDiff ℝ ⊤ (Function.uncurry (exactInnerPoly n)) := by
    have hfn : Function.uncurry (exactInnerPoly n) =
        fun p : ℝ × ℝ ↦
          ∑ m ∈ range (n + 1), wedgeCoeff n m * p.1 ^ m * Real.cos ((m : ℝ) * p.2) := by
      ext ⟨ρ, φ⟩
      exact exactInnerPoly_def n ρ φ
    rw [hfn]
    refine ContDiff.sum fun m _ ↦ ?_
    exact (contDiff_const.mul (contDiff_fst.pow m)).mul ((contDiff_const.mul contDiff_snd).cos)
  refine ⟨(hsmooth.of_le le_top).contDiffOn, hsmooth.continuous.continuousOn,
    fun _ _ h ↦ exactInnerPoly_polarLaplacian n h.1,
    fun ρ hρ ↦ ⟨(hasDerivAt_exactInnerPoly_ang n ρ _).differentiableAt,
      (hasDerivAt_exactInnerPoly_ang n ρ _).differentiableAt,
      exactInnerPoly_robinUpper hn hρ, exactInnerPoly_robinLower hn hρ⟩,
    fun ρ φ _ ↦ exactInnerPoly_symm n ρ φ,
    fun φ _ _ ↦ exactInnerPoly_zero n φ,
    exactInnerPoly_zero n 0⟩

/-! ### 4. Explicit Special Angles (`n = 1, 2, 3`), Matching, and Crossovers (Sections 2.3–2.4) -/

/-- Explicit half-plane (`n = 1`, `α = π`) inner polynomial `u_1(ρ, φ) = 1 + ρ cos φ`. -/
theorem exactInnerPoly_one (ρ φ : ℝ) :
    exactInnerPoly 1 ρ φ = 1 + ρ * Real.cos φ := by
  rw [exactInnerPoly_def, Finset.sum_range_succ, Finset.sum_range_one, wedgeCoeff_zero,
    wedgeCoeff_self le_rfl]
  simp

/-- Explicit quadrant (`n = 2`, `α = π / 2`) inner polynomial
`u_2(ρ, φ) = 1 + √2 ρ cos φ + (1 / 2) ρ^2 cos(2 φ)`. -/
theorem exactInnerPoly_two (ρ φ : ℝ) :
    exactInnerPoly 2 ρ φ =
      1 + Real.sqrt 2 * ρ * Real.cos φ + (1 / 2 : ℝ) * ρ ^ 2 * Real.cos (2 * φ) := by
  have hc1 : wedgeCoeff 2 1 = Real.sqrt 2 := by
    rw [wedgeCoeff_succ_of_lt (by omega), wedgeCoeff_zero]
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one, zero_add, one_mul]
    have harg : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by
      push_cast
      ring
    rw [harg, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
    calc
      1 / (Real.sqrt 2 / 2) = 2 / Real.sqrt 2 := by ring
      _ = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2 := by rw [hsq]
      _ = Real.sqrt 2 := mul_div_cancel_right₀ _ hne
  have hc2 : wedgeCoeff 2 2 = 1 / 2 := by
    rw [wedgeCoeff_self (by omega)]
    norm_num
  rw [exactInnerPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    wedgeCoeff_zero, hc1, hc2]
  simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, pow_one, Nat.cast_one,
    one_mul, Nat.cast_ofNat]

/-- Explicit equilateral-wedge (`n = 3`, `α = π / 3`) inner polynomial
`u_3(ρ, φ) = 1 + 2 ρ cos φ + ρ^2 cos(2 φ) + (1 / 6) ρ^3 cos(3 φ)`. -/
theorem exactInnerPoly_three (ρ φ : ℝ) :
    exactInnerPoly 3 ρ φ =
      1 + 2 * ρ * Real.cos φ + ρ ^ 2 * Real.cos (2 * φ) +
        (1 / 6 : ℝ) * ρ ^ 3 * Real.cos (3 * φ) := by
  have hc1 : wedgeCoeff 3 1 = 2 := by
    rw [wedgeCoeff_succ_of_lt (by omega), wedgeCoeff_zero]
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one, zero_add, one_mul]
    have harg : Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by
      push_cast
      ring
    rw [harg, Real.sin_pi_div_six]
    norm_num
  have hc2 : wedgeCoeff 3 2 = 1 := by
    rw [wedgeCoeff_succ_of_lt (by omega), hc1]
    have harg1 : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by
      push_cast
      ring
    have harg2 : (((1 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 3 := by
      push_cast
      ring
    rw [harg1, harg2, Real.cos_pi_div_six, Real.sin_pi_div_three]
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    push_cast
    field_simp
    ring
  have hc3 : wedgeCoeff 3 3 = 1 / 6 := by
    rw [wedgeCoeff_self (by omega)]
    norm_num
  rw [exactInnerPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, wedgeCoeff_zero, hc1, hc2, hc3]
  simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, pow_one, Nat.cast_one,
    one_mul, Nat.cast_ofNat]

/-- Uniform large-`ρ` asymptotic behavior `u_n(ρ, φ) / ρ^n → b_n cos(n φ)` with `b_n = 1 / n!`,
independent of `φ ∈ ℝ` (Eqs. (9), (12)–(13)). -/
theorem exactInnerPoly_uniform_farField {n : ℕ} (hn : 1 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ ρ φ : ℝ, R ≤ ρ →
        |exactInnerPoly n ρ φ / ρ ^ n - exactConnectionCoeff n * Real.cos ((n : ℝ) * φ)| < ε := by
  intro ε hε
  let M : ℝ := ∑ m ∈ range n, |wedgeCoeff n m|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨max 1 ((M + 1) / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ρ φ hρ ↦ ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hρ
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hρM : (M + 1) / ε ≤ ρ := le_trans (le_max_right _ _) hρ
  have hdiff :
      exactInnerPoly n ρ φ / ρ ^ n - exactConnectionCoeff n * Real.cos ((n : ℝ) * φ) =
        ∑ m ∈ range n, wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (ρ ^ (n - m))⁻¹ := by
    rw [exactInnerPoly_def, Finset.sum_range_succ, add_div, Finset.sum_div]
    have htop : wedgeCoeff n n * ρ ^ n * Real.cos ((n : ℝ) * φ) / ρ ^ n =
        exactConnectionCoeff n * Real.cos ((n : ℝ) * φ) := by
      rw [wedgeCoeff_self hn, exactConnectionCoeff_def]
      field_simp
    rw [htop, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := le_of_lt (Finset.mem_range.mp hm)
    have hsplit : ρ ^ n = ρ ^ m * ρ ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le]
    rw [hsplit]
    field_simp
  rw [hdiff]
  have hbound :
      |∑ m ∈ range n, wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (ρ ^ (n - m))⁻¹| ≤
        M * ρ⁻¹ := by
    calc
      |∑ m ∈ range n, wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (ρ ^ (n - m))⁻¹|
        ≤ ∑ m ∈ range n, |wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (ρ ^ (n - m))⁻¹| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ range n, |wedgeCoeff n m| * ρ⁻¹ := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_lt : m < n := Finset.mem_range.mp hm
            have hpow_ge : ρ ≤ ρ ^ (n - m) := by
              simpa using pow_le_pow_right₀ hρ1 (by omega : 1 ≤ n - m)
            have hinv_le : (ρ ^ (n - m))⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ_pos hpow_ge
            have hcos_le : |Real.cos ((m : ℝ) * φ)| ≤ 1 := Real.abs_cos_le_one _
            have hinv_nonneg : 0 ≤ (ρ ^ (n - m))⁻¹ := by positivity
            rw [abs_mul, abs_mul, abs_of_nonneg hinv_nonneg]
            calc
              |wedgeCoeff n m| * |Real.cos ((m : ℝ) * φ)| * (ρ ^ (n - m))⁻¹
                ≤ |wedgeCoeff n m| * 1 * (ρ ^ (n - m))⁻¹ := by gcongr
              _ = |wedgeCoeff n m| * (ρ ^ (n - m))⁻¹ := by rw [mul_one]
              _ ≤ |wedgeCoeff n m| * ρ⁻¹ := by gcongr
      _ = M * ρ⁻¹ := by rw [← Finset.sum_mul]
  have hlt : M * ρ⁻¹ < ε := by
    have h1 : M + 1 ≤ ε * ρ := by rwa [div_le_iff₀ hε, mul_comm] at hρM
    rw [← div_eq_mul_inv, div_lt_iff₀ hρ_pos]
    linarith
  exact lt_of_le_of_lt hbound hlt

/-- Large-`ρ` asymptotic behavior `u_n(ρ, φ) / ρ^n → b_n cos(n φ)` with `b_n = 1 / n!`
(Eqs. (9) and (13)). -/
theorem tendsto_exactInnerPoly_div_rpow {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    Filter.Tendsto (fun ρ ↦ exactInnerPoly n ρ φ / ρ ^ n) Filter.atTop
      (nhds (exactConnectionCoeff n * Real.cos ((n : ℝ) * φ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exactInnerPoly_uniform_farField hn ε hε with ⟨R, _, hR⟩
  refine ⟨R, fun ρ hρ ↦ ?_⟩
  rw [Real.dist_eq]
  exact hR ρ φ hρ

/-- Substitution of `A_n` and `b_n = 1 / n!` into the matched prefactor yields
`B_{π / n}(q x_0) = (2^(2 - n) / π) * Γ(1 + n / 2) * u_n(q r, φ)` (Eq. (14)). -/
theorem matchedPrefactor_pi_div_nat {n : ℕ} (hn : 1 ≤ n) (q r φ : ℝ) :
    matchedPrefactor (Real.pi / (n : ℝ)) (exactConnectionCoeff n) (exactInnerPoly n) q r φ =
      exactWedgePrefactor n q r φ := by
  rw [matchedPrefactor_def, absorbingAmplitude_def, exactConnectionCoeff_def,
    exactWedgePrefactor_def, wedgeExponent_pi_div_nat (by omega : n ≠ 0)]
  have hgamma : Real.Gamma (1 + (n : ℝ)) = (n.factorial : ℝ) := by
    rw [add_comm]
    exact Real.Gamma_nat_eq_factorial n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hgamma]
  field_simp

/-- At the apex `r = 0`, `B_{π / n}(0) = (2^(2 - n) / π) * Γ(1 + n / 2)` (Eq. (15)). -/
theorem exactWedgePrefactor_apex (n : ℕ) (q φ : ℝ) :
    exactWedgePrefactor n q 0 φ =
      ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) * Real.Gamma (1 + (n : ℝ) / 2) := by
  rw [exactWedgePrefactor_def, mul_zero, exactInnerPoly_zero, mul_one]

/-- Partial reactivity regularizes the apex starting point: for every `n ≥ 1`, `q > 0`, `D > 0`,
and `t > 0`, the apex survival asymptotic is strictly positive (Section 3, lines 650–656). -/
theorem matchedSurvivalAsymptotic_pi_div_nat_apex_pos
    {n : ℕ} (hn : 1 ≤ n) {q D t : ℝ} (hq : 0 < q) (hD : 0 < D) (ht : 0 < t) (φ : ℝ) :
    0 < matchedSurvivalAsymptotic (Real.pi / (n : ℝ)) (exactConnectionCoeff n)
      (exactInnerPoly n) q D t 0 φ := by
  rw [matchedSurvivalAsymptotic_def, matchedPrefactor_pi_div_nat hn, exactWedgePrefactor_apex]
  have h1 : 0 < (2 : ℝ) ^ (2 - (n : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  have h2 : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hs : 0 < q * Real.sqrt (D * t) := mul_pos hq (Real.sqrt_pos.mpr (mul_pos hD ht))
  have h3 : 0 < (q * Real.sqrt (D * t)) ^ (-wedgeExponent (Real.pi / (n : ℝ))) :=
    Real.rpow_pos_of_pos hs _
  positivity

/-- Half-plane (`n = 1`, `α = π`) apex prefactor check `B_π(0) = 1 / √π`
(Section 2.3, line 341). -/
theorem exactWedgePrefactor_one_apex (q φ : ℝ) :
    exactWedgePrefactor 1 q 0 φ = 1 / Real.sqrt Real.pi := by
  rw [exactWedgePrefactor_apex]
  have h1 : (2 : ℝ) - ((1 : ℕ) : ℝ) = 1 := by norm_num
  have h2 : (1 : ℝ) + ((1 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [h1, h2, Real.rpow_one, Real.Gamma_add_one (by norm_num), gamma_one_half_eq_sqrt_pi]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_nonneg
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  calc
    2 / Real.pi * (1 / 2 * Real.sqrt Real.pi)
      = Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
          rw [hsq]
          ring
    _ = 1 / Real.sqrt Real.pi := by field_simp

/-- Quadrant (`n = 2`, `α = π / 2`) apex prefactor check `B_{π/2}(0) = 1 / π`
(Section 2.3, line 344). -/
theorem exactWedgePrefactor_two_apex (q φ : ℝ) :
    exactWedgePrefactor 2 q 0 φ = 1 / Real.pi := by
  rw [exactWedgePrefactor_apex]
  have h1 : (2 : ℝ) - ((2 : ℕ) : ℝ) = 0 := by norm_num
  have h2 : (1 : ℝ) + ((2 : ℕ) : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, h2, Real.rpow_zero, Real.Gamma_nat_eq_factorial 1]
  norm_num

/-- Equilateral wedge (`n = 3`, `α = π / 3`) apex prefactor `B_{π/3}(0) = 3 / (8 √π)`. -/
theorem exactWedgePrefactor_three_apex (q φ : ℝ) :
    exactWedgePrefactor 3 q 0 φ = 3 / (8 * Real.sqrt Real.pi) := by
  rw [exactWedgePrefactor_apex]
  have h1 : (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 := by norm_num
  have h2 : (1 : ℝ) + ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) + 1 := by norm_num
  have h3 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h1, h2, Real.rpow_neg_one, Real.Gamma_add_one (by norm_num), h3,
    Real.Gamma_add_one (by norm_num), gamma_one_half_eq_sqrt_pi]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_nonneg
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  calc
    2⁻¹ / Real.pi * ((1 / 2 + 1) * (1 / 2 * Real.sqrt Real.pi))
      = 3 * Real.sqrt Real.pi / (8 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by
          rw [hsq]
          ring
    _ = 3 / (8 * Real.sqrt Real.pi) := by field_simp

/-- General-angle crossover to the absorbing wedge (Section 2.4, line 364): for any `α > 0` and
any stationary inner function `u_ν` satisfying the far-field asymptotics Eq. (9) with `b_ν ≠ 0`,
as `q → ∞` at fixed `r > 0`, `D > 0`, `t > 0`, and `cos(ν φ) ≠ 0`, the ratio of
`matchedSurvivalAsymptotic` to `absorbingOuterAsymptotic` tends to `1`. -/
theorem tendsto_crossover_to_absorbing_general
    {α b_ν D t r φ : ℝ} {u_ν : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hb : b_ν ≠ 0) (hD : 0 < D) (ht : 0 < t) (hr : 0 < r)
    (hcos : Real.cos (wedgeExponent α * φ) ≠ 0)
    (hu_far : Filter.Tendsto
      (fun ρ ↦ u_ν ρ φ / (ρ ^ wedgeExponent α * Real.cos (wedgeExponent α * φ)))
      Filter.atTop (nhds b_ν)) :
    Filter.Tendsto
      (fun q ↦
        matchedSurvivalAsymptotic α b_ν u_ν q D t r φ /
          absorbingOuterAsymptotic α D t r φ)
      Filter.atTop (nhds 1) := by
  have hν_pos : 0 < wedgeExponent α := div_pos Real.pi_pos hα
  have hA_ne : absorbingAmplitude (wedgeExponent α) ≠ 0 :=
    ne_of_gt (absorbingAmplitude_pos hν_pos)
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hcomp :=
    (hu_far.comp (Filter.Tendsto.atTop_mul_const hr tendsto_id)).div_const b_ν
  rw [div_self hb] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  dsimp only [Function.comp_apply, id_eq]
  have hqr_pow : (q * r) ^ wedgeExponent α = q ^ wedgeExponent α * r ^ wedgeExponent α :=
    Real.mul_rpow (le_of_lt hq) (le_of_lt hr)
  have hdiv_pow :
      (r / Real.sqrt (D * t)) ^ wedgeExponent α =
        r ^ wedgeExponent α / (Real.sqrt (D * t)) ^ wedgeExponent α :=
    Real.div_rpow (le_of_lt hr) (le_of_lt hs_pos) (wedgeExponent α)
  have hqs_pow :
      (q * Real.sqrt (D * t)) ^ (-wedgeExponent α) =
        (q ^ wedgeExponent α * (Real.sqrt (D * t)) ^ wedgeExponent α)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt (mul_pos hq hs_pos)),
      Real.mul_rpow (le_of_lt hq) (le_of_lt hs_pos)]
  have hq_ne : q ^ wedgeExponent α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq _)
  have hr_ne : r ^ wedgeExponent α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  have hs_ne : (Real.sqrt (D * t)) ^ wedgeExponent α ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hs_pos _)
  rw [matchedSurvivalAsymptotic_def, matchedPrefactor_def, absorbingOuterAsymptotic_def,
    hqr_pow, hdiv_pow, hqs_pow]
  field_simp

/-- Crossover to the absorbing wedge for `α = π / n`: for fixed `r > 0`, `D > 0`, `t > 0`, and
`cos(n φ) ≠ 0`, the ratio of the matched survival asymptotic to the absorbing outer asymptotic
tends to `1` as `q → ∞`. -/
theorem tendsto_crossover_to_absorbing {n : ℕ} (hn : 1 ≤ n) {D t r φ : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hr : 0 < r) (hcos : Real.cos ((n : ℝ) * φ) ≠ 0) :
    Filter.Tendsto
      (fun q ↦
        matchedSurvivalAsymptotic (Real.pi / (n : ℝ)) (exactConnectionCoeff n)
          (exactInnerPoly n) q D t r φ /
          absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ)
      Filter.atTop (nhds 1) := by
  have hn_ne : n ≠ 0 := by omega
  have hα : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hν : wedgeExponent (Real.pi / (n : ℝ)) = (n : ℝ) := wedgeExponent_pi_div_nat hn_ne
  have hb_ne : exactConnectionCoeff n ≠ 0 := by
    rw [exactConnectionCoeff_def]
    positivity
  have hcos' : Real.cos (wedgeExponent (Real.pi / (n : ℝ)) * φ) ≠ 0 := by rwa [hν]
  refine tendsto_crossover_to_absorbing_general hα hb_ne hD ht hr hcos' ?_
  rw [hν]
  have hdiv := (tendsto_exactInnerPoly_div_rpow hn φ).div_const (Real.cos ((n : ℝ) * φ))
  rw [mul_div_cancel_right₀ _ hcos] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
  rw [Real.rpow_natCast, div_div]

/-- Robin-corner crossover (`q r ≪ 1`, Section 2.4, lines 352–356): as `r → 0` at fixed `q`, the
spatial prefactor `exactWedgePrefactor n q r φ` converges to its apex value
`exactWedgePrefactor n q 0 φ`. -/
theorem tendsto_exactWedgePrefactor_robin_corner (n : ℕ) (q φ : ℝ) :
    Filter.Tendsto (fun r ↦ exactWedgePrefactor n q r φ) (nhds 0)
      (nhds (exactWedgePrefactor n q 0 φ)) := by
  have hcont : Continuous (fun r : ℝ ↦ exactWedgePrefactor n q r φ) := by
    simp only [exactWedgePrefactor_def, exactInnerPoly_def]
    refine continuous_const.mul ?_
    refine continuous_finset_sum_real (range (n + 1)) fun m _ ↦ ?_
    exact (continuous_const.mul ((continuous_const.mul continuous_id).pow m)).mul continuous_const
  exact hcont.tendsto 0

/-- First-order regular expansion in the Robin corner region (`q r ≪ 1`, Section 2.4, lines
354–356): `(B_{π / n}(q x_0) - B_{π / n}(0)) / (q r) → B_{π / n}(0) * c_1 * cos φ` as `r → 0`
(`r ≠ 0`, `q ≠ 0`, `n ≥ 1`). -/
theorem tendsto_exactWedgePrefactor_sub_apex_div
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ≠ 0) (φ : ℝ) :
    Filter.Tendsto
      (fun r ↦ (exactWedgePrefactor n q r φ - exactWedgePrefactor n q 0 φ) / (q * r))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (exactWedgePrefactor n 1 0 0 * (wedgeCoeff n 1 * Real.cos φ))) := by
  have hd_inner :
      HasDerivAt (fun ρ ↦ exactInnerPoly n ρ φ) (wedgeCoeff n 1 * Real.cos φ) (q * 0) := by
    rw [mul_zero]
    refine (hasDerivAt_exactInnerPoly_rad n 0 φ).congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rcases n with _ | k
    · omega
    · rw [Finset.sum_range_succ']
      have htail : ∑ m ∈ range k,
          wedgeCoeff (k + 1) (m + 1 + 1) * Real.cos (((m + 1 + 1 : ℕ) : ℝ) * φ) *
            (((m + 1 + 1 : ℕ) : ℝ) * (0 : ℝ) ^ (m + 1 + 1 - 1)) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : m + 1 + 1 - 1 ≠ 0 := by omega
        rw [zero_pow hne, mul_zero, mul_zero]
      rw [htail, zero_add]
      simp
  let C : ℝ := ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) * Real.Gamma (1 + (n : ℝ) / 2)
  have hd_pref :
      HasDerivAt (fun r ↦ exactWedgePrefactor n q r φ)
        (C * (wedgeCoeff n 1 * Real.cos φ * q)) 0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ q * r) q 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul q
    have hcomp : HasDerivAt (fun r ↦ exactInnerPoly n (q * r) φ)
        ((wedgeCoeff n 1 * Real.cos φ) * q) 0 :=
      hd_inner.comp (0 : ℝ) hlin
    have hfn : (fun r ↦ exactWedgePrefactor n q r φ) =
        fun r ↦ C * exactInnerPoly n (q * r) φ := by
      ext r
      rw [exactWedgePrefactor_def]
    rw [hfn]
    exact hcomp.const_mul C
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd_pref).div_const q
  have hval : C * (wedgeCoeff n 1 * Real.cos φ * q) / q =
      exactWedgePrefactor n 1 0 0 * (wedgeCoeff n 1 * Real.cos φ) := by
    rw [exactWedgePrefactor_apex]
    dsimp only [C]
    field_simp
  rw [hval] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_ne : r ≠ 0 := hr
  simp only [smul_eq_mul, zero_add]
  field_simp

end Papers.arxiv_2609_02665

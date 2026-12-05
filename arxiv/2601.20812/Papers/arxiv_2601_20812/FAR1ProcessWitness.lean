module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20812.FAR1Operator

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Non-Degenerate Stationary FAR(1) Process Construction

Constructs a concrete, non-degenerate multi-mode stationary `FAR1Process` on `FunctionalSpace`
over the unit-interval probability space `(Set.Icc (0 : ℝ) 1, unitIntervalMeas)` with distinct
nonzero autoregressive eigenvalues $\lambda_0 = 1/2$ and $\lambda_1 = 1/4$, verifying joint
inhabitation of the `FAR1Process` structure from Section 3 (`sec:results`, Subsection 3.3) of:

- Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos,
  *Effective Sample Size for Functional Spatial Data*, `arXiv:2601.20812v1` (2026).

## Main declarations (in `Papers.arxiv_2601_20812`)

- `exists_nondegenerate_far1Process`:
  existence of an orthonormal Hilbert basis `φ : HilbertBasis ℕ ℝ FunctionalSpace`, eigenvalue
  and innovation sequences `lam, eta : ℕ → ℝ` with $\lambda_0 = \eta_0 = 1/2$ and
  $\lambda_1 = \eta_1 = 1/4$, and a stationary `FAR1Process unitIntervalMeas φ lam eta (1 / 2)`.

## Source correspondence (`main.tex`, lines 447–497)

- Subsection 3.3 (lines 447–497): `exists_nondegenerate_far1Process` (intended-domain
  non-vacuity witness for `FAR1Process`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20812

open MeasureTheory Filter Topology Finset
open scoped ENNReal InnerProductSpace BigOperators

/-! ### Explicit trigonometric innovation construction for FAR1Process -/

section FAR1ProcessWitness

private lemma integral_cos_two_pi_mul_succ (m : ℕ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) = 0 := by
  let c : ℝ := 2 * Real.pi * ((m : ℝ) + 1)
  have hc : c ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ Real.sin (c * x) / c) (Real.cos (c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.sin (c * x)) (Real.cos (c * t) * c) t := by
      simpa [mul_comm c] using (hasDerivAt_id t |>.const_mul c).sin
    simpa [div_eq_mul_inv, hc] using h1.div_const c
  have hint : IntervalIntegrable (fun t ↦ Real.cos (c * t)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, c]
  rw [mul_one, show 2 * Real.pi * ((m : ℝ) + 1) = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi by
    push_cast; ring, Real.sin_nat_mul_pi, zero_div]

private lemma integral_trig_orthonormal (m k : ℕ) :
    ∫ ω : Set.Icc (0 : ℝ) 1,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * ω.1)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ω.1)) ∂unitIntervalMeas =
      if m = k then 1 else 0 := by
  rw [unitIntervalMeas_def]
  have hid : (∫ t in (0 : ℝ)..1,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * t))) =
      if m = k then 1 else 0 := by
    have hprod : ∀ t : ℝ,
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t)) *
          (Real.sqrt 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * t)) =
        Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t - 2 * Real.pi * ((k : ℝ) + 1) * t) +
          Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t + 2 * Real.pi * ((k : ℝ) + 1) * t) := by
      intro t
      calc (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t)) *
            (Real.sqrt 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * t))
          = (Real.sqrt 2 * Real.sqrt 2) *
              (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
                Real.cos (2 * Real.pi * ((k : ℝ) + 1) * t)) := by ring
        _ = 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) *
              Real.cos (2 * Real.pi * ((k : ℝ) + 1) * t) := by
            rw [Real.mul_self_sqrt (by norm_num)]; ring
        _ = Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t - 2 * Real.pi * ((k : ℝ) + 1) * t) +
              Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t + 2 * Real.pi * ((k : ℝ) + 1) * t) :=
            Real.two_mul_cos_mul_cos _ _
    simp_rw [hprod]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hplus : (∫ t in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t + 2 * Real.pi * ((k : ℝ) + 1) * t)) = 0 := by
      have harg : ∀ t : ℝ,
          2 * Real.pi * ((m : ℝ) + 1) * t + 2 * Real.pi * ((k : ℝ) + 1) * t =
            2 * Real.pi * (((m + k + 1 : ℕ) : ℝ) + 1) * t := fun t ↦ by
        push_cast; ring
      simp_rw [harg]
      exact integral_cos_two_pi_mul_succ (m + k + 1)
    rw [hplus, add_zero]
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · split_ifs with heq
      · exact absurd heq hlt.ne
      · have hcos : ∀ t : ℝ,
            Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t - 2 * Real.pi * ((k : ℝ) + 1) * t) =
              Real.cos (2 * Real.pi * (((k - m - 1 : ℕ) : ℝ) + 1) * t) := fun t ↦ by
          rw [← Real.cos_neg]
          congr 1
          have hsub : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hlt.le
          have h1 : ((k - m - 1 : ℕ) : ℝ) + 1 = ((k - m : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k - m - 1 + 1 = k - m)
          rw [h1, hsub]
          ring
        simp_rw [hcos]
        exact integral_cos_two_pi_mul_succ (k - m - 1)
    · simp
    · split_ifs with heq
      · exact absurd heq hgt.ne'
      · have hcos : ∀ t : ℝ,
            Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t - 2 * Real.pi * ((k : ℝ) + 1) * t) =
              Real.cos (2 * Real.pi * (((m - k - 1 : ℕ) : ℝ) + 1) * t) := fun t ↦ by
          congr 1
          have hsub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hgt.le
          have h1 : ((m - k - 1 : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m - k - 1 + 1 = m - k)
          rw [h1, hsub]
          ring
        simp_rw [hcos]
        exact integral_cos_two_pi_mul_succ (m - k - 1)
  exact (integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
    (fun _ ↦ rfl)).trans hid

/-- Existence of a genuine, non-degenerate multi-mode `FAR1Process` on `FunctionalSpace`
over the unit-interval probability space `(Set.Icc 0 1, unitIntervalMeas)` with two distinct
nonzero autoregressive eigenvalues `1 / 2` and `1 / 4`. -/
theorem exists_nondegenerate_far1Process :
    ∃ (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam eta : ℕ → ℝ)
      (_ : FAR1Process unitIntervalMeas φ lam eta (1 / 2 : ℝ)),
      lam 0 = 1 / 2 ∧ lam 1 = 1 / 4 ∧ eta 0 = 1 / 2 ∧ eta 1 = 1 / 4 := by
  obtain ⟨φ⟩ := exists_hilbertBasis_nat_functionalSpace
  let lam : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 4 else 0
  let eta : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 4 else 0
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ by rcases k with _ | _ | k <;> norm_num [lam]
  have hlam_le : ∀ k, lam k ≤ 1 / 2 := fun k ↦ by rcases k with _ | _ | k <;> norm_num [lam]
  let u : ℕ → Set.Icc (0 : ℝ) 1 → ℝ :=
    fun m ω ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * ω.1)
  have hu_cont : ∀ m, Continuous (u m) := fun m ↦ by fun_prop
  have hu_bound : ∀ m ω, |u m ω| ≤ Real.sqrt 2 := fun m ω ↦ by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
  let ζ₀ : ℤ → Set.Icc (0 : ℝ) 1 → ℝ := fun z ↦ u (2 * Equiv.intEquivNat z)
  let ζ₁ : ℤ → Set.Icc (0 : ℝ) 1 → ℝ := fun z ↦ u (2 * Equiv.intEquivNat z + 1)
  let X₀ : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun n ω ↦
    (1 / 2 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m * ζ₀ ((n : ℤ) - m) ω
  let X₁ : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun n ω ↦
    (1 / 4 : ℝ) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m * ζ₁ ((n : ℤ) - m) ω
  have hsumm₀ : ∀ n ω, Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ζ₀ ((n : ℤ) - m) ω) :=
    fun n ω ↦ .of_norm_bounded
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (Real.sqrt 2)) fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hu_bound _ _) (by positivity)
  have hsumm₁ : ∀ n ω, Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m * ζ₁ ((n : ℤ) - m) ω) :=
    fun n ω ↦ .of_norm_bounded
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (Real.sqrt 2)) fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hu_bound _ _) (by positivity)
  let χ : ℕ → Set.Icc (0 : ℝ) 1 → FunctionalSpace :=
    fun n ω ↦ X₀ n ω • φ 0 + X₁ n ω • φ 1
  let eps : ℕ → Set.Icc (0 : ℝ) 1 → FunctionalSpace :=
    fun n ω ↦ ((1 / 2 : ℝ) * ζ₀ n ω) • φ 0 + ((1 / 4 : ℝ) * ζ₁ n ω) • φ 1
  have hX₀_cont : ∀ n, Continuous (X₀ n) := fun n ↦
    (continuous_tsum (fun m ↦ (hu_cont _).const_mul ((1 / 2 : ℝ) ^ m))
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (Real.sqrt 2)) fun m ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hu_bound _ _) (by positivity)).const_mul _
  have hX₁_cont : ∀ n, Continuous (X₁ n) := fun n ↦
    (continuous_tsum (fun m ↦ (hu_cont _).const_mul ((1 / 4 : ℝ) ^ m))
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (Real.sqrt 2)) fun m ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hu_bound _ _) (by positivity)).const_mul _
  have hmemLp_smul : ∀ (f : Set.Icc (0 : ℝ) 1 → ℝ), Continuous f → ∀ v : FunctionalSpace,
      MemLp (fun ω ↦ f ω • v) 2 unitIntervalMeas := fun f hf v ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound (hf.aestronglyMeasurable.smul_const v) (C * ‖v‖)
      (.of_forall fun ω ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC ω (Set.mem_univ ω)) (norm_nonneg v))
  have hχ_memLp : ∀ n, MemLp (χ n) 2 unitIntervalMeas :=
    fun n ↦ (hmemLp_smul (X₀ n) (hX₀_cont n) (φ 0)).add (hmemLp_smul (X₁ n) (hX₁_cont n) (φ 1))
  have heps_memLp : ∀ n, MemLp (eps n) 2 unitIntervalMeas := fun n ↦
    (hmemLp_smul _ ((hu_cont _).const_mul _) (φ 0)).add
      (hmemLp_smul _ ((hu_cont _).const_mul _) (φ 1))
  have hrec : ∀ n ω, χ (n + 1) ω = far1Operator φ lam hlam_nn hlam_le (χ n ω) + eps (n + 1) ω := by
    intro n ω
    simp only [χ, eps, map_add, map_smul, far1Operator_apply_basis, lam]
    have hn1 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; rfl
    have h0 : X₀ (n + 1) ω = (1 / 2 : ℝ) * X₀ n ω + (1 / 2 : ℝ) * ζ₀ ((n + 1 : ℕ) : ℤ) ω := by
      dsimp only [X₀]
      rw [hn1, (hsumm₀ ((n : ℤ) + 1) ω).tsum_eq_zero_add]
      simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
      have hshift : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * ζ₀ ((n : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) ω) =
          (1 / 2 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m * ζ₀ ((n : ℤ) - m) ω := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        have hsub : (n : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) = (n : ℤ) - m := by push_cast; ring
        rw [hsub, pow_succ']
        ring
      rw [hshift]
      ring
    have h1 : X₁ (n + 1) ω = (1 / 4 : ℝ) * X₁ n ω + (1 / 4 : ℝ) * ζ₁ ((n + 1 : ℕ) : ℤ) ω := by
      dsimp only [X₁]
      rw [hn1, (hsumm₁ ((n : ℤ) + 1) ω).tsum_eq_zero_add]
      simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
      have hshift : (∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) * ζ₁ ((n : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) ω) =
          (1 / 4 : ℝ) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m * ζ₁ ((n : ℤ) - m) ω := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        have hsub : (n : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) = (n : ℤ) - m := by push_cast; ring
        rw [hsub, pow_succ']
        ring
      rw [hshift]
      ring
    have h01 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
    simp only [↓reduceIte, h01]
    rw [h0, h1]
    module
  have h10 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
  have hinner_χ : ∀ n k ω,
      ⟪χ n ω, φ k⟫_ℝ = if k = 0 then X₀ n ω else if k = 1 then X₁ n ω else 0 := by
    intro n k ω
    simp only [χ, inner_add_left, inner_smul_left]
    rcases k with _ | _ | k
    · have h00 : ⟪φ 0, φ 0⟫_ℝ = 1 := (orthonormal_iff_ite.1 φ.orthonormal 0 0).trans (by simp)
      have h10' : ⟪φ 1, φ 0⟫_ℝ = 0 := (orthonormal_iff_ite.1 φ.orthonormal 1 0).trans (by simp)
      rw [h00, h10']
      simp
    · have h01 : ⟪φ 0, φ 1⟫_ℝ = 0 := (orthonormal_iff_ite.1 φ.orthonormal 0 1).trans (by simp)
      have h11 : ⟪φ 1, φ 1⟫_ℝ = 1 := (orthonormal_iff_ite.1 φ.orthonormal 1 1).trans (by simp)
      rw [h01, h11]
      simp
    · have h0k : ⟪φ 0, φ (k + 2)⟫_ℝ = 0 :=
        (orthonormal_iff_ite.1 φ.orthonormal 0 (k + 2)).trans (by simp)
      have h1k : ⟪φ 1, φ (k + 2)⟫_ℝ = 0 :=
        (orthonormal_iff_ite.1 φ.orthonormal 1 (k + 2)).trans (by simp)
      simp [h0k, h1k]
  have hinner_eps : ∀ n k ω,
      ⟪eps n ω, φ k⟫_ℝ =
        if k = 0 then (1 / 2 : ℝ) * ζ₀ n ω else if k = 1 then (1 / 4 : ℝ) * ζ₁ n ω else 0 := by
    intro n k ω
    simp only [eps, inner_add_left, inner_smul_left]
    rcases k with _ | _ | k
    · have h00 : ⟪φ 0, φ 0⟫_ℝ = 1 := (orthonormal_iff_ite.1 φ.orthonormal 0 0).trans (by simp)
      have h10' : ⟪φ 1, φ 0⟫_ℝ = 0 := (orthonormal_iff_ite.1 φ.orthonormal 1 0).trans (by simp)
      rw [h00, h10']
      simp
    · have h01 : ⟪φ 0, φ 1⟫_ℝ = 0 := (orthonormal_iff_ite.1 φ.orthonormal 0 1).trans (by simp)
      have h11 : ⟪φ 1, φ 1⟫_ℝ = 1 := (orthonormal_iff_ite.1 φ.orthonormal 1 1).trans (by simp)
      rw [h01, h11]
      simp
    · have h0k : ⟪φ 0, φ (k + 2)⟫_ℝ = 0 :=
        (orthonormal_iff_ite.1 φ.orthonormal 0 (k + 2)).trans (by simp)
      have h1k : ⟪φ 1, φ (k + 2)⟫_ℝ = 0 :=
        (orthonormal_iff_ite.1 φ.orthonormal 1 (k + 2)).trans (by simp)
      simp [h0k, h1k]
  have heps_var : ∀ n k, ∫ ω, ⟪eps (n + 1) ω, φ k⟫_ℝ ^ 2 ∂unitIntervalMeas = eta k ^ 2 := by
    intro n k
    rcases k with _ | _ | k
    · have hfn : (fun ω ↦ ⟪eps (n + 1) ω, φ 0⟫_ℝ ^ 2) =
          fun ω ↦ (1 / 4 : ℝ) * (ζ₀ ((n + 1 : ℕ) : ℤ) ω * ζ₀ ((n + 1 : ℕ) : ℤ) ω) := by
        ext ω; rw [hinner_eps]; simp; ring
      have h1 : (∫ ω, ζ₀ ((n + 1 : ℕ) : ℤ) ω * ζ₀ ((n + 1 : ℕ) : ℤ) ω ∂unitIntervalMeas) =
          1 := by
        simpa [ζ₀, u] using integral_trig_orthonormal
          (2 * Equiv.intEquivNat ((n + 1 : ℕ) : ℤ)) (2 * Equiv.intEquivNat ((n + 1 : ℕ) : ℤ))
      rw [hfn, integral_const_mul, h1]
      norm_num [eta]
    · have hfn : (fun ω ↦ ⟪eps (n + 1) ω, φ 1⟫_ℝ ^ 2) =
          fun ω ↦ (1 / 16 : ℝ) * (ζ₁ ((n + 1 : ℕ) : ℤ) ω * ζ₁ ((n + 1 : ℕ) : ℤ) ω) := by
        ext ω; rw [hinner_eps]; simp; ring
      have h1 : (∫ ω, ζ₁ ((n + 1 : ℕ) : ℤ) ω * ζ₁ ((n + 1 : ℕ) : ℤ) ω ∂unitIntervalMeas) =
          1 := by
        simpa [ζ₁, u] using integral_trig_orthonormal
          (2 * Equiv.intEquivNat ((n + 1 : ℕ) : ℤ) + 1)
          (2 * Equiv.intEquivNat ((n + 1 : ℕ) : ℤ) + 1)
      rw [hfn, integral_const_mul, h1]
      norm_num [eta]
    · simp [hinner_eps, eta]
  have hint_prod_u : ∀ a b : ℕ, Integrable (fun ω ↦ u a ω * u b ω) unitIntervalMeas :=
    fun a b ↦ ((hu_cont a).mul (hu_cont b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : ∀ (g : ℕ → Set.Icc (0 : ℝ) 1 → ℝ),
      (∀ r, Integrable (g r) unitIntervalMeas) →
      ∀ N, Integrable (fun ω ↦ ∑ r ∈ Finset.range N, g r ω) unitIntervalMeas ∧
        (∫ ω, ∑ r ∈ Finset.range N, g r ω ∂unitIntervalMeas) =
          ∑ r ∈ Finset.range N, ∫ ω, g r ω ∂unitIntervalMeas := by
    intro g hg N
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ⟨ih.1.add (hg N), (integral_add ih.1 (hg N)).trans (by rw [ih.2])⟩
  have hseries_ortho : ∀ (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (idx : ℤ → ℕ)
      (n : ℕ) (m : ℕ) (hne : ∀ r : ℕ, idx ((n : ℤ) - r) ≠ m),
      ∫ ω, (c * ∑' r : ℕ, c ^ r * u (idx ((n : ℤ) - r)) ω) * u m ω ∂unitIntervalMeas = 0 := by
    intro c hc0 hc1 idx n m hne
    let F : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun N ω ↦
      ∑ r ∈ Finset.range N, (c * c ^ r) * (u (idx ((n : ℤ) - r)) ω * u m ω)
    have hF_prop : ∀ N, Integrable (F N) unitIntervalMeas ∧
        (∫ ω, F N ω ∂unitIntervalMeas) = ∑ r ∈ Finset.range N,
          ∫ ω, (c * c ^ r) * (u (idx ((n : ℤ) - r)) ω * u m ω) ∂unitIntervalMeas :=
      fun N ↦ hsum_int _ (fun r ↦ (hint_prod_u _ _).const_mul _) N
    have hF_bd : ∀ N ω, ‖F N ω‖ ≤ (2 * c) / (1 - c) := fun N ω ↦ by
      rw [Real.norm_eq_abs]
      calc |F N ω|
          ≤ ∑ r ∈ Finset.range N, |(c * c ^ r) * (u (idx ((n : ℤ) - r)) ω * u m ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range N, (2 * c) * c ^ r :=
            Finset.sum_le_sum fun r _ ↦ by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc0, abs_of_nonneg (pow_nonneg hc0.le r)]
              have h1 := hu_bound (idx ((n : ℤ) - r)) ω
              have h2 := hu_bound m ω
              have hu2 : |u (idx ((n : ℤ) - r)) ω| * |u m ω| ≤ 2 := by
                simpa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
                  mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg 2)
              calc c * c ^ r * (|u (idx ((n : ℤ) - r)) ω| * |u m ω|)
                  ≤ c * c ^ r * 2 := mul_le_mul_of_nonneg_left hu2 (by positivity)
                _ = (2 * c) * c ^ r := by ring
        _ = (2 * c) * ∑ r ∈ Finset.range N, c ^ r := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * c) * (1 - c)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ pow_nonneg hc0.le _)
                (summable_geometric_of_lt_one hc0.le hc1) |>.trans_eq
                (tsum_geometric_of_lt_one hc0.le hc1)) (by positivity)
        _ = (2 * c) / (1 - c) := by ring
    have hsumm : ∀ ω, Summable (fun r : ℕ ↦ c ^ r * u (idx ((n : ℤ) - r)) ω) := fun ω ↦
      .of_norm_bounded ((summable_geometric_of_lt_one hc0.le hc1).mul_left (Real.sqrt 2))
        fun r ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hc0.le r), mul_comm]
          exact mul_le_mul_of_nonneg_right (hu_bound _ _) (pow_nonneg hc0.le r)
    have hF_lim : ∀ᵐ ω ∂unitIntervalMeas, Tendsto (fun N ↦ F N ω) atTop
        (𝓝 ((c * ∑' r : ℕ, c ^ r * u (idx ((n : ℤ) - r)) ω) * u m ω)) := by
      refine .of_forall fun ω ↦ ?_
      have hts : (c * ∑' r : ℕ, c ^ r * u (idx ((n : ℤ) - r)) ω) * u m ω =
          ∑' r : ℕ, (c * c ^ r) * (u (idx ((n : ℤ) - r)) ω * u m ω) := by
        rw [← (hsumm ω).tsum_mul_left, ← ((hsumm ω).mul_left c).tsum_mul_right]
        exact tsum_congr fun r ↦ by ring
      rw [hts]
      exact ((hsumm ω).mul_left c |>.mul_right (u m ω) |>.congr
        fun r ↦ by ring).hasSum.tendsto_sum_nat
    have htend := tendsto_integral_of_dominated_convergence
      (fun _ ↦ (2 * c) / (1 - c)) (fun N ↦ (hF_prop N).1.aestronglyMeasurable)
      (integrable_const _) (fun N ↦ .of_forall (hF_bd N)) hF_lim
    have hzero : ∀ N, ∫ ω, F N ω ∂unitIntervalMeas = 0 := fun N ↦ by
      rw [(hF_prop N).2]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [integral_const_mul, integral_trig_orthonormal]
      split_ifs with h
      · exact absurd h (hne r)
      · ring
    simp_rw [hzero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have heps_past : ∀ j m, j < m → ∀ k,
      ∫ ω, ⟪χ j ω, φ k⟫_ℝ * ⟪eps m ω, φ k⟫_ℝ ∂unitIntervalMeas = 0 := by
    intro j m hjm k
    rcases k with _ | _ | k
    · have hfn : (fun ω ↦ ⟪χ j ω, φ 0⟫_ℝ * ⟪eps m ω, φ 0⟫_ℝ) = fun ω ↦
          (1 / 2 : ℝ) * (((1 / 2 : ℝ) * ∑' r : ℕ, (1 / 2 : ℝ) ^ r * ζ₀ ((j : ℤ) - r) ω) *
            ζ₀ m ω) := by
        ext ω; rw [hinner_χ, hinner_eps]; simp only [↓reduceIte]; dsimp only [X₀]; ring
      rw [hfn, integral_const_mul, hseries_ortho (1 / 2) (by norm_num) (by norm_num)
        (fun z ↦ 2 * Equiv.intEquivNat z) j (2 * Equiv.intEquivNat (m : ℤ)) (fun r heq ↦ by
          have hz : (j : ℤ) - r = m :=
            Equiv.intEquivNat.injective (Nat.mul_left_cancel (by norm_num) heq)
          omega), mul_zero]
    · have hfn : (fun ω ↦ ⟪χ j ω, φ 1⟫_ℝ * ⟪eps m ω, φ 1⟫_ℝ) = fun ω ↦
          (1 / 4 : ℝ) * (((1 / 4 : ℝ) * ∑' r : ℕ, (1 / 4 : ℝ) ^ r * ζ₁ ((j : ℤ) - r) ω) *
            ζ₁ m ω) := by
        ext ω; rw [hinner_χ, hinner_eps]; simp only [h10, ↓reduceIte]; dsimp only [X₁]; ring
      rw [hfn, integral_const_mul, hseries_ortho (1 / 4) (by norm_num) (by norm_num)
        (fun z ↦ 2 * Equiv.intEquivNat z + 1) j (2 * Equiv.intEquivNat (m : ℤ) + 1) (fun r heq ↦ by
          have h1 : Equiv.intEquivNat ((j : ℤ) - r) = Equiv.intEquivNat (m : ℤ) := by omega
          have hz : (j : ℤ) - r = m := Equiv.intEquivNat.injective h1
          omega), mul_zero]
    · simp [hinner_χ, hinner_eps]
  have har1_sq : ∀ (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (idx : ℤ → ℕ)
      (hidx : Function.Injective idx) (n : ℕ),
      ∫ ω, (c * ∑' m : ℕ, c ^ m * u (idx ((n : ℤ) - m)) ω) ^ 2 ∂unitIntervalMeas =
        c ^ 2 / (1 - c ^ 2) := by
    intro c hc0 hc1 idx hidx n
    let S : Set.Icc (0 : ℝ) 1 → ℝ := fun ω ↦ c * ∑' m : ℕ, c ^ m * u (idx ((n : ℤ) - m)) ω
    have hsumm : ∀ ω, Summable (fun m : ℕ ↦ c ^ m * u (idx ((n : ℤ) - m)) ω) := fun ω ↦
      .of_norm_bounded ((summable_geometric_of_lt_one hc0.le hc1).mul_left (Real.sqrt 2))
        fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hc0.le m), mul_comm]
          exact mul_le_mul_of_nonneg_right (hu_bound _ _) (pow_nonneg hc0.le m)
    have hS_cont : Continuous S := Continuous.const_mul
      (continuous_tsum (fun m ↦ (hu_cont _).const_mul _)
        ((summable_geometric_of_lt_one hc0.le hc1).mul_left (Real.sqrt 2)) fun m ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hc0.le m), mul_comm]
          exact mul_le_mul_of_nonneg_right (hu_bound _ _) (pow_nonneg hc0.le m)) _
    have hS_bd : ∀ ω, |S ω| ≤ Real.sqrt 2 * c / (1 - c) := fun ω ↦ by
      have habs : |∑' m : ℕ, c ^ m * u (idx ((n : ℤ) - m)) ω| ≤
          ∑' m : ℕ, Real.sqrt 2 * c ^ m := by
        refine (norm_tsum_le_tsum_norm (hsumm ω).norm).trans
          (Summable.tsum_le_tsum (fun m ↦ ?_) (hsumm ω).norm
            ((summable_geometric_of_lt_one hc0.le hc1).mul_left _))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hc0.le m), mul_comm]
        exact mul_le_mul_of_nonneg_right (hu_bound _ _) (pow_nonneg hc0.le m)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hc0.le hc1] at habs
      change |c * ∑' m : ℕ, c ^ m * u (idx ((n : ℤ) - m)) ω| ≤ _
      rw [abs_mul, abs_of_pos hc0]
      calc c * |∑' m : ℕ, c ^ m * u (idx ((n : ℤ) - m)) ω|
          ≤ c * (Real.sqrt 2 * (1 - c)⁻¹) := mul_le_mul_of_nonneg_left habs hc0.le
        _ = Real.sqrt 2 * c / (1 - c) := by ring
    have hterm : ∀ r : ℕ, ∫ ω, S ω * u (idx ((n : ℤ) - r)) ω ∂unitIntervalMeas = c * c ^ r := by
      intro r
      let G : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun N ω ↦
        ∑ s ∈ Finset.range N, (c * c ^ s) * (u (idx ((n : ℤ) - s)) ω * u (idx ((n : ℤ) - r)) ω)
      have hG_prop : ∀ N, Integrable (G N) unitIntervalMeas ∧
          (∫ ω, G N ω ∂unitIntervalMeas) = ∑ s ∈ Finset.range N,
            ∫ ω, (c * c ^ s) * (u (idx ((n : ℤ) - s)) ω * u (idx ((n : ℤ) - r)) ω)
              ∂unitIntervalMeas :=
        fun N ↦ hsum_int _ (fun s ↦ (hint_prod_u _ _).const_mul _) N
      have hG_bd : ∀ N ω, ‖G N ω‖ ≤ (2 * c) / (1 - c) := fun N ω ↦ by
        rw [Real.norm_eq_abs]
        calc |G N ω|
            ≤ ∑ s ∈ Finset.range N,
                |(c * c ^ s) * (u (idx ((n : ℤ) - s)) ω * u (idx ((n : ℤ) - r)) ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range N, (2 * c) * c ^ s :=
              Finset.sum_le_sum fun s _ ↦ by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc0, abs_of_nonneg (pow_nonneg hc0.le s)]
                have h1 := hu_bound (idx ((n : ℤ) - s)) ω
                have h2 := hu_bound (idx ((n : ℤ) - r)) ω
                have hu2 : |u (idx ((n : ℤ) - s)) ω| * |u (idx ((n : ℤ) - r)) ω| ≤ 2 := by
                  simpa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
                    mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg 2)
                calc c * c ^ s * (|u (idx ((n : ℤ) - s)) ω| * |u (idx ((n : ℤ) - r)) ω|)
                    ≤ c * c ^ s * 2 := mul_le_mul_of_nonneg_left hu2 (by positivity)
                  _ = (2 * c) * c ^ s := by ring
          _ = (2 * c) * ∑ s ∈ Finset.range N, c ^ s := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * c) * (1 - c)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ pow_nonneg hc0.le _)
                  (summable_geometric_of_lt_one hc0.le hc1) |>.trans_eq
                  (tsum_geometric_of_lt_one hc0.le hc1)) (by positivity)
          _ = (2 * c) / (1 - c) := by ring
      have hG_lim : ∀ᵐ ω ∂unitIntervalMeas, Tendsto (fun N ↦ G N ω) atTop
          (𝓝 (S ω * u (idx ((n : ℤ) - r)) ω)) := by
        refine .of_forall fun ω ↦ ?_
        have hts : S ω * u (idx ((n : ℤ) - r)) ω =
            ∑' s : ℕ, (c * c ^ s) * (u (idx ((n : ℤ) - s)) ω * u (idx ((n : ℤ) - r)) ω) := by
          dsimp only [S]
          rw [← (hsumm ω).tsum_mul_left, ← ((hsumm ω).mul_left c).tsum_mul_right]
          exact tsum_congr fun s ↦ by ring
        rw [hts]
        exact ((hsumm ω).mul_left c |>.mul_right (u (idx ((n : ℤ) - r)) ω) |>.congr
          fun s ↦ by ring).hasSum.tendsto_sum_nat
      have htend := tendsto_integral_of_dominated_convergence
        (fun _ ↦ (2 * c) / (1 - c)) (fun N ↦ (hG_prop N).1.aestronglyMeasurable)
        (integrable_const _) (fun N ↦ .of_forall (hG_bd N)) hG_lim
      have hG_eq : ∀ N, ∫ ω, G N ω ∂unitIntervalMeas =
          ∑ s ∈ Finset.range N, if s = r then c * c ^ s else 0 := fun N ↦ by
        rw [(hG_prop N).2]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_const_mul, integral_trig_orthonormal]
        split_ifs with h1 h2 h2
        · subst h2; ring
        · have hz : (n : ℤ) - s = (n : ℤ) - r := hidx h1
          exact absurd (by omega : s = r) h2
        · subst h2; exact absurd rfl h1
        · simp
      simp_rw [hG_eq] at htend
      have hsum_single : Summable (fun s : ℕ ↦ if s = r then c * c ^ s else 0) :=
        summable_of_ne_finset_zero (s := {r}) fun s hs ↦ by simp at hs; simp [hs]
      exact (tendsto_nhds_unique htend hsum_single.hasSum.tendsto_sum_nat).trans (tsum_ite_eq r _)
    let H : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun N ω ↦
      ∑ r ∈ Finset.range N, (c * c ^ r) * (S ω * u (idx ((n : ℤ) - r)) ω)
    have hH_prop : ∀ N, Integrable (H N) unitIntervalMeas ∧
        (∫ ω, H N ω ∂unitIntervalMeas) =
          ∑ r ∈ Finset.range N,
            ∫ ω, (c * c ^ r) * (S ω * u (idx ((n : ℤ) - r)) ω) ∂unitIntervalMeas :=
      fun N ↦ hsum_int _ (fun r ↦ (hS_cont.mul (hu_cont _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.const_mul _) N
    let Mbd : ℝ := (Real.sqrt 2 * c / (1 - c)) ^ 2
    have hH_bd : ∀ N ω, ‖H N ω‖ ≤ Mbd := fun N ω ↦ by
      rw [Real.norm_eq_abs]
      calc |H N ω|
          ≤ ∑ r ∈ Finset.range N,
              |(c * c ^ r) * (S ω * u (idx ((n : ℤ) - r)) ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range N, (c * (Real.sqrt 2 * (Real.sqrt 2 * c / (1 - c)))) * c ^ r :=
            Finset.sum_le_sum fun r _ ↦ by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc0, abs_of_nonneg (pow_nonneg hc0.le r)]
              have h1 := hS_bd ω
              have h2 := hu_bound (idx ((n : ℤ) - r)) ω
              have h12 : |S ω| * |u (idx ((n : ℤ) - r)) ω| ≤
                  Real.sqrt 2 * (Real.sqrt 2 * c / (1 - c)) := by
                simpa [mul_comm] using
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt 2 * c / (1 - c))
              calc c * c ^ r * (|S ω| * |u (idx ((n : ℤ) - r)) ω|)
                  ≤ c * c ^ r * (Real.sqrt 2 * (Real.sqrt 2 * c / (1 - c))) :=
                    mul_le_mul_of_nonneg_left h12 (by positivity)
                _ = (c * (Real.sqrt 2 * (Real.sqrt 2 * c / (1 - c)))) * c ^ r := by ring
        _ = (c * (Real.sqrt 2 * (Real.sqrt 2 * c / (1 - c)))) * ∑ r ∈ Finset.range N, c ^ r :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (c * (Real.sqrt 2 * (Real.sqrt 2 * c / (1 - c)))) * (1 - c)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ pow_nonneg hc0.le _)
                (summable_geometric_of_lt_one hc0.le hc1) |>.trans_eq
                (tsum_geometric_of_lt_one hc0.le hc1))
              (mul_nonneg hc0.le (mul_nonneg (Real.sqrt_nonneg 2)
                (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hc0.le) (sub_nonneg.2 hc1.le))))
        _ = Mbd := by
            dsimp only [Mbd]
            rw [div_eq_mul_inv (Real.sqrt 2 * c)]
            ring_nf
    have hH_lim : ∀ᵐ ω ∂unitIntervalMeas, Tendsto (fun N ↦ H N ω) atTop (𝓝 (S ω ^ 2)) := by
      refine .of_forall fun ω ↦ ?_
      have hts : S ω ^ 2 = ∑' r : ℕ, (c * c ^ r) * (S ω * u (idx ((n : ℤ) - r)) ω) := by
        calc S ω ^ 2 = S ω * (c * ∑' r : ℕ, c ^ r * u (idx ((n : ℤ) - r)) ω) := by
              rw [sq]
          _ = (c * S ω) * ∑' r : ℕ, c ^ r * u (idx ((n : ℤ) - r)) ω := by ring
          _ = ∑' r : ℕ, (c * S ω) * (c ^ r * u (idx ((n : ℤ) - r)) ω) := by
              rw [← (hsumm ω).tsum_mul_left]
          _ = ∑' r : ℕ, (c * c ^ r) * (S ω * u (idx ((n : ℤ) - r)) ω) :=
              tsum_congr fun r ↦ by ring
      rw [hts]
      exact ((hsumm ω).mul_left (c * S ω) |>.congr fun r ↦ by ring).hasSum.tendsto_sum_nat
    have htend := tendsto_integral_of_dominated_convergence
      (fun _ ↦ Mbd) (fun N ↦ (hH_prop N).1.aestronglyMeasurable)
      (integrable_const _) (fun N ↦ .of_forall (hH_bd N)) hH_lim
    have hH_eq : ∀ N, ∫ ω, H N ω ∂unitIntervalMeas =
        c ^ 2 * ∑ r ∈ Finset.range N, (c ^ 2) ^ r := fun N ↦ by
      rw [(hH_prop N).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, hterm]
      ring
    simp_rw [hH_eq] at htend
    have hrhs : Tendsto (fun N ↦ c ^ 2 * ∑ r ∈ Finset.range N, (c ^ 2) ^ r) atTop
        (𝓝 (c ^ 2 / (1 - c ^ 2))) := by
      have hgeo :=
        (summable_geometric_of_lt_one (sq_nonneg c) (by nlinarith)).hasSum.tendsto_sum_nat
      simpa [tsum_geometric_of_lt_one (sq_nonneg c) (by nlinarith), div_eq_mul_inv] using
        hgeo.const_mul (c ^ 2)
    exact tendsto_nhds_unique htend hrhs
  have hstat : ∀ n k,
      ∫ ω, ⟪χ (n + 1) ω, φ k⟫_ℝ ^ 2 ∂unitIntervalMeas =
        ∫ ω, ⟪χ n ω, φ k⟫_ℝ ^ 2 ∂unitIntervalMeas := by
    intro n k
    rcases k with _ | _ | k
    · simp only [hinner_χ, ↓reduceIte]
      have h0 : ∀ m, ∫ ω, X₀ m ω ^ 2 ∂unitIntervalMeas = (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) :=
        fun m ↦ har1_sq (1 / 2) (by norm_num) (by norm_num) (fun z ↦ 2 * Equiv.intEquivNat z)
          (fun a b h ↦ Equiv.intEquivNat.injective (Nat.mul_left_cancel (by norm_num) h)) m
      rw [h0 (n + 1), h0 n]
    · simp only [hinner_χ, h10, ↓reduceIte]
      have h1 : ∀ m, ∫ ω, X₁ m ω ^ 2 ∂unitIntervalMeas = (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4 : ℝ) ^ 2) :=
        fun m ↦ har1_sq (1 / 4) (by norm_num) (by norm_num) (fun z ↦ 2 * Equiv.intEquivNat z + 1)
          (fun a b h ↦ Equiv.intEquivNat.injective
            (Nat.mul_left_cancel (by norm_num) (Nat.succ.inj h))) m
      rw [h1 (n + 1), h1 n]
    · simp [hinner_χ]
  exact ⟨φ, lam, eta, ⟨hlam_nn, hlam_le, by norm_num, χ, eps, hχ_memLp, heps_memLp, hrec,
    heps_var, heps_past, hstat⟩, rfl, rfl, rfl, rfl⟩

end FAR1ProcessWitness

end Papers.arxiv_2601_20812

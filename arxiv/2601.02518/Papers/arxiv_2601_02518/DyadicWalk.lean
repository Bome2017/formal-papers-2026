module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# Dyadic Cayley Walk, Doubling Lemma, and Fourier Diagonalization

Formalization of Section 4.1 (, , and spectral
diagonalization of the half-lazy dyadic Cayley walk on `Subgroup.zpowers b ⊆ (ZMod N)ˣ`) of
Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez (`arXiv:2601.02518v1`).

## Main declarations

- `Papers.arxiv_2601_02518.isProbDist_dyadicStepDist`,
  `Papers.arxiv_2601_02518.isStochasticMatrix_dyadicWalkMatrix`,
  `Papers.arxiv_2601_02518.isSymm_dyadicWalkMatrix`,
  `Papers.arxiv_2601_02518.isStochasticMatrix_dyadicHalfLazyMatrix`: `groupWalkMatrix` and
  `Matrix.lazyChain` stochasticity and symmetry bridges for the dyadic walk.
- `Papers.arxiv_2601_02518.dyadicWalkMatrix_mulVec`,
  `Papers.arxiv_2601_02518.dyadicHalfLazyMatrix_mulVec`,
  `Papers.arxiv_2601_02518.dyadicHeatKernel_nonneg`,
  `Papers.arxiv_2601_02518.sum_dyadicHeatKernel`: local averaging and heat-kernel probability
  distribution properties.
- `Papers.arxiv_2601_02518.exists_dyadic_mul_mod_mem_middle_half`,
  `Papers.arxiv_2601_02518.exists_dyadic_cos_nonpos`: doubling lemma guaranteeing a residue in
  `[r / 4, 3 * r / 4]` and a nonpositive cosine term.
- `Papers.arxiv_2601_02518.dyadicWalkEig`,
  `Papers.arxiv_2601_02518.dyadicHalfLazyEig`,
  `Papers.arxiv_2601_02518.dyadicWalkEig_le_sub_inv`,
  `Papers.arxiv_2601_02518.dyadicHalfLazyEig_le_sub_inv`: explicit Fourier eigenvalues and
  spectral gap bounds on `Subgroup.zpowers b`.
- `Papers.arxiv_2601_02518.dyadicHeatKernel_pow_eq`,
  `Papers.arxiv_2601_02518.dyadicHeatKernel_one_eq`,
  `Papers.arxiv_2601_02518.tendsto_dyadicHeatKernel`: exact spectral representation and
  convergence to the uniform stationary distribution `1 / orderOf b`.

## Source correspondence

Corresponds to Section 4.1 of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open scoped BigOperators Matrix
open ProbabilityTheory

/-! ### `groupWalkMatrix` and `Matrix.lazyChain` properties of the dyadic walk -/

/-- Every entry of `dyadicStepDist N b` is nonnegative. -/
theorem dyadicStepDist_nonneg (N : ℕ) (b : (ZMod N)ˣ) (s : Subgroup.zpowers b) :
    0 ≤ dyadicStepDist N b s := by
  rw [dyadicStepDist_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- The step distribution `dyadicStepDist N b` sums to `1` over `Subgroup.zpowers b`. -/
@[simp] theorem sum_dyadicStepDist {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) :
    ∑ s : Subgroup.zpowers b, dyadicStepDist N b s = 1 := by
  classical
  simp only [dyadicStepDist_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t : ℕ,
      ∑ s : Subgroup.zpowers b,
        ((if s = dyadicStep b t then (1 : ℝ) else 0) +
          (if s = (dyadicStep b t)⁻¹ then (1 : ℝ) else 0)) = 2 := fun t ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : (Nat.log 2 N : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

/-- `dyadicStepDist N b` is a probability distribution on `Subgroup.zpowers b`. -/
theorem isProbDist_dyadicStepDist {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) :
    IsProbDist (dyadicStepDist N b) :=
  ⟨dyadicStepDist_nonneg N b, sum_dyadicStepDist b⟩

/-- `dyadicWalkMatrix N b` is a stochastic matrix via `isStochasticMatrix_groupWalkMatrix`. -/
theorem isStochasticMatrix_dyadicWalkMatrix {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) :
    IsStochasticMatrix (dyadicWalkMatrix N b) := by
  rw [dyadicWalkMatrix_def]
  exact isStochasticMatrix_groupWalkMatrix (isProbDist_dyadicStepDist b)

/-- `dyadicWalkMatrix N b` is symmetric because `dyadicStepDist N b` is inverse-invariant. -/
theorem isSymm_dyadicWalkMatrix (N : ℕ) (b : (ZMod N)ˣ) :
    (dyadicWalkMatrix N b).IsSymm := by
  rw [dyadicWalkMatrix_def, isSymm_groupWalkMatrix_iff]
  intro s
  simp only [dyadicStepDist_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : s⁻¹ = dyadicStep b t ↔ s = (dyadicStep b t)⁻¹ := inv_eq_iff_eq_inv
  have h2 : s⁻¹ = (dyadicStep b t)⁻¹ ↔ s = dyadicStep b t := inv_inj
  simp [h1, h2, add_comm]

/-- `dyadicHalfLazyMatrix N b` is a stochastic matrix via `Matrix.isStochasticMatrix_lazyChain`. -/
theorem isStochasticMatrix_dyadicHalfLazyMatrix {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) :
    IsStochasticMatrix (dyadicHalfLazyMatrix N b) := by
  rw [dyadicHalfLazyMatrix_eq_lazyChain]
  exact Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_dyadicWalkMatrix b)

/-! ### Local averaging and heat-kernel probability properties -/

/-- Every entry of `dyadicWalkMatrix N b` is nonnegative. -/
theorem dyadicWalkMatrix_nonneg (N : ℕ) (b : (ZMod N)ˣ) (x y : Subgroup.zpowers b) :
    0 ≤ dyadicWalkMatrix N b x y := by
  rw [dyadicWalkMatrix_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Concrete local averaging action of `dyadicWalkMatrix N b` on functions
`p : Subgroup.zpowers b → ℝ`. -/
theorem dyadicWalkMatrix_mulVec {N : ℕ} [NeZero N] (b : (ZMod N)ˣ)
    (p : Subgroup.zpowers b → ℝ) (x : Subgroup.zpowers b) :
    (dyadicWalkMatrix N b *ᵥ p) x =
      (1 / (2 * (Nat.log 2 N + 2 : ℝ))) *
        ∑ t ∈ Finset.range (Nat.log 2 N + 2),
          (p (x * dyadicStep b t) + p (x * (dyadicStep b t)⁻¹)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, dyadicWalkMatrix_apply]
  have h1 :
      ∑ y : Subgroup.zpowers b,
        (1 / (2 * ((Nat.log 2 N : ℝ) + 2))) *
          (∑ t ∈ Finset.range (Nat.log 2 N + 2),
            ((if y = x * dyadicStep b t then (1 : ℝ) else 0) +
              if y = x * (dyadicStep b t)⁻¹ then (1 : ℝ) else 0)) * p y =
      (1 / (2 * ((Nat.log 2 N : ℝ) + 2))) *
        ∑ y : Subgroup.zpowers b, ∑ t ∈ Finset.range (Nat.log 2 N + 2),
          (((if y = x * dyadicStep b t then (1 : ℝ) else 0) +
            if y = x * (dyadicStep b t)⁻¹ then (1 : ℝ) else 0) * p y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_assoc, Finset.sum_mul]
  rw [h1, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every entry of `dyadicHalfLazyMatrix N b` is nonnegative. -/
theorem dyadicHalfLazyMatrix_nonneg (N : ℕ) (b : (ZMod N)ˣ)
    (x y : Subgroup.zpowers b) :
    0 ≤ dyadicHalfLazyMatrix N b x y := by
  rw [dyadicHalfLazyMatrix_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have h1 : (0 : ℝ) ≤ (1 : Matrix (Subgroup.zpowers b) (Subgroup.zpowers b) ℝ) x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Matrix.one_apply_ne hxy]
  linarith [dyadicWalkMatrix_nonneg N b x y]

/-- Action of `dyadicHalfLazyMatrix N b` on a vector `p : Subgroup.zpowers b → ℝ`. -/
theorem dyadicHalfLazyMatrix_mulVec {N : ℕ} [NeZero N] (b : (ZMod N)ˣ)
    (p : Subgroup.zpowers b → ℝ) (x : Subgroup.zpowers b) :
    (dyadicHalfLazyMatrix N b *ᵥ p) x =
      (1 / 2 : ℝ) * (p x + (dyadicWalkMatrix N b *ᵥ p) x) := by
  rw [dyadicHalfLazyMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  simp

/-- The sum of the entries of `dyadicWalkMatrix N b *ᵥ p` equals the sum of the entries of `p`. -/
theorem sum_dyadicWalkMatrix_mulVec {N : ℕ} [NeZero N] (b : (ZMod N)ˣ)
    (p : Subgroup.zpowers b → ℝ) :
    ∑ x : Subgroup.zpowers b, (dyadicWalkMatrix N b *ᵥ p) x = ∑ x : Subgroup.zpowers b, p x := by
  simp_rw [dyadicWalkMatrix_mulVec]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ t : ℕ,
      ∑ x : Subgroup.zpowers b, (p (x * dyadicStep b t) + p (x * (dyadicStep b t)⁻¹)) =
        2 * ∑ x : Subgroup.zpowers b, p x := fun t ↦ by
    rw [Finset.sum_add_distrib]
    have hpos : ∑ x : Subgroup.zpowers b, p (x * dyadicStep b t) = ∑ x, p x :=
      Equiv.sum_comp (Equiv.mulRight (dyadicStep b t)) p
    have hneg : ∑ x : Subgroup.zpowers b, p (x * (dyadicStep b t)⁻¹) = ∑ x, p x :=
      Equiv.sum_comp (Equiv.mulRight (dyadicStep b t)⁻¹) p
    rw [hpos, hneg, two_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : (Nat.log 2 N : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

/-- The sum of the entries of `dyadicHalfLazyMatrix N b *ᵥ p` equals the sum of the entries
of `p`. -/
theorem sum_dyadicHalfLazyMatrix_mulVec {N : ℕ} [NeZero N] (b : (ZMod N)ˣ)
    (p : Subgroup.zpowers b → ℝ) :
    ∑ x : Subgroup.zpowers b, (dyadicHalfLazyMatrix N b *ᵥ p) x =
      ∑ x : Subgroup.zpowers b, p x := by
  simp_rw [dyadicHalfLazyMatrix_mulVec]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dyadicWalkMatrix_mulVec]
  ring

/-- At `n = 0`, `dyadicHeatKernel N b 0` is the Dirac mass at `1`. -/
@[simp] lemma dyadicHeatKernel_zero (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) :
    dyadicHeatKernel N b 0 = Pi.single 1 1 := by
  rw [dyadicHeatKernel_def, pow_zero, Matrix.one_mulVec]

/-- One-step recursion for the discrete-time heat kernel `dyadicHeatKernel N b`. -/
lemma dyadicHeatKernel_succ (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (n : ℕ) :
    dyadicHeatKernel N b (n + 1) =
      dyadicHalfLazyMatrix N b *ᵥ dyadicHeatKernel N b n := by
  rw [dyadicHeatKernel_def, dyadicHeatKernel_def, pow_succ', Matrix.mulVec_mulVec]

/-- Every entry of `dyadicHeatKernel N b t` is nonnegative. -/
theorem dyadicHeatKernel_nonneg (N : ℕ) [NeZero N] (b : (ZMod N)ˣ)
    (t : ℕ) (x : Subgroup.zpowers b) :
    0 ≤ dyadicHeatKernel N b t x := by
  induction t generalizing x with
  | zero =>
    rw [dyadicHeatKernel_zero]
    by_cases hx : x = 1
    · subst hx; simp
    · simp [Pi.single_eq_of_ne hx]
  | succ t ih =>
    rw [dyadicHeatKernel_succ, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (dyadicHalfLazyMatrix_nonneg N b x y) (ih y)

/-- The heat kernel `dyadicHeatKernel N b t` is a probability distribution on
`Subgroup.zpowers b`. -/
@[simp] theorem sum_dyadicHeatKernel (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    ∑ x : Subgroup.zpowers b, dyadicHeatKernel N b t x = 1 := by
  induction t with
  | zero => rw [dyadicHeatKernel_zero]; simp
  | succ t ih => rw [dyadicHeatKernel_succ, sum_dyadicHalfLazyMatrix_mulVec, ih]

/-! ### Doubling lemma -/

/-- Doubling lemma: if `r < 2 ^ M` and `1 ≤ k < r`, then some dyadic multiple `k * 2 ^ t` with
`0 ≤ t ≤ M` has least nonnegative residue modulo `r` in the middle half `[r / 4, 3 * r / 4]`. -/
theorem exists_dyadic_mul_mod_mem_middle_half {r M k : ℕ}
    (hM : r < 2 ^ M) (hk1 : 1 ≤ k) (hkr : k < r) :
    ∃ t ≤ M, (r : ℝ) / 4 ≤ ((k * 2 ^ t % r : ℕ) : ℝ) ∧
      ((k * 2 ^ t % r : ℕ) : ℝ) ≤ 3 * (r : ℝ) / 4 := by
  by_contra h
  push Not at h
  let a : ℕ → ℕ := fun t ↦ k * 2 ^ t % r
  let d : ℕ → ℕ := fun t ↦ min (a t) (r - a t)
  have houtside : ∀ t ≤ M, 4 * a t < r ∨ 3 * r < 4 * a t := by
    intro t ht
    by_cases hlt : ((a t : ℕ) : ℝ) < (r : ℝ) / 4
    · left; exact_mod_cast (show (4 : ℝ) * ((a t : ℕ) : ℝ) < (r : ℝ) by linarith)
    · right
      have hgt := h t ht (not_lt.mp hlt)
      exact_mod_cast (show (3 : ℝ) * (r : ℝ) < (4 : ℝ) * ((a t : ℕ) : ℝ) by linarith)
  have ha_lt : ∀ t, a t < r := fun t ↦ Nat.mod_lt _ (by omega)
  have ha_step : ∀ t, a (t + 1) = (2 * a t) % r := fun t ↦ by
    dsimp [a]
    rw [pow_succ, ← mul_assoc, mul_comm (k * 2 ^ t) 2, Nat.mul_mod, Nat.mul_mod 2, Nat.mod_mod]
  have hd_step : ∀ t, t < M → d (t + 1) = 2 * d t := by
    intro t ht
    have hlt := ha_lt t
    rcases houtside t (Nat.le_of_lt ht) with hlow | hhigh
    · have ha1 : a (t + 1) = 2 * a t := by rw [ha_step t, Nat.mod_eq_of_lt (by omega)]
      have hd0 : d t = a t := Nat.min_eq_left (by omega)
      have hd1 : d (t + 1) = a (t + 1) := by dsimp [d]; rw [Nat.min_eq_left]; omega
      rw [hd1, ha1, hd0]
    · have ha1 : a (t + 1) = 2 * a t - r := by
        rw [ha_step t]
        have hsub : 2 * a t = (2 * a t - r) + r := by omega
        calc 2 * a t % r = ((2 * a t - r) + r) % r := congrArg (· % r) hsub
          _ = (2 * a t - r) % r := Nat.add_mod_right _ _
          _ = 2 * a t - r := Nat.mod_eq_of_lt (by omega)
      have hd0 : d t = r - a t := Nat.min_eq_right (by omega)
      have hd1 : d (t + 1) = r - a (t + 1) := by dsimp [d]; rw [Nat.min_eq_right]; omega
      rw [hd1, ha1, hd0]; omega
  have hd_pow : ∀ t ≤ M, d t = 2 ^ t * d 0 := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; rw [hd_step t (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht), pow_succ']; ring
  have hd0_ge : 1 ≤ d 0 := by
    have ha0 : a 0 = k := by dsimp [a]; simpa using Nat.mod_eq_of_lt hkr
    dsimp [d]; rw [ha0]; exact le_min hk1 (by omega)
  have hdM_ge : 2 ^ M ≤ d M := by
    rw [hd_pow M le_rfl]
    calc 2 ^ M = 2 ^ M * 1 := (mul_one _).symm
      _ ≤ 2 ^ M * d 0 := Nat.mul_le_mul_left _ hd0_ge
  have hdM_lt : 4 * d M < r := by
    have hlt := ha_lt M
    rcases houtside M le_rfl with hlow | hhigh
    · rw [show d M = a M from Nat.min_eq_left (by omega)]; exact hlow
    · rw [show d M = r - a M from Nat.min_eq_right (by omega)]; omega
  omega

/-- Cosine consequence of the doubling lemma: if `r < 2 ^ M` and `1 ≤ k < r`, then some
`t ≤ M` satisfies `Real.cos (2 * Real.pi * k * 2 ^ t / r) ≤ 0`. -/
theorem exists_dyadic_cos_nonpos {r M k : ℕ}
    (hM : r < 2 ^ M) (hk1 : 1 ≤ k) (hkr : k < r) :
    ∃ t ≤ M, Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ)) ≤ 0 := by
  obtain ⟨t, ht, hlo, hhi⟩ := exists_dyadic_mul_mod_mem_middle_half hM hk1 hkr
  refine ⟨t, ht, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hk1).trans hkr
  set q : ℕ := k * 2 ^ t / r
  set rem : ℕ := k * 2 ^ t % r
  have hdivR : (k : ℝ) * (2 ^ t : ℝ) = (rem : ℝ) + (r : ℝ) * (q : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (k * 2 ^ t) r).symm
  have hangle :
      2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ) =
        2 * Real.pi * (rem : ℝ) / (r : ℝ) + (q : ℕ) * (2 * Real.pi) := by
    rw [mul_assoc (2 * Real.pi), hdivR]
    field_simp [hr_pos.ne']
  rw [hangle, Real.cos_add_nat_mul_two_pi]
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · rw [le_div_iff₀ hr_pos]
    linarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  · rw [div_le_iff₀ hr_pos]
    linarith [mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-! ### Explicit Fourier eigenvalues and spectral expansion -/

/-- Simple dyadic walk eigenvalue `μ_k = (1 / (M + 1)) * ∑_{t=0}^M cos(2π k 2^t / r)`. -/
noncomputable def dyadicWalkEig (r M k : ℕ) : ℝ :=
  (1 / ((M : ℝ) + 1)) *
    ∑ t ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ))

/-- Unfolding lemma for `dyadicWalkEig`. -/
lemma dyadicWalkEig_def (r M k : ℕ) :
    dyadicWalkEig r M k =
      (1 / ((M : ℝ) + 1)) *
        ∑ t ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ)) := by
  unfold dyadicWalkEig; rfl

/-- Half-lazy dyadic walk eigenvalue `λ_k = (1 + μ_k) / 2`. -/
noncomputable def dyadicHalfLazyEig (r M k : ℕ) : ℝ :=
  (1 + dyadicWalkEig r M k) / 2

/-- Unfolding lemma for `dyadicHalfLazyEig`. -/
lemma dyadicHalfLazyEig_def (r M k : ℕ) :
    dyadicHalfLazyEig r M k = (1 + dyadicWalkEig r M k) / 2 := by
  unfold dyadicHalfLazyEig; rfl

/-- Trivial mode eigenvalue of `dyadicWalkEig` equals `1`. -/
@[simp] lemma dyadicWalkEig_zero (r M : ℕ) : dyadicWalkEig r M 0 = 1 := by
  rw [dyadicWalkEig_def]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hpos : (M : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

/-- Trivial mode eigenvalue of `dyadicHalfLazyEig` equals `1`. -/
@[simp] lemma dyadicHalfLazyEig_zero (r M : ℕ) : dyadicHalfLazyEig r M 0 = 1 := by
  rw [dyadicHalfLazyEig_def, dyadicWalkEig_zero]
  norm_num

/-- Each simple-walk eigenvalue lies in `[-1, 1]`. -/
theorem dyadicWalkEig_mem_Icc (r M k : ℕ) :
    -1 ≤ dyadicWalkEig r M k ∧ dyadicWalkEig r M k ≤ 1 := by
  rw [dyadicWalkEig_def]
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  constructor
  · have hsum : -((M : ℝ) + 1) ≤
        ∑ t ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ)) := by
      calc -((M : ℝ) + 1) = ∑ _t ∈ Finset.range (M + 1), (-1 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ Real.neg_one_le_cos _
    calc (-1 : ℝ) = (1 / ((M : ℝ) + 1)) * (-((M : ℝ) + 1)) := by field_simp [hM.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  · have hsum :
        ∑ t ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ)) ≤
          (M : ℝ) + 1 := by
      calc _ ≤ ∑ _t ∈ Finset.range (M + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Real.cos_le_one _
        _ = (M : ℝ) + 1 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (1 / ((M : ℝ) + 1)) * ((M : ℝ) + 1) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hM.ne']

/-- Each half-lazy eigenvalue lies in `[0, 1]`. -/
theorem dyadicHalfLazyEig_mem_Icc (r M k : ℕ) :
    0 ≤ dyadicHalfLazyEig r M k ∧ dyadicHalfLazyEig r M k ≤ 1 := by
  rw [dyadicHalfLazyEig_def]
  have ⟨hlo, hhi⟩ := dyadicWalkEig_mem_Icc r M k
  constructor <;> linarith

/-- Spectral gap bound for `dyadicWalkEig`: if `r < 2 ^ M` and `1 ≤ k < r`, then
`dyadicWalkEig r M k ≤ 1 - 1 / (M + 1)`. -/
theorem dyadicWalkEig_le_sub_inv {r M k : ℕ}
    (hM : r < 2 ^ M) (hk1 : 1 ≤ k) (hkr : k < r) :
    dyadicWalkEig r M k ≤ 1 - 1 / ((M : ℝ) + 1) := by
  obtain ⟨t0, ht0, hcos0⟩ := exists_dyadic_cos_nonpos hM hk1 hkr
  have ht0_mem : t0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht0)
  rw [dyadicWalkEig_def]
  have hsum :
      ∑ t ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ)) ≤
        (M : ℝ) := by
    rw [← Finset.add_sum_erase _ _ ht0_mem]
    have herase :
        ∑ t ∈ (Finset.range (M + 1)).erase t0,
          Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ)) ≤ (M : ℝ) := by
      calc _ ≤ ∑ _t ∈ (Finset.range (M + 1)).erase t0, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Real.cos_le_one _
        _ = ((Finset.range (M + 1)).erase t0).card := by simp
        _ = (M : ℝ) := by rw [Finset.card_erase_of_mem ht0_mem, Finset.card_range]; simp
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  calc (1 / ((M : ℝ) + 1)) *
        ∑ t ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (r : ℝ))
      ≤ (1 / ((M : ℝ) + 1)) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 - 1 / ((M : ℝ) + 1) := by field_simp [hMpos.ne']; ring

/-- Spectral gap bound for `dyadicHalfLazyEig`: if `r < 2 ^ M` and `1 ≤ k < r`, then
`dyadicHalfLazyEig r M k ≤ 1 - 1 / (2 * (M + 1))`. -/
theorem dyadicHalfLazyEig_le_sub_inv {r M k : ℕ}
    (hM : r < 2 ^ M) (hk1 : 1 ≤ k) (hkr : k < r) :
    dyadicHalfLazyEig r M k ≤ 1 - 1 / (2 * ((M : ℝ) + 1)) := by
  rw [dyadicHalfLazyEig_def]
  have hmu := dyadicWalkEig_le_sub_inv hM hk1 hkr
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hring : (1 + (1 - 1 / ((M : ℝ) + 1))) / 2 = 1 - 1 / (2 * ((M : ℝ) + 1)) := by
    field_simp [hMpos.ne']; ring
  linarith

private noncomputable def zpowersChar {N : ℕ} (b : (ZMod N)ˣ) {hfin : IsOfFinOrder b} (k : ℕ)
    (x : Subgroup.zpowers b) : ℂ :=
  let e := finEquivZPowers hfin
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((e.symm x : ℕ) : ℂ) / (orderOf b : ℂ))

private lemma zpowers_eq_pow_symm {N : ℕ} (b : (ZMod N)ˣ) (hfin : IsOfFinOrder b)
    (x : Subgroup.zpowers b) :
    let e := finEquivZPowers hfin
    x = ⟨b ^ (e.symm x : ℕ), Subgroup.npow_mem_zpowers b (e.symm x : ℕ)⟩ := by
  intro e
  apply Subtype.ext
  simpa only [e, finEquivZPowers_apply] using congrArg Subtype.val (e.apply_symm_apply x).symm

private lemma zpowersChar_pow {N : ℕ} (b : (ZMod N)ˣ) (hfin : IsOfFinOrder b) (k j : ℕ) :
    zpowersChar b (hfin := hfin) k ⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (orderOf b : ℂ)) := by
  set r := orderOf b
  have hr_pos : 0 < r := hfin.orderOf_pos
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  let e := finEquivZPowers hfin
  have hsymm : (e.symm ⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ : ℕ) = j % r := by
    have hmod : (⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ : Subgroup.zpowers b) =
        e ⟨j % r, Nat.mod_lt j hr_pos⟩ := by
      apply Subtype.ext
      simp only [e, finEquivZPowers_apply]
      exact (pow_mod_orderOf b j).symm
    rw [hmod, Equiv.symm_apply_apply]
  dsimp only [zpowersChar]
  rw [hsymm]
  have hdivC : (j : ℂ) = ((j % r : ℕ) : ℂ) + (r : ℂ) * ((j / r : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div j r).symm
  have harg :
      2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (r : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * ((j % r : ℕ) : ℂ) / (r : ℂ) +
          ((k * (j / r) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdivC]; push_cast; field_simp [hr_ne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma zpowersChar_mul_step {N : ℕ} (b : (ZMod N)ˣ) (hfin : IsOfFinOrder b) (k : ℕ)
    (x : Subgroup.zpowers b) (s : ℕ) :
    zpowersChar b (hfin := hfin) k
        (x * ⟨b ^ s, Subgroup.npow_mem_zpowers b s⟩) =
      zpowersChar b (hfin := hfin) k x *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ) / (orderOf b : ℂ)) := by
  let e := finEquivZPowers hfin
  set j : ℕ := (e.symm x : ℕ)
  have hx : x = ⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ := zpowers_eq_pow_symm b hfin x
  have hmul : x * ⟨b ^ s, Subgroup.npow_mem_zpowers b s⟩ =
      ⟨b ^ (j + s), Subgroup.npow_mem_zpowers b (j + s)⟩ := by
    rw [hx]; apply Subtype.ext; simp [pow_add]
  rw [hmul, hx, zpowersChar_pow, zpowersChar_pow, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma zpowersChar_mul_inv_step {N : ℕ} (b : (ZMod N)ˣ) (hfin : IsOfFinOrder b) (k : ℕ)
    (x : Subgroup.zpowers b) (s : ℕ) :
    zpowersChar b (hfin := hfin) k
        (x * (⟨b ^ s, Subgroup.npow_mem_zpowers b s⟩)⁻¹) =
      zpowersChar b (hfin := hfin) k x *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ) / (orderOf b : ℂ))) := by
  have h1 := zpowersChar_mul_step b hfin k (x * (⟨b ^ s, Subgroup.npow_mem_zpowers b s⟩)⁻¹) s
  rw [inv_mul_cancel_right] at h1
  rw [h1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

private noncomputable def zpowersCos {N : ℕ} (b : (ZMod N)ˣ) (hfin : IsOfFinOrder b) (k : ℕ)
    (x : Subgroup.zpowers b) : ℝ :=
  (zpowersChar b (hfin := hfin) k x).re

private lemma zpowersCos_pow {N : ℕ} (b : (ZMod N)ˣ) (hfin : IsOfFinOrder b) (k j : ℕ) :
    zpowersCos b hfin k ⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ =
      Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (orderOf b : ℝ)) := by
  unfold zpowersCos
  rw [zpowersChar_pow]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) * (j : ℝ) / (orderOf b : ℝ)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (j : ℂ) / (orderOf b : ℂ) =
        (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp [Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma dyadicWalkMatrix_mulVec_zpowersCos {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (k : ℕ) :
    dyadicWalkMatrix N b *ᵥ zpowersCos b (isOfFinOrder_of_finite b) k =
      dyadicWalkEig (orderOf b) (Nat.log 2 N + 1) k •
        zpowersCos b (isOfFinOrder_of_finite b) k := by
  ext x
  rw [dyadicWalkMatrix_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, dyadicWalkEig_def]
  have hterm : ∀ t : ℕ,
      zpowersCos b (isOfFinOrder_of_finite b) k (x * dyadicStep b t) +
          zpowersCos b (isOfFinOrder_of_finite b) k (x * (dyadicStep b t)⁻¹) =
        2 * Real.cos (2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (orderOf b : ℝ)) *
          zpowersCos b (isOfFinOrder_of_finite b) k x := fun t ↦ by
    unfold zpowersCos
    rw [← Complex.add_re]
    have hstep : dyadicStep b t = ⟨b ^ (2 ^ t), Subgroup.npow_mem_zpowers b (2 ^ t)⟩ := by
      rw [dyadicStep_def]
    rw [hstep, zpowersChar_mul_step, zpowersChar_mul_inv_step, ← mul_add]
    set θ : ℝ := 2 * Real.pi * (k : ℝ) * (2 ^ t : ℝ) / (orderOf b : ℝ)
    have hθ :
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((2 ^ t : ℕ) : ℂ) / (orderOf b : ℂ) =
          (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
    rw [hθ]
    have hsum_exp :
        Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
          ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [hsum_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hM : ((Nat.log 2 N + 1 : ℕ) : ℝ) + 1 = (Nat.log 2 N : ℝ) + 2 := by push_cast; ring
  have hMnat : (Nat.log 2 N + 1) + 1 = Nat.log 2 N + 2 := by omega
  rw [hM, hMnat]
  have hpos : (Nat.log 2 N : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hpos]

private lemma dyadicHalfLazyMatrix_mulVec_zpowersCos {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (k : ℕ) :
    dyadicHalfLazyMatrix N b *ᵥ zpowersCos b (isOfFinOrder_of_finite b) k =
      dyadicHalfLazyEig (orderOf b) (Nat.log 2 N + 1) k •
        zpowersCos b (isOfFinOrder_of_finite b) k := by
  ext x
  rw [dyadicHalfLazyMatrix_mulVec, dyadicWalkMatrix_mulVec_zpowersCos]
  simp only [Pi.smul_apply, smul_eq_mul, dyadicHalfLazyEig_def]
  ring

private lemma dyadicHalfLazyMatrix_pow_mulVec_zpowersCos {N : ℕ} [NeZero N] (b : (ZMod N)ˣ)
    (k n : ℕ) :
    (dyadicHalfLazyMatrix N b ^ n) *ᵥ zpowersCos b (isOfFinOrder_of_finite b) k =
      (dyadicHalfLazyEig (orderOf b) (Nat.log 2 N + 1) k ^ n) •
        zpowersCos b (isOfFinOrder_of_finite b) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      dyadicHalfLazyMatrix_mulVec_zpowersCos, smul_smul, pow_succ]

private lemma single_one_eq_avg_zpowersCos {N : ℕ} (b : (ZMod N)ˣ) (hfin : IsOfFinOrder b) :
    (Pi.single (1 : Subgroup.zpowers b) (1 : ℝ)) =
      (1 / (orderOf b : ℝ)) •
        ∑ k ∈ Finset.range (orderOf b), zpowersCos b hfin k := by
  set r := orderOf b
  have hr_pos : 0 < r := hfin.orderOf_pos
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  have hr_neC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  let e := finEquivZPowers hfin
  ext x
  set j : ℕ := (e.symm x : ℕ)
  have hj_lt : j < r := (e.symm x).isLt
  have hx : x = ⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ := zpowers_eq_pow_symm b hfin x
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hsum_re : ∑ k ∈ Finset.range r, zpowersCos b hfin k x =
      (∑ k ∈ Finset.range r, zpowersChar b (hfin := hfin) k x).re := by rw [Complex.re_sum]; rfl
  rw [hsum_re]
  have hgeom : ∑ k ∈ Finset.range r, zpowersChar b (hfin := hfin) k x =
      ∑ k ∈ Finset.range r, (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (r : ℂ))) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hx, zpowersChar_pow, ← Complex.exp_nat_mul]; congr 1; ring
  rw [hgeom]
  by_cases hj0 : j = 0
  · have hx1 : x = 1 := by rw [hx, hj0]; apply Subtype.ext; simp
    rw [hx1, Pi.single_eq_same, hj0]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.natCast_re]
    field_simp [hr_ne]
  · have hx_ne : x ≠ 1 := fun h1 ↦ by
      have he1 : e ⟨0, hr_pos⟩ = 1 := by apply Subtype.ext; simp [e, finEquivZPowers_apply]
      have hsymm1 : e.symm x = ⟨0, hr_pos⟩ := by rw [h1, ← he1, Equiv.symm_apply_apply]
      exact hj0 (congrArg Fin.val hsymm1)
    rw [Pi.single_eq_of_ne hx_ne]
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (r : ℂ))
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hjm : (j : ℂ) / (r : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by
        rw [show 2 * Real.pi * Complex.I * ((j : ℂ) / (r : ℂ)) =
          2 * Real.pi * Complex.I * (j : ℂ) / (r : ℂ) by ring, hm]; ring
      have hjmZ : (j : ℤ) = m * (r : ℤ) := by exact_mod_cast (div_eq_iff hr_neC).mp hjm
      have hle : r ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) (Int.ofNat_dvd.mp ⟨m, by linarith⟩)
      omega
    have hz_pow : z ^ r = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul,
        show (r : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (r : ℂ)) =
          (j : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hr_neC],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [geom_sum_eq hz_ne_one, hz_pow, sub_self, zero_div, Complex.zero_re, mul_zero]

/-- Exact spectral formula for `dyadicHeatKernel N b n` at every group element `b ^ j`. -/
theorem dyadicHeatKernel_pow_eq {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (n j : ℕ) :
    dyadicHeatKernel N b n ⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ =
      (1 / (orderOf b : ℝ)) *
        ∑ k ∈ Finset.range (orderOf b),
          (dyadicHalfLazyEig (orderOf b) (Nat.log 2 N + 1) k) ^ n *
            Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (orderOf b : ℝ)) := by
  rw [dyadicHeatKernel_def, single_one_eq_avg_zpowersCos b (isOfFinOrder_of_finite b),
    Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dyadicHalfLazyMatrix_pow_mulVec_zpowersCos]
  simp only [Pi.smul_apply, smul_eq_mul, zpowersCos_pow]

/-- Exact spectral formula for `dyadicHeatKernel N b n` evaluated at the identity `1`. -/
theorem dyadicHeatKernel_one_eq {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (n : ℕ) :
    dyadicHeatKernel N b n 1 =
      (1 / (orderOf b : ℝ)) *
        ∑ k ∈ Finset.range (orderOf b),
          (dyadicHalfLazyEig (orderOf b) (Nat.log 2 N + 1) k) ^ n := by
  have h1 : (1 : Subgroup.zpowers b) = ⟨b ^ 0, Subgroup.npow_mem_zpowers b 0⟩ := by
    apply Subtype.ext; simp
  rw [h1, dyadicHeatKernel_pow_eq]; simp

/-- For `1 < N`, the multiplicative order `orderOf b` of any unit `b : (ZMod N)ˣ` satisfies
`orderOf b < N`. -/
lemma orderOf_lt_of_one_lt {N : ℕ} (hN : 1 < N) (b : (ZMod N)ˣ) : orderOf b < N := by
  have : NeZero N := ⟨by omega⟩
  have hdvd : orderOf b ∣ Fintype.card (ZMod N)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient N] at hdvd
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd) (Nat.totient_lt N hN)

/-- For `1 < N`, `orderOf b < 2 ^ (Nat.log 2 N + 1)`. -/
lemma orderOf_lt_two_pow_log_succ {N : ℕ} (hN : 1 < N) (b : (ZMod N)ˣ) :
    orderOf b < 2 ^ (Nat.log 2 N + 1) :=
  lt_trans (orderOf_lt_of_one_lt hN b) (Nat.lt_pow_succ_log_self (by norm_num) N)

/-- Convergence of the half-lazy dyadic heat kernel at every vertex `x ∈ Subgroup.zpowers b`
to the uniform stationary distribution `1 / orderOf b`. -/
theorem tendsto_dyadicHeatKernel {N : ℕ} (hN : 1 < N) [NeZero N] (b : (ZMod N)ˣ)
    (x : Subgroup.zpowers b) :
    Filter.Tendsto (fun t ↦ dyadicHeatKernel N b t x) Filter.atTop
      (nhds (1 / (orderOf b : ℝ))) := by
  let e := finEquivZPowers (isOfFinOrder_of_finite b)
  set j : ℕ := (e.symm x : ℕ)
  have hx : x = ⟨b ^ j, Subgroup.npow_mem_zpowers b j⟩ :=
    zpowers_eq_pow_symm b (isOfFinOrder_of_finite b) x
  have hr_pos : 0 < orderOf b := orderOf_pos b
  have hM : orderOf b < 2 ^ (Nat.log 2 N + 1) := orderOf_lt_two_pow_log_succ hN b
  have hfn : (fun t ↦ dyadicHeatKernel N b t x) =
      fun t ↦ (1 / (orderOf b : ℝ)) *
        (1 + ∑ k ∈ Finset.Ico 1 (orderOf b),
          (dyadicHalfLazyEig (orderOf b) (Nat.log 2 N + 1) k) ^ t *
            Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (orderOf b : ℝ))) := by
    funext t
    rw [hx, dyadicHeatKernel_pow_eq]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr_pos]
    simp
  rw [hfn]
  have hsum_tendsto :
      Filter.Tendsto
        (fun t ↦ ∑ k ∈ Finset.Ico 1 (orderOf b),
          (dyadicHalfLazyEig (orderOf b) (Nat.log 2 N + 1) k) ^ t *
            Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (orderOf b : ℝ)))
        Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.Ico 1 (orderOf b), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hlt_one : dyadicHalfLazyEig (orderOf b) (Nat.log 2 N + 1) k < 1 := by
      have hle := dyadicHalfLazyEig_le_sub_inv hM hk.1 hk.2
      have hpos : (0 : ℝ) < 1 / (2 * (((Nat.log 2 N + 1 : ℕ) : ℝ) + 1)) := by positivity
      linarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (dyadicHalfLazyEig_mem_Icc _ _ _).1
      hlt_one).mul_const (Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (orderOf b : ℝ)))
  simpa using (tendsto_const_nhds (x := 1 / (orderOf b : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add hsum_tendsto)

end Papers.arxiv_2601_02518

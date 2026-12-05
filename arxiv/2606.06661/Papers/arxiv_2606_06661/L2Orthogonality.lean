module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Denisov, "Convergence of sparse
   square-summable NLFT", arXiv:2606.06661 (2026-06-08), https://arxiv.org/abs/2606.06661.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntCorollaries
public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.Analysis.Polynomial.Basic
public import Papers.arxiv_2606_06661.Defs

import Mathlib.Analysis.PSeries

/-!
# Polynomial Realizations, $L^2(\mathbb{T})$ Orthogonality, and Coefficient Stabilization

Unnormalized polynomial recursion, disjoint Fourier support blocks, finite Parseval and
$L^2(\mathbb{T})$ Pythagorean bounds, coefficient stabilization, Carleson partial-sum realizations
for $\mathrm{SU}(1,1)$ and $\mathrm{SU}(2)$, and $L^\infty(\mathbb{T})$ sharpness from Sergey A.
Denisov, *Convergence of sparse square-summable NLFT* (`arXiv:2606.06661`).

## Main declarations

* `alphaPoly`, `betaPoly`,
  `lacunaryIdx`, `unnormTransfer_sparseSeq_stabilize`,
  `eval_alphaPoly_circle`, `eval_betaPoly_circle`.
* `alphaBlock`, `betaBlock`,
  `alphaPoly_eq_sum_alphaBlock`, `betaPoly_eq_sum_betaBlock`,
  `support_alphaPoly_succ_subset`, `support_betaPoly_succ_subset`,
  `disjoint_support_alphaBlock`, `disjoint_support_betaBlock`.
* `polyOnCircle`, `integral_norm_sq_polyOnCircle`,
  `norm_sq_alphaPoly_add_betaPoly`, `norm_sq_alphaPoly_eq`,
  `norm_sq_betaPoly_eq`, `sup_norm_sq_unnormAStar_unnormB_bounds`.
* `limCoeffA`, `limCoeffB`, `limFunA`,
  `limFunB`, `summable_sq_norm_limCoeff`,
  `circlePartialSum_limFunA_eq_polyOnCircle`,
  `circlePartialSum_limFunB_eq_polyOnCircle`,
  `ae_tendsto_unnormAStar_unnormB_sparseSeq`, `sharpnessDelta`,
  `tendsto_norm_su11A_one_atTop_of_not_summable`,
  `not_bddAbove_norm_su11A_sharpnessDelta`.

## Source correspondence

* `NLFT-sparse-corrected.tex`:
  - $L^\infty(\mathbb{T}, m)$ unboundedness remark (`line 216`): `sharpnessDelta`,
    `unnormAStar_add_unnormB_one_eq_prod`, `tendsto_norm_su11A_one_atTop_of_not_summable`,
    `not_bddAbove_norm_su11A_sharpnessDelta`.
  - Recursion `\label{sd1}` and $L^2(\mathbb{T}, m)$ bounds (`lines 238–263`): `alphaPoly`,
    `betaPoly`, `norm_sq_alphaPoly_add_betaPoly`, `sup_norm_sq_unnormAStar_unnormB_bounds_general`,
    `sup_norm_sq_unnormAStar_unnormB_bounds`.
  - Support recursion `\label{le}` and blocks `\label{perh}` (`lines 264–272`, `366–376`):
    `alphaBlock`, `betaBlock`, `support_alphaPoly_succ_subset`, `support_betaPoly_succ_subset`,
    `disjoint_support_alphaBlock`, `disjoint_support_betaBlock`.
  - Stabilization `\label{suv}` and Carleson / $\mathrm{SU}(2)$ limits (`lines 277–295`, `347–357`):
    `limCoeffA`, `limCoeffB`, `summable_sq_norm_limCoeff`, `limFunA`, `limFunB`,
    `circlePartialSum_limFunA_eq_polyOnCircle`, `circlePartialSum_limFunB_eq_polyOnCircle`,
    `ae_tendsto_unnormAStar_unnormB_sparseSeq`.
-/

public section

namespace Papers.arxiv_2606_06661

open Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal Finset NNReal Real Topology

variable {n : ℕ → ℕ} {q : ℝ}

private theorem n_zero_eq_one (hn : IsLacunarySeq n q) : n 0 = 1 :=
  (isLacunarySeq_def n q ▸ hn).2.1

/-! ### Section 1: Conjugate-Reversed Polynomials and Sparse Polynomial Recursion -/

section PolynomialRecursion

/-- Away from `0`, `(Polynomial.circleStar M P).eval z = z ^ M * starInvolution P.eval z` when
`P.natDegree ≤ M`. -/
theorem eval_circleStar_eq_pow_mul_starInvolution {M : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ M)
    {z : ℂ} (hz : z ≠ 0) :
    (circleStar M P).eval z = z ^ M * starInvolution (fun w ↦ P.eval w) z := by
  rw [eval_circleStar_eq_pow_mul_conj_eval M (degree_le_of_natDegree_le hP) hz, starInvolution_def]

private noncomputable def alphaBetaPoly (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (1, Polynomial.C (δ 0) * Polynomial.X ^ n 0)
  | j + 1 =>
    let p := alphaBetaPoly ε n δ j
    (p.1 + Polynomial.C (ε * δ (j + 1)) * circleStar (n (j + 1)) p.2,
     p.2 + Polynomial.C (δ (j + 1)) * circleStar (n (j + 1)) p.1)
/-- Polynomial `\alpha_j` realizing `\widetilde{\frak{a}}_{n_j}^{(*)}` on the unit circle. -/
noncomputable def alphaPoly (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) : ℂ[X] :=
  (alphaBetaPoly ε n δ j).1
/-- Polynomial `\beta_j` realizing `\widetilde{\frak{b}}_{n_j}` on the unit circle. -/
noncomputable def betaPoly (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) : ℂ[X] :=
  (alphaBetaPoly ε n δ j).2

@[simp] theorem alphaPoly_zero (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) : alphaPoly ε n δ 0 = 1 := by rfl
@[simp] theorem betaPoly_zero (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) :
    betaPoly ε n δ 0 = Polynomial.C (δ 0) * Polynomial.X ^ n 0 := by rfl
@[simp] theorem alphaPoly_succ (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    alphaPoly ε n δ (j + 1) = alphaPoly ε n δ j +
      Polynomial.C (ε * δ (j + 1)) * circleStar (n (j + 1)) (betaPoly ε n δ j) := by rfl
@[simp] theorem betaPoly_succ (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    betaPoly ε n δ (j + 1) = betaPoly ε n δ j +
      Polynomial.C (δ (j + 1)) * circleStar (n (j + 1)) (alphaPoly ε n δ j) := by rfl

private theorem alphaPoly_betaPoly_coeff_outside (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) :
    ∀ j : ℕ, (∀ k : ℕ, n j - 1 < k → (alphaPoly ε n δ j).coeff k = 0) ∧
      ((betaPoly ε n δ j).coeff 0 = 0 ∧ ∀ k : ℕ, n j < k → (betaPoly ε n δ j).coeff k = 0)
  | 0 => by
    have hn0 := n_zero_eq_one hn
    exact ⟨fun k hk ↦ by rw [hn0] at hk; rw [alphaPoly_zero, coeff_one, ite_eq_right (by omega)],
      by rw [betaPoly_zero, hn0, pow_one, coeff_C_mul_X, ite_eq_right (by omega)],
      fun k hk ↦ by rw [betaPoly_zero, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]⟩
  | j + 1 => by
    obtain ⟨ihA, ihB0, ihB⟩ := alphaPoly_betaPoly_coeff_outside hn ε δ j
    have := hn.pos (j + 1); have := hn.pos j; have := hn.two_mul_le_succ j
    refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
    · rw [alphaPoly_succ, coeff_add, coeff_C_mul, coeff_circleStar, ihA k (by omega)]
      by_cases hle : k ≤ n (j + 1)
      · rw [ite_eq_left hle, show n (j + 1) - k = 0 by omega, ihB0, map_zero, mul_zero, add_zero]
      · rw [ite_eq_right hle, mul_zero, add_zero]
    · rw [betaPoly_succ, coeff_add, ihB0, zero_add, coeff_C_mul, coeff_circleStar,
        ite_eq_left (Nat.zero_le _), Nat.sub_zero, ihA (n (j + 1)) (by omega), map_zero, mul_zero]
    · rw [betaPoly_succ, coeff_add, coeff_C_mul, coeff_circleStar, ihB k (by omega),
        ite_eq_right (by omega), mul_zero, add_zero]

/-- Coefficients of `alphaPoly ε n δ j` vanish outside `Finset.Icc 0 (n j - 1)`. -/
theorem alphaPoly_coeff_eq_zero_of_not_mem (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ)
    (j k : ℕ) (hk : k ∉ Finset.Icc 0 (n j - 1)) : (alphaPoly ε n δ j).coeff k = 0 := by
  rw [Finset.mem_Icc] at hk; exact (alphaPoly_betaPoly_coeff_outside hn ε δ j).1 k (by omega)
/-- Coefficients of `betaPoly ε n δ j` vanish outside `Finset.Icc 1 (n j)`. -/
theorem betaPoly_coeff_eq_zero_of_not_mem (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ)
    (j k : ℕ) (hk : k ∉ Finset.Icc 1 (n j)) : (betaPoly ε n δ j).coeff k = 0 := by
  rw [Finset.mem_Icc] at hk; rcases Nat.eq_zero_or_pos k with rfl | _
  · exact (alphaPoly_betaPoly_coeff_outside hn ε δ j).2.1
  · exact (alphaPoly_betaPoly_coeff_outside hn ε δ j).2.2 k (by omega)
/-- Degree bound `(alphaPoly ε n δ j).natDegree ≤ n j - 1` for lacunary `n`. -/
theorem natDegree_alphaPoly_le (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ) :
    (alphaPoly ε n δ j).natDegree ≤ n j - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr (alphaPoly_betaPoly_coeff_outside hn ε δ j).1
/-- Degree bound `(betaPoly ε n δ j).natDegree ≤ n j` for lacunary `n`. -/
theorem natDegree_betaPoly_le (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ) :
    (betaPoly ε n δ j).natDegree ≤ n j :=
  natDegree_le_iff_coeff_eq_zero.mpr (alphaPoly_betaPoly_coeff_outside hn ε δ j).2.2

/-- Index-lookup function returning the largest `j ≤ m` with `n j ≤ m` (`0` for `m = 0`). -/
def lacunaryIdx (n : ℕ → ℕ) (m : ℕ) : ℕ := ((Finset.range (m + 1)).filter (fun j ↦ n j ≤ m)).sup id
/-- Definitional formula for `lacunaryIdx`. -/
theorem lacunaryIdx_def (n : ℕ → ℕ) (m : ℕ) :
    lacunaryIdx n m = ((Finset.range (m + 1)).filter (fun j ↦ n j ≤ m)).sup id := by rfl
/-- For `1 ≤ m` and lacunary `n`, `j = lacunaryIdx n m` satisfies `n j ≤ m < n (j + 1)`. -/
theorem lacunaryIdx_spec (hn : IsLacunarySeq n q) {m : ℕ} (hm : 1 ≤ m) :
    n (lacunaryIdx n m) ≤ m ∧ m < n (lacunaryIdx n m + 1) := by
  let s := (Finset.range (m + 1)).filter (fun j ↦ n j ≤ m)
  have hn0 := n_zero_eq_one hn
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup s
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩ id
  have hsup : lacunaryIdx n m = j := hj_eq
  rw [hsup]; refine ⟨(Finset.mem_filter.mp hj_mem).2, ?_⟩
  by_contra hge; push Not at hge
  have := Nat.lt_two_pow_self (n := j + 1); have := hn.two_pow_le (j + 1)
  have hj1_le : j + 1 ≤ lacunaryIdx n m :=
    Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
  omega
/-- Exact evaluation `lacunaryIdx n (n j) = j` for lacunary `n`. -/
theorem lacunaryIdx_apply_self (hn : IsLacunarySeq n q) (j : ℕ) :
    lacunaryIdx n (n j) = j := by
  obtain ⟨h1, h2⟩ := lacunaryIdx_spec hn (hn.pos j)
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hn.strictMono.monotone (by omega : lacunaryIdx n (n j) + 1 ≤ j); omega
  · have := hn.strictMono hgt; omega
/-- Monotonicity of `lacunaryIdx n`. -/
theorem monotone_lacunaryIdx (n : ℕ → ℕ) : Monotone (lacunaryIdx n) := fun _ _ hm ↦
  Finset.sup_mono fun j hj ↦ by rw [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
/-- Divergence `lacunaryIdx n m → ∞` as `m → ∞` for lacunary `n`. -/
theorem tendsto_lacunaryIdx_atTop (hn : IsLacunarySeq n q) : Tendsto (lacunaryIdx n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun J ↦ ⟨n J, fun _ hm ↦ by
    simpa [lacunaryIdx_apply_self hn J] using monotone_lacunaryIdx n hm⟩

private theorem unnormTransfer_sparseSeq_stabilize_aux (hn : IsLacunarySeq n q) (ε : ℂ)
    (δ : ℕ → ℂ) (j : ℕ) (z : ℂ) : ∀ d : ℕ, ∀ m : ℤ, m = (n j : ℤ) + d → m < (n (j + 1) : ℤ) →
      unnormTransfer ε (sparseSeq n δ) m z = unnormTransfer ε (sparseSeq n δ) (n j) z
  | 0, m, hm, _ => by simp [hm]
  | d + 1, m, hm, hlt => by
    have := hn.pos j
    have hFn : sparseSeq n δ m = 0 := sparseSeq_other n δ fun r hr ↦ by
      rcases le_or_gt r j with hrj | hrj
      · have := hn.strictMono.monotone hrj; omega
      · have := hn.strictMono.monotone (by omega : j + 1 ≤ r); omega
    rw [unnormTransfer_eq_prev_of_eq_zero ε (by omega) hFn z]
    exact unnormTransfer_sparseSeq_stabilize_aux hn ε δ j z d (m - 1) (by omega) (by omega)

/-- On `[n j, n (j + 1))`, `unnormTransfer` for `sparseSeq n δ` equals its value at `n j`. -/
theorem unnormTransfer_sparseSeq_stabilize (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j : ℕ}
    {m : ℤ} (hm1 : (n j : ℤ) ≤ m) (hm2 : m < (n (j + 1) : ℤ)) (z : ℂ) :
    unnormTransfer ε (sparseSeq n δ) m z = unnormTransfer ε (sparseSeq n δ) (n j) z :=
  unnormTransfer_sparseSeq_stabilize_aux hn ε δ j z (m - n j).toNat m (by omega) hm2
/-- For every `1 ≤ m`, `unnormTransfer` at `m` equals its value at `n (lacunaryIdx n m)`. -/
theorem unnormTransfer_sparseSeq_eq_lacunaryIdx (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ)
    {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    unnormTransfer ε (sparseSeq n δ) m z =
      unnormTransfer ε (sparseSeq n δ) (n (lacunaryIdx n m)) z := by
  obtain ⟨h1, h2⟩ := lacunaryIdx_spec hn hm
  exact unnormTransfer_sparseSeq_stabilize hn ε δ (by exact_mod_cast h1) (by exact_mod_cast h2) z

private theorem unnormAStar_unnormB_congr_transfer {ε : ℂ} {F : ℤ → ℂ} {m₁ m₂ : ℤ}
    (h : ∀ w : ℂ, unnormTransfer ε F m₁ w = unnormTransfer ε F m₂ w) (z : ℂ) :
    unnormAStar ε F m₁ z = unnormAStar ε F m₂ z ∧ unnormB ε F m₁ z = unnormB ε F m₂ z := by
  have hA : unnormA ε F m₁ = unnormA ε F m₂ := funext fun w ↦ congr_fun (congr_fun (h w) 0) 0
  refine ⟨?_, congr_fun (congr_fun (h z) 1) 0⟩
  change starInvolution (unnormA ε F m₁) z = starInvolution (unnormA ε F m₂) z; rw [hA]

private theorem eval_alphaPoly_betaPoly_circle_aux {ε : ℝ} (hε : ε ^ 2 = 1)
    (hn : IsLacunarySeq n q) (δ : ℕ → ℂ) : ∀ j : ℕ, ∀ z : Circle,
      (alphaPoly (ε : ℂ) n δ j).eval (z : ℂ) =
        unnormAStar (ε : ℂ) (sparseSeq n δ) (n j) (z : ℂ) ∧
      (betaPoly (ε : ℂ) n δ j).eval (z : ℂ) = unnormB (ε : ℂ) (sparseSeq n δ) (n j) (z : ℂ)
  | 0, z => by
    have hn0 := n_zero_eq_one hn
    have hF1 : sparseSeq n δ (n 0) = δ 0 := sparseSeq_apply hn.injective δ 0
    have hA0 : unnormAStar (ε : ℂ) (sparseSeq n δ) 0 (z : ℂ) = 1 := by
      rw [unnormAStar_circle, show unnormA (ε : ℂ) (sparseSeq n δ) 0 (z : ℂ) = 1 from congr_fun
        (congr_fun (unnormTransfer_le_zero (ε : ℂ) (sparseSeq n δ) le_rfl (z : ℂ)) 0) 0, map_one]
    have hB0 : unnormB (ε : ℂ) (sparseSeq n δ) 0 (z : ℂ) = 0 :=
      congr_fun (congr_fun (unnormTransfer_le_zero (ε : ℂ) (sparseSeq n δ) le_rfl (z : ℂ)) 1) 0
    refine ⟨?_, ?_⟩
    · rw [alphaPoly_zero, eval_one, hn0, Nat.cast_one,
        unnormAStar_rec hε (sparseSeq n δ) le_rfl z, sub_self, hA0, hB0, map_zero, mul_zero,
        add_zero]
    · rw [betaPoly_zero, eval_mul, eval_C, eval_pow, eval_X, ← hF1, hn0, pow_one, Nat.cast_one,
        unnormB_rec (ε : ℂ) (sparseSeq n δ) le_rfl z, sub_self, hB0, hA0, map_one, mul_one,
        zero_add, zpow_one]
  | j + 1, z => by
    obtain ⟨ihA, ihB⟩ := eval_alphaPoly_betaPoly_circle_aux hε hn δ j z
    have hlt : n j < n (j + 1) := hn.strictMono (Nat.lt_succ_self j)
    have h1 : (1 : ℤ) ≤ (n (j + 1) : ℤ) := by have := hn.pos (j + 1); omega
    have hstab := unnormAStar_unnormB_congr_transfer (z := (z : ℂ)) fun w ↦
      unnormTransfer_sparseSeq_stabilize hn (ε : ℂ) δ (j := j)
        (m := (n (j + 1) : ℤ) - 1) (by omega) (by omega) w
    have hF : sparseSeq n δ (n (j + 1)) = δ (j + 1) := sparseSeq_apply hn.injective δ (j + 1)
    have hdegB := degree_le_of_natDegree_le ((natDegree_betaPoly_le hn (ε : ℂ) δ j).trans hlt.le)
    have hdegA := degree_le_of_natDegree_le
      (((natDegree_alphaPoly_le hn (ε : ℂ) δ j).trans (Nat.sub_le _ _)).trans hlt.le)
    refine ⟨?_, ?_⟩
    · rw [alphaPoly_succ, eval_add, eval_mul, eval_C, eval_circleStar_circle (n (j + 1)) hdegB z,
        unnormAStar_rec hε (sparseSeq n δ) h1 z, hstab.1, hstab.2, hF, ihA, ihB, zpow_natCast]
      ring
    · rw [betaPoly_succ, eval_add, eval_mul, eval_C, eval_circleStar_circle (n (j + 1)) hdegA z,
        unnormB_rec (ε : ℂ) (sparseSeq n δ) h1 z, hstab.1, hstab.2, hF, ihA, ihB, zpow_natCast]
      ring

/-- On `Circle`, `(alphaPoly (ε : ℂ) n δ j).eval z = unnormAStar (ε : ℂ) (sparseSeq n δ) (n j) z`
whenever `ε ^ 2 = 1`. -/
theorem eval_alphaPoly_circle {ε : ℝ} (hε : ε ^ 2 = 1) (hn : IsLacunarySeq n q) (δ : ℕ → ℂ)
    (j : ℕ) (z : Circle) :
    (alphaPoly (ε : ℂ) n δ j).eval (z : ℂ) = unnormAStar (ε : ℂ) (sparseSeq n δ) (n j) (z : ℂ) :=
  (eval_alphaPoly_betaPoly_circle_aux hε hn δ j z).1
/-- On `Circle`, `(betaPoly (ε : ℂ) n δ j).eval z = unnormB (ε : ℂ) (sparseSeq n δ) (n j) z`
whenever `ε ^ 2 = 1`. -/
theorem eval_betaPoly_circle {ε : ℝ} (hε : ε ^ 2 = 1) (hn : IsLacunarySeq n q) (δ : ℕ → ℂ)
    (j : ℕ) (z : Circle) :
    (betaPoly (ε : ℂ) n δ j).eval (z : ℂ) = unnormB (ε : ℂ) (sparseSeq n δ) (n j) (z : ℂ) :=
  (eval_alphaPoly_betaPoly_circle_aux hε hn δ j z).2

end PolynomialRecursion

/-! ### Section 2: Disjoint Block Decomposition and Fourier Support Bounds -/

section BlockDecomposition

/-- The `j`-th polynomial increment block `P_j` of `alphaPoly`. -/
noncomputable def alphaBlock (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | j + 1 => Polynomial.C (ε * δ (j + 1)) * circleStar (n (j + 1)) (betaPoly ε n δ j)
/-- The `j`-th polynomial increment block `Q_j` of `betaPoly`. -/
noncomputable def betaBlock (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => Polynomial.C (δ 0) * Polynomial.X ^ n 0
  | j + 1 => Polynomial.C (δ (j + 1)) * circleStar (n (j + 1)) (alphaPoly ε n δ j)

@[simp] theorem alphaBlock_zero (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) : alphaBlock ε n δ 0 = 1 := by rfl
@[simp] theorem alphaBlock_succ (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    alphaBlock ε n δ (j + 1) =
      Polynomial.C (ε * δ (j + 1)) * circleStar (n (j + 1)) (betaPoly ε n δ j) := by rfl
@[simp] theorem betaBlock_zero (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) :
    betaBlock ε n δ 0 = Polynomial.C (δ 0) * Polynomial.X ^ n 0 := by rfl
@[simp] theorem betaBlock_succ (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    betaBlock ε n δ (j + 1) =
      Polynomial.C (δ (j + 1)) * circleStar (n (j + 1)) (alphaPoly ε n δ j) := by rfl

/-- Telescoping block decomposition of `alphaPoly ε n δ j`. -/
theorem alphaPoly_eq_sum_alphaBlock (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    alphaPoly ε n δ j = ∑ s ∈ Finset.range (j + 1), alphaBlock ε n δ s := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ← ih, alphaPoly_succ, alphaBlock_succ]
/-- Telescoping block decomposition of `betaPoly ε n δ j`. -/
theorem betaPoly_eq_sum_betaBlock (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) :
    betaPoly ε n δ j = ∑ s ∈ Finset.range (j + 1), betaBlock ε n δ s := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ← ih, betaPoly_succ, betaBlock_succ]

/-- Lower support bound for `alphaBlock`: `(alphaBlock ε n δ j).coeff k = 0` for
`1 ≤ j` and `k < n j - n (j - 1)`. -/
theorem coeff_alphaBlock_eq_zero_of_lt (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j k : ℕ}
    (hj : 1 ≤ j) (hk : k < n j - n (j - 1)) : (alphaBlock ε n δ j).coeff k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Nat.add_sub_cancel] at hk; have := hn.two_mul_le_succ m
  rw [alphaBlock_succ, coeff_C_mul, coeff_circleStar]
  by_cases hle : k ≤ n (m + 1)
  · rw [ite_eq_left hle, betaPoly_coeff_eq_zero_of_not_mem hn ε δ m (n (m + 1) - k)
      (by rw [Finset.mem_Icc]; omega), map_zero, mul_zero]
  · rw [ite_eq_right hle, mul_zero]
/-- Upper support bound for `alphaBlock`: `(alphaBlock ε n δ j).coeff k = 0` when `n j - 1 < k`. -/
theorem coeff_alphaBlock_eq_zero_of_gt (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ)
    {k : ℕ} (hk : n j - 1 < k) : (alphaBlock ε n δ j).coeff k = 0 := by
  cases j with
  | zero => rw [n_zero_eq_one hn] at hk; rw [alphaBlock_zero, coeff_one, ite_eq_right (by omega)]
  | succ m =>
    have := hn.pos (m + 1); rw [alphaBlock_succ, coeff_C_mul, coeff_circleStar]
    by_cases hle : k ≤ n (m + 1)
    · rw [ite_eq_left hle, show n (m + 1) - k = 0 by omega,
        betaPoly_coeff_eq_zero_of_not_mem hn ε δ m 0 (by simp), map_zero, mul_zero]
    · rw [ite_eq_right hle, mul_zero]

/-- Lower support bound for `betaBlock`: `(betaBlock ε n δ j).coeff k = 0` for
`1 ≤ j` and `k < n j - (n (j - 1) - 1)`. -/
theorem coeff_betaBlock_eq_zero_of_lt (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j k : ℕ}
    (hj : 1 ≤ j) (hk : k < n j - (n (j - 1) - 1)) : (betaBlock ε n δ j).coeff k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Nat.add_sub_cancel] at hk; have := hn.pos m; have := hn.two_mul_le_succ m
  rw [betaBlock_succ, coeff_C_mul, coeff_circleStar]
  by_cases hle : k ≤ n (m + 1)
  · rw [ite_eq_left hle, alphaPoly_coeff_eq_zero_of_not_mem hn ε δ m (n (m + 1) - k)
      (by rw [Finset.mem_Icc]; omega), map_zero, mul_zero]
  · rw [ite_eq_right hle, mul_zero]
/-- Upper support bound for `betaBlock`: `(betaBlock ε n δ j).coeff k = 0` when `n j < k`. -/
theorem coeff_betaBlock_eq_zero_of_gt (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (j : ℕ) {k : ℕ}
    (hk : n j < k) : (betaBlock ε n δ j).coeff k = 0 := by
  cases j with
  | zero => rw [betaBlock_zero, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  | succ m => rw [betaBlock_succ, coeff_C_mul, coeff_circleStar, ite_eq_right (by omega), mul_zero]

/-- Fourier support inclusion `(alphaPoly ε n δ j).support ⊆ Finset.Icc 0 (n j - 1)`. -/
theorem support_alphaPoly_subset (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ) :
    (alphaPoly ε n δ j).support ⊆ Finset.Icc 0 (n j - 1) := fun k hk ↦ by
  by_contra h; exact mem_support_iff.mp hk (alphaPoly_coeff_eq_zero_of_not_mem hn ε δ j k h)
/-- Fourier support inclusion `(betaPoly ε n δ j).support ⊆ Finset.Icc 1 (n j)`. -/
theorem support_betaPoly_subset (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ) :
    (betaPoly ε n δ j).support ⊆ Finset.Icc 1 (n j) := fun k hk ↦ by
  by_contra h; exact mem_support_iff.mp hk (betaPoly_coeff_eq_zero_of_not_mem hn ε δ j k h)

private theorem support_add_C_mul_circleStar_subset (c : ℂ) (M : ℕ) (p q : ℂ[X]) :
    (p + Polynomial.C c * circleStar M q).support ⊆
      p.support ∪ q.support.image (fun s ↦ M - s) := fun k hk ↦ by
  rcases Finset.mem_union.mp (support_add hk) with hk1 | hk2
  · exact Finset.mem_union_left _ hk1
  · refine Finset.mem_union_right _ ?_
    rw [mem_support_iff, coeff_C_mul, coeff_circleStar] at hk2
    by_cases hle : k ≤ M
    · rw [ite_eq_left hle] at hk2
      exact Finset.mem_image.mpr ⟨M - k, mem_support_iff.mpr fun h0 ↦ hk2 (by simp [h0]), by omega⟩
    · rw [ite_eq_right hle, mul_zero] at hk2; exact (hk2 rfl).elim

/-- Support inclusion and disjointness for `alphaPoly ε n δ (j + 1)`. -/
theorem support_alphaPoly_succ_subset (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ) :
    (alphaPoly ε n δ (j + 1)).support ⊆
        (alphaPoly ε n δ j).support ∪ (betaPoly ε n δ j).support.image (fun s ↦ n (j + 1) - s) ∧
      Disjoint (alphaPoly ε n δ j).support
        ((betaPoly ε n δ j).support.image (fun s ↦ n (j + 1) - s)) := by
  refine ⟨support_add_C_mul_circleStar_subset _ _ _ _, Finset.disjoint_left.mpr fun k hkA hkB ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hkB
  have := Finset.mem_Icc.mp (support_betaPoly_subset hn ε δ j hs)
  have := Finset.mem_Icc.mp (support_alphaPoly_subset hn ε δ j hkA)
  have := hn.pos j; have := hn.two_mul_le_succ j; omega
/-- Support inclusion and disjointness for `betaPoly ε n δ (j + 1)`. -/
theorem support_betaPoly_succ_subset (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ) :
    (betaPoly ε n δ (j + 1)).support ⊆
        (betaPoly ε n δ j).support ∪ (alphaPoly ε n δ j).support.image (fun s ↦ n (j + 1) - s) ∧
      Disjoint (betaPoly ε n δ j).support
        ((alphaPoly ε n δ j).support.image (fun s ↦ n (j + 1) - s)) := by
  refine ⟨support_add_C_mul_circleStar_subset _ _ _ _, Finset.disjoint_left.mpr fun k hkB hkA ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hkA
  have := Finset.mem_Icc.mp (support_alphaPoly_subset hn ε δ j hs)
  have := Finset.mem_Icc.mp (support_betaPoly_subset hn ε δ j hkB)
  have := hn.pos j; have := hn.two_mul_le_succ j; omega

private theorem disjoint_support_of_bounds {B : ℕ → ℂ[X]} {lo hi : ℕ → ℕ}
    (hlo : ∀ {j k}, 1 ≤ j → k < lo j → (B j).coeff k = 0)
    (hhi : ∀ j {k}, hi j < k → (B j).coeff k = 0)
    (hgap : ∀ {j₁ j₂}, j₁ < j₂ → hi j₁ < lo j₂) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (B j₁).support (B j₂).support := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (by omega)).symm
  refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
  have h1 : k ≤ hi j₁ := by by_contra h; exact mem_support_iff.mp hk1 (hhi j₁ (by omega))
  have h2 : lo j₂ ≤ k := by by_contra h; exact mem_support_iff.mp hk2 (hlo (by omega) (by omega))
  have := hgap hlt; omega

/-- Pairwise disjointness of supports of `alphaBlock ε n δ` across distinct indices. -/
theorem disjoint_support_alphaBlock (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂) : Disjoint (alphaBlock ε n δ j₁).support (alphaBlock ε n δ j₂).support :=
  disjoint_support_of_bounds (lo := fun j ↦ n j - n (j - 1)) (hi := fun j ↦ n j - 1)
    (coeff_alphaBlock_eq_zero_of_lt hn ε δ) (coeff_alphaBlock_eq_zero_of_gt hn ε δ)
    (fun {j₁ j₂} hlt ↦ by
      have := hn.pos j₁; have h2 := hn.two_mul_le_succ (j₂ - 1)
      have := hn.strictMono.monotone (by omega : j₁ ≤ j₂ - 1)
      rw [show j₂ - 1 + 1 = j₂ by omega] at h2; omega) hne
/-- Pairwise disjointness of supports of `betaBlock ε n δ` across distinct indices. -/
theorem disjoint_support_betaBlock (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂) : Disjoint (betaBlock ε n δ j₁).support (betaBlock ε n δ j₂).support :=
  disjoint_support_of_bounds (lo := fun j ↦ n j - (n (j - 1) - 1)) (hi := n)
    (coeff_betaBlock_eq_zero_of_lt hn ε δ) (coeff_betaBlock_eq_zero_of_gt ε n δ)
    (fun {j₁ j₂} hlt ↦ by
      have := hn.pos (j₂ - 1); have h2 := hn.two_mul_le_succ (j₂ - 1)
      have := hn.strictMono.monotone (by omega : j₁ ≤ j₂ - 1)
      rw [show j₂ - 1 + 1 = j₂ by omega] at h2; omega) hne

end BlockDecomposition

/-! ### Section 3: $L^2(\mathbb{T})$ Parseval Identity, Pythagorean Recursion, and Uniform Bounds -/

section L2Estimates

/-- Evaluation of a complex polynomial `p : ℂ[X]` on `UnitAddCircle` via `AddCircle.toCircle`. -/
noncomputable def polyOnCircle (p : ℂ[X]) (x : UnitAddCircle) : ℂ :=
  p.eval (AddCircle.toCircle x : ℂ)
/-- Definitional formula for `polyOnCircle`. -/
theorem polyOnCircle_def (p : ℂ[X]) (x : UnitAddCircle) :
    polyOnCircle p x = p.eval (AddCircle.toCircle x : ℂ) := by rfl
@[fun_prop] theorem continuous_polyOnCircle (p : ℂ[X]) : Continuous (polyOnCircle p) :=
  p.continuous.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)

private theorem fourier_natCast_eq_toCircle_pow (k : ℕ) (x : UnitAddCircle) :
    fourier (k : ℤ) x = (AddCircle.toCircle x : ℂ) ^ k := by
  rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
/-- Expansion of `polyOnCircle p` in the Fourier basis `fourier` on `UnitAddCircle`. -/
theorem polyOnCircle_eq_sum_fourier (p : ℂ[X]) (x : UnitAddCircle) :
    polyOnCircle p x = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * fourier (k : ℤ) x := by
  rw [polyOnCircle_def, eval_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fourier_natCast_eq_toCircle_pow]

/-- Exact Fourier coefficients of `polyOnCircle p` on `UnitAddCircle`. -/
theorem fourierCoeff_polyOnCircle (p : ℂ[X]) (m : ℤ) :
    fourierCoeff (polyOnCircle p) m = if 0 ≤ m then p.coeff m.toNat else 0 := by
  have heq : polyOnCircle p = ∑ k ∈ Finset.range (p.natDegree + 1),
      fun x : UnitAddCircle ↦ p.coeff k * fourier (k : ℤ) x := by
    ext x; simp [polyOnCircle_eq_sum_fourier]
  rw [heq, congr_fun (fourierCoeff.sum (Finset.range (p.natDegree + 1))
    (fun k (x : UnitAddCircle) ↦ p.coeff k * fourier (k : ℤ) x) fun k _ ↦
      (continuous_const.mul (fourier (k : ℤ)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)) m, Finset.sum_apply]
  have hterm (k : ℕ) : fourierCoeff (fun x : UnitAddCircle ↦ p.coeff k * fourier (k : ℤ) x) m =
      if m = (k : ℤ) then p.coeff k else 0 := by
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
    by_cases hmk : m = (k : ℤ) <;> simp [hmk]
  simp_rw [hterm]
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm]; have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
    by_cases hdeg : m.toNat < p.natDegree + 1
    · rw [Finset.sum_eq_single m.toNat (fun _ _ hne ↦ ite_eq_right fun _ ↦ hne (by omega))
        (fun hnot ↦ (hnot (Finset.mem_range.mpr hdeg)).elim)]; simp [hm_eq]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun _ ↦ by
        have := Finset.mem_range.mp hk; omega
  · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun _ ↦ hm (by omega)

/-- **Finite Parseval identity** for complex polynomials evaluated on `UnitAddCircle`. -/
theorem integral_norm_sq_polyOnCircle (p : ℂ[X]) :
    (∫ x : UnitAddCircle, ‖polyOnCircle p x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 := by
  let P_cont : C(UnitAddCircle, ℂ) := ⟨polyOnCircle p, continuous_polyOnCircle p⟩
  let P_L2 := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P_cont
  have hparseval := hasSum_sq_fourierCoeff P_L2
  have hint_eq : (∫ t : UnitAddCircle, ‖P_L2 t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ x : UnitAddCircle, ‖polyOnCircle p x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle P_cont]
      with x hx; rw [hx]; rfl
  rw [hint_eq] at hparseval
  have hfc_eq : (fun i : ℤ ↦ ‖fourierCoeff P_L2 i‖ ^ 2) =
      fun i : ℤ ↦ if 0 ≤ i ∧ i.toNat < p.natDegree + 1 then ‖p.coeff i.toNat‖ ^ 2 else 0 := by
    ext i; rw [fourierCoeff_toLp]
    change ‖fourierCoeff (polyOnCircle p) i‖ ^ 2 = _; rw [fourierCoeff_polyOnCircle]
    by_cases hi : 0 ≤ i
    · by_cases hd : i.toNat < p.natDegree + 1
      · simp [hi, hd]
      · have h0 : p.coeff i.toNat = 0 := coeff_eq_zero_of_natDegree_lt (by omega); simp [hi, hd, h0]
    · simp [hi]
  rw [hfc_eq] at hparseval
  let S : Finset ℤ := (Finset.range (p.natDegree + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hsum_fin : HasSum
      (fun i : ℤ ↦ if 0 ≤ i ∧ i.toNat < p.natDegree + 1 then ‖p.coeff i.toNat‖ ^ 2 else 0)
      (∑ i ∈ S, if 0 ≤ i ∧ i.toNat < p.natDegree + 1 then ‖p.coeff i.toNat‖ ^ 2 else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right fun ⟨h1, h2⟩ ↦
      hi (Finset.mem_map.mpr ⟨i.toNat, Finset.mem_range.mpr h2, Int.toNat_of_nonneg h1⟩)
  rw [hparseval.unique hsum_fin, Finset.sum_map]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]

private theorem integral_norm_sq_polyOnCircle_eq_sum_range {p : ℂ[X]} {M : ℕ}
    (hM : p.natDegree ≤ M) :
    (∫ x : UnitAddCircle, ‖polyOnCircle p x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ k ∈ Finset.range (M + 1), ‖p.coeff k‖ ^ 2 := by
  rw [integral_norm_sq_polyOnCircle]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot; rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; norm_num

/-- $L^2(\mathbb{T})$ Pythagorean identity for polynomials with disjoint coefficient supports. -/
theorem integral_norm_sq_polyOnCircle_add_of_disjoint {p q : ℂ[X]}
    (hdisj : Disjoint p.support q.support) :
    (∫ x : UnitAddCircle, ‖polyOnCircle (p + q) x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (∫ x : UnitAddCircle, ‖polyOnCircle p x‖ ^ 2 ∂AddCircle.haarAddCircle) +
        ∫ x : UnitAddCircle, ‖polyOnCircle q x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let M := max (p + q).natDegree (max p.natDegree q.natDegree)
  rw [integral_norm_sq_polyOnCircle_eq_sum_range (M := M) (le_max_left _ _),
    integral_norm_sq_polyOnCircle_eq_sum_range ((le_max_left _ _).trans (le_max_right _ _)),
    integral_norm_sq_polyOnCircle_eq_sum_range ((le_max_right _ _).trans (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hp : p.coeff k = 0
  · simp [hp]
  · have hq : q.coeff k = 0 := by
      by_contra hq
      exact Finset.disjoint_left.mp hdisj (mem_support_iff.mpr hp) (mem_support_iff.mpr hq)
    simp [hq]

/-- Pointwise circle norm identity for `alphaBlock` at index `j + 1` when `‖ε‖ = 1`. -/
theorem norm_polyOnCircle_alphaBlock_succ (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1)
    (δ : ℕ → ℂ) (j : ℕ) (x : UnitAddCircle) :
    ‖polyOnCircle (alphaBlock ε n δ (j + 1)) x‖ =
      ‖δ (j + 1)‖ * ‖polyOnCircle (betaPoly ε n δ j) x‖ := by
  have hdeg := degree_le_of_natDegree_le
    ((natDegree_betaPoly_le hn ε δ j).trans (hn.strictMono (Nat.lt_succ_self j)).le)
  rw [polyOnCircle_def, alphaBlock_succ, eval_mul, eval_C, eval_circleStar_circle (n (j + 1)) hdeg,
    norm_mul, norm_mul, norm_mul, hε, one_mul, norm_pow, Circle.norm_coe, one_pow, one_mul,
    RCLike.norm_conj, polyOnCircle_def]
/-- Pointwise circle norm identity for `betaBlock` at index `j + 1`. -/
theorem norm_polyOnCircle_betaBlock_succ (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ)
    (x : UnitAddCircle) :
    ‖polyOnCircle (betaBlock ε n δ (j + 1)) x‖ =
      ‖δ (j + 1)‖ * ‖polyOnCircle (alphaPoly ε n δ j) x‖ := by
  have hdeg := degree_le_of_natDegree_le (((natDegree_alphaPoly_le hn ε δ j).trans
    (Nat.sub_le _ _)).trans (hn.strictMono (Nat.lt_succ_self j)).le)
  rw [polyOnCircle_def, betaBlock_succ, eval_mul, eval_C, eval_circleStar_circle (n (j + 1)) hdeg,
    norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, RCLike.norm_conj,
    polyOnCircle_def]

/-- Recursive $L^2(\mathbb{T})$ Pythagorean identity for `alphaPoly`. -/
theorem norm_sq_alphaPoly_eq (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1) (δ : ℕ → ℂ)
    (j : ℕ) :
    (∫ x : UnitAddCircle, ‖polyOnCircle (alphaPoly ε n δ (j + 1)) x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (∫ x : UnitAddCircle, ‖polyOnCircle (alphaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle) +
        ‖δ (j + 1)‖ ^ 2 * ∫ x : UnitAddCircle,
          ‖polyOnCircle (betaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have hdisj : Disjoint (alphaPoly ε n δ j).support (alphaBlock ε n δ (j + 1)).support :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      have := (Finset.mem_Icc.mp (support_alphaPoly_subset hn ε δ j hk1)).2
      have := hn.pos j; have := hn.two_mul_le_succ j
      exact mem_support_iff.mp hk2
        (coeff_alphaBlock_eq_zero_of_lt hn ε δ (Nat.le_add_left 1 j) (by simp; omega))
  change (∫ x, ‖polyOnCircle (alphaPoly ε n δ j + alphaBlock ε n δ (j + 1)) x‖ ^ 2
    ∂AddCircle.haarAddCircle) = _
  rw [integral_norm_sq_polyOnCircle_add_of_disjoint hdisj]
  congr 1; simp_rw [norm_polyOnCircle_alphaBlock_succ hn hε δ j, mul_pow, integral_const_mul]
/-- Recursive $L^2(\mathbb{T})$ Pythagorean identity for `betaPoly`. -/
theorem norm_sq_betaPoly_eq (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) (j : ℕ) :
    (∫ x : UnitAddCircle, ‖polyOnCircle (betaPoly ε n δ (j + 1)) x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (∫ x : UnitAddCircle, ‖polyOnCircle (betaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle) +
        ‖δ (j + 1)‖ ^ 2 * ∫ x : UnitAddCircle,
          ‖polyOnCircle (alphaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have hdisj : Disjoint (betaPoly ε n δ j).support (betaBlock ε n δ (j + 1)).support :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      have := (Finset.mem_Icc.mp (support_betaPoly_subset hn ε δ j hk1)).2
      have := hn.pos j; have := hn.two_mul_le_succ j
      exact mem_support_iff.mp hk2
        (coeff_betaBlock_eq_zero_of_lt hn ε δ (Nat.le_add_left 1 j) (by simp; omega))
  change (∫ x, ‖polyOnCircle (betaPoly ε n δ j + betaBlock ε n δ (j + 1)) x‖ ^ 2
    ∂AddCircle.haarAddCircle) = _
  rw [integral_norm_sq_polyOnCircle_add_of_disjoint hdisj]
  congr 1; simp_rw [norm_polyOnCircle_betaBlock_succ hn ε δ j, mul_pow, integral_const_mul]

/-- Combined $L^2(\mathbb{T})$ norm identity
`∫ (‖alphaPoly j‖^2 + ‖betaPoly j‖^2) = ∏ s ∈ range (j + 1), (1 + ‖δ s‖^2)`. -/
theorem norm_sq_alphaPoly_add_betaPoly (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1)
    (δ : ℕ → ℂ) (j : ℕ) :
    (∫ x : UnitAddCircle, (‖polyOnCircle (alphaPoly ε n δ j) x‖ ^ 2 +
        ‖polyOnCircle (betaPoly ε n δ j) x‖ ^ 2) ∂AddCircle.haarAddCircle) =
      ∏ s ∈ Finset.range (j + 1), (1 + ‖δ s‖ ^ 2) := by
  have hint (p : ℂ[X]) :
      Integrable (fun x : UnitAddCircle ↦ ‖polyOnCircle p x‖ ^ 2) AddCircle.haarAddCircle :=
    ((continuous_polyOnCircle p).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add (hint _) (hint _)]
  induction j with
  | zero => simp [polyOnCircle_def]
  | succ j ih =>
    rw [norm_sq_alphaPoly_eq hn hε δ j, norm_sq_betaPoly_eq hn ε δ j, Finset.prod_range_succ, ← ih]
    ring

/-- Polynomial-level uniform $L^2(\mathbb{T})$ bounds for square-summable `δ` and `‖ε‖ = 1`. -/
theorem norm_sq_alphaPoly_betaPoly_le (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1)
    {δ : ℕ → ℂ} (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) (j : ℕ) :
    (1 ≤ ∫ x : UnitAddCircle, ‖polyOnCircle (alphaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle) ∧
      (∫ x : UnitAddCircle, ‖polyOnCircle (alphaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle ≤
        1 + Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2)) ∧
      (∫ x : UnitAddCircle, ‖polyOnCircle (betaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle ≤
        Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2)) := by
  have h1 : 1 ≤ ∫ x : UnitAddCircle,
      ‖polyOnCircle (alphaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    induction j with
    | zero => simp [polyOnCircle_def]
    | succ m ih =>
      rw [norm_sq_alphaPoly_eq hn hε δ m]
      have hnn : 0 ≤ ∫ x : UnitAddCircle,
          ‖polyOnCircle (betaPoly ε n δ m) x‖ ^ 2 ∂AddCircle.haarAddCircle :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (sq_nonneg ‖δ (m + 1)‖) hnn]
  have hint (p : ℂ[X]) :
      Integrable (fun x : UnitAddCircle ↦ ‖polyOnCircle p x‖ ^ 2) AddCircle.haarAddCircle :=
    ((continuous_polyOnCircle p).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum := norm_sq_alphaPoly_add_betaPoly hn hε δ j
  rw [integral_add (hint _) (hint _)] at hsum
  have hB0 : 0 ≤ ∫ x : UnitAddCircle,
      ‖polyOnCircle (betaPoly ε n δ j) x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hprod : (∏ s ∈ Finset.range (j + 1), (1 + ‖δ s‖ ^ 2)) ≤ Real.exp (∑' s, ‖δ s‖ ^ 2) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s _ ↦ by
      linarith [Real.add_one_le_exp (‖δ s‖ ^ 2)]).trans <| (Real.exp_sum _ _).symm.le.trans <|
        Real.exp_le_exp.mpr (hδ.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
  have hexp : Real.exp (∑' s, ‖δ s‖ ^ 2) - 1 ≤ Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(∑' s, ‖δ s‖ ^ 2)))
      (Real.exp_pos (∑' s, ‖δ s‖ ^ 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  exact ⟨h1, by linarith, by linarith⟩

/-- Uniform quantitative $L^2(\mathbb{T})$ bounds on `unnormAStar` and `unnormB` for arbitrary
square-summable `δ` and `ε ^ 2 = 1`, covering both $\mathrm{SU}(1,1)$ and $\mathrm{SU}(2)$. -/
theorem sup_norm_sq_unnormAStar_unnormB_bounds_general {ε : ℝ} (hε : ε ^ 2 = 1)
    (hn : IsLacunarySeq n q) {δ : ℕ → ℂ} (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) (k : ℤ) :
    (1 ≤ ∫ x : UnitAddCircle,
        ‖unnormAStar (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2
          ∂AddCircle.haarAddCircle) ∧
      (∫ x : UnitAddCircle,
          ‖unnormAStar (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ 1 + Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2)) ∧
      (∫ x : UnitAddCircle,
          ‖unnormB (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2)) := by
  have hRHS_nonneg : 0 ≤ Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2) :=
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun s ↦ sq_nonneg ‖δ s‖)
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    have hsq : |ε| ^ 2 = 1 := by simpa [sq_abs] using hε
    simpa [Complex.norm_real] using (show |ε| = 1 by nlinarith [abs_nonneg ε])
  rcases le_or_gt k 0 with hk0 | hkpos
  · have hA1 (x : UnitAddCircle) :
        ‖unnormAStar (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2 = 1 := by
      have h0 : unnormA (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ) = 1 :=
        congr_fun (congr_fun
          (unnormTransfer_le_zero (ε : ℂ) (sparseSeq n δ) hk0 (AddCircle.toCircle x : ℂ)) 0) 0
      rw [unnormAStar_circle, h0]; simp
    have hB0 (x : UnitAddCircle) :
        ‖unnormB (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2 = 0 := by
      have h0 : unnormB (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ) = 0 :=
        congr_fun (congr_fun
          (unnormTransfer_le_zero (ε : ℂ) (sparseSeq n δ) hk0 (AddCircle.toCircle x : ℂ)) 1) 0
      rw [h0]; simp
    simp_rw [hA1, hB0, integral_const, probReal_univ, one_smul]
    exact ⟨le_rfl, by linarith, hRHS_nonneg⟩
  · let m := k.toNat; have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg (by omega)
    let j := lacunaryIdx n m
    have htr := fun w ↦ unnormTransfer_sparseSeq_eq_lacunaryIdx hn (ε : ℂ) δ (m := m) (by omega) w
    have hA_eq (x : UnitAddCircle) :
        unnormAStar (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ) =
          polyOnCircle (alphaPoly (ε : ℂ) n δ j) x := by
      rw [← hm_eq, (unnormAStar_unnormB_congr_transfer htr _).1, polyOnCircle_def,
        eval_alphaPoly_circle hε hn δ j (AddCircle.toCircle x)]
    have hB_eq (x : UnitAddCircle) :
        unnormB (ε : ℂ) (sparseSeq n δ) k (AddCircle.toCircle x : ℂ) =
          polyOnCircle (betaPoly (ε : ℂ) n δ j) x := by
      rw [← hm_eq, (unnormAStar_unnormB_congr_transfer htr _).2, polyOnCircle_def,
        eval_betaPoly_circle hε hn δ j (AddCircle.toCircle x)]
    simp_rw [hA_eq, hB_eq]; exact norm_sq_alphaPoly_betaPoly_le hn hε_norm hδ j

/-- Uniform $L^2(\mathbb{T})$ bounds for $\mathrm{SU}(1,1)$ unnormalized entries under
`∑' j, ‖δ j‖ ^ 2 ≤ 1 / 4`, giving both `Real.exp S * S` and `Real.exp (1 / 4) * S`. -/
theorem sup_norm_sq_unnormAStar_unnormB_bounds (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_le : (∑' j, ‖δ j‖ ^ 2) ≤ 1 / 4) (k : ℤ) :
    (1 ≤ ∫ x : UnitAddCircle,
        ‖unnormAStar 1 (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2 ∂AddCircle.haarAddCircle) ∧
      (∫ x : UnitAddCircle,
          ‖unnormAStar 1 (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ 1 + Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2)) ∧
      (∫ x : UnitAddCircle,
          ‖unnormAStar 1 (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ 1 + Real.exp (1 / 4) * (∑' s, ‖δ s‖ ^ 2)) ∧
      (∫ x : UnitAddCircle,
          ‖unnormB 1 (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2)) ∧
      (∫ x : UnitAddCircle,
          ‖unnormB 1 (sparseSeq n δ) k (AddCircle.toCircle x : ℂ)‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ Real.exp (1 / 4) * (∑' s, ‖δ s‖ ^ 2)) := by
  obtain ⟨h1, hA, hB⟩ :=
    sup_norm_sq_unnormAStar_unnormB_bounds_general (ε := 1) (by norm_num) hn hδ k
  have hexp : Real.exp (∑' s, ‖δ s‖ ^ 2) * (∑' s, ‖δ s‖ ^ 2) ≤
      Real.exp (1 / 4) * (∑' s, ‖δ s‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ_le) (tsum_nonneg fun s ↦ sq_nonneg ‖δ s‖)
  simp only [Complex.ofReal_one] at h1 hA hB
  exact ⟨h1, hA, hA.trans (by linarith), hB, hB.trans hexp⟩

end L2Estimates

/-! ### Section 4: Coefficient Stabilization, $L^2$ Fourier Limits, and $p = \infty$ Sharpness -/

section StabilizationAndSharpness

/-- Stabilized `s`-th Fourier coefficient `x_s` of the sequence `alphaPoly ε n δ j`. -/
noncomputable def limCoeffA (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (s : ℕ) : ℂ :=
  (alphaPoly ε n δ s).coeff s
/-- Stabilized `s`-th Fourier coefficient `y_s` of the sequence `betaPoly ε n δ j`. -/
noncomputable def limCoeffB (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (s : ℕ) : ℂ :=
  (betaPoly ε n δ s).coeff s
/-- Definitional formula for `limCoeffA`. -/
theorem limCoeffA_def (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (s : ℕ) :
    limCoeffA ε n δ s = (alphaPoly ε n δ s).coeff s := by rfl
/-- Definitional formula for `limCoeffB`. -/
theorem limCoeffB_def (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) (s : ℕ) :
    limCoeffB ε n δ s = (betaPoly ε n δ s).coeff s := by rfl

private theorem monotone_lacunary_gap (hn : IsLacunarySeq n q) :
    Monotone (fun j ↦ n (j + 1) - n j) := fun j m hjm ↦ by
  rcases eq_or_lt_of_le hjm with rfl | hlt
  · exact le_rfl
  · dsimp only; have := hn.strictMono.monotone (by omega : j + 1 ≤ m); have := hn.two_mul_le_succ m
    omega

private theorem coeff_stabilize_of_step {P : ℕ → ℂ[X]} {b : ℕ → ℕ} (hmono : Monotone b)
    (hstep : ∀ j s, s < b j → (P (j + 1)).coeff s = (P j).coeff s)
    {j m s : ℕ} (hjm : j ≤ m) (hs : s < b j) : (P m).coeff s = (P j).coeff s := by
  induction m with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · rfl
    · have hle := Nat.lt_succ_iff.mp hlt; rw [hstep m s (hs.trans_le (hmono hle)), ih hle]

/-- Coefficient stabilization `(alphaPoly ε n δ j).coeff s = limCoeffA ε n δ s` for
`s < n (j + 1) - n j`. -/
theorem coeff_alphaPoly_eq_limCoeffA_of_lt (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j s : ℕ}
    (hs : s < n (j + 1) - n j) : (alphaPoly ε n δ j).coeff s = limCoeffA ε n δ s := by
  have hstep (k r : ℕ) (hr : r < n (k + 1) - n k) :
      (alphaPoly ε n δ (k + 1)).coeff r = (alphaPoly ε n δ k).coeff r := by
    change (alphaPoly ε n δ k + alphaBlock ε n δ (k + 1)).coeff r = _
    rw [coeff_add, coeff_alphaBlock_eq_zero_of_lt hn ε δ (Nat.le_add_left 1 k) (by simpa using hr),
      add_zero]
  rw [limCoeffA_def]; rcases le_or_gt j s with hjs | hjs
  · exact (coeff_stabilize_of_step (monotone_lacunary_gap hn) hstep hjs hs).symm
  · have := Nat.lt_two_pow_self.trans_le (hn.two_pow_le s); have := hn.two_mul_le_succ s
    exact coeff_stabilize_of_step (monotone_lacunary_gap hn) hstep hjs.le (by omega)
/-- Coefficient stabilization for `alphaPoly` for all `j ≥ s`. -/
theorem coeff_alphaPoly_eq_limCoeffA (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j s : ℕ}
    (hjs : s ≤ j) : (alphaPoly ε n δ j).coeff s = limCoeffA ε n δ s := by
  have := Nat.lt_two_pow_self.trans_le (hn.two_pow_le s)
  have := hn.strictMono.monotone hjs; have := hn.two_mul_le_succ j
  exact coeff_alphaPoly_eq_limCoeffA_of_lt hn ε δ (by omega)

/-- Coefficient stabilization `(betaPoly ε n δ j).coeff s = limCoeffB ε n δ s` for
`s ≤ n (j + 1) - n j`. -/
theorem coeff_betaPoly_eq_limCoeffB_of_le (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j s : ℕ}
    (hs : s ≤ n (j + 1) - n j) : (betaPoly ε n δ j).coeff s = limCoeffB ε n δ s := by
  have hmono : Monotone (fun k ↦ n (k + 1) - n k + 1) :=
    fun a b hab ↦ Nat.add_le_add_right (monotone_lacunary_gap hn hab) 1
  have hstep (k r : ℕ) (hr : r < n (k + 1) - n k + 1) :
      (betaPoly ε n δ (k + 1)).coeff r = (betaPoly ε n δ k).coeff r := by
    have := hn.pos k; have := hn.two_mul_le_succ k
    change (betaPoly ε n δ k + betaBlock ε n δ (k + 1)).coeff r = _
    rw [coeff_add, coeff_betaBlock_eq_zero_of_lt hn ε δ (Nat.le_add_left 1 k) (by simp; omega),
      add_zero]
  rw [limCoeffB_def]; rcases le_or_gt j s with hjs | hjs
  · exact (coeff_stabilize_of_step hmono hstep hjs (by omega)).symm
  · have := Nat.lt_two_pow_self.trans_le (hn.two_pow_le s); have := hn.two_mul_le_succ s
    exact coeff_stabilize_of_step hmono hstep hjs.le (by omega)
/-- Coefficient stabilization for `betaPoly` for all `j ≥ s`. -/
theorem coeff_betaPoly_eq_limCoeffB (hn : IsLacunarySeq n q) (ε : ℂ) (δ : ℕ → ℂ) {j s : ℕ}
    (hjs : s ≤ j) : (betaPoly ε n δ j).coeff s = limCoeffB ε n δ s := by
  have := Nat.lt_two_pow_self.trans_le (hn.two_pow_le s)
  have := hn.strictMono.monotone hjs; have := hn.two_mul_le_succ j
  exact coeff_betaPoly_eq_limCoeffB_of_le hn ε δ (by omega)

private theorem summable_sq_of_stabilize_poly (hn : IsLacunarySeq n q) {P : ℕ → ℂ[X]}
    {c : ℕ → ℂ} {B : ℝ} (hdeg : ∀ J, (P J).natDegree ≤ n J)
    (hstab : ∀ {J s}, s ≤ J → (P J).coeff s = c s)
    (hbdd : ∀ J, (∫ x : UnitAddCircle, ‖polyOnCircle (P J) x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ B) :
    Summable (fun s : ℕ ↦ ‖c s‖ ^ 2) :=
  summable_of_sum_le (c := B) (fun _ ↦ sq_nonneg _) fun u ↦ by
    let J := u.sup id
    have hsub : u ⊆ Finset.range (n J + 1) := fun s hs ↦ Finset.mem_range.mpr (by
      have hsJ : s ≤ J := Finset.le_sup (f := id) hs
      have hJn : J < n J := Nat.lt_two_pow_self.trans_le (hn.two_pow_le J); omega)
    rw [show ∑ s ∈ u, ‖c s‖ ^ 2 = ∑ s ∈ u, ‖(P J).coeff s‖ ^ 2 from Finset.sum_congr rfl fun s hs ↦
      by have hsJ : s ≤ J := Finset.le_sup (f := id) hs; rw [hstab hsJ]]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      ((integral_norm_sq_polyOnCircle_eq_sum_range (hdeg J)).symm.le.trans (hbdd J))

/-- Square-summability of the stabilized Fourier coefficients `limCoeffA` and `limCoeffB`. -/
theorem summable_sq_norm_limCoeff (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1) {δ : ℕ → ℂ}
    (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) :
    Summable (fun s : ℕ ↦ ‖limCoeffA ε n δ s‖ ^ 2) ∧
      Summable (fun s : ℕ ↦ ‖limCoeffB ε n δ s‖ ^ 2) :=
  ⟨summable_sq_of_stabilize_poly hn
      (fun J ↦ (natDegree_alphaPoly_le hn ε δ J).trans (Nat.sub_le _ _))
      (fun h ↦ coeff_alphaPoly_eq_limCoeffA hn ε δ h)
      (fun J ↦ (norm_sq_alphaPoly_betaPoly_le hn hε hδ J).2.1),
    summable_sq_of_stabilize_poly hn (fun J ↦ natDegree_betaPoly_le hn ε δ J)
      (fun h ↦ coeff_betaPoly_eq_limCoeffB hn ε δ h)
      (fun J ↦ (norm_sq_alphaPoly_betaPoly_le hn hε hδ J).2.2)⟩

private noncomputable def intCoeffExt (c : ℕ → ℂ) (k : ℤ) : ℂ := if 0 ≤ k then c k.toNat else 0
private theorem memℓp_two_intCoeffExt {c : ℕ → ℂ} (hc : Summable (fun s : ℕ ↦ ‖c s‖ ^ 2)) :
    Memℓp (intCoeffExt c) 2 := by
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine memℓp_gen (Summable.of_nat_of_neg_add_one
    (hc.congr fun s ↦ by rw [h2eq, Real.rpow_two]; simp [intCoeffExt])
    (summable_zero.congr fun s ↦ ?_))
  have hlt : ¬(0 ≤ -((s : ℤ) + 1)) := by omega
  rw [intCoeffExt, ite_eq_right hlt, h2eq]; norm_num

/-- The $L^2(\mathrm{UnitAddCircle})$ limit function `\widecheck{x}` synthesized via `fourierBasis`
from `limCoeffA ε n δ`. -/
noncomputable def limFunA (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  @dite _ (Memℓp (intCoeffExt (limCoeffA ε n δ)) 2) (Classical.propDecidable _)
    (fun h ↦ fourierBasis.repr.symm ⟨intCoeffExt (limCoeffA ε n δ), h⟩) (fun _ ↦ 0)
/-- The $L^2(\mathrm{UnitAddCircle})$ limit function `\widecheck{y}` synthesized via `fourierBasis`
from `limCoeffB ε n δ`. -/
noncomputable def limFunB (ε : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℂ) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  @dite _ (Memℓp (intCoeffExt (limCoeffB ε n δ)) 2) (Classical.propDecidable _)
    (fun h ↦ fourierBasis.repr.symm ⟨intCoeffExt (limCoeffB ε n δ), h⟩) (fun _ ↦ 0)

/-- Exact Fourier coefficients of `limFunA ε n δ` when `n` is lacunary, `‖ε‖ = 1`, and `δ ∈ ℓ²`. -/
theorem fourierCoeff_limFunA (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1) {δ : ℕ → ℂ}
    (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) (k : ℤ) :
    fourierCoeff (limFunA ε n δ) k = if 0 ≤ k then limCoeffA ε n δ k.toNat else 0 := by
  have hmem := memℓp_two_intCoeffExt (summable_sq_norm_limCoeff hn hε hδ).1
  rw [← fourierBasis_repr, limFunA, dite_eq_left hmem, LinearIsometryEquiv.apply_symm_apply]; rfl
/-- Exact Fourier coefficients of `limFunB ε n δ` when `n` is lacunary, `‖ε‖ = 1`, and `δ ∈ ℓ²`. -/
theorem fourierCoeff_limFunB (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1) {δ : ℕ → ℂ}
    (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) (k : ℤ) :
    fourierCoeff (limFunB ε n δ) k = if 0 ≤ k then limCoeffB ε n δ k.toNat else 0 := by
  have hmem := memℓp_two_intCoeffExt (summable_sq_norm_limCoeff hn hε hδ).2
  rw [← fourierBasis_repr, limFunB, dite_eq_left hmem, LinearIsometryEquiv.apply_symm_apply]; rfl

private theorem circlePartialSum_of_nonneg_fc {f : UnitAddCircle → ℂ} {p : ℂ[X]} {N : ℕ}
    (hdeg : p.natDegree ≤ N) (hneg : ∀ k : ℤ, k < 0 → fourierCoeff f k = 0)
    (hpos : ∀ s : ℕ, s ≤ N → fourierCoeff f (s : ℤ) = p.coeff s) (x : UnitAddCircle) :
    AddCircle.circlePartialSum N f x = polyOnCircle p x := by
  rw [AddCircle.circlePartialSum_apply, polyOnCircle_def,
    eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  let emb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hsplit : Finset.Icc (-(N : ℤ)) N =
      Finset.Ico (-(N : ℤ)) 0 ∪ (Finset.range (N + 1)).map emb := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_map,
      Finset.mem_range, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ if hk0 : k < 0 then Or.inl ⟨hk.1, hk0⟩
      else Or.inr ⟨k.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩,
      by rintro (hk | ⟨s, hs, rfl⟩) <;> omega⟩
  have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) ((Finset.range (N + 1)).map emb) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hk2
      dsimp only [emb, Function.Embedding.coeFn_mk] at hk1; rw [Finset.mem_Ico] at hk1; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero fun k hk ↦ by
      rw [hneg k (Finset.mem_Ico.mp hk).2, smul_zero], zero_add, Finset.sum_map]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  dsimp only [emb, Function.Embedding.coeFn_mk]
  rw [hpos s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), smul_eq_mul,
    fourier_natCast_eq_toCircle_pow, mul_comm]

/-- Every polynomial `alphaPoly ε n δ j` is an exact symmetric Fourier partial sum
`AddCircle.circlePartialSum N (limFunA ε n δ)` for `n j - 1 ≤ N < n (j + 1) - n j`. -/
theorem circlePartialSum_limFunA_eq_polyOnCircle (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1)
    {δ : ℕ → ℂ} (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) (j : ℕ) {N : ℕ} (hN1 : n j - 1 ≤ N)
    (hN2 : N < n (j + 1) - n j) (x : UnitAddCircle) :
    AddCircle.circlePartialSum N (limFunA ε n δ) x = polyOnCircle (alphaPoly ε n δ j) x :=
  circlePartialSum_of_nonneg_fc ((natDegree_alphaPoly_le hn ε δ j).trans hN1)
    (fun k hk ↦ by rw [fourierCoeff_limFunA hn hε hδ k, ite_eq_right (by omega)])
    (fun s hs ↦ by rw [fourierCoeff_limFunA hn hε hδ (s : ℤ), ite_eq_left (Nat.cast_nonneg s),
      Int.toNat_natCast, coeff_alphaPoly_eq_limCoeffA_of_lt hn ε δ (by omega)]) x
/-- Every polynomial `betaPoly ε n δ j` is an exact symmetric Fourier partial sum
`AddCircle.circlePartialSum N (limFunB ε n δ)` for `n j ≤ N ≤ n (j + 1) - n j`. -/
theorem circlePartialSum_limFunB_eq_polyOnCircle (hn : IsLacunarySeq n q) {ε : ℂ} (hε : ‖ε‖ = 1)
    {δ : ℕ → ℂ} (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) (j : ℕ) {N : ℕ} (hN1 : n j ≤ N)
    (hN2 : N ≤ n (j + 1) - n j) (x : UnitAddCircle) :
    AddCircle.circlePartialSum N (limFunB ε n δ) x = polyOnCircle (betaPoly ε n δ j) x :=
  circlePartialSum_of_nonneg_fc ((natDegree_betaPoly_le hn ε δ j).trans hN1)
    (fun k hk ↦ by rw [fourierCoeff_limFunB hn hε hδ k, ite_eq_right (by omega)])
    (fun s hs ↦ by rw [fourierCoeff_limFunB hn hε hδ (s : ℤ), ite_eq_left (Nat.cast_nonneg s),
      Int.toNat_natCast, coeff_betaPoly_eq_limCoeffB_of_le hn ε δ (by omega)]) x

/-- Carleson almost-everywhere convergence of `unnormAStar` and `unnormB` to `limFunA` and
`limFunB` on `UnitAddCircle` for `ε ^ 2 = 1`, simultaneously covering $\mathrm{SU}(1,1)$ and
$\mathrm{SU}(2)$. -/
theorem ae_tendsto_unnormAStar_unnormB_sparseSeq {ε : ℝ} (hε : ε ^ 2 = 1) (hn : IsLacunarySeq n q)
    {δ : ℕ → ℂ} (hδ : Summable (fun j ↦ ‖δ j‖ ^ 2)) :
    ∀ᵐ x : UnitAddCircle ∂AddCircle.haarAddCircle,
      Tendsto (fun m : ℕ ↦ unnormAStar (ε : ℂ) (sparseSeq n δ) m (AddCircle.toCircle x : ℂ))
        atTop (𝓝 (limFunA (ε : ℂ) n δ x)) ∧
      Tendsto (fun m : ℕ ↦ unnormB (ε : ℂ) (sparseSeq n δ) m (AddCircle.toCircle x : ℂ))
        atTop (𝓝 (limFunB (ε : ℂ) n δ x)) := by
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    have hsq : |ε| ^ 2 = 1 := by simpa [sq_abs] using hε
    simpa [Complex.norm_real] using (show |ε| = 1 by nlinarith [abs_nonneg ε])
  have haeA := AddCircle.carleson_ae_tendsto_circlePartialSum_of_memLp_two
    (Lp.memLp (limFunA (ε : ℂ) n δ))
  have haeB := AddCircle.carleson_ae_tendsto_circlePartialSum_of_memLp_two
    (Lp.memLp (limFunB (ε : ℂ) n δ))
  have htendB : Tendsto (fun m : ℕ ↦ n (lacunaryIdx n m)) atTop atTop :=
    hn.strictMono.tendsto_atTop.comp (tendsto_lacunaryIdx_atTop hn)
  have htendA : Tendsto (fun m : ℕ ↦ n (lacunaryIdx n m) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp htendB (B + 1)
      exact ⟨M, fun m hm ↦ by have hle : B + 1 ≤ n (lacunaryIdx n m) := hM m hm; omega⟩
  filter_upwards [haeA, haeB] with x hxA hxB
  refine ⟨(hxA.comp htendA).congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩),
    (hxB.comp htendB).congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)⟩
  · let j := lacunaryIdx n m; have := hn.pos j; have := hn.two_mul_le_succ j
    have htr := fun w ↦ unnormTransfer_sparseSeq_eq_lacunaryIdx hn (ε : ℂ) δ hm w
    rw [Function.comp_apply,
      circlePartialSum_limFunA_eq_polyOnCircle hn hε_norm hδ j le_rfl (by omega) x,
      polyOnCircle_def, eval_alphaPoly_circle hε hn δ j (AddCircle.toCircle x),
      ← (unnormAStar_unnormB_congr_transfer htr _).1]
  · let j := lacunaryIdx n m; have := hn.two_mul_le_succ j
    have htr := fun w ↦ unnormTransfer_sparseSeq_eq_lacunaryIdx hn (ε : ℂ) δ hm w
    rw [Function.comp_apply,
      circlePartialSum_limFunB_eq_polyOnCircle hn hε_norm hδ j le_rfl (by omega) x,
      polyOnCircle_def, eval_betaPoly_circle hε hn δ j (AddCircle.toCircle x),
      ← (unnormAStar_unnormB_congr_transfer htr _).2]

/-! #### Sharpness at `p = ∞` -/

private theorem eval_one_alphaPoly_betaPoly_real (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_im : ∀ j, (δ j).im = 0) : ∀ j : ℕ,
      ((alphaPoly 1 n δ j).eval 1).im = 0 ∧ ((betaPoly 1 n δ j).eval 1).im = 0 ∧
      (alphaPoly 1 n δ j).eval 1 + (betaPoly 1 n δ j).eval 1 =
        ∏ s ∈ Finset.range (j + 1), (1 + δ s)
  | 0 => by simp [hδ_im 0]
  | j + 1 => by
    obtain ⟨hAim, hBim, hsum⟩ := eval_one_alphaPoly_betaPoly_real hn hδ_im j
    have hdegB := degree_le_of_natDegree_le
      ((natDegree_betaPoly_le hn 1 δ j).trans (hn.strictMono (Nat.lt_succ_self j)).le)
    have hdegA := degree_le_of_natDegree_le (((natDegree_alphaPoly_le hn 1 δ j).trans
      (Nat.sub_le _ _)).trans (hn.strictMono (Nat.lt_succ_self j)).le)
    have hcsB : (circleStar (n (j + 1)) (betaPoly 1 n δ j)).eval 1 = (betaPoly 1 n δ j).eval 1 := by
      simpa [Complex.conj_eq_iff_im.mpr hBim] using
        eval_circleStar_circle (n (j + 1)) hdegB (1 : Circle)
    have hcsA : (circleStar (n (j + 1)) (alphaPoly 1 n δ j)).eval 1 =
        (alphaPoly 1 n δ j).eval 1 := by
      simpa [Complex.conj_eq_iff_im.mpr hAim] using
        eval_circleStar_circle (n (j + 1)) hdegA (1 : Circle)
    have hA_step : (alphaPoly 1 n δ (j + 1)).eval 1 =
        (alphaPoly 1 n δ j).eval 1 + δ (j + 1) * (betaPoly 1 n δ j).eval 1 := by
      rw [alphaPoly_succ, eval_add, eval_mul, eval_C, one_mul, hcsB]
    have hB_step : (betaPoly 1 n δ (j + 1)).eval 1 =
        (betaPoly 1 n δ j).eval 1 + δ (j + 1) * (alphaPoly 1 n δ j).eval 1 := by
      rw [betaPoly_succ, eval_add, eval_mul, eval_C, hcsA]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA_step, Complex.add_im, Complex.mul_im, hAim, hBim, hδ_im (j + 1)]; ring
    · rw [hB_step, Complex.add_im, Complex.mul_im, hAim, hBim, hδ_im (j + 1)]; ring
    · rw [hA_step, hB_step, Finset.prod_range_succ, ← hsum]; ring

/-- At `z = 1`, when every `δ j` has zero imaginary part, the sum of unnormalized
$\mathrm{SU}(1,1)$ entries at `n j` factors into `∏ s ∈ range (j + 1), (1 + δ s)`. -/
theorem unnormAStar_add_unnormB_one_eq_prod (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_im : ∀ j, (δ j).im = 0) (j : ℕ) :
    unnormAStar 1 (sparseSeq n δ) (n j) 1 + unnormB 1 (sparseSeq n δ) (n j) 1 =
      ∏ s ∈ Finset.range (j + 1), (1 + δ s) := by
  have hA := eval_alphaPoly_circle (ε := 1) (by norm_num) hn δ j (1 : Circle)
  have hB := eval_betaPoly_circle (ε := 1) (by norm_num) hn δ j (1 : Circle)
  simp only [Complex.ofReal_one, Circle.coe_one] at hA hB
  rw [← hA, ← hB]; exact (eval_one_alphaPoly_betaPoly_real hn hδ_im j).2.2

/-- **$p = \infty$ sharpness along `z = 1`**: if `n` is lacunary and `δ` has positive real values
in `(0, 1)` that are not `ℓ¹`-summable, then both the unnormalized sum at `z = 1` and the
normalized $\mathrm{SU}(1,1)$ entry `‖su11A (sparseSeq n δ) (n j) (n j) 1‖` diverge to `+∞`. -/
theorem tendsto_norm_su11A_one_atTop_of_not_summable (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_pos : ∀ j, 0 < (δ j).re) (hδ_im : ∀ j, (δ j).im = 0) (hδ_lt : ∀ j, ‖δ j‖ < 1)
    (hnot_l1 : ¬ Summable (fun j ↦ ‖δ j‖)) :
    Tendsto (fun j ↦ ‖unnormAStar 1 (sparseSeq n δ) (n j) 1 +
        unnormB 1 (sparseSeq n δ) (n j) 1‖) atTop atTop ∧
      Tendsto (fun j ↦ ‖su11A (sparseSeq n δ) (n j) (n j) 1‖) atTop atTop := by
  have hδ_eq (s : ℕ) : δ s = (‖δ s‖ : ℂ) := Complex.ext
    (by rw [Complex.ofReal_re, ← Complex.re_add_im (δ s), hδ_im s]
        simp [Real.norm_of_nonneg (hδ_pos s).le]) (by simp [hδ_im s])
  have h1sum (j : ℕ) : 1 + ∑ s ∈ Finset.range (j + 1), ‖δ s‖ ≤
      ∏ s ∈ Finset.range (j + 1), (1 + ‖δ s‖) := by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hnn : 0 ≤ ∑ s ∈ Finset.range (m + 1), ‖δ s‖ := Finset.sum_nonneg fun s _ ↦ norm_nonneg _
      nlinarith [mul_nonneg hnn (norm_nonneg (δ (m + 1))),
        mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + ‖δ (m + 1)‖)]
  have hprod_div : Tendsto (fun j ↦ ∏ s ∈ Finset.range (j + 1), (1 + ‖δ s‖)) atTop atTop :=
    tendsto_atTop_mono h1sum (tendsto_atTop_add_const_left _ 1 <|
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ norm_nonneg (δ j)).mp hnot_l1).comp
        (tendsto_add_atTop_nat 1))
  have hunnorm_eq (j : ℕ) :
      ‖unnormAStar 1 (sparseSeq n δ) (n j) 1 + unnormB 1 (sparseSeq n δ) (n j) 1‖ =
        ∏ s ∈ Finset.range (j + 1), (1 + ‖δ s‖) := by
    rw [unnormAStar_add_unnormB_one_eq_prod hn hδ_im j, show (∏ s ∈ Finset.range (j + 1), (1 + δ s))
        = ((∏ s ∈ Finset.range (j + 1), (1 + ‖δ s‖) : ℝ) : ℂ) by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun s _ ↦ by
        rw [Complex.ofReal_add, Complex.ofReal_one, ← hδ_eq s],
      Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  have hunnorm_div := hprod_div.congr fun j ↦ (hunnorm_eq j).symm
  refine ⟨hunnorm_div, ?_⟩
  have hF_lt (k : ℤ) : ‖sparseSeq n δ k‖ < 1 := by
    by_cases hk : ∃ j : ℕ, (n j : ℤ) = k
    · obtain ⟨j, rfl⟩ := hk; rw [sparseSeq_apply hn.injective]; exact hδ_lt j
    · push Not at hk; rw [sparseSeq_other n δ hk, norm_zero]; exact zero_lt_one
  have hle_two_su11A (j : ℕ) :
      ‖unnormAStar 1 (sparseSeq n δ) (n j) 1 + unnormB 1 (sparseSeq n δ) (n j) 1‖ ≤
        2 * ‖su11A (sparseSeq n δ) (n j) (n j) 1‖ := by
    have hrel := su11Transfer_eq_prod_smul_unnormTransfer
      (fun k hk ↦ sparseSeq_nonpos n hn.pos δ hk)
      (N := n j) (n := (n j : ℤ)) (Nat.cast_nonneg _) le_rfl 1
    let c : ℝ := ∏ k ∈ Finset.Icc (0 : ℤ) (n j), (Real.sqrt (1 - ‖sparseSeq n δ k‖ ^ 2))⁻¹
    have hc_ge_one : 1 ≤ c := Finset.one_le_prod₀ fun k _ ↦ one_le_inv_iff₀.mpr
      ⟨Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (sparseSeq n δ k), hF_lt k]),
       Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖sparseSeq n δ k‖])⟩
    have hA_entry := congrArg norm (congr_fun (congr_fun hrel 0) 0)
    have hB_entry := congrArg norm (congr_fun (congr_fun hrel 1) 0)
    change ‖su11A (sparseSeq n δ) (n j) (n j) 1‖ = _ at hA_entry
    change ‖su11B (sparseSeq n δ) (n j) (n j) 1‖ = _ at hB_entry
    have hc_cast : (∏ k ∈ Finset.Icc (0 : ℤ) (n j),
        ((Real.sqrt (1 - ‖sparseSeq n δ k‖ ^ 2))⁻¹ : ℂ)) = (c : ℂ) := by simp [c]
    rw [Matrix.smul_apply, smul_eq_mul, hc_cast, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hc_ge_one)] at hA_entry hB_entry
    change _ = c * ‖unnormA 1 (sparseSeq n δ) (n j) 1‖ at hA_entry
    change _ = c * ‖unnormB 1 (sparseSeq n δ) (n j) 1‖ at hB_entry
    have hA_star : ‖unnormAStar 1 (sparseSeq n δ) (n j) 1‖ =
        ‖unnormA 1 (sparseSeq n δ) (n j) 1‖ := by
      simpa using congrArg norm (unnormAStar_circle 1 (sparseSeq n δ) (n j) (1 : Circle))
    have hsq := norm_sq_su11A_eq hF_lt (n j) (n j) (1 : Circle); simp only [Circle.coe_one] at hsq
    have hB_le_A : ‖su11B (sparseSeq n δ) (n j) (n j) 1‖ ≤
        ‖su11A (sparseSeq n δ) (n j) (n j) 1‖ := by
      nlinarith [norm_nonneg (su11A (sparseSeq n δ) (n j) (n j) 1),
        norm_nonneg (su11B (sparseSeq n δ) (n j) (n j) 1)]
    have h1 : ‖unnormAStar 1 (sparseSeq n δ) (n j) 1‖ ≤ ‖su11A (sparseSeq n δ) (n j) (n j) 1‖ := by
      rw [hA_star, hA_entry]; exact le_mul_of_one_le_left (norm_nonneg _) hc_ge_one
    have h2 : ‖unnormB 1 (sparseSeq n δ) (n j) 1‖ ≤ ‖su11B (sparseSeq n δ) (n j) (n j) 1‖ := by
      rw [hB_entry]; exact le_mul_of_one_le_left (norm_nonneg _) hc_ge_one
    linarith [norm_add_le (unnormAStar 1 (sparseSeq n δ) (n j) 1)
      (unnormB 1 (sparseSeq n δ) (n j) 1)]
  exact tendsto_atTop_mono (fun j ↦ by linarith [hle_two_su11A j])
    (hunnorm_div.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2))

/-- Concrete `ℓ² \ ℓ¹` coefficient sequence `δ j = 1 / (j + 2)` witnessing `L^\infty(\mathbb{T})`
unboundedness of the sparse $\mathrm{SU}(1,1)$ NLFT. -/
noncomputable def sharpnessDelta (j : ℕ) : ℂ := Complex.ofReal (((j : ℝ) + 2)⁻¹)
/-- Definitional formula for `sharpnessDelta`. -/
theorem sharpnessDelta_def (j : ℕ) : sharpnessDelta j = Complex.ofReal (((j : ℝ) + 2)⁻¹) := by rfl

/-- The sequence `sharpnessDelta` is square-summable (`∈ ℓ²(ℕ)`), uniformly bounded by `1 / 2 < 1`,
and NOT `ℓ¹`-summable, so for every lacunary sequence `n`, the sequence of $\mathrm{SU}(1,1)$ NLFT
norms at `z = 1` is unbounded in `N`. -/
theorem not_bddAbove_norm_su11A_sharpnessDelta (hn : IsLacunarySeq n q) :
    Summable (fun j : ℕ ↦ ‖sharpnessDelta j‖ ^ 2) ∧ (∀ j : ℕ, ‖sharpnessDelta j‖ ≤ 1 / 2) ∧
      ¬ Summable (fun j : ℕ ↦ ‖sharpnessDelta j‖) ∧
      ¬ BddAbove (Set.range fun N : ℕ ↦ ‖su11A (sparseSeq n sharpnessDelta) N N 1‖) := by
  have hnorm (j : ℕ) : ‖sharpnessDelta j‖ = ((j : ℝ) + 2)⁻¹ := by
    rw [sharpnessDelta_def, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hl2 : Summable (fun j : ℕ ↦ ‖sharpnessDelta j‖ ^ 2) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
      fun j ↦ by rw [hnorm, inv_pow]; push_cast; rfl
  have hle_half (j : ℕ) : ‖sharpnessDelta j‖ ≤ 1 / 2 := by
    rw [hnorm, one_div]; exact inv_anti₀ (by positivity) (by linarith)
  have hnot_l1 : ¬ Summable (fun j : ℕ ↦ ‖sharpnessDelta j‖) := fun hsum ↦
    Real.not_summable_natCast_inv <| (summable_nat_add_iff 2).mp <|
      hsum.congr fun j ↦ by rw [hnorm]; push_cast; rfl
  have hdiv := (tendsto_norm_su11A_one_atTop_of_not_summable hn
    (fun j ↦ by rw [sharpnessDelta_def, Complex.ofReal_re]; positivity)
    (fun j ↦ by rw [sharpnessDelta_def, Complex.ofReal_im])
    (fun j ↦ (hle_half j).trans_lt (by norm_num)) hnot_l1).2
  refine ⟨hl2, hle_half, hnot_l1, fun ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp hdiv (B + 1)).exists
  linarith [hB ⟨n j, rfl⟩]

end StabilizationAndSharpness

end Papers.arxiv_2606_06661

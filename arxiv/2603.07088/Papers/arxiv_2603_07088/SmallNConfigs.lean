module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs

import Mathlib.Analysis.Complex.Norm
import Papers.arxiv_2603_07088.DiameterGraph

/-!
# Small-$n$ Exact Values ($n \le 3$), Square Benchmark, and $n = 4$ KKT System

This module formalizes Section 3.1 (exact values for $n \le 3$, non-optimality of the square for
$n = 4$, and the kite and saddle configurations) together with Claim
`\ref{claim:solve_equations_vv1}` from Appendix A of `arXiv:2603.07088`
under standard Lean axioms. It also exports small helper lemmas on complex norms and unit-circle
elements reused by the $n = 4$, $6$, and $12$ modules.

## Main declarations

- `norm_sq_complex`, `isDiamTwoFeasible_of_lt_sq_le_four`, `unit_ne_zero`, `unit_conj_eq_inv`,
  `unit_re_sq_add_im_sq`, `unit_sub_one_inv_re`: reusable complex-norm and unit-circle helpers
- `normalizedDeltaMax_zero`, `normalizedDeltaMax_one`, `normalizedDeltaMax_two`,
  `normalizedDeltaMax_three`: exact values $\overline{\Delta}_{\max}(n)$ for $n \le 3$
- `squareConfig`, `isDiamTwoFeasible_squareConfig`, `normalizedDiscProd_squareConfig`,
  `not_isMaximizer_squareConfig`: the square benchmark for $n = 4$
- `kiteConfig`, `isDiamTwoFeasible_kiteConfig`, `normalizedDiscProd_kiteConfig`:
  the extremal kite configuration
- `p4SaddleConfig`, `isDiamTwoFeasible_p4SaddleConfig`, `normalizedDiscProd_p4SaddleConfig`:
  the $P_4$ saddle configuration
- `solve_p4_kkt_equations`: Claim `\ref{claim:solve_equations_vv1}`

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 3.1 (unlabelled proposition for $n \le 3$, square benchmark)
  - Appendix A

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Complex Norm Helpers and Exact Values for $n \le 3$ -/

/-- Squared Euclidean norm of a complex number in terms of real and imaginary parts. -/
theorem norm_sq_complex (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- Diameter-$2$ feasibility criterion via upper-triangular squared pairwise distances. -/
theorem isDiamTwoFeasible_of_lt_sq_le_four {n : ℕ} {z : Fin n → ℂ}
    (h : ∀ i j : Fin n, i < j → (z i - z j).re ^ 2 + (z i - z j).im ^ 2 ≤ 4) :
    IsDiamTwoFeasible z := by
  rw [isDiamTwoFeasible_iff]
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact le_of_sq_le_sq (by rw [norm_sq_complex]; linarith [h i j hij]) (by norm_num)
  · simp
  · rw [norm_sub_rev]
    exact le_of_sq_le_sq (by rw [norm_sq_complex]; linarith [h j i hji]) (by norm_num)

private lemma discProd_fin2 (z : Fin 2 → ℂ) :
    discProd z = ‖z 0 - z 1‖ ^ 2 := by
  rw [discProd_eq_prod_lt_sq]
  have h : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  rw [h, Finset.prod_singleton]

private lemma discProd_fin3 (z : Fin 3 → ℂ) :
    discProd z = ‖z 0 - z 1‖ ^ 2 * ‖z 0 - z 2‖ ^ 2 * ‖z 1 - z 2‖ ^ 2 := by
  rw [discProd_eq_prod_lt_sq]
  have h : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma discProd_fin4 (z : Fin 4 → ℂ) :
    discProd z =
      ‖z 0 - z 1‖ ^ 2 * ‖z 0 - z 2‖ ^ 2 * ‖z 0 - z 3‖ ^ 2 *
      ‖z 1 - z 2‖ ^ 2 * ‖z 1 - z 3‖ ^ 2 * ‖z 2 - z 3‖ ^ 2 := by
  rw [discProd_eq_prod_lt_sq]
  have h : Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [h]; iterate 5 rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]; ring

/-- Unlabelled Proposition (Section 3.1): $\overline{\Delta}_{\max}(0) = 1$. -/
theorem normalizedDeltaMax_zero : normalizedDeltaMax 0 = 1 := by
  have hle : normalizedDeltaMax 0 ≤ 1 := normalizedDeltaMax_le_of_forall fun _ _ ↦ by simp
  have hfeas : IsDiamTwoFeasible (Fin.elim0 : Fin 0 → ℂ) :=
    (isDiamTwoFeasible_iff _).mpr fun i ↦ Fin.elim0 i
  have hge : (1 : ℝ) ≤ normalizedDeltaMax 0 := by
    simpa using normalizedDiscProd_le_normalizedDeltaMax hfeas
  linarith

/-- Unlabelled Proposition (Section 3.1): $\overline{\Delta}_{\max}(1) = 1$. -/
theorem normalizedDeltaMax_one : normalizedDeltaMax 1 = 1 := by
  have hle : normalizedDeltaMax 1 ≤ 1 := normalizedDeltaMax_le_of_forall fun _ _ ↦ by simp
  have hfeas : IsDiamTwoFeasible (0 : Fin 1 → ℂ) :=
    (isDiamTwoFeasible_iff _).mpr fun _ _ ↦ by simp
  have hge : (1 : ℝ) ≤ normalizedDeltaMax 1 := by
    simpa using normalizedDiscProd_le_normalizedDeltaMax hfeas
  linarith

/-- Unlabelled Proposition (Section 3.1): $\overline{\Delta}_{\max}(2) = 1$. -/
theorem normalizedDeltaMax_two : normalizedDeltaMax 2 = 1 := by
  have hle : normalizedDeltaMax 2 ≤ 1 := normalizedDeltaMax_le_of_forall fun z hz ↦ by
    rw [normalizedDiscProd_def]; have h4 := hz.discProd_le_two_pow; norm_num at h4 ⊢; linarith
  let z : Fin 2 → ℂ := ![0, 2]
  have hz_feas : IsDiamTwoFeasible z := isDiamTwoFeasible_of_lt_sq_le_four fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [z]
  have hz_val : normalizedDiscProd z = 1 := by
    rw [normalizedDiscProd_def, discProd_fin2, norm_sq_complex]; norm_num [z]
  linarith [normalizedDiscProd_le_normalizedDeltaMax hz_feas]

private lemma fin3_lt_cases {P : Fin 3 → Fin 3 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2) : ∀ i j : Fin 3, i < j → P i j := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

private lemma fin4_lt_cases {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) : ∀ i j : Fin 4, i < j → P i j := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

/-- Unlabelled Proposition (Section 3.1): $\overline{\Delta}_{\max}(3) = 64 / 27$. -/
theorem normalizedDeltaMax_three : normalizedDeltaMax 3 = 64 / 27 := by
  have hle : normalizedDeltaMax 3 ≤ 64 / 27 := normalizedDeltaMax_le_of_forall fun z hz ↦ by
    rw [normalizedDiscProd_def]; have h64 := hz.discProd_le_two_pow; norm_num at h64 ⊢; linarith
  let z : Fin 3 → ℂ := ![0, 2, 1 + (Real.sqrt 3 : ℂ) * Complex.I]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz_feas : IsDiamTwoFeasible z := by
    refine isDiamTwoFeasible_of_lt_sq_le_four (fin3_lt_cases ?_ ?_ ?_)
    · simp [z]; norm_num
    · simp [z]; linarith [h3]
    · simp [z]; ring_nf; linarith [h3]
  have hz_val : normalizedDiscProd z = 64 / 27 := by
    rw [normalizedDiscProd_def, discProd_fin3]
    have h01 : ‖z 0 - z 1‖ ^ 2 = 4 := by rw [norm_sq_complex]; simp [z]; norm_num
    have h02 : ‖z 0 - z 2‖ ^ 2 = 4 := by rw [norm_sq_complex]; simp [z]; linarith [h3]
    have h12 : ‖z 1 - z 2‖ ^ 2 = 4 := by rw [norm_sq_complex]; simp [z]; norm_num
    rw [h01, h02, h12]; norm_num
  linarith [normalizedDiscProd_le_normalizedDeltaMax hz_feas]

/-! ### 2. The Square Benchmark for $n = 4$ -/

/-- The regular square on the diameter-$2$ circle: `(1, i, -1, -i)`. -/
def squareConfig : Fin 4 → ℂ :=
  ![1, Complex.I, -1, -Complex.I]

/-- Definitional unfolding of `squareConfig`. -/
theorem squareConfig_def : squareConfig = ![1, Complex.I, -1, -Complex.I] := by rfl

/-- Componentwise evaluation of `squareConfig`. -/
@[simp] theorem squareConfig_apply (i : Fin 4) :
    squareConfig i = ![1, Complex.I, -1, -Complex.I] i := by rfl

/-- The square configuration `squareConfig` is diameter-$2$ feasible. -/
theorem isDiamTwoFeasible_squareConfig : IsDiamTwoFeasible squareConfig := by
  refine isDiamTwoFeasible_of_lt_sq_le_four fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | norm_num [squareConfig_def]

/-- The square configuration satisfies $\overline{\Delta}(\mathbf{z}) = 1$. -/
theorem normalizedDiscProd_squareConfig : normalizedDiscProd squareConfig = 1 := by
  rw [normalizedDiscProd_def, discProd_fin4]
  iterate 6 rw [norm_sq_complex]
  norm_num [squareConfig_def]

/-- The square is not a maximizer because its diameter graph consists only of the two diagonals
and is therefore disconnected, contradicting `diameterGraph_connected_of_isMaximizer`
(`lem:conn`). -/
theorem not_isMaximizer_squareConfig : ¬ IsMaximizer squareConfig := by
  intro hmax
  obtain ⟨w⟩ :=
    (diameterGraph_connected_of_isMaximizer (by norm_num : 1 ≤ 4) hmax).preconnected 0 1
  have hinv : ∀ {u v : Fin 4} (p : (diameterGraph squareConfig).Walk u v),
      u = 0 ∨ u = 2 → v = 0 ∨ v = 2 := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons a b c hab _ ih =>
      apply ih
      rw [diameterGraph_adj] at hab
      have hsq : ‖squareConfig a - squareConfig b‖ ^ 2 = 4 := by rw [hab.2]; norm_num
      rw [norm_sq_complex] at hsq
      rcases hu with rfl | rfl <;> fin_cases b <;> first
        | exact absurd rfl hab.1 | exact Or.inl rfl | exact Or.inr rfl
        | norm_num [squareConfig_def] at hsq
  rcases hinv w (Or.inl rfl) with h | h <;> exact absurd h (by decide)

/-! ### 3. The Kite Configuration, Saddle Configuration, and Claim `claim:solve_equations_vv1` -/

/-- The extremal kite configuration for $n = 4$ (`fig:n=4`):
`![Real.sqrt 3 + Complex.I, 0, Real.sqrt 3 - Complex.I, 2]`. -/
noncomputable def kiteConfig : Fin 4 → ℂ :=
  ![Real.sqrt 3 + Complex.I, 0, Real.sqrt 3 - Complex.I, 2]

/-- Definitional unfolding of `kiteConfig`. -/
theorem kiteConfig_def :
    kiteConfig = ![Real.sqrt 3 + Complex.I, 0, Real.sqrt 3 - Complex.I, 2] := by rfl

/-- Componentwise evaluation of `kiteConfig`. -/
@[simp] theorem kiteConfig_apply (i : Fin 4) :
    kiteConfig i = ![Real.sqrt 3 + Complex.I, 0, Real.sqrt 3 - Complex.I, 2] i := by rfl

/-- The kite configuration `kiteConfig` is diameter-$2$ feasible. -/
theorem isDiamTwoFeasible_kiteConfig : IsDiamTwoFeasible kiteConfig := by
  have h1 : 1 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine isDiamTwoFeasible_of_lt_sq_le_four (fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [kiteConfig_def]; linarith [h3]
  · simp [kiteConfig_def]; norm_num
  · simp [kiteConfig_def]; ring_nf; linarith [h1, h3]
  · simp [kiteConfig_def]; linarith [h3]
  · simp [kiteConfig_def]; norm_num
  · simp [kiteConfig_def]; ring_nf; linarith [h1, h3]

/-- The kite configuration achieves $\overline{\Delta} = 16(7 - 4\sqrt{3})$. -/
theorem normalizedDiscProd_kiteConfig :
    normalizedDiscProd kiteConfig = 16 * (7 - 4 * Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [normalizedDiscProd_def, discProd_fin4]
  have h01 : ‖kiteConfig 0 - kiteConfig 1‖ ^ 2 = 4 := by
    rw [norm_sq_complex]; simp [kiteConfig_def]; linarith [h3]
  have h02 : ‖kiteConfig 0 - kiteConfig 2‖ ^ 2 = 4 := by
    rw [norm_sq_complex]; simp [kiteConfig_def]; norm_num
  have h03 : ‖kiteConfig 0 - kiteConfig 3‖ ^ 2 = 8 - 4 * Real.sqrt 3 := by
    rw [norm_sq_complex]; simp [kiteConfig_def]; ring_nf; linarith [h3]
  have h12 : ‖kiteConfig 1 - kiteConfig 2‖ ^ 2 = 4 := by
    rw [norm_sq_complex]; simp [kiteConfig_def]; linarith [h3]
  have h13 : ‖kiteConfig 1 - kiteConfig 3‖ ^ 2 = 4 := by
    rw [norm_sq_complex]; simp [kiteConfig_def]; norm_num
  have h23 : ‖kiteConfig 2 - kiteConfig 3‖ ^ 2 = 8 - 4 * Real.sqrt 3 := by
    rw [norm_sq_complex]; simp [kiteConfig_def]; ring_nf; linarith [h3]
  rw [h01, h02, h03, h12, h13, h23]; ring_nf; linarith [h3]

/-- The $P_4$ saddle KKT configuration in Case (iii) of Appendix A:
`![5 / 4 + (Real.sqrt 7 / 4) * Complex.I, 0, 3 / 2 - (Real.sqrt 7 / 2) * Complex.I, 2]`. -/
noncomputable def p4SaddleConfig : Fin 4 → ℂ :=
  ![5 / 4 + (Real.sqrt 7 / 4) * Complex.I, 0, 3 / 2 - (Real.sqrt 7 / 2) * Complex.I, 2]

/-- Definitional unfolding of `p4SaddleConfig`. -/
theorem p4SaddleConfig_def :
    p4SaddleConfig =
      ![5 / 4 + (Real.sqrt 7 / 4) * Complex.I, 0,
        3 / 2 - (Real.sqrt 7 / 2) * Complex.I, 2] := by rfl

/-- Componentwise evaluation of `p4SaddleConfig`. -/
@[simp] theorem p4SaddleConfig_apply (i : Fin 4) :
    p4SaddleConfig i =
      ![5 / 4 + (Real.sqrt 7 / 4) * Complex.I, 0,
        3 / 2 - (Real.sqrt 7 / 2) * Complex.I, 2] i := by rfl

/-- The $P_4$ saddle configuration is diameter-$2$ feasible. -/
theorem isDiamTwoFeasible_p4SaddleConfig : IsDiamTwoFeasible p4SaddleConfig := by
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  refine isDiamTwoFeasible_of_lt_sq_le_four (fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [p4SaddleConfig_def, div_pow]; linarith [h7]
  · have hre : (p4SaddleConfig 0 - p4SaddleConfig 2).re = -1 / 4 := by
      simp [p4SaddleConfig_def]; ring
    have him : (p4SaddleConfig 0 - p4SaddleConfig 2).im = (3 / 4) * Real.sqrt 7 := by
      simp [p4SaddleConfig_def]; ring
    rw [hre, him, mul_pow]; nlinarith [h7]
  · simp [p4SaddleConfig_def, div_pow]; linarith [h7]
  · simp [p4SaddleConfig_def, div_pow]; linarith [h7]
  · simp [p4SaddleConfig_def]; norm_num
  · simp [p4SaddleConfig_def, div_pow]; linarith [h7]

/-- The $P_4$ saddle configuration satisfies $\overline{\Delta} = 1$. -/
theorem normalizedDiscProd_p4SaddleConfig : normalizedDiscProd p4SaddleConfig = 1 := by
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [normalizedDiscProd_def, discProd_fin4]
  have h01 : ‖p4SaddleConfig 0 - p4SaddleConfig 1‖ ^ 2 = 2 := by
    rw [norm_sq_complex]; simp [p4SaddleConfig_def]; ring_nf; norm_num [h7]
  have h02 : ‖p4SaddleConfig 0 - p4SaddleConfig 2‖ ^ 2 = 4 := by
    rw [norm_sq_complex]; simp [p4SaddleConfig_def]; ring_nf; norm_num [h7]
  have h03 : ‖p4SaddleConfig 0 - p4SaddleConfig 3‖ ^ 2 = 1 := by
    rw [norm_sq_complex]; simp [p4SaddleConfig_def]; ring_nf; norm_num [h7]
  have h12 : ‖p4SaddleConfig 1 - p4SaddleConfig 2‖ ^ 2 = 4 := by
    rw [norm_sq_complex]; simp [p4SaddleConfig_def]; ring_nf; norm_num [h7]
  have h13 : ‖p4SaddleConfig 1 - p4SaddleConfig 3‖ ^ 2 = 4 := by
    rw [norm_sq_complex]; simp [p4SaddleConfig_def]; norm_num
  have h23 : ‖p4SaddleConfig 2 - p4SaddleConfig 3‖ ^ 2 = 2 := by
    rw [norm_sq_complex]; simp [p4SaddleConfig_def]; ring_nf; norm_num [h7]
  rw [h01, h02, h03, h12, h13, h23]; norm_num

/-- A unit complex number is nonzero. -/
theorem unit_ne_zero {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h; simp [h] at hu

/-- For a unit complex number `u`, its conjugate equals its inverse `u⁻¹`. -/
theorem unit_conj_eq_inv {u : ℂ} (hu : ‖u‖ = 1) : starRingEnd ℂ u = u⁻¹ := by
  have hmul : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  exact eq_inv_of_mul_eq_one_left hmul

/-- A unit complex number satisfies `u.re ^ 2 + u.im ^ 2 = 1`. -/
theorem unit_re_sq_add_im_sq {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h := norm_sq_complex u; rw [hu, one_pow] at h; exact h.symm

/-- For a unit complex number `u ≠ 1`, `((u - 1)⁻¹).re = -1 / 2`. -/
theorem unit_sub_one_inv_re {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    ((u - 1)⁻¹).re = -1 / 2 := by
  have hu0 : u ≠ 0 := unit_ne_zero hu
  have h1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h2 : u⁻¹ - 1 ≠ 0 := by
    rw [← unit_conj_eq_inv hu, ← map_one (starRingEnd ℂ), ← map_sub]
    exact fun h ↦ h1 (by simpa using congr_arg (starRingEnd ℂ) h)
  have hsum : (u - 1)⁻¹ + starRingEnd ℂ (u - 1)⁻¹ = -1 := by
    rw [map_inv₀, map_sub, map_one, unit_conj_eq_inv hu]
    field_simp [h1, h2, hu0]; ring
  have hre := congr_arg Complex.re hsum
  simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] at hre
  linarith

/-- Claim: solving `\eqref{eq:P4-k4}`--`\eqref{eq:P4-k3}`
for unit $A, B \in \mathbb{C}$ with $\{3,4\}$ inactive (`‖2 * B - 2‖ < 2`) yields uniquely (up to
complex conjugation) $B = \frac{3}{4} \mp \frac{\sqrt{7}}{4} i$,
$A = -\frac{1}{8} \pm \frac{3\sqrt{7}}{8} i$, and
$\lambda_{2,4} = \lambda_{1,3} = \frac{3}{4}$, $\lambda_{2,3} = 0$. -/
theorem solve_p4_kkt_equations {A B : ℂ} {lam24 lam13 lam23 : ℝ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB0 : A + B ≠ 0) (hB1 : B ≠ 1) (hAB1 : A + B ≠ 1)
    (h34 : ‖2 * B - 2‖ < 2) :
    ((2 * (A + B) - 2)⁻¹ + (-2 : ℂ)⁻¹ + (2 * B - 2)⁻¹ = -2 * (lam24 : ℂ) ∧
     (2 * (A + B))⁻¹ + (2 * B)⁻¹ + (2 : ℂ)⁻¹ =
       2 * (lam23 : ℂ) * starRingEnd ℂ B + 2 * (lam24 : ℂ) ∧
     (-2 * (A + B))⁻¹ + (-2 * A)⁻¹ + (2 - 2 * (A + B))⁻¹ =
       -2 * (lam13 : ℂ) * starRingEnd ℂ A ∧
     (2 * A)⁻¹ + (-2 * B)⁻¹ + (2 - 2 * B)⁻¹ =
       2 * (lam13 : ℂ) * starRingEnd ℂ A - 2 * (lam23 : ℂ) * starRingEnd ℂ B) ↔
    (((B = 3 / 4 - (Real.sqrt 7 / 4) * Complex.I ∧
       A = -1 / 8 + (3 * Real.sqrt 7 / 8) * Complex.I) ∨
      (B = 3 / 4 + (Real.sqrt 7 / 4) * Complex.I ∧
       A = -1 / 8 - (3 * Real.sqrt 7 / 8) * Complex.I)) ∧
     lam24 = 3 / 4 ∧ lam13 = 3 / 4 ∧ lam23 = 0) := by
  have hA0 : A ≠ 0 := unit_ne_zero hA
  have hB0 : B ≠ 0 := unit_ne_zero hB
  have hAconj : starRingEnd ℂ A = A⁻¹ := unit_conj_eq_inv hA
  have hBconj : starRingEnd ℂ B = B⁻¹ := unit_conj_eq_inv hB
  have hBm1 : B - 1 ≠ 0 := sub_ne_zero.mpr hB1
  have hABm1 : A + B - 1 ≠ 0 := sub_ne_zero.mpr hAB1
  have h2AB2 : 2 * (A + B) - 2 ≠ 0 := fun h ↦ hABm1 (by linear_combination h / 2)
  have h2B2 : 2 * B - 2 ≠ 0 := fun h ↦ hBm1 (by linear_combination h / 2)
  have h2AB : 2 * (A + B) ≠ 0 := mul_ne_zero two_ne_zero hAB0
  have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB0
  have hn2AB : -2 * (A + B) ≠ 0 := mul_ne_zero (by norm_num) hAB0
  have hn2A : -2 * A ≠ 0 := mul_ne_zero (by norm_num) hA0
  have h2n2AB : 2 - 2 * (A + B) ≠ 0 := fun h ↦ hABm1 (by linear_combination -h / 2)
  have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA0
  have hn2B : -2 * B ≠ 0 := mul_ne_zero (by norm_num) hB0
  have h2n2B : 2 - 2 * B ≠ 0 := fun h ↦ hBm1 (by linear_combination -h / 2)
  constructor
  · rintro ⟨hk4, hk2, hk1, _⟩
    have hlam24_eq : 4 * (lam24 : ℂ) = 1 - (A + B - 1)⁻¹ - (B - 1)⁻¹ := by
      have h1 : -2 * ((2 * (A + B) - 2)⁻¹ + (-2 : ℂ)⁻¹ + (2 * B - 2)⁻¹) =
          1 - (A + B - 1)⁻¹ - (B - 1)⁻¹ := by field_simp [h2AB2, h2B2, hABm1, hBm1]; ring
      linear_combination h1 - congr_arg (fun x : ℂ ↦ -2 * x) hk4
    have hlam13_eq : 4 * (lam13 : ℂ) = 1 + A / (A + B) + A / (A + B - 1) := by
      have hm := congr_arg (fun x : ℂ ↦ -2 * A * x) hk1
      have hAA : A * starRingEnd ℂ A = 1 := by rw [hAconj, mul_inv_cancel₀ hA0]
      have hm' : -2 * A * ((-2 * (A + B))⁻¹ + (-2 * A)⁻¹ + (2 - 2 * (A + B))⁻¹) =
          4 * (lam13 : ℂ) := by
        rw [hm, show -2 * A * (-2 * (lam13 : ℂ) * starRingEnd ℂ A) =
          4 * (lam13 : ℂ) * (A * starRingEnd ℂ A) by ring, hAA, mul_one]
      have h1 : -2 * A * ((-2 * (A + B))⁻¹ + (-2 * A)⁻¹ + (2 - 2 * (A + B))⁻¹) =
          1 + A / (A + B) + A / (A + B - 1) := by
        field_simp [hn2AB, hn2A, h2n2AB, hA0, hAB0, hABm1]; ring
      exact hm'.symm.trans h1
    have hlam23_eq : 4 * (lam23 : ℂ) =
        ((A + 2 * B - 1) * (A * (2 * B - 1) + 2 * B * (B - 1))) /
          ((A + B) * (B - 1) * (A + B - 1)) := by
      have hm := congr_arg (fun x : ℂ ↦ 2 * B * x) hk2
      have hBB : B * starRingEnd ℂ B = 1 := by rw [hBconj, mul_inv_cancel₀ hB0]
      have hm' : 2 * B * ((2 * (A + B))⁻¹ + (2 * B)⁻¹ + (2 : ℂ)⁻¹) =
          4 * (lam23 : ℂ) + 4 * (lam24 : ℂ) * B := by
        rw [hm, show 2 * B * (2 * (lam23 : ℂ) * starRingEnd ℂ B + 2 * (lam24 : ℂ)) =
          4 * (lam23 : ℂ) * (B * starRingEnd ℂ B) + 4 * (lam24 : ℂ) * B by ring, hBB, mul_one]
      have hlhs : 2 * B * ((2 * (A + B))⁻¹ + (2 * B)⁻¹ + (2 : ℂ)⁻¹) =
          B / (A + B) + 1 + B := by field_simp [h2AB, h2B, hAB0, hB0]
      have h4 : 4 * (lam23 : ℂ) =
          B / (A + B) + 1 + B - B * (1 - (A + B - 1)⁻¹ - (B - 1)⁻¹) := by
        rw [← hlam24_eq]; linear_combination hlhs - hm'
      rw [h4]; field_simp [hAB0, hBm1, hABm1]; ring
    have hAB_conj_ne : A + B - A * B ≠ 0 := by
      intro h0
      have hst : starRingEnd ℂ (A + B - 1) = (A + B - A * B) / (A * B) := by
        simp only [map_sub, map_add, map_one, hAconj, hBconj]; field_simp [hA0, hB0]; ring
      rw [h0, zero_div] at hst
      exact hABm1 (by simpa using congr_arg (starRingEnd ℂ) hst)
    have h1B : 1 - B ≠ 0 := fun h ↦ hBm1 (by linear_combination -h)
    have hBinvm1_eq : B⁻¹ - 1 = (1 - B) / B := by field_simp [hB0]
    have hABinvm1_eq : A⁻¹ + B⁻¹ - 1 = (A + B - A * B) / (A * B) := by
      field_simp [hA0, hB0]; ring
    have hABinv0_eq : A⁻¹ + B⁻¹ = (A + B) / (A * B) := by field_simp [hA0, hB0]; ring
    have hconj_lam24 : (A + B - 1)⁻¹ + (B - 1)⁻¹ = (A⁻¹ + B⁻¹ - 1)⁻¹ + (B⁻¹ - 1)⁻¹ := by
      have hc := congr_arg (starRingEnd ℂ) hlam24_eq
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_sub, map_one, map_inv₀, map_add,
        hAconj, hBconj] at hc
      linear_combination hlam24_eq - hc
    have hp24 : 2 * A ^ 2 * B ^ 2 - A ^ 2 * B - A ^ 2 + 2 * A * B ^ 3 - 3 * A * B ^ 2 -
        3 * A * B + 2 * A - B ^ 3 - B ^ 2 + 2 * B = 0 := by
      have hsub : ((A + B - 1)⁻¹ + (B - 1)⁻¹) - ((A⁻¹ + B⁻¹ - 1)⁻¹ + (B⁻¹ - 1)⁻¹) = 0 :=
        sub_eq_zero.mpr hconj_lam24
      rw [hBinvm1_eq, hABinvm1_eq] at hsub
      have hid : ((A + B - 1)⁻¹ + (B - 1)⁻¹) -
            (((A + B - A * B) / (A * B))⁻¹ + ((1 - B) / B)⁻¹) =
          -(2 * A ^ 2 * B ^ 2 - A ^ 2 * B - A ^ 2 + 2 * A * B ^ 3 - 3 * A * B ^ 2 -
            3 * A * B + 2 * A - B ^ 3 - B ^ 2 + 2 * B) /
          ((A + B - 1) * (B - 1) * (A + B - A * B)) := by
        field_simp [hABm1, hBm1, h1B, hAB_conj_ne, hA0, hB0]; ring
      rw [hid] at hsub
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right
        (mul_ne_zero (mul_ne_zero hABm1 hBm1) hAB_conj_ne))
    have hp23 : (A + B ^ 2) *
        (3 * A ^ 2 * B - 3 * A ^ 2 + 3 * A * B ^ 2 - 8 * A * B + 3 * A - 3 * B ^ 2 + 3 * B) =
        0 := by
      have hc := congr_arg (starRingEnd ℂ) hlam23_eq
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_div₀, map_sub, map_add, map_one,
        hAconj, hBconj] at hc
      have hdiff : ((A + 2 * B - 1) * (A * (2 * B - 1) + 2 * B * (B - 1))) /
            ((A + B) * (B - 1) * (A + B - 1)) -
          ((A⁻¹ + 2 * B⁻¹ - 1) * (A⁻¹ * (2 * B⁻¹ - 1) + 2 * B⁻¹ * (B⁻¹ - 1))) /
            ((A⁻¹ + B⁻¹) * (B⁻¹ - 1) * (A⁻¹ + B⁻¹ - 1)) = 0 := by
        linear_combination -hlam23_eq + hc
      rw [hBinvm1_eq, hABinvm1_eq, hABinv0_eq] at hdiff
      have hid : ((A + 2 * B - 1) * (A * (2 * B - 1) + 2 * B * (B - 1))) /
            ((A + B) * (B - 1) * (A + B - 1)) -
          ((A⁻¹ + 2 * B⁻¹ - 1) * (A⁻¹ * (2 * B⁻¹ - 1) + 2 * B⁻¹ * ((1 - B) / B))) /
            (((A + B) / (A * B)) * ((1 - B) / B) * ((A + B - A * B) / (A * B))) =
          -((A + B ^ 2) * (3 * A ^ 2 * B - 3 * A ^ 2 + 3 * A * B ^ 2 - 8 * A * B + 3 * A -
            3 * B ^ 2 + 3 * B)) / ((A + B) * (B - 1) * (A + B - 1) * (A + B - A * B)) := by
        field_simp [hAB0, hBm1, h1B, hABm1, hA0, hB0, hAB_conj_ne]; ring
      rw [hid] at hdiff
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hAB0 hBm1) hABm1) hAB_conj_ne))
    have hA_eq : A = -B ^ 2 := by
      rcases mul_eq_zero.mp hp23 with h1 | hF
      · exact eq_neg_of_add_eq_zero_left h1
      · exfalso
        have hlin : (B - 1) * ((4 * B - 3) * A + 3 * B * (B - 1)) = 0 := by
          linear_combination -(2 * B + 1) * hF + 3 * hp24
        have hlin2 : (4 * B - 3) * A = -3 * B * (B - 1) := by
          linear_combination (mul_eq_zero.mp hlin).resolve_left hBm1
        have hnorm_eq : ‖4 * B - 3‖ ^ 2 = 9 * ‖B - 1‖ ^ 2 := by
          have hn := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) hlin2
          simp only [norm_mul, norm_neg, Complex.norm_ofNat, mul_pow, hA, hB, mul_one] at hn
          linarith
        have hBsq : B.re ^ 2 + B.im ^ 2 = 1 := unit_re_sq_add_im_sq hB
        have hn1 : ‖4 * B - 3‖ ^ 2 = 25 - 24 * B.re := by
          rw [norm_sq_complex]; simp; nlinarith [hBsq]
        have hn2 : ‖B - 1‖ ^ 2 = 2 - 2 * B.re := by
          rw [norm_sq_complex]; simp; linarith [hBsq]
        rw [hn1, hn2] at hnorm_eq; nlinarith [sq_nonneg B.im]
    have hpolyB : B * (B + 1) * (B ^ 2 - B + 1) * (2 * B ^ 2 - 3 * B + 2) = 0 := by
      have hs := hp24; rw [hA_eq] at hs; linear_combination hs
    have hBp1 : B + 1 ≠ 0 := fun h0 ↦ by
      rw [eq_neg_of_add_eq_zero_left h0] at h34; norm_num at h34
    have hBcyc : B ^ 2 - B + 1 ≠ 0 := by
      intro h0
      have hn : ‖B - 1‖ ^ 2 = 1 := by
        rw [← norm_pow, show (B - 1) ^ 2 = -B by linear_combination h0, norm_neg, hB]
      have h2B : ‖2 * B - 2‖ = 2 := by
        rw [show (2 * B - 2 : ℂ) = 2 * (B - 1) by ring, norm_mul, Complex.norm_ofNat]
        nlinarith [norm_nonneg (B - 1)]
      linarith
    have hBquad : 2 * B ^ 2 - 3 * B + 2 = 0 := by
      rcases mul_eq_zero.mp hpolyB with h1 | h4
      · rcases mul_eq_zero.mp h1 with h2 | h3
        · exact absurd ((mul_eq_zero.mp h2).resolve_left hB0) hBp1
        · exact absurd h3 hBcyc
      · exact h4
    have h7c : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hBsq : (4 * B - 3) ^ 2 = ((Real.sqrt 7 : ℂ) * Complex.I) ^ 2 := by
      rw [mul_pow, Complex.I_sq, h7c]; linear_combination 8 * hBquad
    have hB_sol : B = 3 / 4 - (Real.sqrt 7 / 4) * Complex.I ∨
        B = 3 / 4 + (Real.sqrt 7 / 4) * Complex.I := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBsq with h | h
      · right; linear_combination h / 4
      · left; linear_combination h / 4
    have hsol_pair : (B = 3 / 4 - (Real.sqrt 7 / 4) * Complex.I ∧
          A = -1 / 8 + (3 * Real.sqrt 7 / 8) * Complex.I) ∨
        (B = 3 / 4 + (Real.sqrt 7 / 4) * Complex.I ∧
          A = -1 / 8 - (3 * Real.sqrt 7 / 8) * Complex.I) := by
      rcases hB_sol with hBm | hBp
      · left; refine ⟨hBm, ?_⟩; rw [hA_eq, hBm]; ring_nf; rw [Complex.I_sq, h7c]; ring
      · right; refine ⟨hBp, ?_⟩; rw [hA_eq, hBp]; ring_nf; rw [Complex.I_sq, h7c]; ring
    have h24c : (lam24 : ℂ) = 3 / 4 := by
      have h1 : 4 * (lam24 : ℂ) * (A + B - 1) * (B - 1) =
          (A + B - 1) * (B - 1) - (B - 1) - (A + B - 1) := by
        rw [hlam24_eq]; field_simp [hABm1, hBm1]
      rw [hA_eq] at h1
      have hden : (-B ^ 2 + B - 1) * (B - 1) ≠ 0 := by
        rw [show -B ^ 2 + B - 1 = -(B ^ 2 - B + 1) by ring]
        exact mul_ne_zero (neg_ne_zero.mpr hBcyc) hBm1
      have h4c : 4 * (lam24 : ℂ) = 3 := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination h1 + B * hBquad :
          (4 * (lam24 : ℂ) - 3) * ((-B ^ 2 + B - 1) * (B - 1)) = 0)).resolve_right hden)
      linear_combination h4c / 4
    have h13c : (lam13 : ℂ) = 3 / 4 := by
      have h1 : 4 * (lam13 : ℂ) * (A + B) * (A + B - 1) =
          (A + B) * (A + B - 1) + A * (A + B - 1) + A * (A + B) := by
        rw [hlam13_eq]; field_simp [hAB0, hABm1]
      rw [hA_eq] at h1
      have hden : (-B ^ 2 + B) * (-B ^ 2 + B - 1) ≠ 0 := by
        rw [← hA_eq]; exact mul_ne_zero hAB0 hABm1
      have h4c : 4 * (lam13 : ℂ) = 3 := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination h1 + B * hBquad :
          (4 * (lam13 : ℂ) - 3) * ((-B ^ 2 + B) * (-B ^ 2 + B - 1)) = 0)).resolve_right hden)
      linear_combination h4c / 4
    have h23c : (lam23 : ℂ) = 0 := by
      have hnum : (A + 2 * B - 1) * (A * (2 * B - 1) + 2 * B * (B - 1)) = 0 := by
        rw [hA_eq]; linear_combination -((-B ^ 2 + 2 * B - 1) * B) * hBquad
      rw [hnum, zero_div] at hlam23_eq
      linear_combination hlam23_eq / 4
    exact ⟨hsol_pair, Complex.ofReal_inj.mp (by simpa using h24c),
      Complex.ofReal_inj.mp (by simpa using h13c), Complex.ofReal_inj.mp (by simpa using h23c)⟩
  · rintro ⟨hABsol, rfl, rfl, rfl⟩
    have verify : ∀ (s : ℝ), s ^ 2 = 7 → B = 3 / 4 + ((s / 4 : ℝ) : ℂ) * Complex.I →
        A = -1 / 8 - ((3 * s / 8 : ℝ) : ℂ) * Complex.I →
        (2 * (A + B) - 2)⁻¹ + (-2 : ℂ)⁻¹ + (2 * B - 2)⁻¹ = -2 * ((3 / 4 : ℝ) : ℂ) ∧
        (2 * (A + B))⁻¹ + (2 * B)⁻¹ + (2 : ℂ)⁻¹ =
          2 * ((0 : ℝ) : ℂ) * starRingEnd ℂ B + 2 * ((3 / 4 : ℝ) : ℂ) ∧
        (-2 * (A + B))⁻¹ + (-2 * A)⁻¹ + (2 - 2 * (A + B))⁻¹ =
          -2 * ((3 / 4 : ℝ) : ℂ) * starRingEnd ℂ A ∧
        (2 * A)⁻¹ + (-2 * B)⁻¹ + (2 - 2 * B)⁻¹ =
          2 * ((3 / 4 : ℝ) : ℂ) * starRingEnd ℂ A - 2 * ((0 : ℝ) : ℂ) * starRingEnd ℂ B := by
      intro s hs hBs hAs
      have hsc : (s : ℂ) ^ 2 = 7 := by rw [← Complex.ofReal_pow, hs]; norm_num
      have hB_sq : 2 * B ^ 2 - 3 * B + 2 = 0 := by
        rw [hBs]; push_cast; ring_nf; rw [Complex.I_sq]; ring_nf; rw [hsc]; norm_num
      have hA_eq : A = -B ^ 2 := by
        rw [hAs, hBs]; push_cast; ring_nf; rw [Complex.I_sq, hsc]; ring
      have h34c : ((3 / 4 : ℝ) : ℂ) = 3 / 4 := by norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h34c]; field_simp [h2AB2, h2B2]; rw [hA_eq]; linear_combination -4 * B * hB_sq
      · simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
        rw [h34c]; field_simp [h2AB, h2B]; rw [hA_eq]; linear_combination 4 * B * hB_sq
      · rw [hAconj, h34c]; field_simp [hn2AB, hn2A, h2n2AB, hA0]; rw [hA_eq]
        linear_combination 4 * B * hB_sq
      · simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
        rw [hAconj, h34c]; field_simp [h2A, hn2B, h2n2B, hA0]; rw [hA_eq]
        linear_combination -4 * B * hB_sq
    rcases hABsol with ⟨hBm, hAp⟩ | ⟨hBp, hAm⟩
    · exact verify (-Real.sqrt 7) (by simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)])
        (by rw [hBm]; push_cast; ring) (by rw [hAp]; push_cast; ring)
    · exact verify (Real.sqrt 7) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7))
        (by rw [hBp]; push_cast; ring) (by rw [hAm]; push_cast; ring)

end Papers.arxiv_2603_07088

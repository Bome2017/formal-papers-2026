module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Stanley Osher, "Scalable
   Fixed-Point Framework for High-Dimensional Hamilton-Jacobi Equations", arXiv:2602.05124 (v1),
   https://arxiv.org/abs/2602.05124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05124.FixedPointHopfLax

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# High-Dimensional Smooth Hamilton--Jacobi Benchmarks: Burgers, LQR, and Cubic Hamiltonians

Formalizes Section 3.1 (`\label{sec:experiments}`) of Yesom Park and Stanley Osher,
*Scalable Fixed-Point Framework for High-Dimensional Hamilton--Jacobi Equations*
(`arXiv:2602.05124v1`):

1. **Isotropic quadratic / Burgers' equation** (`\label{tab:comparison}`, `main.tex`
   lines 785--794):
   `burgersQuad`, Legendre self-duality, unique global minimizer `(1 + t)⁻¹ • x` and exact value
   `‖x‖ ^ 2 / (2 * (1 + t))` for all `0 < t`, classical and evolutionary Crandall--Lions viscosity
   Hamilton--Jacobi PDE (`hamiltonJacobi_pde_burgersQuad`, `isEvolutiveHJSolutionOn_burgersQuad`),
   closed-form Picard iterates, and global linear convergence for `0 ≤ t < 1`.
2. **Anisotropic LQR optimal control** (`\label{eq:lqr_ocp}`, `\label{tab:lqr_results}`, `main.tex`
   lines 849--903): random Gaussian SPD Gram construction `posDef_smul_transpose_mul_self_add_one`,
   `lqrHamiltonian`, `lqrLagrangian`, `lqrInitCost`, Legendre duality, invertibility of
   `1 + t • (R⁻¹ * Q)` and `1 + t • (Q * R⁻¹)` for all `0 < t`, unique global Hopf--Lax and Bolza
   minimizer `Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x` (matching `(1 + t • (Q * R⁻¹))⁻¹ x`
   under `Commute Q R`), unconditional value `(1 / 2) * ⟪x, ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ`,
   `Fin 2` non-commuting SPD counterexample `counterexample_lqr_noncommuting_minimizer`, non-vacuity
   witness `witness_lqr_convergence_fin2`, and Picard convergence under `t * ‖R⁻¹ * Q‖₂ < 1`.
3. **Cubic Hamiltonian problem** (`\label{tab:hopf_lax_results}`, `main.tex` lines 905--934):
   `cubicHamiltonian`, `cubicInitCost`, exact Legendre--Fenchel conjugate `(2 / 3) * ‖q‖ ^ (3 / 2)`,
   Fréchet gradients, explicit Picard step `x - (9 * t * ‖y‖ ^ 3) • y`, strict convexity of
   `cubicHamiltonian`, convexity of `cubicInitCost`, and unique variational minimizer
   `existsUnique_min_hopfLaxRealObj_cubic`.

## Main declarations

- Burgers' quadratic HJ: `burgersQuad`, `burgersQuad_nonneg`, `continuous_burgersQuad`,
  `convexOn_burgersQuad`, `fenchelConjugate_burgersQuad`, `toReal_fenchelConjugate_burgersQuad`,
  `hopfLaxRealObj_burgersQuad_eq`, `hopfLaxRealObj_burgersQuad_strict_min`,
  `hopfLaxConjugateObj_burgersQuad_strict_min`, `hopfLaxVal_burgersQuad`, `hopfLax_burgersQuad_eq`,
  `hasGradientAt_burgersQuad`, `gradient_burgersQuad`, `hamiltonJacobi_pde_burgersQuad`,
  `isEvolutiveHJSolutionOn_burgersQuad`, `picardHopfLaxOp_burgersQuad`,
  `picardHopfLaxIter_burgersQuad`, `tendsto_picardHopfLaxIter_burgersQuad`.
- Anisotropic LQR control: `posDef_smul_transpose_mul_self_add_one`, `lqrHamiltonian`,
  `lqrLagrangian`, `lqrInitCost`, `fenchelConjugate_lqrHamiltonian`,
  `toReal_fenchelConjugate_lqrHamiltonian`, `gradient_lqrHamiltonian`, `gradient_lqrInitCost`,
  `isUnit_one_add_smul_inv_mul`, `isUnit_one_add_smul_mul_inv`, `lqr_minimizer_eq_of_commute`,
  `hopfLaxRealObj_lqr_eq`, `hopfLaxRealObj_lqr_strict_min`, `hopfLaxVal_lqr`,
  `lqr_bolza_minimizer`, `counterexample_lqr_noncommuting_minimizer`,
  `tendsto_picardHopfLaxIter_lqr`, `witness_lqr_convergence_fin2`.
- Cubic Hamiltonian: `cubicHamiltonian`, `cubicInitCost`, `fenchelConjugate_cubicHamiltonian`,
  `hasGradientAt_cubicInitCost`, `hasGradientAt_cubicHamiltonian`, `gradient_cubicInitCost`,
  `gradient_cubicHamiltonian`, `picardHopfLaxOp_cubic`, `strictConvexOn_cubicHamiltonian`,
  `convexOn_cubicInitCost`, `existsUnique_min_hopfLaxRealObj_cubic`.

## Source correspondence

- `main.tex`:
  - `\label{sec:experiments}`, `\label{tab:comparison}` (Section 3.1.1, lines 784--848):
    `burgersQuad`, `hopfLaxVal_burgersQuad`, `hamiltonJacobi_pde_burgersQuad`,
    `isEvolutiveHJSolutionOn_burgersQuad`, `picardHopfLaxIter_burgersQuad`,
    `tendsto_picardHopfLaxIter_burgersQuad`.
  - `\label{eq:lqr_ocp}`, `\label{tab:lqr_results}` (Section 3.1.2, lines 849--903):
    `posDef_smul_transpose_mul_self_add_one`, `lqrHamiltonian`, `lqrLagrangian`, `lqrInitCost`,
    `hopfLaxRealObj_lqr_strict_min`, `lqr_minimizer_eq_of_commute`, `hopfLaxVal_lqr`,
    `lqr_bolza_minimizer`, `counterexample_lqr_noncommuting_minimizer`,
    `tendsto_picardHopfLaxIter_lqr`, `witness_lqr_convergence_fin2`.
  - `\label{tab:hopf_lax_results}` (Section 3.1.3, lines 905--934): `cubicHamiltonian`,
    `cubicInitCost`, `fenchelConjugate_cubicHamiltonian`, `picardHopfLaxOp_cubic`,
    `existsUnique_min_hopfLaxRealObj_cubic`.

## Formalization notes

Line 862 (`main.tex`, Section 3.1.2) writes the LQR minimizer as
`y* = (I + t Q R⁻¹)⁻¹ x`, whereas for non-commuting SPD matrices `Q, R` the unique minimizer is
`y* = (I + t R⁻¹ Q)⁻¹ x` (`hopfLaxRealObj_lqr_strict_min`, `lqr_bolza_minimizer`), coinciding with
`(I + t Q R⁻¹)⁻¹ x` under `Commute Q R` (`lqr_minimizer_eq_of_commute`) and refuted in `Fin 2` by
`counterexample_lqr_noncommuting_minimizer`; meanwhile line 863's closed-form value
`(1 / 2) xᵀ (I + t Q R⁻¹)⁻¹ Q x` holds unconditionally (`hopfLaxVal_lqr`). See
`README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_05124

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. High-Dimensional Burgers' / Isotropic Quadratic Hamilton--Jacobi Benchmark -/

section BurgersQuadratic

/-- Isotropic quadratic potential `(1 / 2) * ‖z‖ ^ 2` on a normed additive commutative group. -/
def burgersQuad {E : Type*} [NormedAddCommGroup E] (z : E) : ℝ := (1 / 2) * ‖z‖ ^ 2
theorem burgersQuad_def {E : Type*} [NormedAddCommGroup E] :
    burgersQuad = fun z : E ↦ (1 / 2) * ‖z‖ ^ 2 := by funext z; rw [burgersQuad]
@[simp, grind =] theorem burgersQuad_apply {E : Type*} [NormedAddCommGroup E] (z : E) :
    burgersQuad z = (1 / 2) * ‖z‖ ^ 2 := by rw [burgersQuad]

/-- `burgersQuad` is nonnegative everywhere on any normed additive commutative group. -/
theorem burgersQuad_nonneg {E : Type*} [NormedAddCommGroup E] (z : E) :
    0 ≤ burgersQuad z := by rw [burgersQuad_apply]; positivity
/-- `burgersQuad` is continuous on any normed additive commutative group. -/
theorem continuous_burgersQuad {E : Type*} [NormedAddCommGroup E] :
    Continuous (burgersQuad : E → ℝ) := by rw [burgersQuad_def]; fun_prop

section BurgersInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- `burgersQuad` is convex on `Set.univ` in any real inner product space. -/
theorem convexOn_burgersQuad : ConvexOn ℝ univ (burgersQuad : E → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [burgersQuad_apply, burgersQuad_apply, burgersQuad_apply, smul_eq_mul, smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at h2
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; rw [h1]; nlinarith [mul_nonneg ha hb]

/-- Self-duality of `burgersQuad` under `TauCeti.fenchelConjugate` on any real inner product
space. -/
theorem fenchelConjugate_burgersQuad (q : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (burgersQuad p : EReal)) q =
      (burgersQuad q : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun p ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, burgersQuad_apply,
      burgersQuad_apply]
    have hsq : 0 ≤ ‖p - q‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at hsq; linarith
  · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun p ↦ (burgersQuad p : EReal)) q q)
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, burgersQuad_apply,
      real_inner_self_eq_norm_sq]; linarith

/-- Real representative of the Legendre--Fenchel conjugate of `burgersQuad`. -/
theorem toReal_fenchelConjugate_burgersQuad (q : E) :
    (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (burgersQuad p : EReal)) q).toReal =
      burgersQuad q := by rw [fenchelConjugate_burgersQuad, EReal.toReal_coe]

/-- Exact completion-of-squares decomposition of `hopfLaxRealObj burgersQuad burgersQuad t x y`
around `(1 + t)⁻¹ • x` for all `0 < t`. -/
theorem hopfLaxRealObj_burgersQuad_eq {t : ℝ} (ht : 0 < t) (x y : E) :
    hopfLaxRealObj burgersQuad burgersQuad t x y =
      ‖x‖ ^ 2 / (2 * (1 + t)) + ((1 + t) / (2 * t)) * ‖y - (1 + t)⁻¹ • x‖ ^ 2 := by
  have ht1 : 0 < 1 + t := by linarith
  let yStar : E := (1 + t)⁻¹ • x; let d : E := y - yStar
  have hy : y = yStar + d := by simp [d]
  have hxy : x - y = (t * (1 + t)⁻¹) • x - d := by
    dsimp only [yStar, d]
    calc x - y = (1 - (1 + t)⁻¹) • x - (y - (1 + t)⁻¹ • x) := by rw [sub_smul, one_smul]; abel
      _ = (t * (1 + t)⁻¹) • x - (y - (1 + t)⁻¹ • x) := by
        congr 2; have := ht1.ne'; field_simp; ring
  rw [hopfLaxRealObj_apply, toReal_fenchelConjugate_burgersQuad, burgersQuad_apply,
    burgersQuad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow, hxy,
    norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, real_inner_smul_left]
  conv_lhs => arg 2; arg 2; arg 1; arg 1; rw [hy]
  rw [norm_add_sq_real, show ⟪yStar, d⟫_ℝ = (1 + t)⁻¹ * ⟪x, d⟫_ℝ from
    real_inner_smul_left x d (1 + t)⁻¹,
    show ‖yStar‖ = (1 + t)⁻¹ * ‖x‖ from by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht1.le)], mul_pow]
  have hnorm_d : ‖y - (1 + t)⁻¹ • x‖ = ‖d‖ := rfl
  rw [hnorm_d]; have := ht.ne'; have := ht1.ne'; field_simp; ring

private lemma hopfLaxRealObj_burgersQuad_min {t : ℝ} (ht : 0 < t) (x : E) :
    hopfLaxRealObj burgersQuad burgersQuad t x ((1 + t)⁻¹ • x) = ‖x‖ ^ 2 / (2 * (1 + t)) := by
  rw [hopfLaxRealObj_burgersQuad_eq ht, sub_self, norm_zero]; ring

/-- For all `0 < t`, `(1 + t)⁻¹ • x` is the unique strict global minimizer of
`hopfLaxRealObj burgersQuad burgersQuad t x`. -/
theorem hopfLaxRealObj_burgersQuad_strict_min {t : ℝ} (ht : 0 < t) {x y : E}
    (hy : y ≠ (1 + t)⁻¹ • x) :
    hopfLaxRealObj burgersQuad burgersQuad t x ((1 + t)⁻¹ • x) <
      hopfLaxRealObj burgersQuad burgersQuad t x y := by
  rw [hopfLaxRealObj_burgersQuad_min ht, hopfLaxRealObj_burgersQuad_eq ht]
  linarith [mul_pos (by positivity : 0 < (1 + t) / (2 * t))
    (sq_pos_of_pos (norm_sub_pos_iff.2 hy))]

/-- For all `0 < t`, `(1 + t)⁻¹ • x` is the unique strict global minimizer of
`hopfLaxConjugateObj burgersQuad burgersQuad t x`. -/
theorem hopfLaxConjugateObj_burgersQuad_strict_min {t : ℝ} (ht : 0 < t) {x y : E}
    (hy : y ≠ (1 + t)⁻¹ • x) :
    hopfLaxConjugateObj burgersQuad burgersQuad t x ((1 + t)⁻¹ • x) <
      hopfLaxConjugateObj burgersQuad burgersQuad t x y := by
  have hcoe (z : E) : hopfLaxConjugateObj burgersQuad burgersQuad t x z =
      (hopfLaxRealObj burgersQuad burgersQuad t x z : EReal) := by
    rw [hopfLaxConjugateObj_apply, hopfLaxRealObj_apply, fenchelConjugate_burgersQuad,
      EReal.toReal_coe, ← EReal.coe_mul, ← EReal.coe_add]
  rw [hcoe, hcoe, EReal.coe_lt_coe_iff]; exact hopfLaxRealObj_burgersQuad_strict_min ht hy

/-- Closed-form Hopf--Lax value `hopfLaxVal burgersQuad burgersQuad t x = ‖x‖ ^ 2 / (2 * (1 + t))`
for all `0 < t`. -/
theorem hopfLaxVal_burgersQuad {t : ℝ} (ht : 0 < t) (x : E) :
    hopfLaxVal burgersQuad burgersQuad t x = ‖x‖ ^ 2 / (2 * (1 + t)) := by
  have hcoe (z : E) : hopfLaxConjugateObj burgersQuad burgersQuad t x z =
      (hopfLaxRealObj burgersQuad burgersQuad t x z : EReal) := by
    rw [hopfLaxConjugateObj_apply, hopfLaxRealObj_apply, fenchelConjugate_burgersQuad,
      EReal.toReal_coe, ← EReal.coe_mul, ← EReal.coe_add]
  have hval : hopfLaxConjugateVal burgersQuad burgersQuad t x =
      ((‖x‖ ^ 2 / (2 * (1 + t)) : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_hopfLaxConjugateVal_iff.2 fun y ↦ ?_)
    · exact (hopfLaxConjugateVal_le burgersQuad burgersQuad t x ((1 + t)⁻¹ • x)).trans_eq
        (by rw [hcoe, hopfLaxRealObj_burgersQuad_min ht])
    · rw [hcoe, EReal.coe_le_coe_iff, hopfLaxRealObj_burgersQuad_eq ht]
      linarith [show 0 ≤ ((1 + t) / (2 * t)) * ‖y - (1 + t)⁻¹ • x‖ ^ 2 by positivity]
  rw [hopfLaxVal_apply, hval, EReal.toReal_coe]

/-- Exact equality `TauCeti.hopfLax burgersQuad burgersQuad t x = ‖x‖ ^ 2 / (2 * (1 + t))` and
agreement with `hopfLaxVal` for all `0 < t`. -/
theorem hopfLax_burgersQuad_eq {t : ℝ} (ht : 0 < t) (x : E) :
    TauCeti.hopfLax burgersQuad burgersQuad t x = ‖x‖ ^ 2 / (2 * (1 + t)) ∧
      hopfLaxVal burgersQuad burgersQuad t x = TauCeti.hopfLax burgersQuad burgersQuad t x := by
  have hfin (q : E) :
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (burgersQuad p : EReal)) q ≠ ⊤ := by
    rw [fenchelConjugate_burgersQuad]; exact EReal.coe_ne_top _
  have hbdd : BddBelow (range (burgersQuad : E → ℝ)) := ⟨0, forall_mem_range.2 burgersQuad_nonneg⟩
  have hL_bdd : BddBelow (range fun q : E ↦
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (burgersQuad p : EReal)) q).toReal) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; dsimp only; rw [toReal_fenchelConjugate_burgersQuad]
           exact burgersQuad_nonneg q⟩
  have hbridge := hopfLaxVal_eq_hopfLax ht.le hfin hbdd hL_bdd x
  have hcong : TauCeti.hopfLax
      (fun q : E ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (burgersQuad p : EReal)) q).toReal)
      burgersQuad t x = TauCeti.hopfLax burgersQuad burgersQuad t x := by
    rw [TauCeti.hopfLax_def, TauCeti.hopfLax_def]
    exact iInf_congr fun y ↦ by rw [toReal_fenchelConjugate_burgersQuad]
  rw [hcong] at hbridge; exact ⟨hbridge.symm.trans (hopfLaxVal_burgersQuad ht x), hbridge⟩
end BurgersInnerProduct

section BurgersHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient derivative `HasGradientAt burgersQuad z z` on a complete real inner product space. -/
theorem hasGradientAt_burgersQuad [CompleteSpace E] (z : E) : HasGradientAt burgersQuad z z := by
  have hfd : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (toDual ℝ E ((2 : ℝ) • z)) z := by
    convert (hasStrictFDerivAt_norm_sq z).hasFDerivAt using 1; ext w; simp
  rw [hasGradientAt_iff_hasFDerivAt]; convert hfd.const_mul (1 / 2 : ℝ) using 1
  · exact burgersQuad_def
  · ext w; simp

@[simp, grind =] theorem gradient_burgersQuad [CompleteSpace E] (z : E) :
    gradient burgersQuad z = z := (hasGradientAt_burgersQuad z).gradient

private lemma hasGradientAt_hopfLaxVal_burgersQuad [CompleteSpace E] {t : ℝ} (ht : 0 < t) (x : E) :
    HasGradientAt (fun x' ↦ hopfLaxVal burgersQuad burgersQuad t x') ((1 + t)⁻¹ • x) x := by
  have ht1 : 0 < 1 + t := by linarith
  have hfd : HasFDerivAt (fun x' : E ↦ (1 + t)⁻¹ * burgersQuad x')
      (toDual ℝ E ((1 + t)⁻¹ • x)) x := by
    convert (hasGradientAt_burgersQuad x).hasFDerivAt.const_mul (1 + t)⁻¹ using 1; ext w; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)
  dsimp only; rw [hopfLaxVal_burgersQuad ht x', burgersQuad_apply]; have := ht1.ne'; field_simp
private lemma hasDerivAt_hopfLaxVal_burgersQuad {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ hopfLaxVal burgersQuad burgersQuad s x)
      (-(‖x‖ ^ 2 / (2 * (1 + t) ^ 2))) t := by
  have ht1 : 1 + t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 / (2 * (1 + s)))
      (-(‖x‖ ^ 2 / (2 * (1 + t) ^ 2))) t := by
    convert (hasDerivAt_const t (‖x‖ ^ 2 / 2)).div h1 ht1 using 1
    · ext s; simp [div_eq_mul_inv]; ring
    · field_simp; ring
  exact h2.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hopfLaxVal_burgersQuad hs x)

/-- Classical Hamilton--Jacobi PDE `u_t + (1 / 2) ‖∇_x u‖² = 0` for `burgersQuad` at all `0 < t`. -/
theorem hamiltonJacobi_pde_burgersQuad [CompleteSpace E] {t : ℝ} (ht : 0 < t) (x : E) :
    deriv (fun s ↦ hopfLaxVal burgersQuad burgersQuad s x) t +
      burgersQuad (gradient (fun x' ↦ hopfLaxVal burgersQuad burgersQuad t x') x) = 0 := by
  have ht1 : 0 < 1 + t := by linarith
  rw [(hasDerivAt_hopfLaxVal_burgersQuad ht x).deriv,
    (hasGradientAt_hopfLaxVal_burgersQuad ht x).gradient, burgersQuad_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 ht1.le), mul_pow]
  have := ht1.ne'; field_simp; ring

/-- Evolutionary Crandall--Lions viscosity solution property for Burgers' quadratic Hopf--Lax
value `fun t x ↦ hopfLaxVal burgersQuad burgersQuad t x` on `(0, ∞) × E`. -/
theorem isEvolutiveHJSolutionOn_burgersQuad [CompleteSpace E] :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ (p : E) ↦ burgersQuad p) (Set.Ioi 0) Set.univ
      (fun t x ↦ hopfLaxVal burgersQuad burgersQuad t x) := by
  have hcd_num : ContDiff ℝ 1 (fun q : ℝ × E ↦ ‖q.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := E) (n := 1)).comp (contDiff_snd : ContDiff ℝ 1 fun q : ℝ × E ↦ q.2)
  have hcd_den : ContDiff ℝ 1 (fun q : ℝ × E ↦ (2 : ℝ) * (1 + q.1)) :=
    contDiff_const.mul (contDiff_const.add (contDiff_fst : ContDiff ℝ 1 fun q : ℝ × E ↦ q.1))
  have hcd_div : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ ‖q.2‖ ^ 2 / (2 * (1 + q.1)))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) :=
    hcd_num.contDiffOn.div hcd_den.contDiffOn fun q hq ↦ by
      have hq1 : 0 < q.1 := hq.1
      linarith
  have hcd_u : ContDiffOn ℝ 1
      (Function.uncurry (fun t (x : E) ↦ hopfLaxVal burgersQuad burgersQuad t x))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) :=
    hcd_div.congr fun q hq ↦ hopfLaxVal_burgersQuad hq.1 q.2
  exact (TauCeti.PDE.isEvolutiveHJSolutionOn_iff_classical (isOpen_Ioi.prod isOpen_univ)
    hcd_u).mpr fun t₀ ht₀ x₀ _ ↦ hamiltonJacobi_pde_burgersQuad ht₀ x₀

/-- Explicit Picard operator `x - t • y` for `burgersQuad`. -/
theorem picardHopfLaxOp_burgersQuad [CompleteSpace E] (t : ℝ) (x y : E) :
    picardHopfLaxOp burgersQuad burgersQuad t x y = x - t • y := by
  rw [picardHopfLaxOp_apply, gradient_burgersQuad, gradient_burgersQuad]

/-- Closed-form `k`-th Picard iterate for `burgersQuad` whenever `1 + t ≠ 0`. -/
theorem picardHopfLaxIter_burgersQuad [CompleteSpace E] {t : ℝ} (ht : 1 + t ≠ 0)
    (x y₀ : E) (k : ℕ) :
    picardHopfLaxIter burgersQuad burgersQuad t x y₀ k =
      (1 + t)⁻¹ • x + (-t) ^ k • (y₀ - (1 + t)⁻¹ • x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [picardHopfLaxIter_succ, ih, picardHopfLaxOp_burgersQuad, smul_add, sub_add_eq_sub_sub]
    have hsc : 1 - t * (1 + t)⁻¹ = (1 + t)⁻¹ := by field_simp; ring
    have h1 : x - t • (1 + t)⁻¹ • x = (1 + t)⁻¹ • x := by
      calc x - t • (1 + t)⁻¹ • x = (1 : ℝ) • x - (t * (1 + t)⁻¹) • x := by rw [one_smul, smul_smul]
        _ = (1 - t * (1 + t)⁻¹) • x := (sub_smul _ _ _).symm
        _ = (1 + t)⁻¹ • x := by rw [hsc]
    rw [h1, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; rw [pow_succ']; ring

/-- Global convergence of `picardHopfLaxIter burgersQuad burgersQuad t x y₀` to `(1 + t)⁻¹ • x`
when `0 ≤ t` and `t < 1`. -/
theorem tendsto_picardHopfLaxIter_burgersQuad [CompleteSpace E] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (x y₀ : E) :
    Tendsto (fun k ↦ picardHopfLaxIter burgersQuad burgersQuad t x y₀ k)
      atTop (𝓝 ((1 + t)⁻¹ • x)) := by
  have hne : 1 + t ≠ 0 := by linarith
  have hpow : Tendsto (fun k : ℕ ↦ (-t) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1)
  have hlim : Tendsto (fun k : ℕ ↦ (1 + t)⁻¹ • x + (-t) ^ k • (y₀ - (1 + t)⁻¹ • x))
      atTop (𝓝 ((1 + t)⁻¹ • x + (0 : ℝ) • (y₀ - (1 + t)⁻¹ • x))) :=
    Tendsto.add tendsto_const_nhds (hpow.smul_const (y₀ - (1 + t)⁻¹ • x))
  rw [zero_smul, add_zero] at hlim
  exact hlim.congr fun k ↦ (picardHopfLaxIter_burgersQuad hne x y₀ k).symm
end BurgersHilbert
end BurgersQuadratic

/-! ### 2. Anisotropic LQR Optimal Control Benchmark -/

section LQRBenchmark

/-- Random-matrix Gram construction: for `0 < s` and any `A : Matrix (Fin d) (Fin d) ℝ`,
`s • (A.transpose * A + 1)` is symmetric positive definite. -/
theorem posDef_smul_transpose_mul_self_add_one {d : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Matrix (Fin d) (Fin d) ℝ) : (s • (A.transpose * A + 1)).PosDef := by
  have hpsd : (A.transpose * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact (Matrix.PosDef.posSemidef_add hpsd Matrix.PosDef.one).smul hs

/-- Anisotropic quadratic LQR Hamiltonian `(1 / 2) * ⟪Matrix.toEuclideanLin R⁻¹ p, p⟫_ℝ`. -/
def lqrHamiltonian {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ⟪Matrix.toEuclideanLin R⁻¹ p, p⟫_ℝ
theorem lqrHamiltonian_def {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    lqrHamiltonian R = fun p ↦ (1 / 2) * ⟪Matrix.toEuclideanLin R⁻¹ p, p⟫_ℝ := by
  funext p; rw [lqrHamiltonian]
@[simp, grind =] theorem lqrHamiltonian_apply {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    lqrHamiltonian R p = (1 / 2) * ⟪Matrix.toEuclideanLin R⁻¹ p, p⟫_ℝ := by
  rw [lqrHamiltonian]

/-- Anisotropic quadratic LQR running Lagrangian `(1 / 2) * ⟪Matrix.toEuclideanLin R q, q⟫_ℝ`. -/
def lqrLagrangian {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ⟪Matrix.toEuclideanLin R q, q⟫_ℝ
theorem lqrLagrangian_def {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    lqrLagrangian R = fun q ↦ (1 / 2) * ⟪Matrix.toEuclideanLin R q, q⟫_ℝ := by
  funext q; rw [lqrLagrangian]
@[simp, grind =] theorem lqrLagrangian_apply {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    lqrLagrangian R q = (1 / 2) * ⟪Matrix.toEuclideanLin R q, q⟫_ℝ := by
  rw [lqrLagrangian]

/-- Anisotropic quadratic LQR initial-state cost `(1 / 2) * ⟪Matrix.toEuclideanLin Q y, y⟫_ℝ`. -/
def lqrInitCost {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ⟪Matrix.toEuclideanLin Q y, y⟫_ℝ
theorem lqrInitCost_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    lqrInitCost Q = fun y ↦ (1 / 2) * ⟪Matrix.toEuclideanLin Q y, y⟫_ℝ := by
  funext y; rw [lqrInitCost]
@[simp, grind =] theorem lqrInitCost_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    lqrInitCost Q y = (1 / 2) * ⟪Matrix.toEuclideanLin Q y, y⟫_ℝ := by
  rw [lqrInitCost]

private lemma inner_toEuclideanLin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin M u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin M v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  calc WithLp.ofLp v ⬝ᵥ (M *ᵥ WithLp.ofLp u)
      = (WithLp.ofLp v ᵥ* M) ⬝ᵥ WithLp.ofLp u := Matrix.dotProduct_mulVec _ _ _
    _ = (Mᵀ *ᵥ WithLp.ofLp v) ⬝ᵥ WithLp.ofLp u := by rw [Matrix.mulVec_transpose]
    _ = (M *ᵥ WithLp.ofLp v) ⬝ᵥ WithLp.ofLp u := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, hM.eq]
private lemma inner_toEuclideanLin_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : 0 < ⟪Matrix.toEuclideanLin M u, u⟫_ℝ := by
  have hu' : WithLp.ofLp u ≠ 0 := fun h ↦ hu (WithLp.ofLp_injective 2 h)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa only [star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
    hM.dotProduct_mulVec_pos hu'
private lemma inner_toEuclideanLin_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪Matrix.toEuclideanLin M u, u⟫_ℝ :=
  (eq_or_ne u 0).elim (fun h ↦ by simp [h]) fun hu ↦ (inner_toEuclideanLin_pos hM hu).le
private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) u = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B u) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
private lemma toEuclideanLin_one_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) u = u := by simp [Matrix.toLpLin_one]
private lemma hasGradientAt_quadForm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin M z, z⟫_ℝ)
      (Matrix.toEuclideanLin M u) u := by
  let T := (Matrix.toEuclideanLin M).toContinuousLinearMap
  have h1 := (T.hasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id u)).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]; refine h1.congr_fderiv ?_; ext w
  simp only [T, FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
    toDual_apply_apply, Pi.smul_apply, smul_eq_mul, id_eq]
  rw [inner_toEuclideanLin_symm hM w u, real_inner_comm w (Matrix.toEuclideanLin M u)]; ring

/-- Legendre--Fenchel conjugate of `lqrHamiltonian R` equals `lqrLagrangian R` for SPD `R`. -/
theorem fenchelConjugate_lqrHamiltonian {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    (q : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun p ↦ (lqrHamiltonian R p : EReal)) q = (lqrLagrangian R q : EReal) := by
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR.isUnit
  let pStar := Matrix.toEuclideanLin R q
  have hq : Matrix.toEuclideanLin R⁻¹ pStar = q := by
    dsimp only [pStar]
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul R hR_det, toEuclideanLin_one_apply]
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun p ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, lqrHamiltonian_apply,
      lqrLagrangian_apply]
    have hnn := inner_toEuclideanLin_nonneg hR.inv (p - pStar)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hq,
      inner_toEuclideanLin_symm hR.inv.isHermitian p pStar, hq, real_inner_comm p q] at hnn
    have hq_eq : ⟪q, pStar⟫_ℝ = ⟪Matrix.toEuclideanLin R q, q⟫_ℝ := real_inner_comm _ _; linarith
  · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun p ↦ (lqrHamiltonian R p : EReal)) pStar q)
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, lqrHamiltonian_apply,
      lqrLagrangian_apply, hq, real_inner_comm q pStar]; dsimp only [pStar]; linarith

/-- Real representative of the Legendre--Fenchel conjugate of `lqrHamiltonian R` for SPD `R`. -/
theorem toReal_fenchelConjugate_lqrHamiltonian {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosDef) (q : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun p ↦ (lqrHamiltonian R p : EReal)) q).toReal = lqrLagrangian R q := by
  rw [fenchelConjugate_lqrHamiltonian hR, EReal.toReal_coe]

/-- Gradient formula `gradient (lqrHamiltonian R) p = Matrix.toEuclideanLin R⁻¹ p` for SPD `R`. -/
theorem gradient_lqrHamiltonian {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    (p : EuclideanSpace ℝ (Fin d)) :
    gradient (lqrHamiltonian R) p = Matrix.toEuclideanLin R⁻¹ p :=
  (hasGradientAt_quadForm hR.inv.isHermitian p).gradient

/-- Gradient formula `gradient (lqrInitCost Q) y = Matrix.toEuclideanLin Q y` for SPD `Q`. -/
theorem gradient_lqrInitCost {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) :
    gradient (lqrInitCost Q) y = Matrix.toEuclideanLin Q y :=
  (hasGradientAt_quadForm hQ.isHermitian y).gradient

/-- For SPD `Q, R` and `0 < t`, `1 + t • (R⁻¹ * Q)` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_inv_mul {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 < t) : IsUnit (1 + t • (R⁻¹ * Q)) := by
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR.isUnit
  have hfac : R⁻¹ * (R + t • Q) = 1 + t • (R⁻¹ * Q) := by
    rw [mul_add, Matrix.nonsing_inv_mul R hR_det, Matrix.mul_smul]
  rw [← hfac]; exact hR.inv.isUnit.mul (hR.add (hQ.smul ht)).isUnit

/-- For SPD `Q, R` and `0 < t`, `1 + t • (Q * R⁻¹)` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_mul_inv {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 < t) : IsUnit (1 + t • (Q * R⁻¹)) := by
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR.isUnit
  have hfac : (R + t • Q) * R⁻¹ = 1 + t • (Q * R⁻¹) := by
    rw [add_mul, Matrix.mul_nonsing_inv R hR_det, Matrix.smul_mul]
  rw [← hfac]; exact (hR.add (hQ.smul ht)).isUnit.mul hR.inv.isUnit

private lemma inv_one_add_mul_inv_mul_eq {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 < t) :
    (1 + t • (Q * R⁻¹))⁻¹ * Q = (Q⁻¹ + t • R⁻¹)⁻¹ ∧
      Q * (1 + t • (R⁻¹ * Q))⁻¹ = (Q⁻¹ + t • R⁻¹)⁻¹ := by
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hS : (Q⁻¹ + t • R⁻¹).PosDef := hQ.inv.add (hR.inv.smul ht)
  let _ : Invertible Q := hQ.isUnit.invertible
  let _ : Invertible (Q⁻¹ + t • R⁻¹) := hS.isUnit.invertible
  have h1 : 1 + t • (Q * R⁻¹) = Q * (Q⁻¹ + t • R⁻¹) := by
    rw [mul_add, Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_smul]
  have h2 : 1 + t • (R⁻¹ * Q) = (Q⁻¹ + t • R⁻¹) * Q := by
    rw [add_mul, Matrix.nonsing_inv_mul Q hQ_det, Matrix.smul_mul]
  exact ⟨by rw [h1, Matrix.mul_inv_rev, mul_assoc, Matrix.nonsing_inv_mul Q hQ_det, mul_one],
    by rw [h2, Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv Q hQ_det, one_mul]⟩

/-- When `Commute Q R`, `(1 + t • (R⁻¹ * Q))⁻¹ x` and `(1 + t • (Q * R⁻¹))⁻¹ x` coincide. -/
theorem lqr_minimizer_eq_of_commute {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosDef) (hcomm : Commute Q R) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x =
      Matrix.toEuclideanLin (1 + t • (Q * R⁻¹))⁻¹ x := by
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR.isUnit
  have hQR : R⁻¹ * Q = Q * R⁻¹ := by
    calc R⁻¹ * Q = R⁻¹ * (Q * (R * R⁻¹)) := by rw [Matrix.mul_nonsing_inv R hR_det, mul_one]
      _ = R⁻¹ * ((R * Q) * R⁻¹) := by rw [← mul_assoc Q R R⁻¹, hcomm.eq]
      _ = (R⁻¹ * R) * (Q * R⁻¹) := by simp only [mul_assoc]
      _ = Q * R⁻¹ := by rw [Matrix.nonsing_inv_mul R hR_det, one_mul]
  rw [hQR]

/-- Exact quadratic expansion of `hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x y` around
`y* = Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x` for all SPD `Q, R` and `0 < t`. -/
theorem hopfLaxRealObj_lqr_eq {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    let yStar := Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x
    hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x y =
      (1 / 2) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ +
        (1 / 2) * ⟪Matrix.toEuclideanLin (t⁻¹ • R + Q) (y - yStar), y - yStar⟫_ℝ := by
  intro yStar
  have hM_det : IsUnit (1 + t • (R⁻¹ * Q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add_smul_inv_mul hQ hR ht)
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR.isUnit
  have hMy : Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q)) yStar = x := by
    dsimp only [yStar]
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hM_det, toEuclideanLin_one_apply]
  have hxy_eq : x - yStar = t • Matrix.toEuclideanLin (R⁻¹ * Q) yStar := by
    have hsum : yStar + t • Matrix.toEuclideanLin (R⁻¹ * Q) yStar = x := by
      simpa [map_add, map_smul, toEuclideanLin_one_apply] using hMy
    rw [← hsum, add_sub_cancel_left]
  have hRxy : Matrix.toEuclideanLin (t⁻¹ • R) (x - yStar) = Matrix.toEuclideanLin Q yStar := by
    rw [hxy_eq, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ ht.ne',
      one_smul, ← toEuclideanLin_mul_apply, ← mul_assoc, Matrix.mul_nonsing_inv R hR_det, one_mul]
  let w := y - yStar; have hy_w : y = yStar + w := by simp [w]
  have hxy_w : x - y = (x - yStar) - w := by dsimp only [w]; abel
  rw [hopfLaxRealObj_apply, toReal_fenchelConjugate_lqrHamiltonian hR, lqrLagrangian_apply,
    lqrInitCost_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
  have hscale : t * ((1 / 2) * (t⁻¹ * (t⁻¹ * ⟪Matrix.toEuclideanLin R (x - y), x - y⟫_ℝ))) =
      (1 / 2) * ⟪Matrix.toEuclideanLin (t⁻¹ • R) (x - y), x - y⟫_ℝ := by
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_left]; have := ht.ne'; field_simp
  rw [hscale, hxy_w, map_sub, inner_sub_left]
  conv_lhs => arg 1; arg 2; arg 1; rw [inner_sub_right]
  conv_lhs => arg 1; arg 2; arg 2; rw [inner_sub_right]
  rw [hRxy]
  conv_lhs => arg 2; arg 2; rw [hy_w]
  rw [map_add (Matrix.toEuclideanLin Q) yStar w, inner_add_left, inner_add_right, inner_add_right]
  have hsymR : ⟪Matrix.toEuclideanLin (t⁻¹ • R) w, x - yStar⟫_ℝ =
      ⟪Matrix.toEuclideanLin Q yStar, w⟫_ℝ := by
    rw [inner_toEuclideanLin_symm (hR.smul (inv_pos.2 ht)).isHermitian w (x - yStar), hRxy,
      real_inner_comm]
  have hsymQ : ⟪Matrix.toEuclideanLin Q w, yStar⟫_ℝ = ⟪Matrix.toEuclideanLin Q yStar, w⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hQ.isHermitian w yStar, real_inner_comm]
  have hval_eq : ⟪Matrix.toEuclideanLin Q yStar, x - yStar⟫_ℝ +
      ⟪Matrix.toEuclideanLin Q yStar, yStar⟫_ℝ =
      ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ := by
    rw [← inner_add_right, sub_add_cancel, real_inner_comm]; dsimp only [yStar]
    rw [← toEuclideanLin_mul_apply, (inv_one_add_mul_inv_mul_eq hQ hR ht).2,
      ← (inv_one_add_mul_inv_mul_eq hQ hR ht).1]
  have hquad_w : ⟪Matrix.toEuclideanLin (t⁻¹ • R + Q) w, w⟫_ℝ =
      ⟪Matrix.toEuclideanLin (t⁻¹ • R) w, w⟫_ℝ + ⟪Matrix.toEuclideanLin Q w, w⟫_ℝ := by
    simp [map_add, inner_add_left]
  rw [hsymR, hsymQ, hquad_w, ← hval_eq]; ring

/-- For all SPD `Q, R` and `0 < t`, `y* = Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x` is the
unique strict global minimizer of `hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x`. -/
theorem hopfLaxRealObj_lqr_strict_min {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hy : y ≠ Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x) :
    hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x
        (Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x) <
      hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x y := by
  rw [hopfLaxRealObj_lqr_eq hQ hR ht x (Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x),
    hopfLaxRealObj_lqr_eq hQ hR ht x y, sub_self, map_zero, inner_zero_left, mul_zero, add_zero]
  linarith [inner_toEuclideanLin_pos ((hR.smul (inv_pos.2 ht)).add hQ) (sub_ne_zero.2 hy)]

/-- Unconditional closed-form LQR value function: for all SPD `Q, R` and `0 < t` (even when `Q` and
`R` do not commute), both `hopfLaxVal` and `TauCeti.hopfLax` equal
`(1 / 2) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ`. -/
theorem hopfLaxVal_lqr {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxVal (lqrHamiltonian R) (lqrInitCost Q) t x =
        (1 / 2) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ ∧
      TauCeti.hopfLax (lqrLagrangian R) (lqrInitCost Q) t x =
        (1 / 2) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ := by
  let yStar := Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x
  let val := (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ
  have hcoe (z : EuclideanSpace ℝ (Fin d)) :
      hopfLaxConjugateObj (lqrHamiltonian R) (lqrInitCost Q) t x z =
        (hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x z : EReal) := by
    rw [hopfLaxConjugateObj_apply, hopfLaxRealObj_apply, fenchelConjugate_lqrHamiltonian hR,
      EReal.toReal_coe, ← EReal.coe_mul, ← EReal.coe_add]
  have hyStar : hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x yStar = val := by
    rw [hopfLaxRealObj_lqr_eq hQ hR ht x yStar, sub_self, map_zero, inner_zero_left]; ring
  have hcval : hopfLaxConjugateVal (lqrHamiltonian R) (lqrInitCost Q) t x = (val : EReal) := by
    refine le_antisymm ((hopfLaxConjugateVal_le _ _ t x yStar).trans_eq (by rw [hcoe, hyStar]))
      (le_hopfLaxConjugateVal_iff.2 fun y ↦ ?_)
    rw [hcoe, EReal.coe_le_coe_iff, hopfLaxRealObj_lqr_eq hQ hR ht x y]
    have hnn := inner_toEuclideanLin_nonneg ((hR.smul (inv_pos.2 ht)).add hQ) (y - yStar)
    change val ≤ val + (1 / 2) * ⟪Matrix.toEuclideanLin (t⁻¹ • R + Q) (y - yStar), y - yStar⟫_ℝ
    linarith
  have hval : hopfLaxVal (lqrHamiltonian R) (lqrInitCost Q) t x = val := by
    rw [hopfLaxVal_apply, hcval, EReal.toReal_coe]
  have hfin (q : EuclideanSpace ℝ (Fin d)) :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (lqrHamiltonian R p : EReal)) q ≠ ⊤ := by
    rw [fenchelConjugate_lqrHamiltonian hR]; exact EReal.coe_ne_top _
  have hQ_bdd : BddBelow (range (lqrInitCost Q)) := ⟨0, forall_mem_range.2 fun y ↦ by
    rw [lqrInitCost_apply]; exact mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg hQ y)⟩
  have hR_bdd : BddBelow (range fun q : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (lqrHamiltonian R p : EReal)) q).toReal) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; dsimp only; rw [toReal_fenchelConjugate_lqrHamiltonian hR,
             lqrLagrangian_apply]
           exact mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg hR q)⟩
  have hbridge := hopfLaxVal_eq_hopfLax ht.le hfin hQ_bdd hR_bdd x
  have hcong : TauCeti.hopfLax
      (fun q : EuclideanSpace ℝ (Fin d) ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (lqrHamiltonian R p : EReal)) q).toReal)
      (lqrInitCost Q) t x = TauCeti.hopfLax (lqrLagrangian R) (lqrInitCost Q) t x := by
    rw [TauCeti.hopfLax_def, TauCeti.hopfLax_def]; exact iInf_congr fun y ↦ by
      rw [toReal_fenchelConjugate_lqrHamiltonian hR]
  rw [hcong] at hbridge; exact ⟨hval, hbridge.symm.trans hval⟩

private lemma convexOn_lqrLagrangian {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) :
    ConvexOn ℝ univ (lqrLagrangian R) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [lqrLagrangian_apply, lqrLagrangian_apply, lqrLagrangian_apply, map_add, map_smul, map_smul,
    inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  have hsym : ⟪Matrix.toEuclideanLin R v, u⟫_ℝ = ⟪Matrix.toEuclideanLin R u, v⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hR.isHermitian v u, real_inner_comm]
  have hdiff := inner_toEuclideanLin_nonneg hR (u - v)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym] at hdiff
  have hsym' : ⟪Matrix.toEuclideanLin R u, v⟫_ℝ = ⟪Matrix.toEuclideanLin R v, u⟫_ℝ := hsym.symm
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [mul_nonneg ha hb, show ⟪u, Matrix.toEuclideanLin R u⟫_ℝ =
      ⟪Matrix.toEuclideanLin R u, u⟫_ℝ from real_inner_comm _ _,
    show ⟪v, Matrix.toEuclideanLin R v⟫_ℝ = ⟪Matrix.toEuclideanLin R v, v⟫_ℝ from
      real_inner_comm _ _]

/-- Bolza optimal control theorem for LQR: `y* = Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x` and
`q* = fun _ ↦ t⁻¹ • (x - y*)` uniquely minimize `optimalControlCost` over all integrable steering
controls on `[0, t]`, with strict inequality whenever `y₀ ≠ y*`. -/
theorem lqr_bolza_minimizer {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    let yStar := Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x
    let qStar : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ t⁻¹ • (x - yStar)
    IntegrableOn qStar (Icc 0 t) ∧ IntegrableOn (lqrLagrangian R ∘ qStar) (Icc 0 t) ∧
      yStar + (∫ s in Icc 0 t, qStar s) = x ∧
      optimalControlCost (lqrLagrangian R) (lqrInitCost Q) t yStar qStar =
        (1 / 2) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ ∧
      (∀ (y₀ : EuclideanSpace ℝ (Fin d)) (q : ℝ → EuclideanSpace ℝ (Fin d)),
        IntegrableOn q (Icc 0 t) → IntegrableOn (lqrLagrangian R ∘ q) (Icc 0 t) →
          y₀ + (∫ s in Icc 0 t, q s) = x →
          optimalControlCost (lqrLagrangian R) (lqrInitCost Q) t yStar qStar ≤
            optimalControlCost (lqrLagrangian R) (lqrInitCost Q) t y₀ q ∧
            (y₀ ≠ yStar → optimalControlCost (lqrLagrangian R) (lqrInitCost Q) t yStar qStar <
              optimalControlCost (lqrLagrangian R) (lqrInitCost Q) t y₀ q)) := by
  intro yStar qStar
  obtain ⟨hq_int, hLq_int, hsteer, hcost⟩ :=
    constant_control_spec (lqrLagrangian R) (lqrInitCost Q) ht x yStar
  have hobj_yStar : hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x yStar =
      (1 / 2) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ := by
    rw [hopfLaxRealObj_lqr_eq hQ hR ht x yStar, sub_self, map_zero, inner_zero_left]; ring
  have hcost_val : optimalControlCost (lqrLagrangian R) (lqrInitCost Q) t yStar qStar =
      hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x yStar := by
    rw [hcost, hopfLaxRealObj_apply, toReal_fenchelConjugate_lqrHamiltonian hR]
  have hL_cont : Continuous (lqrLagrangian R) :=
    Differentiable.continuous fun z ↦ (hasGradientAt_quadForm hR.isHermitian z).differentiableAt
  refine ⟨hq_int, hLq_int, hsteer, hcost_val.trans hobj_yStar, fun y₀ q hq hLq hs ↦ ?_⟩
  have hjensen : hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) t x y₀ ≤
      optimalControlCost (lqrLagrangian R) (lqrInitCost Q) t y₀ q := by
    rw [hopfLaxRealObj_apply, toReal_fenchelConjugate_lqrHamiltonian hR]
    exact mul_add_le_optimalControlCost ht (convexOn_lqrLagrangian hR) hL_cont hq hLq hs
  rw [hcost_val]
  refine ⟨?_, fun hne ↦ (hopfLaxRealObj_lqr_strict_min hQ hR ht hne).trans_le hjensen⟩
  exact (eq_or_ne y₀ yStar).elim (fun h ↦ h ▸ hjensen) fun hne ↦
    ((hopfLaxRealObj_lqr_strict_min hQ hR ht hne).trans_le hjensen).le

/-- Compiling `2 × 2` SPD counterexample showing that when `Q` and `R` do not commute,
`Matrix.toEuclideanLin (1 + (1 : ℝ) • (Q * R⁻¹))⁻¹ x` differs from
`Matrix.toEuclideanLin (1 + (1 : ℝ) • (R⁻¹ * Q))⁻¹ x` and fails to minimize `hopfLaxRealObj`. -/
theorem counterexample_lqr_noncommuting_minimizer :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 1 / 2
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    Q.PosDef ∧ R.PosDef ∧
      Matrix.toEuclideanLin (1 + (1 : ℝ) • (Q * R⁻¹))⁻¹ x ≠
        Matrix.toEuclideanLin (1 + (1 : ℝ) • (R⁻¹ * Q))⁻¹ x ∧
      ¬ IsMinOn (hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) 1 x) univ
        (Matrix.toEuclideanLin (1 + (1 : ℝ) • (Q * R⁻¹))⁻¹ x) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 1 / 2
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hQ : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]) fun v hv ↦ ?_
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h; exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
    have hquad : star v ⬝ᵥ (Q *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp [Q, Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
    rw [hquad]; rcases hv01 with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hR : R.PosDef := Matrix.posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  have hRinv : R⁻¹ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2 :=
    Matrix.inv_eq_left_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two])
  set yWrong := Matrix.toEuclideanLin (1 + (1 : ℝ) • (Q * R⁻¹))⁻¹ x
  set yStar := Matrix.toEuclideanLin (1 + (1 : ℝ) • (R⁻¹ * Q))⁻¹ x
  have hne : yWrong ≠ yStar := by
    intro heq
    have h1_det : IsUnit (1 + (1 : ℝ) • (R⁻¹ * Q)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add_smul_inv_mul hQ hR zero_lt_one)
    have h2_det : IsUnit (1 + (1 : ℝ) • (Q * R⁻¹)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add_smul_mul_inv hQ hR zero_lt_one)
    have hx1 : Matrix.toEuclideanLin (1 + (1 : ℝ) • (R⁻¹ * Q)) yWrong = x := by
      rw [heq]; dsimp only [yStar]
      rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ h1_det, toEuclideanLin_one_apply]
    have hx2 : Matrix.toEuclideanLin (1 + (1 : ℝ) • (Q * R⁻¹)) yWrong = x := by
      dsimp only [yWrong]
      rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ h2_det, toEuclideanLin_one_apply]
    have hmul_eq : (R⁻¹ * Q) *ᵥ WithLp.ofLp yWrong = (Q * R⁻¹) *ᵥ WithLp.ofLp yWrong := by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, one_smul, Matrix.add_mulVec,
        Matrix.one_mulVec, add_right_inj] using congrArg WithLp.ofLp (hx1.trans hx2.symm)
    have hc0 : yWrong.ofLp 1 = 0 := by
      have h0 := congrFun hmul_eq 0
      simp only [Q, hRinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue] at h0; norm_num at h0; linarith
    have hc1 : yWrong.ofLp 0 = 0 := by
      have h1 := congrFun hmul_eq 1
      simp only [Q, hRinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue] at h1; norm_num at h1; linarith
    have hy0 : yWrong = 0 := by ext i; fin_cases i; exacts [hc1, hc0]
    rw [hy0, map_zero] at hx2
    have hx0 : (0 : ℝ) = x 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hx2
    simp [x] at hx0
  exact ⟨hQ, hR, hne, fun hmin ↦
    not_lt_of_ge (hmin (mem_univ yStar)) (hopfLaxRealObj_lqr_strict_min hQ hR zero_lt_one hne)⟩

private lemma picardHopfLaxOp_lqr {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    picardHopfLaxOp (lqrHamiltonian R) (lqrInitCost Q) t x y =
      x - t • Matrix.toEuclideanLin (R⁻¹ * Q) y := by
  rw [picardHopfLaxOp_apply, gradient_lqrInitCost hQ, gradient_lqrHamiltonian hR,
    toEuclideanLin_mul_apply]

/-- Global linear convergence of `picardHopfLaxIter (lqrHamiltonian R) (lqrInitCost Q) t x y₀` to
`Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x` under `0 ≤ t` and `t * ‖R⁻¹ * Q‖₂ < 1`. -/
theorem tendsto_picardHopfLaxIter_lqr {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {t : ℝ} (ht : 0 ≤ t)
    (hspec : t * ‖(Matrix.toEuclideanLin (R⁻¹ * Q)).toContinuousLinearMap‖ < 1)
    (x y₀ : EuclideanSpace ℝ (Fin d)) :
    let yStar := Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x
    let κ := t * ‖(Matrix.toEuclideanLin (R⁻¹ * Q)).toContinuousLinearMap‖
    (∀ k : ℕ, ‖picardHopfLaxIter (lqrHamiltonian R) (lqrInitCost Q) t x y₀ k - yStar‖ ≤
        κ ^ k * ‖y₀ - yStar‖) ∧
      Tendsto (fun k ↦ picardHopfLaxIter (lqrHamiltonian R) (lqrInitCost Q) t x y₀ k)
        atTop (𝓝 yStar) := by
  intro yStar κ; let A := (Matrix.toEuclideanLin (R⁻¹ * Q)).toContinuousLinearMap
  have hκ0 : 0 ≤ κ := mul_nonneg ht (norm_nonneg A)
  have hfix : picardHopfLaxOp (lqrHamiltonian R) (lqrInitCost Q) t x yStar = yStar := by
    rw [picardHopfLaxOp_lqr hQ hR]; rcases ht.eq_or_lt with rfl | ht_pos
    · simp [yStar, Matrix.toLpLin_one]
    · have hdet : IsUnit (1 + t • (R⁻¹ * Q)).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add_smul_inv_mul hQ hR ht_pos)
      have hMy : Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q)) yStar = x := by
        dsimp only [yStar]
        rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hdet, toEuclideanLin_one_apply]
      have hsum : yStar + t • Matrix.toEuclideanLin (R⁻¹ * Q) yStar = x := by
        simpa [map_add, map_smul, toEuclideanLin_one_apply] using hMy
      rw [← hsum]; abel
  have hbound (k : ℕ) :
      ‖picardHopfLaxIter (lqrHamiltonian R) (lqrInitCost Q) t x y₀ k - yStar‖ ≤
        κ ^ k * ‖y₀ - yStar‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [picardHopfLaxIter_succ]; conv_lhs => arg 1; arg 2; rw [← hfix]
      rw [picardHopfLaxOp_lqr hQ hR, picardHopfLaxOp_lqr hQ hR]
      set yk := picardHopfLaxIter (lqrHamiltonian R) (lqrInitCost Q) t x y₀ k
      have hsub : x - t • Matrix.toEuclideanLin (R⁻¹ * Q) yk -
          (x - t • Matrix.toEuclideanLin (R⁻¹ * Q) yStar) = -(t • A (yk - yStar)) := by
        dsimp only [A]; rw [LinearMap.coe_toContinuousLinearMap', map_sub]; module
      calc ‖x - t • Matrix.toEuclideanLin (R⁻¹ * Q) yk -
              (x - t • Matrix.toEuclideanLin (R⁻¹ * Q) yStar)‖
          = t * ‖A (yk - yStar)‖ := by rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht]
        _ ≤ t * (‖A‖ * ‖yk - yStar‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) ht
        _ = κ * ‖yk - yStar‖ := (mul_assoc _ _ _).symm
        _ ≤ κ * (κ ^ k * ‖y₀ - yStar‖) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (k + 1) * ‖y₀ - yStar‖ := by rw [pow_succ']; ring
  refine ⟨hbound, ?_⟩; rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ κ ^ k * ‖y₀ - yStar‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hspec).mul_const ‖y₀ - yStar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `tendsto_picardHopfLaxIter_lqr`:
exhibits concrete non-commuting SPD Gram matrices `Q = Aᵀ * A + 1`, `R = Bᵀ * B + 1` and step size
`t = 1 / 8 > 0` satisfying `t * ‖R⁻¹ * Q‖₂ < 1`, together with global linear convergence of
`picardHopfLaxIter` to a non-trivial fixed point `y* ≠ 0`. -/
theorem witness_lqr_convergence_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • (A.transpose * A + 1)
    let R : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • (B.transpose * B + 1)
    let t : ℝ := 1 / 8
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let yStar : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q))⁻¹ x₀
    let κ : ℝ := t * ‖(Matrix.toEuclideanLin (R⁻¹ * Q)).toContinuousLinearMap‖
    Q.PosDef ∧ R.PosDef ∧ ¬ Commute Q R ∧ (0 : ℝ) < t ∧ κ < 1 ∧ yStar ≠ 0 ∧
      (∀ y₀ : EuclideanSpace ℝ (Fin 2),
        (∀ k : ℕ, ‖picardHopfLaxIter (lqrHamiltonian R) (lqrInitCost Q) t x₀ y₀ k - yStar‖ ≤
            κ ^ k * ‖y₀ - yStar‖) ∧
          Tendsto (fun k ↦ picardHopfLaxIter (lqrHamiltonian R) (lqrInitCost Q) t x₀ y₀ k)
            atTop (𝓝 yStar)) := by
  intro A B Q R t x₀ yStar κ
  have hQ : Q.PosDef := posDef_smul_transpose_mul_self_add_one zero_lt_one A
  have hR : R.PosDef := posDef_smul_transpose_mul_self_add_one zero_lt_one B
  have hnc : ¬ Commute Q R := by
    intro hcomm
    have h01 : (Q * R) 0 1 = (R * Q) 0 1 := congrFun (congrFun hcomm.eq 0) 1
    simp only [Q, R, A, B, one_smul, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue] at h01
    norm_num at h01
  have ht : (0 : ℝ) < t := by norm_num
  have hRinv : R⁻¹ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 1 / 2 :=
    Matrix.inv_eq_left_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R, B, Matrix.mul_apply, Function.swap, Fin.sum_univ_two]; norm_num)
  have hop : ‖(Matrix.toEuclideanLin (R⁻¹ * Q)).toContinuousLinearMap‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    set v := Matrix.toEuclideanLin (R⁻¹ * Q) u
    have hv_sq : ‖v‖ ^ 2 ≤ (4 * ‖u‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hv0 : v.ofLp 0 = 2 * u.ofLp 0 + u.ofLp 1 := by
        simp only [v, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.mul_apply, hRinv, Matrix.diagonal_apply, Q, A, one_smul,
          Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.isValue]
        norm_num
      have hv1 : v.ofLp 1 = (1 / 2 : ℝ) * u.ofLp 0 + u.ofLp 1 := by
        simp only [v, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.mul_apply, hRinv, Matrix.diagonal_apply, Q, A, one_smul,
          Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.isValue]
        norm_num
      rw [hv0, hv1]
      nlinarith [sq_nonneg (u.ofLp 0 - u.ofLp 1), sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hv_sq
  have hκ : κ < 1 := by
    calc κ = (1 / 8 : ℝ) * ‖(Matrix.toEuclideanLin (R⁻¹ * Q)).toContinuousLinearMap‖ := rfl
      _ ≤ (1 / 8 : ℝ) * 4 := mul_le_mul_of_nonneg_left hop (by norm_num)
      _ < 1 := by norm_num
  have hyStar_ne : yStar ≠ 0 := by
    intro hy0
    have hdet : IsUnit (1 + t • (R⁻¹ * Q)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add_smul_inv_mul hQ hR ht)
    have hMy : Matrix.toEuclideanLin (1 + t • (R⁻¹ * Q)) yStar = x₀ := by
      dsimp only [yStar]
      rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hdet, toEuclideanLin_one_apply]
    rw [hy0, map_zero] at hMy
    have hx0 : (0 : ℝ) = x₀ 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hMy
    simp [x₀] at hx0
  exact ⟨hQ, hR, hnc, ht, hκ, hyStar_ne,
    fun y₀ ↦ tendsto_picardHopfLaxIter_lqr hQ hR ht.le hκ x₀ y₀⟩
end LQRBenchmark

/-! ### 3. Cubic Hamiltonian Benchmark -/

section CubicBenchmark

/-- Cubic Hamiltonian `(1 / 3) * ‖p‖ ^ 3` on a normed additive commutative group. -/
def cubicHamiltonian {E : Type*} [NormedAddCommGroup E] (p : E) : ℝ := (1 / 3) * ‖p‖ ^ 3
theorem cubicHamiltonian_def {E : Type*} [NormedAddCommGroup E] :
    cubicHamiltonian = fun p : E ↦ (1 / 3) * ‖p‖ ^ 3 := by funext p; rw [cubicHamiltonian]
@[simp, grind =] theorem cubicHamiltonian_apply {E : Type*} [NormedAddCommGroup E] (p : E) :
    cubicHamiltonian p = (1 / 3) * ‖p‖ ^ 3 := by rw [cubicHamiltonian]

/-- Cubic initial-value function `‖x‖ ^ 3` on a normed additive commutative group. -/
def cubicInitCost {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ := ‖x‖ ^ 3
theorem cubicInitCost_def {E : Type*} [NormedAddCommGroup E] :
    cubicInitCost = fun x : E ↦ ‖x‖ ^ 3 := by funext x; rw [cubicInitCost]
@[simp, grind =] theorem cubicInitCost_apply {E : Type*} [NormedAddCommGroup E] (x : E) :
    cubicInitCost x = ‖x‖ ^ 3 := by rw [cubicInitCost]

section CubicInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma rpow_three_halves_eq_sqrt_pow {r : ℝ} (hr : 0 ≤ r) :
    r ^ ((3 : ℝ) / 2) = (Real.sqrt r) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num

/-- Exact Legendre--Fenchel conjugate `(2 / 3) * ‖q‖ ^ (3 / 2)` of `cubicHamiltonian` on any real
inner product space. -/
theorem fenchelConjugate_cubicHamiltonian (q : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (cubicHamiltonian p : EReal)) q =
      (((2 / 3 : ℝ) * ‖q‖ ^ ((3 : ℝ) / 2) : ℝ) : EReal) := by
  let b := Real.sqrt ‖q‖; have hb0 : 0 ≤ b := Real.sqrt_nonneg ‖q‖
  have hbsq : b ^ 2 = ‖q‖ := Real.sq_sqrt (norm_nonneg q)
  have hb3 : ‖q‖ ^ ((3 : ℝ) / 2) = b ^ 3 := rpow_three_halves_eq_sqrt_pow (norm_nonneg q)
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun p ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, cubicHamiltonian_apply, hb3]
    let a := ‖p‖; have ha0 : 0 ≤ a := norm_nonneg p
    have hcs : ⟪p, q⟫_ℝ ≤ a * b ^ 2 := by rw [hbsq]; exact real_inner_le_norm p q
    have hpoly : 0 ≤ (1 / 3 : ℝ) * (a - b) ^ 2 * (a + 2 * b) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    dsimp only [a] at hcs hpoly; linarith
  · rcases eq_or_ne q 0 with rfl | hq
    · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun p ↦ (cubicHamiltonian p : EReal)) 0 0)
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, cubicHamiltonian_apply,
        norm_zero, Real.zero_rpow (by norm_num)]; norm_num
    · have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq
      let pStar : E := (b / ‖q‖) • q
      refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun p ↦ (cubicHamiltonian p : EReal)) pStar q)
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, cubicHamiltonian_apply, hb3]
      have hp_norm : ‖pStar‖ = b := by
        dsimp only [pStar]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hb0 hq_pos.le), div_mul_cancel₀ _ hq_pos.ne']
      have hp_in : ⟪pStar, q⟫_ℝ = b ^ 3 := by
        dsimp only [pStar]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← hbsq]; field_simp [hq_pos.ne']
      rw [hp_norm, hp_in]; linarith

private lemma strictConvexOn_norm_cube : StrictConvexOn ℝ univ (fun z : E ↦ ‖z‖ ^ 3) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  rcases eq_or_ne ‖x‖ ‖y‖ with hnorm | hnorm
  · have hlt : ⟪x, y⟫_ℝ < ‖x‖ * ‖y‖ := by
      refine lt_of_le_of_ne (real_inner_le_norm x y) fun heq ↦ ?_
      have hzero : ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, heq]
        ring
      have hvec : ‖y‖ • x = ‖x‖ • y := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))
      rw [← hnorm] at hvec
      rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
      · exact hxy ((norm_eq_zero.1 hx0).trans (norm_eq_zero.1 (hnorm.symm.trans hx0)).symm)
      · exact hxy (smul_right_injective E hx0 hvec)
    have hdiff : ‖x‖ ^ 2 - ‖a • x + (1 - a) • y‖ ^ 2 =
        2 * a * (1 - a) * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, ← hnorm]
      ring
    have hdiff_pos : 0 < 2 * a * (1 - a) * (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) :=
      mul_pos (mul_pos (mul_pos two_pos ha) hb) (sub_pos.2 hlt)
    have hsq : ‖a • x + (1 - a) • y‖ ^ 2 < ‖x‖ ^ 2 := by linarith
    have h1 : ‖a • x + (1 - a) • y‖ < ‖x‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x) hsq
    have h3 : ‖a • x + (1 - a) • y‖ ^ 3 < ‖x‖ ^ 3 :=
      pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
    dsimp only; rw [smul_eq_mul, smul_eq_mul, ← hnorm]
    nlinarith
  · have hle : ‖a • x + (1 - a) • y‖ ≤ a * ‖x‖ + (1 - a) * ‖y‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le])
    have hpow : ‖a • x + (1 - a) • y‖ ^ 3 ≤ (a * ‖x‖ + (1 - a) * ‖y‖) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 3
    have hid : a * ‖x‖ ^ 3 + (1 - a) * ‖y‖ ^ 3 - (a * ‖x‖ + (1 - a) * ‖y‖) ^ 3 =
        a * (1 - a) * (‖x‖ - ‖y‖) ^ 2 * ((1 + a) * ‖x‖ + (2 - a) * ‖y‖) := by ring
    have hpos_lin : 0 < (1 + a) * ‖x‖ + (2 - a) * ‖y‖ := by
      rcases lt_or_gt_of_ne hnorm with hlt | hgt
      · have hy_pos : 0 < ‖y‖ := (norm_nonneg x).trans_lt hlt
        have h1a : 0 ≤ (1 + a) * ‖x‖ := mul_nonneg (by linarith) (norm_nonneg x)
        have h2a : 0 < (2 - a) * ‖y‖ := mul_pos (by linarith) hy_pos
        linarith
      · have hx_pos : 0 < ‖x‖ := (norm_nonneg y).trans_lt hgt
        have h1a : 0 < (1 + a) * ‖x‖ := mul_pos (by linarith) hx_pos
        have h2a : 0 ≤ (2 - a) * ‖y‖ := mul_nonneg (by linarith) (norm_nonneg y)
        linarith
    have hdiff_pos : 0 < a * (1 - a) * (‖x‖ - ‖y‖) ^ 2 * ((1 + a) * ‖x‖ + (2 - a) * ‖y‖) :=
      mul_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hnorm))) hpos_lin
    rw [smul_eq_mul, smul_eq_mul]; linarith

/-- `cubicHamiltonian` is strictly convex on `Set.univ` in any real inner product space. -/
theorem strictConvexOn_cubicHamiltonian :
    StrictConvexOn ℝ univ (cubicHamiltonian : E → ℝ) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ hne a b ha hb hab ↦ ?_⟩
  rw [cubicHamiltonian_apply, cubicHamiltonian_apply, cubicHamiltonian_apply, smul_eq_mul,
    smul_eq_mul]
  have hlt := (strictConvexOn_norm_cube (E := E)).2 (mem_univ p₁) (mem_univ p₂) hne ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hlt
  linarith

/-- `cubicInitCost` is convex on `Set.univ` in any real inner product space. -/
theorem convexOn_cubicInitCost : ConvexOn ℝ univ (cubicInitCost : E → ℝ) := by
  simpa only [cubicInitCost_def] using (strictConvexOn_norm_cube (E := E)).convexOn
end CubicInnerProduct

section CubicHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient derivative `HasGradientAt cubicInitCost ((3 * ‖y‖) • y) y` on any complete real inner
product space. -/
theorem hasGradientAt_cubicInitCost (y : E) :
    HasGradientAt cubicInitCost ((3 * ‖y‖) • y) y := by
  rw [hasGradientAt_iff_tendsto]
  have hzero : Tendsto (fun z : E ↦ (‖z‖ + 2 * ‖y‖) * ‖z - y‖) (𝓝 y) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun z : E ↦ (‖z‖ + 2 * ‖y‖) * ‖z - y‖).tendsto y
  refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) hzero
  by_cases hzy : z = y
  · subst hzy; simp
  · have hpos : 0 < ‖z - y‖ := norm_sub_pos_iff.2 hzy
    have hsq : ‖z‖ ^ 2 - ‖y‖ ^ 2 - ‖z - y‖ ^ 2 = 2 * ⟪y, z - y⟫_ℝ := by
      have := norm_add_sq_real y (z - y); rw [add_sub_cancel] at this; linarith
    have hid : ‖z‖ ^ 3 - ‖y‖ ^ 3 - ⟪(3 * ‖y‖) • y, z - y⟫_ℝ =
        (‖z‖ - ‖y‖) ^ 2 * (‖z‖ + (1 / 2) * ‖y‖) + (3 / 2) * ‖y‖ * ‖z - y‖ ^ 2 := by
      rw [real_inner_smul_left]; linarith [congrArg (fun r ↦ (3 / 2 : ℝ) * ‖y‖ * r) hsq]
    have hnn : 0 ≤ ‖z‖ ^ 3 - ‖y‖ ^ 3 - ⟪(3 * ‖y‖) • y, z - y⟫_ℝ := by rw [hid]; positivity
    have hsub_le : (‖z‖ - ‖y‖) ^ 2 ≤ ‖z - y‖ ^ 2 :=
      sq_le_sq.2 (by rw [abs_of_nonneg hpos.le]; exact abs_norm_sub_norm_le z y)
    have hupp : ‖z‖ ^ 3 - ‖y‖ ^ 3 - ⟪(3 * ‖y‖) • y, z - y⟫_ℝ ≤
        (‖z‖ + 2 * ‖y‖) * ‖z - y‖ ^ 2 := by
      rw [hid]
      linarith [mul_le_mul_of_nonneg_right hsub_le (by positivity : 0 ≤ ‖z‖ + (1 / 2) * ‖y‖)]
    rw [cubicInitCost_apply, cubicInitCost_apply, Real.norm_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left hupp (inv_nonneg.2 hpos.le)).trans_eq
      (by field_simp [hpos.ne'])

/-- Gradient derivative `HasGradientAt cubicHamiltonian (‖p‖ • p) p` on any complete real inner
product space. -/
theorem hasGradientAt_cubicHamiltonian (p : E) :
    HasGradientAt cubicHamiltonian (‖p‖ • p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasGradientAt_cubicInitCost p).hasFDerivAt.const_mul (1 / 3 : ℝ) using 1
  · exact cubicHamiltonian_def
  · ext w; simp [smul_smul]

@[simp, grind =] theorem gradient_cubicInitCost (y : E) :
    gradient cubicInitCost y = (3 * ‖y‖) • y := (hasGradientAt_cubicInitCost y).gradient
@[simp, grind =] theorem gradient_cubicHamiltonian (p : E) :
    gradient cubicHamiltonian p = ‖p‖ • p := (hasGradientAt_cubicHamiltonian p).gradient

/-- Explicit Picard operator `picardHopfLaxOp cubicHamiltonian cubicInitCost t x y =
x - (9 * t * ‖y‖ ^ 3) • y`, whose update step has Euclidean norm `9 * |t| * ‖y‖ ^ 4`. -/
theorem picardHopfLaxOp_cubic (t : ℝ) (x y : E) :
    picardHopfLaxOp cubicHamiltonian cubicInitCost t x y = x - (9 * t * ‖y‖ ^ 3) • y ∧
      ‖x - picardHopfLaxOp cubicHamiltonian cubicInitCost t x y‖ = 9 * |t| * ‖y‖ ^ 4 := by
  have hop : picardHopfLaxOp cubicHamiltonian cubicInitCost t x y =
      x - (9 * t * ‖y‖ ^ 3) • y := by
    rw [picardHopfLaxOp_apply, gradient_cubicInitCost, gradient_cubicHamiltonian, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 3 * ‖y‖), smul_smul, smul_smul]
    congr 2; ring
  refine ⟨hop, ?_⟩; rw [hop, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖y‖ ^ 3), abs_of_pos (by norm_num : (0 : ℝ) < 9)]; ring

/-- Analytic variational solution for the cubic Hamiltonian benchmark: for any `0 < t` and `x : E`,
there exists a unique scaling parameter `s ∈ Set.Icc (0 : ℝ) 1` satisfying
`s + 9 * t * ‖x‖ ^ 3 * s ^ 4 = 1`, and for this `s`, `y* = s • x` is a fixed point of
`picardHopfLaxOp cubicHamiltonian cubicInitCost t x`, the unique strict global minimizer of
`hopfLaxRealObj cubicHamiltonian cubicInitCost t x`, and attains `hopfLaxVal`. -/
theorem existsUnique_min_hopfLaxRealObj_cubic {t : ℝ} (ht : 0 < t) (x : E) :
    (∃! s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ s + 9 * t * ‖x‖ ^ 3 * s ^ 4 = 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, s + 9 * t * ‖x‖ ^ 3 * s ^ 4 = 1 →
        let yStar : E := s • x
        picardHopfLaxOp cubicHamiltonian cubicInitCost t x yStar = yStar ∧
          (∀ y : E, y ≠ yStar →
            hopfLaxRealObj cubicHamiltonian cubicInitCost t x yStar <
              hopfLaxRealObj cubicHamiltonian cubicInitCost t x y) ∧
          hopfLaxVal cubicHamiltonian cubicInitCost t x =
            hopfLaxRealObj cubicHamiltonian cubicInitCost t x yStar := by
  let f : ℝ → ℝ := fun s ↦ s + 9 * t * ‖x‖ ^ 3 * s ^ 4
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : 1 ≤ f 1 := by
    simp only [f, one_pow, mul_one]
    have hnn : 0 ≤ 9 * t * ‖x‖ ^ 3 := by positivity
    linarith
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    intro a ha b hb hab
    have hpow : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha hab.le 4
    have hmul : 9 * t * ‖x‖ ^ 3 * a ^ 4 ≤ 9 * t * ‖x‖ ^ 3 * b ^ 4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    dsimp only [f]; linarith
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn
      (⟨by linarith [hf0], hf1⟩ : (1 : ℝ) ∈ Set.Icc (f 0) (f 1))
  refine ⟨⟨s₀, ⟨hs₀_mem, hs₀_eq⟩, fun s₁ ⟨hs₁_mem, hs₁_eq⟩ ↦
    hf_mono.injOn hs₁_mem.1 hs₀_mem.1 (hs₁_eq.trans hs₀_eq.symm)⟩, fun s hs_mem hs_eq ↦ ?_⟩
  intro yStar
  have hfix : picardHopfLaxOp cubicHamiltonian cubicInitCost t x yStar = yStar := by
    rw [(picardHopfLaxOp_cubic t x yStar).1]
    have hnorm : ‖yStar‖ = s * ‖x‖ := by
      dsimp only [yStar]; rw [norm_smul, Real.norm_of_nonneg hs_mem.1]
    have hsmul : (9 * t * ‖yStar‖ ^ 3) • yStar = (1 - s) • x := by
      rw [hnorm]; dsimp only [yStar]; rw [smul_smul]
      congr 1
      have hsc : 9 * t * (s * ‖x‖) ^ 3 * s = 9 * t * ‖x‖ ^ 3 * s ^ 4 := by ring
      linarith
    rw [hsmul, sub_smul, one_smul, sub_sub_cancel]
  have hH_diff : Differentiable ℝ (cubicHamiltonian : E → ℝ) :=
    fun p ↦ (hasGradientAt_cubicHamiltonian p).differentiableAt
  have hg_diff : Differentiable ℝ (cubicInitCost : E → ℝ) :=
    fun y ↦ (hasGradientAt_cubicInitCost y).differentiableAt
  have hcoe (z : E) : hopfLaxConjugateObj cubicHamiltonian cubicInitCost t x z =
      (hopfLaxRealObj cubicHamiltonian cubicInitCost t x z : EReal) := by
    rw [hopfLaxConjugateObj_apply, hopfLaxRealObj_apply, fenchelConjugate_cubicHamiltonian,
      EReal.toReal_coe, ← EReal.coe_mul, ← EReal.coe_add]
  refine ⟨hfix, fun y hy ↦ ?_,
    (hopfLaxVal_eq_of_fixedPoint hH_diff strictConvexOn_cubicHamiltonian hg_diff
      convexOn_cubicInitCost ht hfix).1⟩
  have hlt := hopfLaxConjugateObj_lt_of_fixedPoint hH_diff strictConvexOn_cubicHamiltonian
    hg_diff convexOn_cubicInitCost ht hfix hy
  rwa [hcoe, hcoe, EReal.coe_lt_coe_iff] at hlt
end CubicHilbert
end CubicBenchmark

end Papers.arxiv_2602_05124

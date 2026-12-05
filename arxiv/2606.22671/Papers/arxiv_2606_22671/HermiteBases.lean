module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Nikolay Korgin,
   "Interpolations: a linear algebra approach", arXiv:2606.22671,
   https://arxiv.org/abs/2606.22671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22671.HermiteSplines

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.NormNum

/-!
# Explicit Hermite Basis Polynomials, Vector Curves, and Confluent Vandermonde Matrices

Formalization of Sections 4.1–4.4 and Section 5.1 Corollary 5.1.1
of Arutyunov and Korgin (`arXiv:2606.22671v1`, `splines-eng.tex`) under standard Lean axioms.

## Main declarations

* `linearBasis₁`, `linearBasis₂`, `linearBasis_biorthogonal`, `coe_hermiteBasis₁_zero`,
  `coe_hermiteBasis₂_zero`, `hermiteInterpolant_zero_eval`, `existsUnique_linearHermite`:
  closed-form linear ($n = 0$) Hermite dual basis and interpolant in $\mathbb{R}_1[t]$.
* `cubicBasisPaper₁₀`, `cubicBasisPaper₂₀`, `cubicBasisPaper_counterexample`,
  `cubicBasis₁₀`..`cubicBasis₂₁`, `coe_hermiteBasis_one`, `existsUnique_cubicHermite`:
  closed-form cubic ($n = 1$) Hermite dual basis in $\mathbb{R}_3[t]$ and counterexample to the
  printed sign slip.
* `quinticBasis₁₀`..`quinticBasis₂₂`, `coe_hermiteBasis_two`, `existsUnique_quinticHermite`:
  closed-form quintic ($n = 2$) Hermite dual basis in $\mathbb{R}_5[t]$.
* `hermiteVecPoly`, `hermiteVecEval`, `existsUnique_hermiteVecPoly`, `hermiteVec3D`,
  `existsUnique_hermiteVec3D`: $d$-dimensional and 3D vector Hermite polynomial curves.
* `confluentVandermonde`, `polyDerivEval_X_pow`, `isUnit_confluentVandermonde`,
  `det_confluentVandermonde_ne_zero`, `coeff_hermiteBasis_eq_confluentVandermonde_inv`,
  `confluentVandermondePaper_size_discrepancy`: confluent Vandermonde matrix $\mathbf{A}_n$ and
  inverse-column monomial coefficient formula.

## Source correspondence

* Sections 4.1–4.4: linear (`linearBasis₁`, `linearBasis₂`, `existsUnique_linearHermite`),
  `\label{eq-schemecubic}` & Proposition 4.1 (`cubicBasis₁₀`..`cubicBasis₂₁`,
  `existsUnique_cubicHermite`), `\label{p_{t_1,2}}`,
  `\label{p_{t_1,1}}`, `\label{p_{t_1,0}}`, `\label{pt_2-0}`..`\label{pt_2-2}`
  (`quinticBasis₁₀`..`quinticBasis₂₂`, `existsUnique_quinticHermite`), and 3D curves
  (`hermiteVecPoly`, `hermiteVec3D`, `existsUnique_hermiteVec3D`).
* Section 5.1: `\label{eq-CVM}` (`confluentVandermonde`, `polyDerivEval_X_pow`) and Corollary 5.1.1
  (`\label{corol-splinesgeneral}`, `isUnit_confluentVandermonde`,
  `coeff_hermiteBasis_eq_confluentVandermonde_inv`).

## Formalization Notes

* Section 4.2 (`splines-eng.tex`, lines 883–896, `arXiv:2606.22671v1`) prints the linear factors in
  $p^3_{t_1,0}(t)$ and $p^3_{t_2,0}(t)$ as $-2t + t_2 - 3t_1$ and $-2t + t_1 - 3t_2$; at
  $t_1 = 0 < t_2 = 1$, these yield $p^3_{t_1,0}(0) = -1 \neq 1$, $(p^3_{t_1,0})'(0) = 4 \neq 0$,
  and $p^3_{t_2,0}(1) = -5 \neq 1$ (`cubicBasisPaper_counterexample`). The repaired factors
  $-2t + 3t_1 - t_2$ and $-2t + 3t_2 - t_1$ are formalized in `cubicBasis₁₀` and `cubicBasis₂₀`.
* Section 5.1 (`splines-eng.tex`, lines 1244–1252, `\eqref{eq-CVM}`, `arXiv:2606.22671v1`) stops
  columns of $\mathbf{A}_n$ at $t_i^{2n-1}$ ($2n$ columns), whereas $\mathbb{R}_{2n+1}[t]$ in
  Corollary 5.1.1 has dimension $2n + 2$
  (`confluentVandermondePaper_size_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2606_22671

open scoped Polynomial Matrix
open Polynomial

section ExplicitBasisHelpers

private lemma natDegree_C_mul_le (c : ℝ) (p : ℝ[X]) : (C c * p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_mul_le.trans (by simp)

private lemma natDegree_pow_X_sub_C_le (v : ℝ) (k : ℕ) : ((X - C v) ^ k).natDegree ≤ k :=
  Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])

private lemma natDegree_linear_combo_le (a b : ℝ) : (C a * X + C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le a X).trans Polynomial.natDegree_X_le) (by simp))

private lemma natDegree_quad_le (a b c : ℝ) : (C a * X ^ 2 - C b * X + C c).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le a (X ^ 2)).trans (by simp)
  · exact (natDegree_C_mul_le b X).trans (Polynomial.natDegree_X_le.trans (by decide))

private lemma polyDerivEval_C_inv_mul_eq {d c x : ℝ} (hd : d ≠ 0) (k : ℕ) (P : ℝ[X])
    (hval : polyDerivEval k x P = d * c) : polyDerivEval k x (C d⁻¹ * P) = c := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, hval, inv_mul_cancel_left₀ hd]

end ExplicitBasisHelpers

section LinearSplines

/-- Left linear Hermite basis polynomial $p_1(t) = (t_1 - t_2)^{-1}(t - t_2)$. -/
noncomputable def linearBasis₁ (t₁ t₂ : ℝ) : ℝ[X] := C (t₁ - t₂)⁻¹ * (X - C t₂)

/-- Right linear Hermite basis polynomial $p_2(t) = (t_2 - t_1)^{-1}(t - t_1)$. -/
noncomputable def linearBasis₂ (t₁ t₂ : ℝ) : ℝ[X] := C (t₂ - t₁)⁻¹ * (X - C t₁)

private lemma linearBasis₁_def (t₁ t₂ : ℝ) : linearBasis₁ t₁ t₂ = C (t₁ - t₂)⁻¹ * (X - C t₂) := rfl

private lemma linearBasis₂_def (t₁ t₂ : ℝ) : linearBasis₂ t₁ t₂ = C (t₂ - t₁)⁻¹ * (X - C t₁) := rfl

private lemma linearBasis₂_eq_swap (t₁ t₂ : ℝ) : linearBasis₂ t₁ t₂ = linearBasis₁ t₂ t₁ := rfl

/-- Degree bound $\mathrm{natDegree}(p_1) \le 1$. -/
theorem natDegree_linearBasis₁_le (t₁ t₂ : ℝ) : (linearBasis₁ t₁ t₂).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C t₂).le

/-- Degree bound $\mathrm{natDegree}(p_2) \le 1$. -/
theorem natDegree_linearBasis₂_le (t₁ t₂ : ℝ) : (linearBasis₂ t₁ t₂).natDegree ≤ 1 :=
  natDegree_linearBasis₁_le t₂ t₁

/-- Biorthogonality of `linearBasis₁` and `linearBasis₂` at distinct endpoints $t_1 \neq t_2$. -/
theorem linearBasis_biorthogonal {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (linearBasis₁ t₁ t₂).eval t₁ = 1 ∧ (linearBasis₁ t₁ t₂).eval t₂ = 0 ∧
      (linearBasis₂ t₁ t₂).eval t₁ = 0 ∧ (linearBasis₂ t₁ t₂).eval t₂ = 1 :=
  ⟨by simp [linearBasis₁_def, inv_mul_cancel₀ (sub_ne_zero.mpr h)],
   by simp [linearBasis₁_def], by simp [linearBasis₂_def],
   by simp [linearBasis₂_def, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm)]⟩

/-- Agreement of `hermiteBasis₁ h 0 0` with `linearBasis₁ t₁ t₂`. -/
theorem coe_hermiteBasis₁_zero {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (hermiteBasis₁ h 0 0 : ℝ[X]) = linearBasis₁ t₁ t₂ := by
  have hb := linearBasis_biorthogonal h
  exact hermiteBasis₁_eq_of_polyDerivEval h 0 (natDegree_linearBasis₁_le t₁ t₂)
    (fun l ↦ by fin_cases l; simpa using hb.1) (fun l ↦ by fin_cases l; simpa using hb.2.1)

/-- Agreement of `hermiteBasis₂ h 0 0` with `linearBasis₂ t₁ t₂`. -/
theorem coe_hermiteBasis₂_zero {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (hermiteBasis₂ h 0 0 : ℝ[X]) = linearBasis₂ t₁ t₂ := by
  have hb := linearBasis_biorthogonal h
  exact hermiteBasis₂_eq_of_polyDerivEval h 0 (natDegree_linearBasis₂_le t₁ t₂)
    (fun l ↦ by fin_cases l; simpa using hb.2.2.1) (fun l ↦ by fin_cases l; simpa using hb.2.2.2)

/-- Explicit linear spline interpolant formula
$p_*(t) = \alpha_{1,0}\frac{t - t_2}{t_1 - t_2} + \alpha_{2,0}\frac{t - t_1}{t_2 - t_1}$. -/
theorem hermiteInterpolant_zero_eval {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (α₁ α₂ : Fin 1 → ℝ) (t : ℝ) :
    (hermiteInterpolant h α₁ α₂).1.eval t =
      α₁ 0 * ((t - t₂) / (t₁ - t₂)) + α₂ 0 * ((t - t₁) / (t₂ - t₁)) := by
  rw [hermiteInterpolant_eval_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one, coe_hermiteBasis₁_zero,
    coe_hermiteBasis₂_zero]
  simp [linearBasis₁_def, linearBasis₂_def, div_eq_inv_mul]

/-- Existence, uniqueness, and closed-form representation of linear Hermite interpolation in
$\mathbb{R}_1[t]$. -/
theorem existsUnique_linearHermite {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (α₁₀ α₂₀ : ℝ) :
    (∃! p : polySpace 1, p.1.eval t₁ = α₁₀ ∧ p.1.eval t₂ = α₂₀) ∧
      (hermiteInterpolant h (fun _ : Fin 1 ↦ α₁₀) (fun _ : Fin 1 ↦ α₂₀) : ℝ[X]) =
        C α₁₀ * linearBasis₁ t₁ t₂ + C α₂₀ * linearBasis₂ t₁ t₂ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, huniq⟩ := existsUnique_hermite_polySpace h 0 (fun _ ↦ α₁₀) (fun _ ↦ α₂₀)
    refine ⟨p, ⟨by simpa using hp.1 0, by simpa using hp.2 0⟩, fun q hq ↦ huniq q ⟨?_, ?_⟩⟩
    · intro k; fin_cases k; simpa using hq.1
    · intro k; fin_cases k; simpa using hq.2
  · rw [hermiteInterpolant_def, Fin.sum_univ_one, Fin.sum_univ_one, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, coe_hermiteBasis₁_zero, coe_hermiteBasis₂_zero,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]

end LinearSplines

section CubicSplines

/-- Printed cubic polynomial $(t - t_2)^2 (-2t + t_2 - 3t_1) / (t_1 - t_2)^3$ from the source text,
retained solely to witness the sign slip in its linear factor. -/
noncomputable def cubicBasisPaper₁₀ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₁ - t₂) ^ 3)⁻¹ * ((X - C t₂) ^ 2 * (C (-2) * X + C (t₂ - 3 * t₁)))

/-- Printed cubic polynomial $(t - t_1)^2 (-2t + t_1 - 3t_2) / (t_2 - t_1)^3$ from the source text,
retained solely to witness the sign slip in its linear factor. -/
noncomputable def cubicBasisPaper₂₀ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₂ - t₁) ^ 3)⁻¹ * ((X - C t₁) ^ 2 * (C (-2) * X + C (t₁ - 3 * t₂)))

/-- Repaired cubic Hermite basis $p^3_{t_1,0}(t) = (t - t_2)^2 (-2t + 3t_1 - t_2)/(t_1 - t_2)^3$. -/
noncomputable def cubicBasis₁₀ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₁ - t₂) ^ 3)⁻¹ * ((X - C t₂) ^ 2 * (C (-2) * X + C (3 * t₁ - t₂)))

/-- Left-derivative cubic Hermite basis $p^3_{t_1,1}(t) = (t - t_2)^2 (t - t_1)/(t_1 - t_2)^2$. -/
noncomputable def cubicBasis₁₁ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₁ - t₂) ^ 2)⁻¹ * ((X - C t₂) ^ 2 * (X - C t₁))

/-- Repaired cubic Hermite basis $p^3_{t_2,0}(t) = (t - t_1)^2 (-2t + 3t_2 - t_1)/(t_2 - t_1)^3$. -/
noncomputable def cubicBasis₂₀ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₂ - t₁) ^ 3)⁻¹ * ((X - C t₁) ^ 2 * (C (-2) * X + C (3 * t₂ - t₁)))

/-- Right-derivative cubic Hermite basis $p^3_{t_2,1}(t) = (t - t_1)^2 (t - t_2)/(t_2 - t_1)^2$. -/
noncomputable def cubicBasis₂₁ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₂ - t₁) ^ 2)⁻¹ * ((X - C t₁) ^ 2 * (X - C t₂))

private lemma cubicBasis₁₀_def (t₁ t₂ : ℝ) :
    cubicBasis₁₀ t₁ t₂ =
      C ((t₁ - t₂) ^ 3)⁻¹ * ((X - C t₂) ^ 2 * (C (-2) * X + C (3 * t₁ - t₂))) := rfl

private lemma cubicBasis₁₁_def (t₁ t₂ : ℝ) :
    cubicBasis₁₁ t₁ t₂ = C ((t₁ - t₂) ^ 2)⁻¹ * ((X - C t₂) ^ 2 * (X - C t₁)) := rfl

private lemma cubicBasis₂₀_def (t₁ t₂ : ℝ) :
    cubicBasis₂₀ t₁ t₂ =
      C ((t₂ - t₁) ^ 3)⁻¹ * ((X - C t₁) ^ 2 * (C (-2) * X + C (3 * t₂ - t₁))) := rfl

private lemma cubicBasis₂₁_def (t₁ t₂ : ℝ) :
    cubicBasis₂₁ t₁ t₂ = C ((t₂ - t₁) ^ 2)⁻¹ * ((X - C t₁) ^ 2 * (X - C t₂)) := rfl

/-- Counterexample on the strict grid $t_1 = 0 < t_2 = 1$: `cubicBasisPaper₁₀` and
`cubicBasisPaper₂₀` violate the Kronecker-delta endpoint conditions, so the linear combination for
$\alpha_{1,0} = 1$, $\alpha_{1,1} = \alpha_{2,0} = \alpha_{2,1} = 0$ fails $p_*(0) = 1$ and
$p_*'(0) = 0$. -/
theorem cubicBasisPaper_counterexample :
    IsGrid (![0, 1] : Fin 2 → ℝ) ∧
      (cubicBasisPaper₁₀ 0 1).eval 0 = -1 ∧ (cubicBasisPaper₁₀ 0 1).eval 0 ≠ 1 ∧
      (cubicBasisPaper₁₀ 0 1).derivative.eval 0 = 4 ∧
      (cubicBasisPaper₁₀ 0 1).derivative.eval 0 ≠ 0 ∧
      (cubicBasisPaper₂₀ 0 1).eval 1 = -5 ∧ (cubicBasisPaper₂₀ 0 1).eval 1 ≠ 1 ∧
      (C 1 * cubicBasisPaper₁₀ 0 1 + C 0 * cubicBasis₁₁ 0 1 +
          C 0 * cubicBasisPaper₂₀ 0 1 + C 0 * cubicBasis₂₁ 0 1).eval 0 ≠ 1 ∧
      (C 1 * cubicBasisPaper₁₀ 0 1 + C 0 * cubicBasis₁₁ 0 1 +
          C 0 * cubicBasisPaper₂₀ 0 1 + C 0 * cubicBasis₂₁ 0 1).derivative.eval 0 ≠ 0 := by
  have he1 : (cubicBasisPaper₁₀ 0 1).eval 0 = -1 := by simp [cubicBasisPaper₁₀]; norm_num
  have hd1 : (cubicBasisPaper₁₀ 0 1).derivative.eval 0 = 4 := by
    simp [cubicBasisPaper₁₀, Polynomial.derivative_mul, Polynomial.derivative_pow]; norm_num
  have he2 : (cubicBasisPaper₂₀ 0 1).eval 1 = -5 := by simp [cubicBasisPaper₂₀]; norm_num
  refine ⟨(isGrid_iff _).mpr fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
    he1, by linarith, hd1, by linarith, he2, by linarith, ?_, ?_⟩
  · norm_num [he1]
  · norm_num [hd1]

/-- Swap symmetries $p^3_{t_2,k} = p^3_{t_1,k}|_{t_1 \leftrightarrow t_2}$ for $k = 0, 1$. -/
theorem cubicBasis₂_eq_swap (t₁ t₂ : ℝ) :
    cubicBasis₂₀ t₁ t₂ = cubicBasis₁₀ t₂ t₁ ∧ cubicBasis₂₁ t₁ t₂ = cubicBasis₁₁ t₂ t₁ := ⟨rfl, rfl⟩

/-- Degree bounds $\mathrm{natDegree} \le 3$ for all four repaired cubic Hermite basis
polynomials. -/
theorem natDegree_cubicBasis_le (t₁ t₂ : ℝ) :
    (cubicBasis₁₀ t₁ t₂).natDegree ≤ 3 ∧ (cubicBasis₁₁ t₁ t₂).natDegree ≤ 3 ∧
      (cubicBasis₂₀ t₁ t₂).natDegree ≤ 3 ∧ (cubicBasis₂₁ t₁ t₂).natDegree ≤ 3 := by
  have h10 : ∀ u v : ℝ, (cubicBasis₁₀ u v).natDegree ≤ 3 := fun u v ↦
    (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_pow_X_sub_C_le v 2) (natDegree_linear_combo_le (-2) (3 * u - v))))
  have h11 : ∀ u v : ℝ, (cubicBasis₁₁ u v).natDegree ≤ 3 := fun u v ↦
    (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_pow_X_sub_C_le v 2) (Polynomial.natDegree_X_sub_C u).le))
  exact ⟨h10 t₁ t₂, h11 t₁ t₂, h10 t₂ t₁, h11 t₂ t₁⟩

/-- Endpoint values and first derivatives of `cubicBasis₁₀` at $t_1 \neq t_2$. -/
theorem cubicBasis₁₀_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (cubicBasis₁₀ t₁ t₂).eval t₁ = 1 ∧ (cubicBasis₁₀ t₁ t₂).derivative.eval t₁ = 0 ∧
      (cubicBasis₁₀ t₁ t₂).eval t₂ = 0 ∧ (cubicBasis₁₀ t₁ t₂).derivative.eval t₂ = 0 := by
  have hd : (t₁ - t₂) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr h)
  have h0 : polyDerivEval 0 t₁ (cubicBasis₁₀ t₁ t₂) = 1 :=
    polyDerivEval_C_inv_mul_eq hd 0 _ (by simp; ring)
  have h1 : polyDerivEval 1 t₁ (cubicBasis₁₀ t₁ t₂) = 0 :=
    polyDerivEval_C_inv_mul_eq hd 1 _ (by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]; ring)
  have hr := (pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero t₂ 1 (cubicBasis₁₀ t₁ t₂)).mp
    ⟨C ((t₁ - t₂) ^ 3)⁻¹ * (C (-2) * X + C (3 * t₁ - t₂)), by rw [cubicBasis₁₀_def]; ring⟩
  exact ⟨by simpa using h0, by simpa using h1, by simpa using hr 0, by simpa using hr 1⟩

/-- Endpoint values and first derivatives of `cubicBasis₁₁` at $t_1 \neq t_2$. -/
theorem cubicBasis₁₁_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (cubicBasis₁₁ t₁ t₂).eval t₁ = 0 ∧ (cubicBasis₁₁ t₁ t₂).derivative.eval t₁ = 1 ∧
      (cubicBasis₁₁ t₁ t₂).eval t₂ = 0 ∧ (cubicBasis₁₁ t₁ t₂).derivative.eval t₂ = 0 := by
  have hd : (t₁ - t₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
  have h0 : polyDerivEval 0 t₁ (cubicBasis₁₁ t₁ t₂) = 0 :=
    polyDerivEval_C_inv_mul_eq hd 0 _ (by simp)
  have h1 : polyDerivEval 1 t₁ (cubicBasis₁₁ t₁ t₂) = 1 :=
    polyDerivEval_C_inv_mul_eq hd 1 _ (by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow])
  have hr := (pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero t₂ 1 (cubicBasis₁₁ t₁ t₂)).mp
    ⟨C ((t₁ - t₂) ^ 2)⁻¹ * (X - C t₁), by rw [cubicBasis₁₁_def]; ring⟩
  exact ⟨by simpa using h0, by simpa using h1, by simpa using hr 0, by simpa using hr 1⟩

/-- Endpoint values and first derivatives of `cubicBasis₂₀` at $t_1 \neq t_2$. -/
theorem cubicBasis₂₀_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (cubicBasis₂₀ t₁ t₂).eval t₂ = 1 ∧ (cubicBasis₂₀ t₁ t₂).derivative.eval t₂ = 0 ∧
      (cubicBasis₂₀ t₁ t₂).eval t₁ = 0 ∧ (cubicBasis₂₀ t₁ t₂).derivative.eval t₁ = 0 :=
  cubicBasis₁₀_endpoints h.symm

/-- Endpoint values and first derivatives of `cubicBasis₂₁` at $t_1 \neq t_2$. -/
theorem cubicBasis₂₁_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (cubicBasis₂₁ t₁ t₂).eval t₂ = 0 ∧ (cubicBasis₂₁ t₁ t₂).derivative.eval t₂ = 1 ∧
      (cubicBasis₂₁ t₁ t₂).eval t₁ = 0 ∧ (cubicBasis₂₁ t₁ t₂).derivative.eval t₁ = 0 :=
  cubicBasis₁₁_endpoints h.symm

/-- Agreement of `hermiteBasis₁ h 1` and `hermiteBasis₂ h 1` with the repaired cubic polynomials. -/
theorem coe_hermiteBasis_one {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (hermiteBasis₁ h 1 0 : ℝ[X]) = cubicBasis₁₀ t₁ t₂ ∧
      (hermiteBasis₁ h 1 1 : ℝ[X]) = cubicBasis₁₁ t₁ t₂ ∧
      (hermiteBasis₂ h 1 0 : ℝ[X]) = cubicBasis₂₀ t₁ t₂ ∧
      (hermiteBasis₂ h 1 1 : ℝ[X]) = cubicBasis₂₁ t₁ t₂ := by
  obtain ⟨hd10, hd11, hd20, hd21⟩ := natDegree_cubicBasis_le t₁ t₂
  obtain ⟨e10_1, d10_1, e10_2, d10_2⟩ := cubicBasis₁₀_endpoints h
  obtain ⟨e11_1, d11_1, e11_2, d11_2⟩ := cubicBasis₁₁_endpoints h
  obtain ⟨e20_2, d20_2, e20_1, d20_1⟩ := cubicBasis₂₀_endpoints h
  obtain ⟨e21_2, d21_2, e21_1, d21_1⟩ := cubicBasis₂₁_endpoints h
  exact ⟨hermiteBasis₁_eq_of_polyDerivEval h 0 hd10
      (fun l ↦ by fin_cases l <;> simp [e10_1, d10_1])
      (fun l ↦ by fin_cases l <;> simp [e10_2, d10_2]),
    hermiteBasis₁_eq_of_polyDerivEval h 1 hd11
      (fun l ↦ by fin_cases l <;> simp [e11_1, d11_1])
      (fun l ↦ by fin_cases l <;> simp [e11_2, d11_2]),
    hermiteBasis₂_eq_of_polyDerivEval h 0 hd20
      (fun l ↦ by fin_cases l <;> simp [e20_1, d20_1])
      (fun l ↦ by fin_cases l <;> simp [e20_2, d20_2]),
    hermiteBasis₂_eq_of_polyDerivEval h 1 hd21
      (fun l ↦ by fin_cases l <;> simp [e21_1, d21_1])
      (fun l ↦ by fin_cases l <;> simp [e21_2, d21_2])⟩

/-- Existence, uniqueness, and explicit 4-term cubic Hermite expansion in $\mathbb{R}_3[t]$ for
$t_1 \neq t_2$. -/
theorem existsUnique_cubicHermite {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (α₁₀ α₁₁ α₂₀ α₂₁ : ℝ) :
    (∃! p : polySpace 3,
      p.1.eval t₁ = α₁₀ ∧ p.1.derivative.eval t₁ = α₁₁ ∧
        p.1.eval t₂ = α₂₀ ∧ p.1.derivative.eval t₂ = α₂₁) ∧
      (hermiteInterpolant h ![α₁₀, α₁₁] ![α₂₀, α₂₁] : ℝ[X]) =
        C α₁₀ * cubicBasis₁₀ t₁ t₂ + C α₁₁ * cubicBasis₁₁ t₁ t₂ +
          C α₂₀ * cubicBasis₂₀ t₁ t₂ + C α₂₁ * cubicBasis₂₁ t₁ t₂ := by
  obtain ⟨hb10, hb11, hb20, hb21⟩ := coe_hermiteBasis_one h
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, huniq⟩ := existsUnique_hermite_polySpace h 1 ![α₁₀, α₁₁] ![α₂₀, α₂₁]
    refine ⟨p, ⟨by simpa using hp.1 0, by simpa using hp.1 1,
      by simpa using hp.2 0, by simpa using hp.2 1⟩, fun q hq ↦ huniq q ⟨?_, ?_⟩⟩
    · intro k; fin_cases k <;> simp [hq.1, hq.2.1]
    · intro k; fin_cases k <;> simp [hq.2.2.1, hq.2.2.2]
  · rw [hermiteInterpolant_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Submodule.coe_add, Submodule.coe_smul, Polynomial.smul_eq_C_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change C α₁₀ * (hermiteBasis₁ h 1 0 : ℝ[X]) + C α₁₁ * (hermiteBasis₁ h 1 1 : ℝ[X]) +
      (C α₂₀ * (hermiteBasis₂ h 1 0 : ℝ[X]) + C α₂₁ * (hermiteBasis₂ h 1 1 : ℝ[X])) = _
    rw [hb10, hb11, hb20, hb21]; ring

end CubicSplines

section QuinticSplines

/-- Left-value quintic Hermite basis polynomial $p_{t_1,0}(t)$. -/
noncomputable def quinticBasis₁₀ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₁ - t₂) ^ 5)⁻¹ *
    ((C 6 * X ^ 2 - C (3 * (5 * t₁ - t₂)) * X + C (10 * t₁ ^ 2 - 5 * t₁ * t₂ + t₂ ^ 2)) *
      (X - C t₂) ^ 3)

/-- Left-first-derivative quintic Hermite basis polynomial $p_{t_1,1}(t)$. -/
noncomputable def quinticBasis₁₁ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₁ - t₂) ^ 4)⁻¹ * ((C (-3) * X + C (4 * t₁ - t₂)) * (X - C t₁) * (X - C t₂) ^ 3)

/-- Left-second-derivative quintic Hermite basis polynomial $p_{t_1,2}(t)$. -/
noncomputable def quinticBasis₁₂ (t₁ t₂ : ℝ) : ℝ[X] :=
  C (2 * (t₁ - t₂) ^ 3)⁻¹ * ((X - C t₁) ^ 2 * (X - C t₂) ^ 3)

/-- Right-value quintic Hermite basis polynomial $p_{t_2,0}(t)$. -/
noncomputable def quinticBasis₂₀ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₂ - t₁) ^ 5)⁻¹ *
    ((C 6 * X ^ 2 - C (3 * (5 * t₂ - t₁)) * X + C (10 * t₂ ^ 2 - 5 * t₂ * t₁ + t₁ ^ 2)) *
      (X - C t₁) ^ 3)

/-- Right-first-derivative quintic Hermite basis polynomial $p_{t_2,1}(t)$. -/
noncomputable def quinticBasis₂₁ (t₁ t₂ : ℝ) : ℝ[X] :=
  C ((t₂ - t₁) ^ 4)⁻¹ * ((C (-3) * X + C (4 * t₂ - t₁)) * (X - C t₂) * (X - C t₁) ^ 3)

/-- Right-second-derivative quintic Hermite basis polynomial $p_{t_2,2}(t)$. -/
noncomputable def quinticBasis₂₂ (t₁ t₂ : ℝ) : ℝ[X] :=
  C (2 * (t₂ - t₁) ^ 3)⁻¹ * ((X - C t₂) ^ 2 * (X - C t₁) ^ 3)

private lemma quinticBasis₁₀_def (t₁ t₂ : ℝ) :
    quinticBasis₁₀ t₁ t₂ = C ((t₁ - t₂) ^ 5)⁻¹ *
      ((C 6 * X ^ 2 - C (3 * (5 * t₁ - t₂)) * X + C (10 * t₁ ^ 2 - 5 * t₁ * t₂ + t₂ ^ 2)) *
        (X - C t₂) ^ 3) := rfl

private lemma quinticBasis₁₁_def (t₁ t₂ : ℝ) :
    quinticBasis₁₁ t₁ t₂ =
      C ((t₁ - t₂) ^ 4)⁻¹ * ((C (-3) * X + C (4 * t₁ - t₂)) * (X - C t₁) * (X - C t₂) ^ 3) := rfl

private lemma quinticBasis₁₂_def (t₁ t₂ : ℝ) :
    quinticBasis₁₂ t₁ t₂ = C (2 * (t₁ - t₂) ^ 3)⁻¹ * ((X - C t₁) ^ 2 * (X - C t₂) ^ 3) := rfl

private lemma quinticBasis₂₀_def (t₁ t₂ : ℝ) :
    quinticBasis₂₀ t₁ t₂ = C ((t₂ - t₁) ^ 5)⁻¹ *
      ((C 6 * X ^ 2 - C (3 * (5 * t₂ - t₁)) * X + C (10 * t₂ ^ 2 - 5 * t₂ * t₁ + t₁ ^ 2)) *
        (X - C t₁) ^ 3) := rfl

private lemma quinticBasis₂₁_def (t₁ t₂ : ℝ) :
    quinticBasis₂₁ t₁ t₂ =
      C ((t₂ - t₁) ^ 4)⁻¹ * ((C (-3) * X + C (4 * t₂ - t₁)) * (X - C t₂) * (X - C t₁) ^ 3) := rfl

private lemma quinticBasis₂₂_def (t₁ t₂ : ℝ) :
    quinticBasis₂₂ t₁ t₂ = C (2 * (t₂ - t₁) ^ 3)⁻¹ * ((X - C t₂) ^ 2 * (X - C t₁) ^ 3) := rfl

/-- Node-swap symmetries $p_{t_2,k}(t) = p_{t_1,k}|_{t_1 \leftrightarrow t_2}(t)$ for
$k = 0,1,2$. -/
theorem quinticBasis₂_eq_swap (t₁ t₂ : ℝ) :
    quinticBasis₂₀ t₁ t₂ = quinticBasis₁₀ t₂ t₁ ∧
      quinticBasis₂₁ t₁ t₂ = quinticBasis₁₁ t₂ t₁ ∧
      quinticBasis₂₂ t₁ t₂ = quinticBasis₁₂ t₂ t₁ := ⟨rfl, rfl, rfl⟩

/-- Degree bounds $\mathrm{natDegree} \le 5$ for all six quintic Hermite basis polynomials. -/
theorem natDegree_quinticBasis_le (t₁ t₂ : ℝ) :
    (quinticBasis₁₀ t₁ t₂).natDegree ≤ 5 ∧ (quinticBasis₁₁ t₁ t₂).natDegree ≤ 5 ∧
      (quinticBasis₁₂ t₁ t₂).natDegree ≤ 5 ∧ (quinticBasis₂₀ t₁ t₂).natDegree ≤ 5 ∧
      (quinticBasis₂₁ t₁ t₂).natDegree ≤ 5 ∧ (quinticBasis₂₂ t₁ t₂).natDegree ≤ 5 := by
  have h10 : ∀ u v : ℝ, (quinticBasis₁₀ u v).natDegree ≤ 5 := fun u v ↦
    (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_quad_le _ _ _) (natDegree_pow_X_sub_C_le v 3)))
  have h11 : ∀ u v : ℝ, (quinticBasis₁₁ u v).natDegree ≤ 5 := fun u v ↦
    (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_linear_combo_le _ _) (Polynomial.natDegree_X_sub_C u).le))
      (natDegree_pow_X_sub_C_le v 3)))
  have h12 : ∀ u v : ℝ, (quinticBasis₁₂ u v).natDegree ≤ 5 := fun u v ↦
    (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_pow_X_sub_C_le u 2) (natDegree_pow_X_sub_C_le v 3)))
  exact ⟨h10 t₁ t₂, h11 t₁ t₂, h12 t₁ t₂, h10 t₂ t₁, h11 t₂ t₁, h12 t₂ t₁⟩

/-- Kronecker-delta endpoint conditions for `quinticBasis₁₀` up to order $2$ when $t_1 \neq t_2$. -/
theorem quinticBasis₁₀_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    polyDerivEval 0 t₁ (quinticBasis₁₀ t₁ t₂) = 1 ∧
      polyDerivEval 1 t₁ (quinticBasis₁₀ t₁ t₂) = 0 ∧
      polyDerivEval 2 t₁ (quinticBasis₁₀ t₁ t₂) = 0 ∧
      (∀ l : Fin 3, polyDerivEval l.val t₂ (quinticBasis₁₀ t₁ t₂) = 0) := by
  have hd : (t₁ - t₂) ^ 5 ≠ 0 := pow_ne_zero 5 (sub_ne_zero.mpr h)
  refine ⟨polyDerivEval_C_inv_mul_eq hd 0 _ (by simp; ring),
    polyDerivEval_C_inv_mul_eq hd 1 _ (by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]; ring),
    polyDerivEval_C_inv_mul_eq hd 2 _ (by
      simp [Function.iterate_succ_apply', Polynomial.derivative_mul, Polynomial.derivative_pow]
      ring),
    (pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero t₂ 2 (quinticBasis₁₀ t₁ t₂)).mp
      ⟨C ((t₁ - t₂) ^ 5)⁻¹ *
        (C 6 * X ^ 2 - C (3 * (5 * t₁ - t₂)) * X + C (10 * t₁ ^ 2 - 5 * t₁ * t₂ + t₂ ^ 2)),
        by rw [quinticBasis₁₀_def]; ring⟩⟩

/-- Kronecker-delta endpoint conditions for `quinticBasis₁₁` up to order $2$ when $t_1 \neq t_2$. -/
theorem quinticBasis₁₁_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    polyDerivEval 0 t₁ (quinticBasis₁₁ t₁ t₂) = 0 ∧
      polyDerivEval 1 t₁ (quinticBasis₁₁ t₁ t₂) = 1 ∧
      polyDerivEval 2 t₁ (quinticBasis₁₁ t₁ t₂) = 0 ∧
      (∀ l : Fin 3, polyDerivEval l.val t₂ (quinticBasis₁₁ t₁ t₂) = 0) := by
  have hd : (t₁ - t₂) ^ 4 ≠ 0 := pow_ne_zero 4 (sub_ne_zero.mpr h)
  refine ⟨polyDerivEval_C_inv_mul_eq hd 0 _ (by simp),
    polyDerivEval_C_inv_mul_eq hd 1 _ (by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]; ring),
    polyDerivEval_C_inv_mul_eq hd 2 _ (by
      simp [Function.iterate_succ_apply', Polynomial.derivative_mul, Polynomial.derivative_pow]
      ring),
    (pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero t₂ 2 (quinticBasis₁₁ t₁ t₂)).mp
      ⟨C ((t₁ - t₂) ^ 4)⁻¹ * ((C (-3) * X + C (4 * t₁ - t₂)) * (X - C t₁)),
        by rw [quinticBasis₁₁_def]; ring⟩⟩

/-- Kronecker-delta endpoint conditions for `quinticBasis₁₂` up to order $2$ when $t_1 \neq t_2$. -/
theorem quinticBasis₁₂_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    polyDerivEval 0 t₁ (quinticBasis₁₂ t₁ t₂) = 0 ∧
      polyDerivEval 1 t₁ (quinticBasis₁₂ t₁ t₂) = 0 ∧
      polyDerivEval 2 t₁ (quinticBasis₁₂ t₁ t₂) = 1 ∧
      (∀ l : Fin 3, polyDerivEval l.val t₂ (quinticBasis₁₂ t₁ t₂) = 0) := by
  have hd : 2 * (t₁ - t₂) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr h))
  refine ⟨polyDerivEval_C_inv_mul_eq hd 0 _ (by simp),
    polyDerivEval_C_inv_mul_eq hd 1 _ (by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]),
    polyDerivEval_C_inv_mul_eq hd 2 _ (by
      simp [Function.iterate_succ_apply', Polynomial.derivative_mul, Polynomial.derivative_pow]),
    (pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero t₂ 2 (quinticBasis₁₂ t₁ t₂)).mp
      ⟨C (2 * (t₁ - t₂) ^ 3)⁻¹ * (X - C t₁) ^ 2, by rw [quinticBasis₁₂_def]; ring⟩⟩

/-- Kronecker-delta endpoint conditions for `quinticBasis₂₀`, `quinticBasis₂₁`, and
`quinticBasis₂₂` deduced by swap symmetry at $t_1 \neq t_2$. -/
theorem quinticBasis₂_endpoints {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (polyDerivEval 0 t₂ (quinticBasis₂₀ t₁ t₂) = 1 ∧
      polyDerivEval 1 t₂ (quinticBasis₂₀ t₁ t₂) = 0 ∧
      polyDerivEval 2 t₂ (quinticBasis₂₀ t₁ t₂) = 0 ∧
      ∀ l : Fin 3, polyDerivEval l.val t₁ (quinticBasis₂₀ t₁ t₂) = 0) ∧
    (polyDerivEval 0 t₂ (quinticBasis₂₁ t₁ t₂) = 0 ∧
      polyDerivEval 1 t₂ (quinticBasis₂₁ t₁ t₂) = 1 ∧
      polyDerivEval 2 t₂ (quinticBasis₂₁ t₁ t₂) = 0 ∧
      ∀ l : Fin 3, polyDerivEval l.val t₁ (quinticBasis₂₁ t₁ t₂) = 0) ∧
    (polyDerivEval 0 t₂ (quinticBasis₂₂ t₁ t₂) = 0 ∧
      polyDerivEval 1 t₂ (quinticBasis₂₂ t₁ t₂) = 0 ∧
      polyDerivEval 2 t₂ (quinticBasis₂₂ t₁ t₂) = 1 ∧
      ∀ l : Fin 3, polyDerivEval l.val t₁ (quinticBasis₂₂ t₁ t₂) = 0) :=
  ⟨quinticBasis₁₀_endpoints h.symm, quinticBasis₁₁_endpoints h.symm,
    quinticBasis₁₂_endpoints h.symm⟩

/-- Agreement of `hermiteBasis₁ h 2` and `hermiteBasis₂ h 2` with the six closed-form quintic
basis polynomials. -/
theorem coe_hermiteBasis_two {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (hermiteBasis₁ h 2 0 : ℝ[X]) = quinticBasis₁₀ t₁ t₂ ∧
      (hermiteBasis₁ h 2 1 : ℝ[X]) = quinticBasis₁₁ t₁ t₂ ∧
      (hermiteBasis₁ h 2 2 : ℝ[X]) = quinticBasis₁₂ t₁ t₂ ∧
      (hermiteBasis₂ h 2 0 : ℝ[X]) = quinticBasis₂₀ t₁ t₂ ∧
      (hermiteBasis₂ h 2 1 : ℝ[X]) = quinticBasis₂₁ t₁ t₂ ∧
      (hermiteBasis₂ h 2 2 : ℝ[X]) = quinticBasis₂₂ t₁ t₂ := by
  obtain ⟨hd10, hd11, hd12, hd20, hd21, hd22⟩ := natDegree_quinticBasis_le t₁ t₂
  obtain ⟨e10_0, e10_1, e10_2, r10⟩ := quinticBasis₁₀_endpoints h
  obtain ⟨e11_0, e11_1, e11_2, r11⟩ := quinticBasis₁₁_endpoints h
  obtain ⟨e12_0, e12_1, e12_2, r12⟩ := quinticBasis₁₂_endpoints h
  obtain ⟨⟨e20_0, e20_1, e20_2, l20⟩, ⟨e21_0, e21_1, e21_2, l21⟩, ⟨e22_0, e22_1, e22_2, l22⟩⟩ :=
    quinticBasis₂_endpoints h
  have hl : ∀ {p : ℝ[X]} {k : Fin 3},
      polyDerivEval 0 t₁ p = (if (0 : Fin 3) = k then 1 else 0) →
      polyDerivEval 1 t₁ p = (if (1 : Fin 3) = k then 1 else 0) →
      polyDerivEval 2 t₁ p = (if (2 : Fin 3) = k then 1 else 0) →
      ∀ l : Fin 3, polyDerivEval l.val t₁ p = if l = k then 1 else 0 := by
    intro p k h0 h1 h2 l; fin_cases l
    · exact h0
    · exact h1
    · exact h2
  have hr : ∀ {p : ℝ[X]} {k : Fin 3},
      polyDerivEval 0 t₂ p = (if (0 : Fin 3) = k then 1 else 0) →
      polyDerivEval 1 t₂ p = (if (1 : Fin 3) = k then 1 else 0) →
      polyDerivEval 2 t₂ p = (if (2 : Fin 3) = k then 1 else 0) →
      ∀ l : Fin 3, polyDerivEval l.val t₂ p = if l = k then 1 else 0 := by
    intro p k h0 h1 h2 l; fin_cases l
    · exact h0
    · exact h1
    · exact h2
  exact ⟨hermiteBasis₁_eq_of_polyDerivEval h 0 hd10 (hl e10_0 e10_1 e10_2) r10,
    hermiteBasis₁_eq_of_polyDerivEval h 1 hd11 (hl e11_0 e11_1 e11_2) r11,
    hermiteBasis₁_eq_of_polyDerivEval h 2 hd12 (hl e12_0 e12_1 e12_2) r12,
    hermiteBasis₂_eq_of_polyDerivEval h 0 hd20 l20 (hr e20_0 e20_1 e20_2),
    hermiteBasis₂_eq_of_polyDerivEval h 1 hd21 l21 (hr e21_0 e21_1 e21_2),
    hermiteBasis₂_eq_of_polyDerivEval h 2 hd22 l22 (hr e22_0 e22_1 e22_2)⟩

/-- Existence, uniqueness, and explicit 6-term quintic Hermite expansion in $\mathbb{R}_5[t]$ for
$t_1 \neq t_2$. -/
theorem existsUnique_quinticHermite {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (α₁ α₂ : Fin 3 → ℝ) :
    (∃! p : polySpace 5,
      (∀ k : Fin 3, polyDerivEval k.val t₁ p.1 = α₁ k) ∧
        (∀ k : Fin 3, polyDerivEval k.val t₂ p.1 = α₂ k)) ∧
      (hermiteInterpolant h α₁ α₂ : ℝ[X]) =
        C (α₁ 0) * quinticBasis₁₀ t₁ t₂ + C (α₁ 1) * quinticBasis₁₁ t₁ t₂ +
          C (α₁ 2) * quinticBasis₁₂ t₁ t₂ + C (α₂ 0) * quinticBasis₂₀ t₁ t₂ +
          C (α₂ 1) * quinticBasis₂₁ t₁ t₂ + C (α₂ 2) * quinticBasis₂₂ t₁ t₂ := by
  obtain ⟨hb10, hb11, hb12, hb20, hb21, hb22⟩ := coe_hermiteBasis_two h
  refine ⟨existsUnique_hermite_polySpace h 2 α₁ α₂, ?_⟩
  rw [hermiteInterpolant_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Submodule.coe_add, Submodule.coe_smul, Polynomial.smul_eq_C_mul]
  change C (α₁ 0) * (hermiteBasis₁ h 2 0 : ℝ[X]) + C (α₁ 1) * (hermiteBasis₁ h 2 1 : ℝ[X]) +
      C (α₁ 2) * (hermiteBasis₁ h 2 2 : ℝ[X]) +
      (C (α₂ 0) * (hermiteBasis₂ h 2 0 : ℝ[X]) + C (α₂ 1) * (hermiteBasis₂ h 2 1 : ℝ[X]) +
        C (α₂ 2) * (hermiteBasis₂ h 2 2 : ℝ[X])) = _
  rw [hb10, hb11, hb12, hb20, hb21, hb22]; ring

end QuinticSplines

section VectorHermite

/-- Coordinatewise $d$-dimensional Hermite polynomial tuple in $(\mathbb{R}_{2n+1}[t])^d$ matching
endpoint derivative vectors $\alpha_1, \alpha_2 : \mathrm{Fin}(n+1) \to \mathbb{R}^d$ at
$t_1 \neq t_2$. -/
noncomputable def hermiteVecPoly {n d : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin d → ℝ) : Fin d → polySpace (2 * n + 1) :=
  fun coord ↦ hermiteInterpolant h (fun k ↦ α₁ k coord) (fun k ↦ α₂ k coord)

theorem hermiteVecPoly_def {n d : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin d → ℝ) (coord : Fin d) :
    hermiteVecPoly h α₁ α₂ coord =
      hermiteInterpolant h (fun k ↦ α₁ k coord) (fun k ↦ α₂ k coord) := rfl

@[simp, grind =]
theorem hermiteVecPoly_apply {n d : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin d → ℝ) (coord : Fin d) :
    hermiteVecPoly h α₁ α₂ coord =
      hermiteInterpolant h (fun k ↦ α₁ k coord) (fun k ↦ α₂ k coord) := rfl

/-- Evaluated $d$-dimensional Hermite polynomial curve $r_* : \mathbb{R} \to \mathbb{R}^d$. -/
noncomputable def hermiteVecEval {n d : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun coord ↦ (hermiteVecPoly h α₁ α₂ coord).1.eval t

theorem hermiteVecEval_def {n d : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin d → ℝ) (t : ℝ) (coord : Fin d) :
    hermiteVecEval h α₁ α₂ t coord = (hermiteVecPoly h α₁ α₂ coord).1.eval t := rfl

@[simp, grind =]
theorem hermiteVecEval_apply {n d : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin d → ℝ) (t : ℝ) (coord : Fin d) :
    hermiteVecEval h α₁ α₂ t coord = (hermiteVecPoly h α₁ α₂ coord).1.eval t := rfl

/-- Three-dimensional Hermite polynomial curve
$r_*(t) = (x_*(t), y_*(t), z_*(t)) \in \mathbb{R}^3$. -/
noncomputable def hermiteVec3D {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := hermiteVecEval h α₁ α₂ t

theorem hermiteVec3D_def {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) : hermiteVec3D h α₁ α₂ t = hermiteVecEval h α₁ α₂ t :=
  rfl

@[simp, grind =]
theorem hermiteVec3D_apply {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (coord : Fin 3) :
    hermiteVec3D h α₁ α₂ t coord = (hermiteVecPoly h α₁ α₂ coord).1.eval t := rfl

/-- Existence and uniqueness of coordinatewise degree-$\le 2n+1$ $d$-dimensional Hermite polynomial
curves matching endpoint derivative vectors $\alpha_1, \alpha_2$ at $t_1 \neq t_2$. -/
theorem existsUnique_hermiteVecPoly {n d : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin d → ℝ) :
    ∃! p : Fin d → polySpace (2 * n + 1),
      (∀ k : Fin (n + 1), ∀ coord : Fin d, polyDerivEval k.val t₁ (p coord).1 = α₁ k coord) ∧
        (∀ k : Fin (n + 1), ∀ coord : Fin d, polyDerivEval k.val t₂ (p coord).1 = α₂ k coord) := by
  refine ⟨hermiteVecPoly h α₁ α₂,
    ⟨fun k _ ↦ polyDerivEval_hermiteInterpolant_left h _ _ k,
      fun k _ ↦ polyDerivEval_hermiteInterpolant_right h _ _ k⟩, fun p hp ↦ ?_⟩
  funext coord
  exact (existsUnique_hermite_polySpace h n (fun k ↦ α₁ k coord) (fun k ↦ α₂ k coord)).unique
    ⟨fun k ↦ hp.1 k coord, fun k ↦ hp.2 k coord⟩
    ⟨polyDerivEval_hermiteInterpolant_left h _ _, polyDerivEval_hermiteInterpolant_right h _ _⟩

/-- Three-dimensional componentwise projection package: `hermiteVec3D h α₁ α₂` equals the tuple of
independent scalar Hermite interpolants $(x_*, y_*, z_*)$ along the three coordinate projections,
and uniquely solves the 3D Hermite boundary value problem in $(\mathbb{R}_{2n+1}[t])^3$. -/
theorem existsUnique_hermiteVec3D {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → Fin 3 → ℝ) :
    (∀ t : ℝ, hermiteVec3D h α₁ α₂ t =
      ![(hermiteInterpolant h (fun k ↦ α₁ k 0) (fun k ↦ α₂ k 0)).1.eval t,
        (hermiteInterpolant h (fun k ↦ α₁ k 1) (fun k ↦ α₂ k 1)).1.eval t,
        (hermiteInterpolant h (fun k ↦ α₁ k 2) (fun k ↦ α₂ k 2)).1.eval t]) ∧
    ∃! p : Fin 3 → polySpace (2 * n + 1),
      (∀ k : Fin (n + 1),
        polyDerivEval k.val t₁ (p 0).1 = α₁ k 0 ∧
        polyDerivEval k.val t₁ (p 1).1 = α₁ k 1 ∧
        polyDerivEval k.val t₁ (p 2).1 = α₁ k 2) ∧
      (∀ k : Fin (n + 1),
        polyDerivEval k.val t₂ (p 0).1 = α₂ k 0 ∧
        polyDerivEval k.val t₂ (p 1).1 = α₂ k 1 ∧
        polyDerivEval k.val t₂ (p 2).1 = α₂ k 2) := by
  refine ⟨fun t ↦ by ext coord; fin_cases coord <;> rfl, ?_⟩
  obtain ⟨p, hp, huniq⟩ := existsUnique_hermiteVecPoly h α₁ α₂
  refine ⟨p, ⟨fun k ↦ ⟨hp.1 k 0, hp.1 k 1, hp.1 k 2⟩, fun k ↦ ⟨hp.2 k 0, hp.2 k 1, hp.2 k 2⟩⟩,
    fun q hq ↦ huniq q ⟨fun k coord ↦ ?_, fun k coord ↦ ?_⟩⟩
  · fin_cases coord
    · exact (hq.1 k).1
    · exact (hq.1 k).2.1
    · exact (hq.1 k).2.2
  · fin_cases coord
    · exact (hq.2 k).1
    · exact (hq.2 k).2.1
    · exact (hq.2 k).2.2

end VectorHermite

section ConfluentVandermonde

/-- Confluent Vandermonde matrix $\mathbf{A}_n \in M_{2n+2}(\mathbb{R})$ evaluating
`hermiteFunctional n t₁ t₂` on `monomialBasis (2 * n + 1)` of $\mathbb{R}_{2n+1}[t]$. -/
noncomputable def confluentVandermonde (n : ℕ) (t₁ t₂ : ℝ) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ :=
  dualEvalMatrix (hermiteFunctional n t₁ t₂) (monomialBasis (2 * n + 1))

theorem confluentVandermonde_def (n : ℕ) (t₁ t₂ : ℝ) :
    confluentVandermonde n t₁ t₂ =
      dualEvalMatrix (hermiteFunctional n t₁ t₂) (monomialBasis (2 * n + 1)) := rfl

/-- Falling-factorial formula $\delta_x^k(X^j) = j^{\underline{k}}\,x^{j - k}$. -/
theorem polyDerivEval_X_pow (k j : ℕ) (x : ℝ) :
    polyDerivEval k x (X ^ j) = (Nat.descFactorial j k : ℝ) * x ^ (j - k) := by
  rw [polyDerivEval_apply, Polynomial.iterate_derivative_X_pow_eq_C_mul]; simp

/-- Factorial-quotient and vanishing split of $\delta_x^k(X^j)$: zero when $j < k$, and
$(j! / (j - k)!)\,x^{j - k}$ when $k \le j$. -/
theorem polyDerivEval_X_pow_split (k j : ℕ) (x : ℝ) :
    polyDerivEval k x (X ^ j) =
      if j < k then 0 else ((j.factorial : ℝ) / ((j - k).factorial : ℝ)) * x ^ (j - k) := by
  rw [polyDerivEval_X_pow]; split_ifs with hlt
  · rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_mul]
  · have hle : k ≤ j := Nat.not_lt.mp hlt
    have hfac : (Nat.descFactorial j k : ℝ) = (j.factorial : ℝ) / ((j - k).factorial : ℝ) := by
      refine (eq_div_iff (Nat.cast_ne_zero.mpr (j - k).factorial_ne_zero)).mpr ?_
      rw [mul_comm]; exact_mod_cast Nat.factorial_mul_descFactorial hle
    rw [hfac]

/-- Left-node row entries $(\mathbf{A}_n)_{k, j} = j^{\underline{k}}\,t_1^{j - k}$. -/
theorem confluentVandermonde_apply_left (n : ℕ) (t₁ t₂ : ℝ)
    (k : Fin (n + 1)) (j : Fin (2 * n + 2)) :
    confluentVandermonde n t₁ t₂ (hermiteIdx₁ n k) j =
      (Nat.descFactorial j.val k.val : ℝ) * t₁ ^ (j.val - k.val) := by
  rw [confluentVandermonde_def, dualEvalMatrix_apply, hermiteFunctional_hermiteIdx₁,
    polySpaceDerivEval_apply, coe_monomialBasis, polyDerivEval_X_pow]

/-- Right-node row entries $(\mathbf{A}_n)_{n + 1 + k, j} = j^{\underline{k}}\,t_2^{j - k}$. -/
theorem confluentVandermonde_apply_right (n : ℕ) (t₁ t₂ : ℝ)
    (k : Fin (n + 1)) (j : Fin (2 * n + 2)) :
    confluentVandermonde n t₁ t₂ (hermiteIdx₂ n k) j =
      (Nat.descFactorial j.val k.val : ℝ) * t₂ ^ (j.val - k.val) := by
  rw [confluentVandermonde_def, dualEvalMatrix_apply, hermiteFunctional_hermiteIdx₂,
    polySpaceDerivEval_apply, coe_monomialBasis, polyDerivEval_X_pow]

/-- For distinct endpoints $t_1 \neq t_2$, $\mathbf{A}_n$ is invertible. -/
theorem isUnit_confluentVandermonde {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    IsUnit (confluentVandermonde n t₁ t₂) :=
  (isUnit_dualEvalMatrix_iff (hermiteFunctional n t₁ t₂) (monomialBasis (2 * n + 1))).mpr
    (linearIndependent_hermiteFunctional h n)

/-- For distinct endpoints $t_1 \neq t_2$, $\det(\mathbf{A}_n) \neq 0$. -/
theorem det_confluentVandermonde_ne_zero {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    (confluentVandermonde n t₁ t₂).det ≠ 0 :=
  (det_dualEvalMatrix_ne_zero_iff (hermiteFunctional n t₁ t₂) (monomialBasis (2 * n + 1))).mpr
    (linearIndependent_hermiteFunctional h n)

/-- Inverse-column formula for Hermite basis polynomials: for $t_1 \neq t_2$, the columns of
$(\mathbf{A}_n)^{-1}$ are the monomial coefficients of `hermitePrimalBasis h n` (and specifically of
`hermiteBasis₁ h n k` and `hermiteBasis₂ h n k`) in $\mathbb{R}_{2n+1}[t]$. -/
theorem coeff_hermiteBasis_eq_confluentVandermonde_inv {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    (∀ i j : Fin (2 * n + 2),
      (hermitePrimalBasis h n i).1.coeff j.val = (confluentVandermonde n t₁ t₂)⁻¹ j i) ∧
    (∀ k : Fin (n + 1), ∀ j : Fin (2 * n + 2),
      (hermiteBasis₁ h n k).1.coeff j.val =
        (confluentVandermonde n t₁ t₂)⁻¹ j (hermiteIdx₁ n k)) ∧
    (∀ k : Fin (n + 1), ∀ j : Fin (2 * n + 2),
      (hermiteBasis₂ h n k).1.coeff j.val =
        (confluentVandermonde n t₁ t₂)⁻¹ j (hermiteIdx₂ n k)) := by
  have hmat : dualEvalMatrix (⇑(hermiteDualBasis h n)) (monomialBasis (2 * n + 1)) =
      confluentVandermonde n t₁ t₂ :=
    Matrix.ext fun i j ↦ by rw [confluentVandermonde_def, dualEvalMatrix_apply,
      dualEvalMatrix_apply, hermiteDualBasis_apply]
  have hall : ∀ i j : Fin (2 * n + 2),
      (hermitePrimalBasis h n i).1.coeff j.val = (confluentVandermonde n t₁ t₂)⁻¹ j i := by
    intro i j
    rw [← monomialBasis_repr_apply (2 * n + 1) (hermitePrimalBasis h n i) j,
      hermitePrimalBasis_def,
      repr_primalBasisOfDual_eq_inv_col (monomialBasis (2 * n + 1)) (hermiteDualBasis h n) i j,
      hmat]
  exact ⟨hall, fun k j ↦ hall (hermiteIdx₁ n k) j, fun k j ↦ hall (hermiteIdx₂ n k) j⟩

/-- Witness for the column-truncation discrepancy in the printed confluent Vandermonde display:
$\dim_{\mathbb{R}} \mathbb{R}_{2n+1}[t] = 2n + 2 \neq 2n$, and for $n = 1$ on $t_1 = 0 < t_2 = 1$,
truncating monomials at $t_i^{2n-1} = t_i^1$ (`polySpace 1`, $2$ columns) leaves the cubic Hermite
condition $p(0) = 0, p'(0) = 1, p(1) = 0, p'(1) = 0$ unsolvable. -/
theorem confluentVandermondePaper_size_discrepancy (n : ℕ) :
    (Module.finrank ℝ (polySpace (2 * n + 1)) = 2 * n + 2 ∧ 2 * n + 2 ≠ 2 * n) ∧
      ¬∃ p : polySpace (2 * 1 - 1),
        polyDerivEval 0 0 p.1 = 0 ∧ polyDerivEval 1 0 p.1 = 1 ∧
          polyDerivEval 0 1 p.1 = 0 ∧ polyDerivEval 1 1 p.1 = 0 := by
  refine ⟨⟨finrank_polySpace (2 * n + 1), by omega⟩, ?_⟩
  rintro ⟨p, h00, h10, h01, _⟩
  have htay := taylor_eq_sum_of_natDegree_le 0 (mem_polySpace_iff_natDegree.mp p.2)
  rw [Fin.sum_univ_two] at htay
  simp only [Fin.val_zero, Fin.val_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    div_one, sub_zero, pow_zero, pow_one, mul_one, h00, h10, map_zero, map_one, zero_add,
    one_mul] at htay
  have heval1 : p.1.eval 1 = 1 := by rw [htay, Polynomial.eval_X]
  have heval0 : p.1.eval 1 = 0 := by simpa using h01
  linarith

end ConfluentVandermonde

end Papers.arxiv_2606_22671

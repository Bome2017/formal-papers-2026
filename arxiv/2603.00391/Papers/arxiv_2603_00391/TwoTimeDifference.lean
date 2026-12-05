module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00391.GeneralM

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-Time Perturbed Laguerre System: Auxiliary Quantities and Difference Equations

Formalizes Section 2 of Lyu--Lyu (`arXiv:2603.00391v1`) for the two-variable (`m = 2`)
singularly perturbed Laguerre weight
$$w(x; t_1, t_2) = x^{\alpha} \exp\!\left(-x - \frac{t_1}{x} - \frac{t_2}{x^2}\right),
\qquad x > 0,\quad t_2 > 0.$$
Provides the two-variable parameter API (`tVec2`), two-variable partial derivatives
(`pderiv1`, `pderiv2`, `pderiv11`, `pderiv12`, `pderiv21`, `pderiv22`) with bridges to
`partialDeriv`/`partialDeriv₂` and `C^∞` smoothness on `ValidParam 2`, Lemma 2.1, the `(S_1)` and
`(S_2')` difference equations, Lemma 2.2, Proposition 2.3 (first-order difference system and
initial conditions), Remark 1, and Lemma 2.4.

## Main declarations

* `tVec2`, `tVec2_mem_validParam`, `tVec2_ne_zero`, `update_tVec2_zero`, `update_tVec2_one`:
  two-variable parameter vector API.
* `pderiv1`, `pderiv2`, `pderiv11`, `pderiv12`, `pderiv21`, `pderiv22`, `pderiv1_eq_partialDeriv`,
  `pderiv2_eq_partialDeriv`, `pderiv1_tVec2`, `pderiv2_tVec2`, `hasDerivAt_pderiv1_of_contDiffOn`,
  `hasDerivAt_pderiv2_of_contDiffOn`, `contDiffOn_pderiv1`, `contDiffOn_pderiv2`,
  `pderiv12_eq_pderiv21`: two-variable partial derivatives, smoothness, and Schwarz symmetry.
* `w2`, `P2`, `h2`, `D2`, `alpha2`, `beta2`, `p2`, `A2`, `B2`, `tau2`, `R2`, `R2Star`, `r2`,
  `r2Star`: two-variable orthogonal-polynomial and auxiliary quantities, positivity/nonvanishing,
  and `C^∞` smoothness (`contDiffOn_*`).
* `R2_eq_integral`, `R2Star_eq_integral`, `r2_eq_integral`, `r2Star_eq_integral`, `A2_eq`,
  `B2_eq`: Lemma 2.1 (`\eqref{An-2}`–`\eqref{Bn-2}`, `\eqref{defR}`–`\eqref{defr*}`).
* `alpha2_eq`, `s1_eq2_twoTime`, `s1_eq4_twoTime`, `s1_eq5_twoTime`, `s2prime_eq1_twoTime`,
  `s2prime_eq2_twoTime`, `s2prime_eq3_twoTime`, `s2prime_eq6_twoTime`, `s2prime_eq7_twoTime`,
  `s2prime_eq8_twoTime`, `beta2_mul_R2Star_pred`: intermediate `(S_1)` and `(S_2')` equations.
* `beta2_eq`: Lemma 2.2 (`\eqref{alphanRn}`, `\eqref{betanRnrn}`).
* `diffEq_r2`, `diffEq_r2Star`, `diffEq_R2`, `diffEq_R2Star`, `R2_zero_eq`, `R2Star_zero_eq`,
  `r2_zero`, `r2Star_zero`: Proposition 2.3 (`\eqref{Rnrndiffeq1}`–`\eqref{Rnrndiffeq4}`).
* `R2Star_div_tau2`, `r2Star_div_tau2`: Remark 1 integral ratio formulas.
* `p2_eq_neg_sum`, `p2_eq_r_sub_beta2`: Lemma 2.4 (`\eqref{betasumR}`–`\eqref{betap}`).

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Section 2, lines
189–341): Lemma 2.1 (`\eqref{An-2}`–`\eqref{defr*}`), `(S_1)`/`(S_2')` equations
(`\eqref{S1eq1}`–`\eqref{betanRn-1*}`), Lemma 2.2 (`\eqref{alphanRn}`–`\eqref{betanRnrn}`),
Proposition 2.3 (`\eqref{Rnrndiffeq1}`–`\eqref{Rnrndiffeq4}`), Remark 1 (line 324), Lemma 2.4
(`\eqref{betasumR}`–`\eqref{betap}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Filter Finset MeasureTheory Set
open scoped ContDiff Polynomial Topology

/-! ### Two-variable parameter vector and partial derivatives -/

/-- The two-variable parameter vector `![t₁, t₂] : Fin 2 → ℝ`. -/
def tVec2 (t₁ t₂ : ℝ) : Fin 2 → ℝ := ![t₁, t₂]

theorem tVec2_def (t₁ t₂ : ℝ) : tVec2 t₁ t₂ = ![t₁, t₂] := rfl

@[simp]
theorem tVec2_zero (t₁ t₂ : ℝ) : tVec2 t₁ t₂ 0 = t₁ := rfl

@[simp]
theorem tVec2_one (t₁ t₂ : ℝ) : tVec2 t₁ t₂ 1 = t₂ := rfl

@[simp]
theorem tVec2_eta (s : Fin 2 → ℝ) : tVec2 (s 0) (s 1) = s := by
  ext i; fin_cases i <;> rfl

/-- Membership of `tVec2 t₁ t₂` in `ValidParam 2` when `0 < t₂`. -/
theorem tVec2_mem_validParam (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) :
    tVec2 t₁ t₂ ∈ ValidParam 2 (by decide) :=
  ht₂

/-- Coordinatewise nonvanishing of `tVec2 t₁ t₂` when `t₁ ≠ 0` and `0 < t₂`. -/
theorem tVec2_ne_zero {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) :
    ∀ i : Fin 2, tVec2 t₁ t₂ i ≠ 0 := by
  intro i; fin_cases i
  · exact ht₁
  · exact ht₂.ne'

/-- Updating coordinate `0` of `tVec2 t₁ t₂` to `u` produces `tVec2 u t₂`. -/
theorem update_tVec2_zero (t₁ t₂ u : ℝ) : Function.update (tVec2 t₁ t₂) 0 u = tVec2 u t₂ := by
  ext i; fin_cases i <;> simp [tVec2]

/-- Updating coordinate `1` of `tVec2 t₁ t₂` to `v` produces `tVec2 t₁ v`. -/
theorem update_tVec2_one (t₁ t₂ v : ℝ) : Function.update (tVec2 t₁ t₂) 1 v = tVec2 t₁ v := by
  ext i; fin_cases i <;> simp [tVec2]

/-- First-order partial derivative `∂_{t₁} f(t₁, t₂)` of a two-variable real function. -/
noncomputable def pderiv1 (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := deriv (fun u ↦ f u t₂) t₁

theorem pderiv1_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv1 f t₁ t₂ = deriv (fun u ↦ f u t₂) t₁ := rfl

/-- First-order partial derivative `∂_{t₂} f(t₁, t₂)` of a two-variable real function. -/
noncomputable def pderiv2 (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := deriv (fun v ↦ f t₁ v) t₂

theorem pderiv2_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv2 f t₁ t₂ = deriv (fun v ↦ f t₁ v) t₂ := rfl

/-- Second-order partial derivative `∂_{t₁ t₁} f(t₁, t₂)`. -/
noncomputable def pderiv11 (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := pderiv1 (pderiv1 f) t₁ t₂

theorem pderiv11_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv11 f t₁ t₂ = pderiv1 (pderiv1 f) t₁ t₂ := rfl

/-- Mixed second-order partial derivative `∂_{t₁ t₂} f(t₁, t₂) = ∂_{t₁} (∂_{t₂} f)(t₁, t₂)`. -/
noncomputable def pderiv12 (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := pderiv1 (pderiv2 f) t₁ t₂

theorem pderiv12_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv12 f t₁ t₂ = pderiv1 (pderiv2 f) t₁ t₂ := rfl

/-- Mixed second-order partial derivative `∂_{t₂ t₁} f(t₁, t₂) = ∂_{t₂} (∂_{t₁} f)(t₁, t₂)`. -/
noncomputable def pderiv21 (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := pderiv2 (pderiv1 f) t₁ t₂

theorem pderiv21_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv21 f t₁ t₂ = pderiv2 (pderiv1 f) t₁ t₂ := rfl

/-- Second-order partial derivative `∂_{t₂ t₂} f(t₁, t₂)`. -/
noncomputable def pderiv22 (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := pderiv2 (pderiv2 f) t₁ t₂

theorem pderiv22_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv22 f t₁ t₂ = pderiv2 (pderiv2 f) t₁ t₂ := rfl

/-- Bridge from `pderiv1` to `partialDeriv 0` on `Fin 2 → ℝ`. -/
theorem pderiv1_eq_partialDeriv (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv1 f t₁ t₂ = partialDeriv 0 (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (tVec2 t₁ t₂) := by
  simp only [pderiv1_def, partialDeriv_def, update_tVec2_zero, tVec2_zero, tVec2_one]

/-- Bridge from `pderiv2` to `partialDeriv 1` on `Fin 2 → ℝ`. -/
theorem pderiv2_eq_partialDeriv (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv2 f t₁ t₂ = partialDeriv 1 (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (tVec2 t₁ t₂) := by
  simp only [pderiv2_def, partialDeriv_def, update_tVec2_one, tVec2_zero, tVec2_one]

/-- Evaluating `pderiv1` on a function of `tVec2 u v` equals `partialDeriv 0`. -/
theorem pderiv1_tVec2 (g : (Fin 2 → ℝ) → ℝ) (t₁ t₂ : ℝ) :
    pderiv1 (fun u v ↦ g (tVec2 u v)) t₁ t₂ = partialDeriv 0 g (tVec2 t₁ t₂) := by
  simp only [pderiv1_def, partialDeriv_def, update_tVec2_zero, tVec2_zero]

/-- Evaluating `pderiv2` on a function of `tVec2 u v` equals `partialDeriv 1`. -/
theorem pderiv2_tVec2 (g : (Fin 2 → ℝ) → ℝ) (t₁ t₂ : ℝ) :
    pderiv2 (fun u v ↦ g (tVec2 u v)) t₁ t₂ = partialDeriv 1 g (tVec2 t₁ t₂) := by
  simp only [pderiv2_def, partialDeriv_def, update_tVec2_one, tVec2_one]

/-- Bridge from `pderiv11` to `partialDeriv₂ 0 0`. -/
theorem pderiv11_eq_partialDeriv₂ (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv11 f t₁ t₂ = partialDeriv₂ 0 0 (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (tVec2 t₁ t₂) := by
  rw [pderiv11_def, pderiv1_eq_partialDeriv, partialDeriv₂_def]; congr 1

/-- Bridge from `pderiv12` to `partialDeriv₂ 0 1`. -/
theorem pderiv12_eq_partialDeriv₂ (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv12 f t₁ t₂ = partialDeriv₂ 0 1 (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (tVec2 t₁ t₂) := by
  rw [pderiv12_def, pderiv1_eq_partialDeriv, partialDeriv₂_def]; congr 1

/-- Bridge from `pderiv21` to `partialDeriv₂ 1 0`. -/
theorem pderiv21_eq_partialDeriv₂ (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv21 f t₁ t₂ = partialDeriv₂ 1 0 (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (tVec2 t₁ t₂) := by
  rw [pderiv21_def, pderiv2_eq_partialDeriv, partialDeriv₂_def]; congr 1

/-- Bridge from `pderiv22` to `partialDeriv₂ 1 1`. -/
theorem pderiv22_eq_partialDeriv₂ (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    pderiv22 f t₁ t₂ = partialDeriv₂ 1 1 (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (tVec2 t₁ t₂) := by
  rw [pderiv22_def, pderiv2_eq_partialDeriv, partialDeriv₂_def]; congr 1

/-- Evaluating `pderiv11` on `g ∘ tVec2` equals `partialDeriv₂ 0 0 g`. -/
theorem pderiv11_tVec2 (g : (Fin 2 → ℝ) → ℝ) (t₁ t₂ : ℝ) :
    pderiv11 (fun u v ↦ g (tVec2 u v)) t₁ t₂ = partialDeriv₂ 0 0 g (tVec2 t₁ t₂) := by
  rw [pderiv11_def, pderiv1_eq_partialDeriv, partialDeriv₂_def]
  congr 1; ext s; rw [pderiv1_tVec2, tVec2_eta]

/-- Evaluating `pderiv12` on `g ∘ tVec2` equals `partialDeriv₂ 0 1 g`. -/
theorem pderiv12_tVec2 (g : (Fin 2 → ℝ) → ℝ) (t₁ t₂ : ℝ) :
    pderiv12 (fun u v ↦ g (tVec2 u v)) t₁ t₂ = partialDeriv₂ 0 1 g (tVec2 t₁ t₂) := by
  rw [pderiv12_def, pderiv1_eq_partialDeriv, partialDeriv₂_def]
  congr 1; ext s; rw [pderiv2_tVec2, tVec2_eta]

/-- Evaluating `pderiv21` on `g ∘ tVec2` equals `partialDeriv₂ 1 0 g`. -/
theorem pderiv21_tVec2 (g : (Fin 2 → ℝ) → ℝ) (t₁ t₂ : ℝ) :
    pderiv21 (fun u v ↦ g (tVec2 u v)) t₁ t₂ = partialDeriv₂ 1 0 g (tVec2 t₁ t₂) := by
  rw [pderiv21_def, pderiv2_eq_partialDeriv, partialDeriv₂_def]
  congr 1; ext s; rw [pderiv1_tVec2, tVec2_eta]

/-- Evaluating `pderiv22` on `g ∘ tVec2` equals `partialDeriv₂ 1 1 g`. -/
theorem pderiv22_tVec2 (g : (Fin 2 → ℝ) → ℝ) (t₁ t₂ : ℝ) :
    pderiv22 (fun u v ↦ g (tVec2 u v)) t₁ t₂ = partialDeriv₂ 1 1 g (tVec2 t₁ t₂) := by
  rw [pderiv22_def, pderiv2_eq_partialDeriv, partialDeriv₂_def]
  congr 1; ext s; rw [pderiv2_tVec2, tVec2_eta]

/-- For a jointly `C^∞` function on `ValidParam 2`, its first coordinate slice has derivative
`pderiv1 f t₁ t₂` at `t₁` whenever `0 < t₂`. -/
theorem hasDerivAt_pderiv1_of_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) :
    HasDerivAt (fun u ↦ f u t₂) (pderiv1 f t₁ t₂) t₁ := by
  have h := hasDerivAt_update_of_contDiffOn hf (isOpen_validParam 2 (by decide))
    (tVec2_mem_validParam t₁ ht₂) 0
  simpa only [update_tVec2_zero, tVec2_zero, tVec2_one, ← pderiv1_eq_partialDeriv] using h

/-- For a jointly `C^∞` function on `ValidParam 2`, its second coordinate slice has derivative
`pderiv2 f t₁ t₂` at `t₂` whenever `0 < t₂`. -/
theorem hasDerivAt_pderiv2_of_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) :
    HasDerivAt (fun v ↦ f t₁ v) (pderiv2 f t₁ t₂) t₂ := by
  have h := hasDerivAt_update_of_contDiffOn hf (isOpen_validParam 2 (by decide))
    (tVec2_mem_validParam t₁ ht₂) 1
  simpa only [update_tVec2_one, tVec2_zero, tVec2_one, ← pderiv2_eq_partialDeriv] using h

/-- First-slice differentiability for jointly `C^∞` functions on `ValidParam 2`. -/
theorem differentiableAt_pderiv1_of_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) :
    DifferentiableAt ℝ (fun u ↦ f u t₂) t₁ :=
  (hasDerivAt_pderiv1_of_contDiffOn hf t₁ ht₂).differentiableAt

/-- Second-slice differentiability for jointly `C^∞` functions on `ValidParam 2`. -/
theorem differentiableAt_pderiv2_of_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) :
    DifferentiableAt ℝ (fun v ↦ f t₁ v) t₂ :=
  (hasDerivAt_pderiv2_of_contDiffOn hf t₁ ht₂).differentiableAt

/-- `pderiv1` preserves joint `C^∞` smoothness on `ValidParam 2`. -/
theorem contDiffOn_pderiv1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide))) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ pderiv1 f (s 0) (s 1)) (ValidParam 2 (by decide)) :=
  (contDiffOn_partialDeriv hf (isOpen_validParam 2 (by decide)) 0).congr fun s _ ↦ by
    rw [pderiv1_eq_partialDeriv, tVec2_eta]

/-- `pderiv2` preserves joint `C^∞` smoothness on `ValidParam 2`. -/
theorem contDiffOn_pderiv2 {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide))) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ pderiv2 f (s 0) (s 1)) (ValidParam 2 (by decide)) :=
  (contDiffOn_partialDeriv hf (isOpen_validParam 2 (by decide)) 1).congr fun s _ ↦ by
    rw [pderiv2_eq_partialDeriv, tVec2_eta]

/-- Schwarz symmetry `∂_{t₁ t₂} f = ∂_{t₂ t₁} f` for jointly `C^∞` functions on `ValidParam 2`. -/
theorem pderiv12_eq_pderiv21 {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) :
    pderiv12 f t₁ t₂ = pderiv21 f t₁ t₂ := by
  rw [pderiv12_eq_partialDeriv₂, pderiv21_eq_partialDeriv₂]
  exact partialDeriv₂_comm hf (by simp) (isOpen_validParam 2 (by decide))
    (tVec2_mem_validParam t₁ ht₂) 0 1

/-- Congruence of `pderiv1` for functions agreeing on `0 < v`. -/
theorem pderiv1_congr_validParam {f g : ℝ → ℝ → ℝ} (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂)
    (hfg : ∀ u v, 0 < v → f u v = g u v) :
    pderiv1 f t₁ t₂ = pderiv1 g t₁ t₂ := by
  rw [pderiv1_eq_partialDeriv, pderiv1_eq_partialDeriv]
  exact partialDeriv_congr_of_isOpen (isOpen_validParam 2 (by decide))
    (tVec2_mem_validParam t₁ ht₂) (fun s hs ↦ hfg (s 0) (s 1) hs) 0

/-- Congruence of `pderiv2` for functions agreeing on `0 < v`. -/
theorem pderiv2_congr_validParam {f g : ℝ → ℝ → ℝ} (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂)
    (hfg : ∀ u v, 0 < v → f u v = g u v) :
    pderiv2 f t₁ t₂ = pderiv2 g t₁ t₂ := by
  rw [pderiv2_eq_partialDeriv, pderiv2_eq_partialDeriv]
  exact partialDeriv_congr_of_isOpen (isOpen_validParam 2 (by decide))
    (tVec2_mem_validParam t₁ ht₂) (fun s hs ↦ hfg (s 0) (s 1) hs) 1

/-! ### Two-variable orthogonal-polynomial and auxiliary quantities -/

/-- The two-variable singularly perturbed Laguerre weight `w(x; t₁, t₂)` (`\eqref{w}`). -/
noncomputable def w2 (α t₁ t₂ x : ℝ) : ℝ := perturbedWeight 2 α (tVec2 t₁ t₂) x

theorem w2_def (α t₁ t₂ x : ℝ) : w2 α t₁ t₂ x = perturbedWeight 2 α (tVec2 t₁ t₂) x := rfl

/-- Explicit formula for `w2 α t₁ t₂ x` on `0 < x`: `x^α exp(-x - t₁/x - t₂/x^2)`. -/
theorem w2_of_pos (α t₁ t₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    w2 α t₁ t₂ x = x ^ α * Real.exp (-x - t₁ / x - t₂ / x ^ 2) := by
  rw [w2_def, perturbedWeight_of_pos 2 α (tVec2 t₁ t₂) hx, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, pow_one, tVec2_zero, Fin.val_one, Nat.reduceAdd, tVec2_one]
  ring_nf

/-- The two-variable monic orthogonal polynomial `P_n(x; t₁, t₂)`. -/
noncomputable def P2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ[X] := monicPoly 2 α (tVec2 t₁ t₂) n

theorem P2_def (α t₁ t₂ : ℝ) (n : ℕ) : P2 α t₁ t₂ n = monicPoly 2 α (tVec2 t₁ t₂) n := rfl

@[simp]
theorem P2_zero (α t₁ t₂ : ℝ) : P2 α t₁ t₂ 0 = 1 := monicPoly_zero 2 α (tVec2 t₁ t₂)

/-- The two-variable squared `L²`-norm `h_n(t₁, t₂)`. -/
noncomputable def h2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := normSq 2 α (tVec2 t₁ t₂) n

theorem h2_def (α t₁ t₂ : ℝ) (n : ℕ) : h2 α t₁ t₂ n = normSq 2 α (tVec2 t₁ t₂) n := rfl

/-- The two-variable `n × n` Hankel determinant `D_n(t₁, t₂)`. -/
noncomputable def D2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := hankelDet 2 α (tVec2 t₁ t₂) n

theorem D2_def (α t₁ t₂ : ℝ) (n : ℕ) : D2 α t₁ t₂ n = hankelDet 2 α (tVec2 t₁ t₂) n := rfl

@[simp]
theorem D2_zero (α t₁ t₂ : ℝ) : D2 α t₁ t₂ 0 = 1 := hankelDet_zero 2 α (tVec2 t₁ t₂)

/-- The two-variable diagonal recurrence coefficient `α_n(t₁, t₂)`. -/
noncomputable def alpha2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := recAlpha 2 α (tVec2 t₁ t₂) n

theorem alpha2_def (α t₁ t₂ : ℝ) (n : ℕ) : alpha2 α t₁ t₂ n = recAlpha 2 α (tVec2 t₁ t₂) n := rfl

/-- The two-variable off-diagonal recurrence coefficient `β_n(t₁, t₂)` (`β_0 = 0`). -/
noncomputable def beta2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := recBeta 2 α (tVec2 t₁ t₂) n

theorem beta2_def (α t₁ t₂ : ℝ) (n : ℕ) : beta2 α t₁ t₂ n = recBeta 2 α (tVec2 t₁ t₂) n := rfl

@[simp]
theorem beta2_zero (α t₁ t₂ : ℝ) : beta2 α t₁ t₂ 0 = 0 := rfl

/-- The two-variable subleading coefficient `p(n, t₁, t₂)` (`p(0, t₁, t₂) = 0`). -/
noncomputable def p2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := subleadingP 2 α (tVec2 t₁ t₂) n

theorem p2_def (α t₁ t₂ : ℝ) (n : ℕ) : p2 α t₁ t₂ n = subleadingP 2 α (tVec2 t₁ t₂) n := rfl

@[simp]
theorem p2_zero (α t₁ t₂ : ℝ) : p2 α t₁ t₂ 0 = 0 := rfl

/-- The two-variable ladder coefficient `A_n(z; t₁, t₂)`. -/
noncomputable def A2 (α t₁ t₂ : ℝ) (n : ℕ) (z : ℝ) : ℝ := paperA 2 α (tVec2 t₁ t₂) n z

theorem A2_def (α t₁ t₂ : ℝ) (n : ℕ) (z : ℝ) :
    A2 α t₁ t₂ n z = paperA 2 α (tVec2 t₁ t₂) n z := rfl

/-- The two-variable ladder coefficient `B_n(z; t₁, t₂)`. -/
noncomputable def B2 (α t₁ t₂ : ℝ) (n : ℕ) (z : ℝ) : ℝ := paperB 2 α (tVec2 t₁ t₂) n z

theorem B2_def (α t₁ t₂ : ℝ) (n : ℕ) (z : ℝ) :
    B2 α t₁ t₂ n z = paperB 2 α (tVec2 t₁ t₂) n z := rfl

@[simp]
theorem B2_zero (α t₁ t₂ z : ℝ) : B2 α t₁ t₂ 0 z = 0 := rfl

/-- The ratio parameter `τ := 2 t₂ / t₁` (Lemma 2.1, line 213). -/
noncomputable def tau2 (t₁ t₂ : ℝ) : ℝ := 2 * t₂ / t₁

theorem tau2_def (t₁ t₂ : ℝ) : tau2 t₁ t₂ = 2 * t₂ / t₁ := rfl

/-- The two-variable auxiliary quantity `R_n(t₁, t₂)` (`\eqref{defR}`). -/
noncomputable def R2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := auxR 2 α (tVec2 t₁ t₂) n 0

theorem R2_def (α t₁ t₂ : ℝ) (n : ℕ) : R2 α t₁ t₂ n = auxR 2 α (tVec2 t₁ t₂) n 0 := rfl

/-- The two-variable auxiliary quantity `R_n^*(t₁, t₂)` (`\eqref{defR*}`). -/
noncomputable def R2Star (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := auxR 2 α (tVec2 t₁ t₂) n 1

theorem R2Star_def (α t₁ t₂ : ℝ) (n : ℕ) : R2Star α t₁ t₂ n = auxR 2 α (tVec2 t₁ t₂) n 1 := rfl

/-- The two-variable auxiliary quantity `r_n(t₁, t₂)` (`\eqref{defr}`, `r_0 = 0`). -/
noncomputable def r2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := auxr 2 α (tVec2 t₁ t₂) n 0

theorem r2_def (α t₁ t₂ : ℝ) (n : ℕ) : r2 α t₁ t₂ n = auxr 2 α (tVec2 t₁ t₂) n 0 := rfl

/-- The two-variable auxiliary quantity `r_n^*(t₁, t₂)` (`\eqref{defr*}`, `r_0^* = 0`). -/
noncomputable def r2Star (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := auxr 2 α (tVec2 t₁ t₂) n 1

theorem r2Star_def (α t₁ t₂ : ℝ) (n : ℕ) : r2Star α t₁ t₂ n = auxr 2 α (tVec2 t₁ t₂) n 1 := rfl

@[simp]
theorem r2_zero (α t₁ t₂ : ℝ) : r2 α t₁ t₂ 0 = 0 := rfl

@[simp]
theorem r2Star_zero (α t₁ t₂ : ℝ) : r2Star α t₁ t₂ 0 = 0 := rfl

/-! #### Positivity, sign, nonvanishing, and joint `C^∞` smoothness -/

/-- Strict positivity of `h2 α t₁ t₂ n` for `0 < t₂`. -/
theorem h2_pos (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) : 0 < h2 α t₁ t₂ n :=
  normSq_pos α (tVec2_mem_validParam t₁ ht₂) n

/-- Nonvanishing of `h2 α t₁ t₂ n` for `0 < t₂`. -/
theorem h2_ne_zero (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) : h2 α t₁ t₂ n ≠ 0 :=
  (h2_pos α t₁ ht₂ n).ne'

/-- Strict positivity of `D2 α t₁ t₂ n` for `0 < t₂`. -/
theorem D2_pos (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) : 0 < D2 α t₁ t₂ n :=
  hankelDet_pos α (tVec2_mem_validParam t₁ ht₂) n

/-- Nonvanishing of `D2 α t₁ t₂ n` for `0 < t₂`. -/
theorem D2_ne_zero (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) : D2 α t₁ t₂ n ≠ 0 :=
  (D2_pos α t₁ ht₂ n).ne'

/-- Strict positivity of `beta2 α t₁ t₂ n` for `0 < t₂` and `1 ≤ n`. -/
theorem beta2_pos (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    0 < beta2 α t₁ t₂ n :=
  recBeta_pos α (tVec2_mem_validParam t₁ ht₂) hn

/-- Nonvanishing of `beta2 α t₁ t₂ n` for `0 < t₂` and `1 ≤ n`. -/
theorem beta2_ne_zero (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    beta2 α t₁ t₂ n ≠ 0 :=
  (beta2_pos α t₁ ht₂ hn).ne'

/-- Nonvanishing of `tau2 t₁ t₂ = 2 t₂ / t₁` when `t₁ ≠ 0` and `0 < t₂`. -/
theorem tau2_ne_zero {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) : tau2 t₁ t₂ ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero ht₂.ne') ht₁

/-- Strict positivity of `R2 α t₁ t₂ n` when `0 < t₁` and `0 < t₂`. -/
theorem R2_pos_of_pos (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (n : ℕ) :
    0 < R2 α t₁ t₂ n :=
  auxR_pos_of_pos α (tVec2_mem_validParam t₁ ht₂) n (i := 0) ht₁

/-- Strict negativity of `R2 α t₁ t₂ n` when `t₁ < 0` and `0 < t₂`. -/
theorem R2_neg_of_neg (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ < 0) (ht₂ : 0 < t₂) (n : ℕ) :
    R2 α t₁ t₂ n < 0 :=
  auxR_neg_of_neg α (tVec2_mem_validParam t₁ ht₂) n (i := 0) ht₁

/-- Nonvanishing of `R2 α t₁ t₂ n` when `t₁ ≠ 0` and `0 < t₂`. -/
theorem R2_ne_zero (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    R2 α t₁ t₂ n ≠ 0 :=
  auxR_ne_zero α (tVec2_mem_validParam t₁ ht₂) n (i := 0) ht₁

/-- `R2 α t₁ t₂ n * t₁ > 0` whenever `t₁ ≠ 0` and `0 < t₂` (`R_n` has the same sign as `t₁`). -/
theorem R2_mul_t1_pos (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    0 < R2 α t₁ t₂ n * t₁ := by
  rw [mul_comm]
  exact auxR_mul_pos α (tVec2_mem_validParam t₁ ht₂) n (i := 0) ht₁

/-- Strict positivity of `R2Star α t₁ t₂ n` for `0 < t₂`. -/
theorem R2Star_pos (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) : 0 < R2Star α t₁ t₂ n :=
  auxR_pos_of_pos α (tVec2_mem_validParam t₁ ht₂) n (i := 1) ht₂

/-- Nonvanishing of `R2Star α t₁ t₂ n` for `0 < t₂`. -/
theorem R2Star_ne_zero (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) : R2Star α t₁ t₂ n ≠ 0 :=
  (R2Star_pos α t₁ ht₂ n).ne'

/-- Joint `C^∞` smoothness of `h2` on `ValidParam 2`. -/
theorem contDiffOn_h2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ h2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [h2_def, tVec2_eta] using contDiffOn_normSq 2 (by decide) α n

/-- Joint `C^∞` smoothness of `Real.log ∘ h2` on `ValidParam 2`. -/
theorem contDiffOn_log_h2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ Real.log (h2 α (s 0) (s 1) n))
      (ValidParam 2 (by decide)) := by
  simpa only [h2_def, tVec2_eta] using contDiffOn_log_normSq 2 (by decide) α n

/-- Joint `C^∞` smoothness of `D2` on `ValidParam 2`. -/
theorem contDiffOn_D2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ D2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [D2_def, tVec2_eta] using contDiffOn_hankelDet 2 (by decide) α n

/-- Joint `C^∞` smoothness of `Real.log ∘ D2` on `ValidParam 2`. -/
theorem contDiffOn_log_D2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ Real.log (D2 α (s 0) (s 1) n))
      (ValidParam 2 (by decide)) := by
  simpa only [D2_def, tVec2_eta] using contDiffOn_log_hankelDet 2 (by decide) α n

/-- Joint `C^∞` smoothness of `alpha2` on `ValidParam 2`. -/
theorem contDiffOn_alpha2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ alpha2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [alpha2_def, tVec2_eta] using contDiffOn_recAlpha 2 (by decide) α n

/-- Joint `C^∞` smoothness of `beta2` on `ValidParam 2`. -/
theorem contDiffOn_beta2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ beta2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [beta2_def, tVec2_eta] using contDiffOn_recBeta 2 (by decide) α n

/-- Joint `C^∞` smoothness of `Real.log ∘ beta2` on `ValidParam 2` for `1 ≤ n`. -/
theorem contDiffOn_log_beta2 (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ Real.log (beta2 α (s 0) (s 1) n))
      (ValidParam 2 (by decide)) := by
  simpa only [beta2_def, tVec2_eta] using contDiffOn_log_recBeta 2 (by decide) α hn

/-- Joint `C^∞` smoothness of `p2` on `ValidParam 2`. -/
theorem contDiffOn_p2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ p2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [p2_def, tVec2_eta] using contDiffOn_subleadingP 2 (by decide) α n

/-- Joint `C^∞` smoothness of `R2` on `ValidParam 2`. -/
theorem contDiffOn_R2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ R2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [R2_def, tVec2_eta] using contDiffOn_auxR 2 (by decide) α n 0

/-- Joint `C^∞` smoothness of `R2Star` on `ValidParam 2`. -/
theorem contDiffOn_R2Star (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ R2Star α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [R2Star_def, tVec2_eta] using contDiffOn_auxR 2 (by decide) α n 1

/-- Joint `C^∞` smoothness of `r2` on `ValidParam 2`. -/
theorem contDiffOn_r2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ r2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [r2_def, tVec2_eta] using contDiffOn_auxr 2 (by decide) α n 0

/-- Joint `C^∞` smoothness of `r2Star` on `ValidParam 2`. -/
theorem contDiffOn_r2Star (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ r2Star α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [r2Star_def, tVec2_eta] using contDiffOn_auxr 2 (by decide) α n 1

/-! ### Lemma 2.1: Integral formulas and Laurent expansions of `A_n` and `B_n` -/

/-- Integral representation of `R_n(t₁, t₂)` (`\eqref{defR}`). -/
theorem R2_eq_integral (α t₁ t₂ : ℝ) (n : ℕ) :
    R2 α t₁ t₂ n =
      (t₁ / h2 α t₁ t₂ n) *
        ∫ y in Set.Ioi 0, ((P2 α t₁ t₂ n).eval y) ^ 2 * w2 α t₁ t₂ y / y := by
  simp [R2_def, auxR_def, h2_def, P2_def, w2_def]

/-- Integral representation of `R_n^*(t₁, t₂)` (`\eqref{defR*}`). -/
theorem R2Star_eq_integral (α t₁ t₂ : ℝ) (n : ℕ) :
    R2Star α t₁ t₂ n =
      (2 * t₂ / h2 α t₁ t₂ n) *
        ∫ y in Set.Ioi 0, ((P2 α t₁ t₂ n).eval y) ^ 2 * w2 α t₁ t₂ y / y ^ 2 := by
  simp only [R2Star_def, auxR_def, h2_def, P2_def, w2_def, Fin.val_one, Nat.cast_one,
    one_add_one_eq_two, tVec2_one]

/-- Integral representation of `r_n(t₁, t₂)` (`\eqref{defr}`) for `1 ≤ n`. -/
theorem r2_eq_integral (α t₁ t₂ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    r2 α t₁ t₂ n =
      (t₁ / h2 α t₁ t₂ (n - 1)) *
        ∫ y in Set.Ioi 0, (P2 α t₁ t₂ n).eval y * (P2 α t₁ t₂ (n - 1)).eval y *
          w2 α t₁ t₂ y / y := by
  simp [r2_def, auxr_def, Nat.one_le_iff_ne_zero.mp hn, h2_def, P2_def, w2_def]

/-- Integral representation of `r_n^*(t₁, t₂)` (`\eqref{defr*}`) for `1 ≤ n`. -/
theorem r2Star_eq_integral (α t₁ t₂ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    r2Star α t₁ t₂ n =
      (2 * t₂ / h2 α t₁ t₂ (n - 1)) *
        ∫ y in Set.Ioi 0, (P2 α t₁ t₂ n).eval y * (P2 α t₁ t₂ (n - 1)).eval y *
          w2 α t₁ t₂ y / y ^ 2 := by
  simp only [r2Star_def, auxr_def, ite_eq_right (Nat.one_le_iff_ne_zero.mp hn), h2_def, P2_def,
    w2_def, Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec2_one]

private lemma laurentCoeffR2_zero (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    laurentCoeffR 2 α (tVec2 t₁ t₂) n 0 = R2 α t₁ t₂ n + R2Star α t₁ t₂ n := by
  rw [laurentCoeffR_zero α (tVec2_ne_zero ht₁ ht₂) n, Fin.sum_univ_two]; rfl

private lemma laurentCoeffR2_one (α t₁ t₂ : ℝ) (n : ℕ) :
    laurentCoeffR 2 α (tVec2 t₁ t₂) n 1 = tau2 t₁ t₂ * R2 α t₁ t₂ n := by
  simpa [tau2_def, R2_def] using laurentCoeffR_last (m := 2) (by decide) α (tVec2 t₁ t₂) n

private lemma laurentCoeffr2_zero (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    laurentCoeffr 2 α (tVec2 t₁ t₂) n 0 = r2 α t₁ t₂ n + r2Star α t₁ t₂ n := by
  rw [laurentCoeffr_zero α (tVec2_ne_zero ht₁ ht₂) n, Fin.sum_univ_two]; rfl

private lemma laurentCoeffr2_one (α t₁ t₂ : ℝ) (n : ℕ) :
    laurentCoeffr 2 α (tVec2 t₁ t₂) n 1 = tau2 t₁ t₂ * r2 α t₁ t₂ n := by
  simpa [tau2_def, r2_def] using laurentCoeffr_last (m := 2) (by decide) α (tVec2 t₁ t₂) n

/-- **Lemma 2.1** (`\eqref{An-2}`): explicit Laurent expansion of `A_n(z)` for `m = 2`. -/
theorem A2_eq (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    A2 α t₁ t₂ n z =
      1 / z + (R2 α t₁ t₂ n + R2Star α t₁ t₂ n) / z ^ 2 +
        tau2 t₁ t₂ * R2 α t₁ t₂ n / z ^ 3 := by
  rw [A2_def, paperA_laurent_generalM α (tVec2_mem_validParam t₁ ht₂) (tVec2_ne_zero ht₁ ht₂) n hz,
    Finset.sum_range_succ, Finset.sum_range_one, laurentCoeffR2_zero α ht₁ ht₂ n,
    laurentCoeffR2_one α t₁ t₂ n]
  ring

/-- **Lemma 2.1** (`\eqref{Bn-2}`): explicit Laurent expansion of `B_n(z)` for `m = 2`. -/
theorem B2_eq (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    B2 α t₁ t₂ n z =
      -(n : ℝ) / z + (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) / z ^ 2 +
        tau2 t₁ t₂ * r2 α t₁ t₂ n / z ^ 3 := by
  rw [B2_def, paperB_laurent_generalM α (tVec2_mem_validParam t₁ ht₂) (tVec2_ne_zero ht₁ ht₂) n hz,
    Finset.sum_range_succ, Finset.sum_range_one, laurentCoeffr2_zero α ht₁ ht₂ n,
    laurentCoeffr2_one α t₁ t₂ n]
  ring

/-! ### Intermediate `(S_1)` and `(S_2')` compatibility equations -/

/-- **Lemma 2.2 (part 1)** / `(S_1)` at `z^{-1}` (`\eqref{S1eq1}`, `\eqref{alphanRn}`):
`α_n = 2 n + 1 + α + R_n + R_n^*`. -/
theorem alpha2_eq (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    alpha2 α t₁ t₂ n = 2 * (n : ℝ) + 1 + α + R2 α t₁ t₂ n + R2Star α t₁ t₂ n := by
  have h := recAlpha_eq_generalM α (tVec2_mem_validParam t₁ ht₂) n
  rw [Fin.sum_univ_two] at h
  change alpha2 α t₁ t₂ n = 2 * (n : ℝ) + 1 + α + (R2 α t₁ t₂ n + R2Star α t₁ t₂ n) at h
  linarith

/-- `(S_1)` at `z^{-3}` after dividing by `τ` (`\eqref{S1eq4}`):
`r_{n+1} + r_n = t₁ - α_n R_n`. -/
theorem s1_eq4_twoTime (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    r2 α t₁ t₂ (n + 1) + r2 α t₁ t₂ n = t₁ - alpha2 α t₁ t₂ n * R2 α t₁ t₂ n := by
  have h := s1_coeff_top_generalM α (tVec2_mem_validParam t₁ ht₂) n
  change r2 α t₁ t₂ (n + 1) + r2 α t₁ t₂ n + alpha2 α t₁ t₂ n * R2 α t₁ t₂ n - t₁ = 0 at h
  linarith

/-- `(S_1)` step identity for `r_n^*` (`\eqref{S1eq5}`):
`r_{n+1}^* + r_n^* = τ R_n - α_n R_n^*`. -/
theorem s1_eq5_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    r2Star α t₁ t₂ (n + 1) + r2Star α t₁ t₂ n =
      tau2 t₁ t₂ * R2 α t₁ t₂ n - alpha2 α t₁ t₂ n * R2Star α t₁ t₂ n := by
  have h := s1_step_generalM α (tVec2_mem_validParam t₁ ht₂) (tVec2_ne_zero ht₁ ht₂) n 1 le_rfl
  simp only [Fin.val_one, Nat.cast_one, Nat.sub_self, one_mul, one_add_one_eq_two] at h
  change r2Star α t₁ t₂ (n + 1) + r2Star α t₁ t₂ n + alpha2 α t₁ t₂ n * R2Star α t₁ t₂ n -
      2 * t₂ * R2 α t₁ t₂ n / t₁ = 0 at h
  rw [tau2_def]
  linarith [show 2 * t₂ * R2 α t₁ t₂ n / t₁ = 2 * t₂ / t₁ * R2 α t₁ t₂ n by ring]

/-- `(S_1)` at `z^{-2}` (`\eqref{S1eq2}`):
`r_{n+1} + r_n + r_{n+1}^* + r_n^* = τ R_n - α_n (R_n + R_n^*) + t₁`. -/
theorem s1_eq2_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    r2 α t₁ t₂ (n + 1) + r2 α t₁ t₂ n + r2Star α t₁ t₂ (n + 1) + r2Star α t₁ t₂ n =
      tau2 t₁ t₂ * R2 α t₁ t₂ n - alpha2 α t₁ t₂ n * (R2 α t₁ t₂ n + R2Star α t₁ t₂ n) + t₁ := by
  linarith [s1_eq4_twoTime α t₁ ht₂ n, s1_eq5_twoTime α ht₁ ht₂ n]

/-- `(S_2')` at `z^{-2}` (`\eqref{S2'eq1}`):
`β_n = n (n + α) + r_n + r_n^* + ∑_{j < n} R_j + ∑_{j < n} R_j^*`. -/
theorem s2prime_eq1_twoTime (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n =
      (n : ℝ) * ((n : ℝ) + α) + r2 α t₁ t₂ n + r2Star α t₁ t₂ n +
        (∑ j ∈ Finset.range n, R2 α t₁ t₂ j) + ∑ j ∈ Finset.range n, R2Star α t₁ t₂ j := by
  have h := recBeta_eq_sum_generalM α (tVec2_mem_validParam t₁ ht₂) n
  rw [Fin.sum_univ_two] at h
  change beta2 α t₁ t₂ n =
      (n : ℝ) * ((n : ℝ) + α) +
        (((∑ j ∈ Finset.range n, R2 α t₁ t₂ j) + r2 α t₁ t₂ n) +
          ((∑ j ∈ Finset.range n, R2Star α t₁ t₂ j) + r2Star α t₁ t₂ n)) at h
  linarith

/-- `(S_2')` at `z^{-3}` (Section 2, line 243). -/
theorem s2prime_eq2_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n *
        (R2 α t₁ t₂ (n - 1) + R2 α t₁ t₂ n + R2Star α t₁ t₂ (n - 1) + R2Star α t₁ t₂ n) =
      -(2 * (n : ℝ) + α) * (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) + tau2 t₁ t₂ * r2 α t₁ t₂ n +
        (n : ℝ) * t₁ + tau2 t₁ t₂ * ∑ j ∈ Finset.range n, R2 α t₁ t₂ j := by
  have h := s2prime_z3_generalM α (tVec2_mem_validParam t₁ ht₂) (tVec2_ne_zero ht₁ ht₂) n
  simp_rw [laurentCoeffR2_one, laurentCoeffr2_one, ← Finset.mul_sum, Fin.sum_univ_two] at h
  change (tau2 t₁ t₂ * ∑ j ∈ Finset.range n, R2 α t₁ t₂ j) + tau2 t₁ t₂ * r2 α t₁ t₂ n -
      (2 * (n : ℝ) + α) * (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) + (n : ℝ) * t₁ =
      beta2 α t₁ t₂ n *
        ((R2 α t₁ t₂ (n - 1) + R2 α t₁ t₂ n) + (R2Star α t₁ t₂ (n - 1) + R2Star α t₁ t₂ n)) at h
  linarith

/-- `(S_2')` at `z^{-4}` (`\eqref{S2'eq3}`). -/
theorem s2prime_eq3_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n *
        (tau2 t₁ t₂ * (R2 α t₁ t₂ n + R2 α t₁ t₂ (n - 1)) +
          (R2 α t₁ t₂ n + R2Star α t₁ t₂ n) * (R2 α t₁ t₂ (n - 1) + R2Star α t₁ t₂ (n - 1))) =
      (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) ^ 2 - t₁ * (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) -
        (2 * (n : ℝ) + α) * tau2 t₁ t₂ * r2 α t₁ t₂ n + 2 * (n : ℝ) * t₂ := by
  have h := s2prime_m2_generalM α (tVec2_mem_validParam t₁ ht₂) (tVec2_ne_zero ht₁ ht₂) n
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.reduceSub,
    dite_eq_left (by decide : 0 < 2), Nat.cast_one, one_mul, Nat.cast_ofNat,
    laurentCoeffr2_zero α ht₁ ht₂, laurentCoeffR2_zero α ht₁ ht₂] at h
  change (-t₁ + (r2 α t₁ t₂ n + r2Star α t₁ t₂ n)) * (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) -
      (2 * (n : ℝ) + α) * (tau2 t₁ t₂ * r2 α t₁ t₂ n) + (n : ℝ) * (2 * t₂) =
      beta2 α t₁ t₂ n *
        ((R2 α t₁ t₂ n + R2Star α t₁ t₂ n) * (R2 α t₁ t₂ (n - 1) + R2Star α t₁ t₂ (n - 1)) +
          tau2 t₁ t₂ * (R2 α t₁ t₂ (n - 1) + R2 α t₁ t₂ n)) at h
  linarith

/-- `(S_2')` at `z^{-6}` divided by `τ^2` (`\eqref{S2'eq6}`):
`β_n R_n R_{n-1} = r_n (r_n - t₁)` (holds for all `n : ℕ`, and in particular for `1 ≤ n`). -/
theorem s2prime_eq6_twoTime (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n * R2 α t₁ t₂ n * R2 α t₁ t₂ (n - 1) =
      r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) :=
  (s2prime_top_generalM α (tVec2_mem_validParam t₁ ht₂) n).symm

/-- `(S_2')` cross-term identity (`\eqref{S2'eq7}`):
`β_n (R_{n-1} R_n^* + R_n R_{n-1}^*) = r_n^* (2 r_n - t₁)` (holds for all `n : ℕ`, and in
particular for `1 ≤ n`). -/
theorem s2prime_eq7_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n *
        (R2 α t₁ t₂ (n - 1) * R2Star α t₁ t₂ n + R2 α t₁ t₂ n * R2Star α t₁ t₂ (n - 1)) =
      r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) := by
  have h5 := s2prime_high_generalM α (tVec2_mem_validParam t₁ ht₂) (tVec2_ne_zero ht₁ ht₂) n
    (ℓ := 5) le_rfl le_rfl
  have hIcc : Finset.Icc (5 - (2 + 1)) (2 + 1) = ({2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h5
  simp only [Nat.reduceSub, dite_eq_left (by decide : 0 < 2), dite_eq_left (by decide : 1 < 2),
    Nat.cast_one, one_mul, Nat.cast_ofNat, laurentCoeffr2_zero α ht₁ ht₂, laurentCoeffr2_one,
    laurentCoeffR2_zero α ht₁ ht₂, laurentCoeffR2_one] at h5
  have h2t2 : 2 * t₂ = tau2 t₁ t₂ * t₁ := by rw [tau2_def]; field_simp [ht₁]
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  have hmul : tau2 t₁ t₂ *
      (beta2 α t₁ t₂ n *
        (R2 α t₁ t₂ (n - 1) * R2Star α t₁ t₂ n + R2 α t₁ t₂ n * R2Star α t₁ t₂ (n - 1))) =
      tau2 t₁ t₂ * (r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁)) := by
    change (-t₁ + (r2 α t₁ t₂ n + r2Star α t₁ t₂ n)) * (tau2 t₁ t₂ * r2 α t₁ t₂ n) +
        (-(2 * t₂) + tau2 t₁ t₂ * r2 α t₁ t₂ n) * (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) =
        beta2 α t₁ t₂ n *
          ((R2 α t₁ t₂ n + R2Star α t₁ t₂ n) * (tau2 t₁ t₂ * R2 α t₁ t₂ (n - 1)) +
            tau2 t₁ t₂ * R2 α t₁ t₂ n * (R2 α t₁ t₂ (n - 1) + R2Star α t₁ t₂ (n - 1))) at h5
    linear_combination -h5 - 2 * tau2 t₁ t₂ * h6 - (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) * h2t2
  exact mul_left_cancel₀ (tau2_ne_zero ht₁ ht₂) hmul

/-- Reduced `(S_2')` identity at `z^{-4}` (`\eqref{S2'eq8}`):
`β_n (τ (R_n + R_{n-1}) + R_n^* R_{n-1}^*) = (r_n^*)^2 - (2 n + α) τ r_n + 2 n t₂` (holds for all
`n : ℕ`, and in particular for `1 ≤ n`). -/
theorem s2prime_eq8_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n *
        (tau2 t₁ t₂ * (R2 α t₁ t₂ n + R2 α t₁ t₂ (n - 1)) +
          R2Star α t₁ t₂ n * R2Star α t₁ t₂ (n - 1)) =
      (r2Star α t₁ t₂ n) ^ 2 - (2 * (n : ℝ) + α) * tau2 t₁ t₂ * r2 α t₁ t₂ n +
        2 * (n : ℝ) * t₂ := by
  linear_combination s2prime_eq3_twoTime α ht₁ ht₂ n - s2prime_eq6_twoTime α t₁ ht₂ n -
    s2prime_eq7_twoTime α ht₁ ht₂ n

/-- Elimination of `R_{n-1}` from `\eqref{S2'eq6}` and `\eqref{S2'eq7}` (`\eqref{betanRn-1*}`):
`β_n R_{n-1}^* = r_n^* (2 r_n - t₁) / R_n + r_n (t₁ - r_n) (R_n^* / R_n^2)` (holds for all `n : ℕ`,
and in particular for `1 ≤ n`). -/
theorem beta2_mul_R2Star_pred (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n * R2Star α t₁ t₂ (n - 1) =
      r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n +
        r2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) * (R2Star α t₁ t₂ n / R2 α t₁ t₂ n ^ 2) := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  have h7 := s2prime_eq7_twoTime α ht₁ ht₂ n
  field_simp [hR]
  linear_combination R2 α t₁ t₂ n * h7 - R2Star α t₁ t₂ n * h6

/-! ### Lemma 2.2: Explicit formula for `β_n` in terms of `R_n, R_n^*, r_n, r_n^*` -/

/-- **Lemma 2.2 (part 2)** (`\eqref{betanRnrn}`): explicit expression for `β_n` in terms of the
four auxiliary quantities at index `n`, valid for all `n : ℕ` (including `n = 0`). -/
theorem beta2_eq (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n =
      1 / (tau2 t₁ t₂ * R2 α t₁ t₂ n) *
          (r2Star α t₁ t₂ n - r2 α t₁ t₂ n * (R2Star α t₁ t₂ n / R2 α t₁ t₂ n)) *
          (r2Star α t₁ t₂ n + (t₁ - r2 α t₁ t₂ n) * (R2Star α t₁ t₂ n / R2 α t₁ t₂ n)) +
        r2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) / R2 α t₁ t₂ n ^ 2 +
        ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r2 α t₁ t₂ n) / R2 α t₁ t₂ n := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have hτ : tau2 t₁ t₂ ≠ 0 := tau2_ne_zero ht₁ ht₂
  have h2t2 : 2 * t₂ = tau2 t₁ t₂ * t₁ := by rw [tau2_def]; field_simp [ht₁]
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  have h7 := s2prime_eq7_twoTime α ht₁ ht₂ n
  have h8 := s2prime_eq8_twoTime α ht₁ ht₂ n
  field_simp [hR, hτ]
  linear_combination R2 α t₁ t₂ n ^ 2 * h8 -
    (tau2 t₁ t₂ * R2 α t₁ t₂ n - R2Star α t₁ t₂ n ^ 2) * h6 -
    R2 α t₁ t₂ n * R2Star α t₁ t₂ n * h7 + (n : ℝ) * R2 α t₁ t₂ n ^ 2 * h2t2

/-! ### Proposition 2.3: First-order difference system and initial conditions -/

/-- **Proposition 2.3 (eq. 1)** (`\eqref{Rnrndiffeq1}`): first-order difference equation for `r_n`
for all `n : ℕ`. -/
theorem diffEq_r2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    r2 α t₁ t₂ (n + 1) =
      -r2 α t₁ t₂ n + t₁ -
        (2 * (n : ℝ) + 1 + α + R2 α t₁ t₂ n + R2Star α t₁ t₂ n) * R2 α t₁ t₂ n := by
  have hα := alpha2_eq α t₁ ht₂ n
  have h4 := s1_eq4_twoTime α t₁ ht₂ n
  rw [hα] at h4
  linarith

/-- **Proposition 2.3 (eq. 2)** (`\eqref{Rnrndiffeq2}`): first-order difference equation for `r_n^*`
for all `n : ℕ`. -/
theorem diffEq_r2Star (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    r2Star α t₁ t₂ (n + 1) =
      -r2Star α t₁ t₂ n + tau2 t₁ t₂ * R2 α t₁ t₂ n -
        (2 * (n : ℝ) + 1 + α + R2 α t₁ t₂ n + R2Star α t₁ t₂ n) * R2Star α t₁ t₂ n := by
  have hα := alpha2_eq α t₁ ht₂ n
  have h5 := s1_eq5_twoTime α ht₁ ht₂ n
  rw [hα] at h5
  linarith

/-- **Proposition 2.3 (eq. 4)** (`\eqref{Rnrndiffeq4}`): algebraic difference equation determining
`R_n^*` from `R_n, R_{n-1}, R_{n-1}^*, r_n, r_n^*` (holds for all `n : ℕ`, and in particular for
`1 ≤ n`). -/
theorem diffEq_R2Star (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * R2 α t₁ t₂ (n - 1) * R2Star α t₁ t₂ n =
      (r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) * R2 α t₁ t₂ (n - 1) +
        r2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) * R2Star α t₁ t₂ (n - 1)) * R2 α t₁ t₂ n := by
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  have h7 := s2prime_eq7_twoTime α ht₁ ht₂ n
  linear_combination
    R2 α t₁ t₂ n * R2 α t₁ t₂ (n - 1) * h7 -
    (R2 α t₁ t₂ (n - 1) * R2Star α t₁ t₂ n + R2 α t₁ t₂ n * R2Star α t₁ t₂ (n - 1)) * h6

/-- **Proposition 2.3 (eq. 3)** (`\eqref{Rnrndiffeq3}`): algebraic difference equation determining
`R_n` from `R_{n-1}, R_{n-1}^*, r_n, r_n^*` (holds for all `n : ℕ`, and in particular for
`1 ≤ n`). -/
theorem diffEq_R2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    R2 α t₁ t₂ n *
        (((r2Star α t₁ t₂ n ^ 2 / tau2 t₁ t₂ - (2 * (n : ℝ) + α) * r2 α t₁ t₂ n + (n : ℝ) * t₁) *
            R2 α t₁ t₂ (n - 1) ^ 2 +
          r2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) * R2 α t₁ t₂ (n - 1)) +
        (r2Star α t₁ t₂ n * (t₁ - 2 * r2 α t₁ t₂ n) * R2 α t₁ t₂ (n - 1) +
          r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * R2Star α t₁ t₂ (n - 1)) *
          (R2Star α t₁ t₂ (n - 1) / tau2 t₁ t₂)) =
      r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * R2 α t₁ t₂ (n - 1) ^ 2 := by
  have hτ : tau2 t₁ t₂ ≠ 0 := tau2_ne_zero ht₁ ht₂
  have h2t2 : 2 * t₂ = tau2 t₁ t₂ * t₁ := by rw [tau2_def]; field_simp [ht₁]
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  have h8 := s2prime_eq8_twoTime α ht₁ ht₂ n
  have h4 := diffEq_R2Star α ht₁ ht₂ n
  field_simp [hτ]
  linear_combination
    -R2 α t₁ t₂ n * R2 α t₁ t₂ (n - 1) ^ 2 * h8 +
    R2 α t₁ t₂ (n - 1) *
      (tau2 t₁ t₂ * (R2 α t₁ t₂ n + R2 α t₁ t₂ (n - 1)) +
        R2Star α t₁ t₂ n * R2Star α t₁ t₂ (n - 1)) * h6 +
    R2Star α t₁ t₂ (n - 1) * h4 - (n : ℝ) * R2 α t₁ t₂ n * R2 α t₁ t₂ (n - 1) ^ 2 * h2t2

/-- Initial condition for `R_0(t₁, t₂)` (Proposition 2.3, line 304). -/
theorem R2_zero_eq (α t₁ t₂ : ℝ) :
    R2 α t₁ t₂ 0 =
      t₁ * ((∫ y in Set.Ioi 0, y ^ (α - 1) * Real.exp (-y - t₁ / y - t₂ / y ^ 2)) /
        ∫ y in Set.Ioi 0, y ^ α * Real.exp (-y - t₁ / y - t₂ / y ^ 2)) := by
  rw [R2_eq_integral, h2_def, normSq_def]
  have hnum : ∫ y in Set.Ioi 0, ((P2 α t₁ t₂ 0).eval y) ^ 2 * w2 α t₁ t₂ y / y =
      ∫ y in Set.Ioi 0, y ^ (α - 1) * Real.exp (-y - t₁ / y - t₂ / y ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [P2_zero, Polynomial.eval_one, one_pow, one_mul, w2_of_pos α t₁ t₂ hy,
      Real.rpow_sub hy, Real.rpow_one]
    ring
  have hden : ∫ y in Set.Ioi 0, ((monicPoly 2 α (tVec2 t₁ t₂) 0).eval y) ^ 2 *
        perturbedWeight 2 α (tVec2 t₁ t₂) y =
      ∫ y in Set.Ioi 0, y ^ α * Real.exp (-y - t₁ / y - t₂ / y ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [monicPoly_zero, Polynomial.eval_one, one_pow, one_mul, ← w2_def, w2_of_pos α t₁ t₂ hy]
  rw [hnum, hden]
  ring

/-- Initial condition for `R_0^*(t₁, t₂)` (Proposition 2.3, line 305). -/
theorem R2Star_zero_eq (α t₁ t₂ : ℝ) :
    R2Star α t₁ t₂ 0 =
      2 * t₂ * ((∫ y in Set.Ioi 0, y ^ (α - 2) * Real.exp (-y - t₁ / y - t₂ / y ^ 2)) /
        ∫ y in Set.Ioi 0, y ^ α * Real.exp (-y - t₁ / y - t₂ / y ^ 2)) := by
  rw [R2Star_eq_integral, h2_def, normSq_def]
  have hnum : ∫ y in Set.Ioi 0, ((P2 α t₁ t₂ 0).eval y) ^ 2 * w2 α t₁ t₂ y / y ^ 2 =
      ∫ y in Set.Ioi 0, y ^ (α - 2) * Real.exp (-y - t₁ / y - t₂ / y ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [P2_zero, Polynomial.eval_one, one_pow, one_mul, w2_of_pos α t₁ t₂ hy,
      Real.rpow_sub hy, Real.rpow_two]
    ring
  have hden : ∫ y in Set.Ioi 0, ((monicPoly 2 α (tVec2 t₁ t₂) 0).eval y) ^ 2 *
        perturbedWeight 2 α (tVec2 t₁ t₂) y =
      ∫ y in Set.Ioi 0, y ^ α * Real.exp (-y - t₁ / y - t₂ / y ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [monicPoly_zero, Polynomial.eval_one, one_pow, one_mul, ← w2_def, w2_of_pos α t₁ t₂ hy]
  rw [hnum, hden]
  ring

/-! ### Remark 1 and Lemma 2.4 -/

/-- **Remark 1** (line 324): exact integral representation of `R_n^* / τ`. -/
theorem R2Star_div_tau2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    R2Star α t₁ t₂ n / tau2 t₁ t₂ =
      (t₁ / h2 α t₁ t₂ n) *
        ∫ y in Set.Ioi 0, ((P2 α t₁ t₂ n).eval y) ^ 2 * w2 α t₁ t₂ y / y ^ 2 := by
  rw [div_eq_iff (tau2_ne_zero ht₁ ht₂), R2Star_eq_integral, tau2_def]
  field_simp [ht₁]

/-- **Remark 1** (line 324): exact integral representation of `r_n^* / τ` for `1 ≤ n`. -/
theorem r2Star_div_tau2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ}
    (hn : 1 ≤ n) :
    r2Star α t₁ t₂ n / tau2 t₁ t₂ =
      (t₁ / h2 α t₁ t₂ (n - 1)) *
        ∫ y in Set.Ioi 0, (P2 α t₁ t₂ n).eval y * (P2 α t₁ t₂ (n - 1)).eval y *
          w2 α t₁ t₂ y / y ^ 2 := by
  rw [div_eq_iff (tau2_ne_zero ht₁ ht₂), r2Star_eq_integral α t₁ t₂ hn, tau2_def]
  field_simp [ht₁]

/-- **Remark 1** (lines 326–329): as `t₂ → 0⁺` (`τ → 0`), when `R_n → R₀`, `R_n^* → 0`,
and `α_n → α₀`, equation `\eqref{alphanRn}` reduces to `(2.9)` of Chen--Its (2010):
`α₀ = 2 n + 1 + α + R₀`. -/
theorem alpha2_tendsto_zero (α t₁ : ℝ) (n : ℕ) {α₀ R₀ : ℝ}
    (hα : Tendsto (fun t₂ ↦ alpha2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 α₀))
    (hR : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀))
    (hRStar : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0)) :
    α₀ = 2 * (n : ℝ) + 1 + α + R₀ := by
  have hrhs : Tendsto
      (fun t₂ ↦ 2 * (n : ℝ) + 1 + α + R2 α t₁ t₂ n + R2Star α t₁ t₂ n)
      (𝓝[>] 0) (𝓝 (2 * (n : ℝ) + 1 + α + R₀)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hR).add hRStar
  have heq : Tendsto (fun t₂ ↦ alpha2 α t₁ t₂ n)
      (𝓝[>] 0) (𝓝 (2 * (n : ℝ) + 1 + α + R₀)) :=
    hrhs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
      exact (alpha2_eq α t₁ ht₂ n).symm)
  exact tendsto_nhds_unique hα heq

/-- **Remark 1** (lines 326–329): as `t₂ → 0⁺` (`τ → 0`), when `R_n → R₀ ≠ 0`, `r_n → r₀`,
`R_n^* → 0`, `r_n^* → 0`, `β_n → β₀`, and `R_n^* / τ`, `r_n^* / τ` converge, `\eqref{betanRnrn}`
reduces to `(2.14)` of Chen--Its (2010):
`β₀ = r₀ (t₁ - r₀) / R₀^2 + (n t₁ - (2 n + α) r₀) / R₀`. -/
theorem beta2_tendsto_zero (α : ℝ) {t₁ : ℝ} (ht₁ : t₁ ≠ 0) (n : ℕ)
    {β₀ R₀ r₀ cR cr : ℝ} (hR₀ : R₀ ≠ 0)
    (hβ : Tendsto (fun t₂ ↦ beta2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 β₀))
    (hR : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀))
    (hr : Tendsto (fun t₂ ↦ r2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 r₀))
    (hRStar : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0))
    (hrStar : Tendsto (fun t₂ ↦ r2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0))
    (hcR : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n / tau2 t₁ t₂) (𝓝[>] 0) (𝓝 cR))
    (hcr : Tendsto (fun t₂ ↦ r2Star α t₁ t₂ n / tau2 t₁ t₂) (𝓝[>] 0) (𝓝 cr)) :
    β₀ = r₀ * (t₁ - r₀) / R₀ ^ 2 +
      ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) / R₀ := by
  have ht1 : Tendsto (fun t₂ ↦ (1 / R2 α t₁ t₂ n) *
        (r2Star α t₁ t₂ n / tau2 t₁ t₂ -
          r2 α t₁ t₂ n * (R2Star α t₁ t₂ n / tau2 t₁ t₂) / R2 α t₁ t₂ n) *
        (r2Star α t₁ t₂ n + (t₁ - r2 α t₁ t₂ n) * (R2Star α t₁ t₂ n / R2 α t₁ t₂ n)))
      (𝓝[>] 0) (𝓝 0) := by
    have hfac1 : Tendsto (fun t₂ ↦ (1 / R2 α t₁ t₂ n) *
        (r2Star α t₁ t₂ n / tau2 t₁ t₂ -
          r2 α t₁ t₂ n * (R2Star α t₁ t₂ n / tau2 t₁ t₂) / R2 α t₁ t₂ n))
        (𝓝[>] 0) (𝓝 ((1 / R₀) * (cr - r₀ * cR / R₀))) :=
      (tendsto_const_nhds.div hR hR₀).mul (hcr.sub ((hr.mul hcR).div hR hR₀))
    have hdiv : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n / R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 0) := by
      have hd := hRStar.div hR hR₀
      rw [zero_div] at hd
      exact hd
    have hfac2 : Tendsto
        (fun t₂ ↦ r2Star α t₁ t₂ n +
          (t₁ - r2 α t₁ t₂ n) * (R2Star α t₁ t₂ n / R2 α t₁ t₂ n))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hrStar.add ((tendsto_const_nhds.sub hr).mul hdiv)
    simpa only [mul_zero] using hfac1.mul hfac2
  have ht2 : Tendsto
      (fun t₂ ↦ r2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) / R2 α t₁ t₂ n ^ 2)
      (𝓝[>] 0) (𝓝 (r₀ * (t₁ - r₀) / R₀ ^ 2)) :=
    (hr.mul (tendsto_const_nhds.sub hr)).div (hR.pow 2) (pow_ne_zero 2 hR₀)
  have ht3 : Tendsto
      (fun t₂ ↦ ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r2 α t₁ t₂ n) / R2 α t₁ t₂ n)
      (𝓝[>] 0) (𝓝 (((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) / R₀)) :=
    (tendsto_const_nhds.sub (hr.const_mul _)).div hR hR₀
  have htot := (ht1.add ht2).add ht3
  rw [zero_add] at htot
  have hβ' : Tendsto (fun t₂ ↦ beta2 α t₁ t₂ n) (𝓝[>] 0)
      (𝓝 (r₀ * (t₁ - r₀) / R₀ ^ 2 + ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) / R₀)) :=
    htot.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
      have heq := beta2_eq α ht₁ ht₂ n
      rw [heq]
      ring)
  exact tendsto_nhds_unique hβ hβ'

/-- **Remark 1** (lines 327–329): as `t₂ → 0⁺`, `\eqref{Rnrndiffeq1}` reduces to `(2.16)` of
Chen--Its (2010): `r_next = -r₀ + t₁ - (2 n + 1 + α + R₀) R₀`. -/
theorem diffEq_r2_tendsto_zero (α t₁ : ℝ) (n : ℕ) {R₀ r₀ r_next : ℝ}
    (hR : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀))
    (hRStar : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto (fun t₂ ↦ r2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 r₀))
    (hr_next : Tendsto (fun t₂ ↦ r2 α t₁ t₂ (n + 1)) (𝓝[>] 0) (𝓝 r_next)) :
    r_next = -r₀ + t₁ - (2 * (n : ℝ) + 1 + α + R₀) * R₀ := by
  have hrhs : Tendsto
      (fun t₂ ↦ -r2 α t₁ t₂ n + t₁ -
        (2 * (n : ℝ) + 1 + α + R2 α t₁ t₂ n + R2Star α t₁ t₂ n) * R2 α t₁ t₂ n)
      (𝓝[>] 0) (𝓝 (-r₀ + t₁ - (2 * (n : ℝ) + 1 + α + R₀) * R₀)) := by
    simpa only [add_zero] using
      (hr.neg.add tendsto_const_nhds).sub (((tendsto_const_nhds.add hR).add hRStar).mul hR)
  have hlim : Tendsto (fun t₂ ↦ r2 α t₁ t₂ (n + 1)) (𝓝[>] 0)
      (𝓝 (-r₀ + t₁ - (2 * (n : ℝ) + 1 + α + R₀) * R₀)) :=
    hrhs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
      exact (diffEq_r2 α t₁ ht₂ n).symm)
  exact tendsto_nhds_unique hr_next hlim

/-- **Remark 1** (lines 327–329): as `t₂ → 0⁺`, when `R_n, R_{n-1}, r_n` converge, `r_n^* → 0`,
`R_{n-1}^* → 0`, and `r_n^* / τ`, `R_{n-1}^* / τ` converge, `\eqref{Rnrndiffeq3}` reduces to
`(2.17)` of Chen--Its (2010):
`R₀ ((n t₁ - (2 n + α) r₀) R_prev^2 + r₀ (t₁ - r₀) R_prev) = r₀ (r₀ - t₁) R_prev^2`. -/
theorem diffEq_R2_tendsto_zero (α : ℝ) {t₁ : ℝ} (ht₁ : t₁ ≠ 0) (n : ℕ)
    {R₀ R_prev r₀ cr cR_prev : ℝ}
    (hR : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀))
    (hR_prev : Tendsto (fun t₂ ↦ R2 α t₁ t₂ (n - 1)) (𝓝[>] 0) (𝓝 R_prev))
    (hr : Tendsto (fun t₂ ↦ r2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 r₀))
    (hRStar_prev : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hrStar : Tendsto (fun t₂ ↦ r2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0))
    (hcr : Tendsto (fun t₂ ↦ r2Star α t₁ t₂ n / tau2 t₁ t₂) (𝓝[>] 0) (𝓝 cr))
    (hcR_prev : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ (n - 1) / tau2 t₁ t₂) (𝓝[>] 0) (𝓝 cR_prev)) :
    R₀ * (((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) * R_prev ^ 2 +
        r₀ * (t₁ - r₀) * R_prev) =
      r₀ * (r₀ - t₁) * R_prev ^ 2 := by
  have hlhs : Tendsto
      (fun t₂ ↦ R2 α t₁ t₂ n *
        (((r2Star α t₁ t₂ n * (r2Star α t₁ t₂ n / tau2 t₁ t₂) -
            (2 * (n : ℝ) + α) * r2 α t₁ t₂ n + (n : ℝ) * t₁) *
            R2 α t₁ t₂ (n - 1) ^ 2 +
          r2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) * R2 α t₁ t₂ (n - 1)) +
        (r2Star α t₁ t₂ n * (t₁ - 2 * r2 α t₁ t₂ n) * R2 α t₁ t₂ (n - 1) +
          r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * R2Star α t₁ t₂ (n - 1)) *
          (R2Star α t₁ t₂ (n - 1) / tau2 t₁ t₂)))
      (𝓝[>] 0)
      (𝓝 (R₀ * (((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) * R_prev ^ 2 +
        r₀ * (t₁ - r₀) * R_prev))) := by
    have hsq1 : Tendsto (fun t₂ ↦ r2Star α t₁ t₂ n * (r2Star α t₁ t₂ n / tau2 t₁ t₂))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hrStar.mul hcr
    have hrem : Tendsto
        (fun t₂ ↦ (r2Star α t₁ t₂ n * (t₁ - 2 * r2 α t₁ t₂ n) * R2 α t₁ t₂ (n - 1) +
            r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * R2Star α t₁ t₂ (n - 1)) *
            (R2Star α t₁ t₂ (n - 1) / tau2 t₁ t₂))
        (𝓝[>] 0) (𝓝 0) := by
      have ha : Tendsto (fun t₂ ↦ r2Star α t₁ t₂ n * (t₁ - 2 * r2 α t₁ t₂ n) *
          R2 α t₁ t₂ (n - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using
          (hrStar.mul (tendsto_const_nhds.sub (hr.const_mul 2))).mul hR_prev
      have hb : Tendsto (fun t₂ ↦ r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) *
          R2Star α t₁ t₂ (n - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (hr.mul (hr.sub tendsto_const_nhds)).mul hRStar_prev
      simpa only [add_zero, zero_mul] using (ha.add hb).mul hcR_prev
    have hc : Tendsto
        (fun t₂ ↦ (r2Star α t₁ t₂ n * (r2Star α t₁ t₂ n / tau2 t₁ t₂) -
            (2 * (n : ℝ) + α) * r2 α t₁ t₂ n + (n : ℝ) * t₁) * R2 α t₁ t₂ (n - 1) ^ 2)
        (𝓝[>] 0) (𝓝 (((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) * R_prev ^ 2)) := by
      have hinner : Tendsto
          (fun t₂ ↦ r2Star α t₁ t₂ n * (r2Star α t₁ t₂ n / tau2 t₁ t₂) -
            (2 * (n : ℝ) + α) * r2 α t₁ t₂ n + (n : ℝ) * t₁)
          (𝓝[>] 0) (𝓝 ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀)) := by
        have ht := (hsq1.sub (hr.const_mul (2 * (n : ℝ) + α))).add
          (tendsto_const_nhds (x := (n : ℝ) * t₁))
        convert ht using 2; ring
      exact hinner.mul (hR_prev.pow 2)
    have hd : Tendsto
        (fun t₂ ↦ r2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) * R2 α t₁ t₂ (n - 1))
        (𝓝[>] 0) (𝓝 (r₀ * (t₁ - r₀) * R_prev)) :=
      (hr.mul (tendsto_const_nhds.sub hr)).mul hR_prev
    simpa only [add_zero] using hR.mul ((hc.add hd).add hrem)
  have hrhs : Tendsto
      (fun t₂ ↦ r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * R2 α t₁ t₂ (n - 1) ^ 2)
      (𝓝[>] 0) (𝓝 (r₀ * (r₀ - t₁) * R_prev ^ 2)) :=
    (hr.mul (hr.sub tendsto_const_nhds)).mul (hR_prev.pow 2)
  have hlhs' : Tendsto
      (fun t₂ ↦ r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * R2 α t₁ t₂ (n - 1) ^ 2)
      (𝓝[>] 0)
      (𝓝 (R₀ * (((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) * R_prev ^ 2 +
        r₀ * (t₁ - r₀) * R_prev))) := by
    refine hlhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
    have h := diffEq_R2 α ht₁ ht₂ n
    have hsq : r2Star α t₁ t₂ n * (r2Star α t₁ t₂ n / tau2 t₁ t₂) =
        r2Star α t₁ t₂ n ^ 2 / tau2 t₁ t₂ := by ring
    rw [hsq]
    exact h
  exact tendsto_nhds_unique hlhs' hrhs

/-- **Lemma 2.4 (part 1)** (`\eqref{betasumR}`):
`p(n, t₁, t₂) = -n (n + α) - ∑_{j < n} R_j - ∑_{j < n} R_j^*`. -/
theorem p2_eq_neg_sum (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    p2 α t₁ t₂ n =
      -(n : ℝ) * ((n : ℝ) + α) - (∑ j ∈ Finset.range n, R2 α t₁ t₂ j) -
        ∑ j ∈ Finset.range n, R2Star α t₁ t₂ j := by
  have h := subleadingP_eq_neg_sum_auxR α (tVec2_mem_validParam t₁ ht₂) n
  simp_rw [Fin.sum_univ_two, Finset.sum_add_distrib] at h
  change p2 α t₁ t₂ n =
      -(n : ℝ) * ((n : ℝ) + α) -
        ((∑ j ∈ Finset.range n, R2 α t₁ t₂ j) + ∑ j ∈ Finset.range n, R2Star α t₁ t₂ j) at h
  linarith

/-- **Lemma 2.4 (part 2)** (`\eqref{betap}`):
`p(n, t₁, t₂) = r_n + r_n^* - β_n`. -/
theorem p2_eq_r_sub_beta2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    p2 α t₁ t₂ n = r2 α t₁ t₂ n + r2Star α t₁ t₂ n - beta2 α t₁ t₂ n := by
  have h := subleadingP_eq_sum_auxr_sub_recBeta α (tVec2_mem_validParam t₁ ht₂) n
  rw [Fin.sum_univ_two] at h
  exact h

end Papers.arxiv_2603_00391

end

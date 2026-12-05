module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damir Shamuratov, "Integral representations
   and asymptotic behaviors of the Multivariate Mittag-Leffler function", arXiv:2607.19103,
   https://arxiv.org/abs/2607.19103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19103.MultivariateResidues

/-!
# Hankel Contour Integral Representations of Two- and Three-Variable Mittag-Leffler Functions

Specializes the multivariate Hankel contour integral representations to the two-variable
Mittag-Leffler function $E_{\alpha, \beta}(x, y; \mu)$ (Section 2, Lemmas 2.1 and 2.2) and
derives the Hankel contour integral representations for the three-variable Mittag-Leffler
function $E_{\alpha, \beta, \gamma}(x, y, z; \mu)$ in the exterior region (Lemma 3.1),
intermediate one- and two-residue sectors (eqs. `\label{1.3}`,
and Remarks), and the all-interior region (Lemma 3.2).

## Main declarations

- `Papers.arxiv_2607_19103.twoVarMittagLeffler_eq_hankelLogPolarIntegral`,
  `Papers.arxiv_2607_19103.twoVarMittagLeffler_eq_hankelContourIntegral`: Lemma 2.1.
- `Papers.arxiv_2607_19103.twoVarMittagLeffler_eq_residue_add_hankelLogPolarIntegral`,
  `Papers.arxiv_2607_19103.twoVarMittagLeffler_eq_residue_add_hankelContourIntegral`:
  Lemma 2.2.
- `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_hankelLogPolarIntegral`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_hankelContourIntegral`: Lemma 3.1
  (`\label{l3.1}`, eq. `\label{three-variable integral representation}`).
- `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_singleVar_hankelContourIntegral`:
  single-variable contour representation eq. `\label{1.3}`.
- `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_one_residue_z`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_one_residue_x`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_one_residue_y`: one-residue
  representations eq. `\label{3.12}` and Remark 3.1.
- `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_two_residues_yz`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_two_residues_xy`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_two_residues_xz`: two-residue
  representations eq. `\label{3.16}` and Remark 3.2.
- `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_three_residues_add_hankelLogPolarIntegral`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_eq_three_residues_add_hankelContourIntegral`:
  Lemma 3.2 (`\label{l3.2}`, eqs. `\label{3.9}` and `\label{3.20}`).

## Source correspondence

* `main__3_.tex` (`arXiv:2607.19103`):
  - Section 2, Lemma 2.1, Lemma 2.2.
  - Section 3, Lemma 3.1, eqs. `\label{1.3}`, Remarks, and Lemma 3.2.

## Formalization Notes

See `README.md#formalization-notes`: Lemma 2.2, eqs. `\label{3.12}`/`\label{3.16}`, and
Lemma 3.2 require distinct transformed poles ($x^{\beta/\alpha} \ne y$, etc.) so that the
simple-pole residue denominators are nonzero, and $\eta \le \pi \min(\beta\gamma, \alpha\gamma,
\alpha\beta)$ (respectively $\eta \le \pi \min(\alpha, \beta)$ in Lemma 2.2) so that each
rescaled sector lies in the principal slit plane.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-! ### Parameter Reductions on `Fin 2` and `Fin 3` -/

private lemma prod_fin2 (α β : ℝ) : (∏ j : Fin 2, ![α, β] j) = α * β := by
  simp [Fin.prod_univ_two]

private lemma sum_fin2 (α β : ℝ) : (∑ j : Fin 2, ![α, β] j) = α + β := by
  simp [Fin.sum_univ_two]

private lemma betaScale_fin2_0 {α β : ℝ} (hα : α ≠ 0) : betaScale ![α, β] 0 = β := by
  rw [betaScale_def, prod_fin2]
  simp [mul_div_cancel_left₀ _ hα]

private lemma betaScale_fin2_1 {α β : ℝ} (hβ : β ≠ 0) : betaScale ![α, β] 1 = α := by
  rw [betaScale_def, prod_fin2]
  simp [mul_div_cancel_right₀ _ hβ]

private lemma gammaShift_fin2_0 (α β : ℝ) : gammaShift ![α, β] 0 = β := by
  rw [gammaShift_def, sum_fin2]
  simp

private lemma gammaShift_fin2_1 (α β : ℝ) : gammaShift ![α, β] 1 = α := by
  rw [gammaShift_def, sum_fin2]
  simp

private lemma prod_fin3 (α β γ : ℝ) : (∏ j : Fin 3, ![α, β, γ] j) = α * β * γ := by
  simp [Fin.prod_univ_three, mul_assoc]

private lemma sum_fin3 (α β γ : ℝ) : (∑ j : Fin 3, ![α, β, γ] j) = α + β + γ := by
  simp [Fin.sum_univ_three, add_assoc]

private lemma betaScale_fin3_0 {α β γ : ℝ} (hα : α ≠ 0) :
    betaScale ![α, β, γ] 0 = β * γ := by
  rw [betaScale_def, prod_fin3]
  simp only [Matrix.cons_val_zero]
  field_simp [hα]

private lemma betaScale_fin3_1 {α β γ : ℝ} (hβ : β ≠ 0) :
    betaScale ![α, β, γ] 1 = α * γ := by
  rw [betaScale_def, prod_fin3]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [hβ]

private lemma betaScale_fin3_2 {α β γ : ℝ} (hγ : γ ≠ 0) :
    betaScale ![α, β, γ] 2 = α * β := by
  rw [betaScale_def, prod_fin3]
  change (α * β * γ) / γ = α * β
  field_simp [hγ]

private lemma gammaShift_fin3_0 (α β γ : ℝ) : gammaShift ![α, β, γ] 0 = β + γ := by
  rw [gammaShift_def, sum_fin3]
  change α + β + γ - α = β + γ
  ring

private lemma gammaShift_fin3_1 (α β γ : ℝ) : gammaShift ![α, β, γ] 1 = α + γ := by
  rw [gammaShift_def, sum_fin3]
  change α + β + γ - β = α + γ
  ring

private lemma gammaShift_fin3_2 (α β γ : ℝ) : gammaShift ![α, β, γ] 2 = α + β := by
  rw [gammaShift_def, sum_fin3]
  change α + β + γ - γ = α + β
  ring

private lemma ofReal_vec2 (α β : ℝ) :
    (fun j : Fin 2 ↦ ((![α, β] j : ℝ) : ℂ)) = ![(α : ℂ), (β : ℂ)] := by
  ext j; fin_cases j <;> rfl

private lemma ofReal_vec3 (α β γ : ℝ) :
    (fun j : Fin 3 ↦ ((![α, β, γ] j : ℝ) : ℂ)) = ![(α : ℂ), (β : ℂ), (γ : ℂ)] := by
  ext j; fin_cases j <;> rfl

/-! ### Section 2: Two-Variable Hankel Representations (Lemmas 2.1 & 2.2) -/

/-- **Lemma 2.1 (`\label{l2.1}`, log-polar form)**:
For $0 < \alpha, \beta < 2$, $\alpha \beta < 2$, $\frac{\pi \alpha \beta}{2} < \eta \le
\min(\pi, \pi \alpha \beta)$, $x \in \Omega^{(-)}(\varepsilon^{1/\beta}; \eta/\beta)$, and
$y \in \Omega^{(-)}(\varepsilon^{1/\alpha}; \eta/\alpha)$,
$$E_{\alpha, \beta}(x, y; \mu) = \frac{1}{2\pi\mathrm{i}\alpha\beta}
  \mathrm{hankelLogPolarIntegral}(\log \varepsilon, \eta, K_2([\alpha, \beta], \mu, [x, y])).$$ -/
theorem twoVarMittagLeffler_eq_hankelLogPolarIntegral {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαβ : α * β < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β) / 2 < η) (hη₂ : η ≤ min π (π * (α * β)))
    {x y : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε β) (rescaledAngle η β))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε α) (rescaledAngle η α)) :
    twoVarMittagLeffler (α : ℂ) (β : ℂ) x y μ =
      (2 * (π : ℂ) * I * ((α * β : ℝ) : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral (Real.log ε) η
          (multivariateHankelKernel ![α, β] μ ![x, y]) := by
  rw [twoVarMittagLeffler_eq_multivariateMittagLeffler, ← ofReal_vec2]
  have hvec_pos : ∀ j : Fin 2, 0 < ![α, β] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 2, ![α, β] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 2, ![α, β] j) < 2 := by simpa [prod_fin2] using hαβ
  have hz : ∀ j : Fin 2, ![x, y] j ∈
      hankelLeftRegion (rescaledRadius ε (betaScale ![α, β] j))
        (rescaledAngle η (betaScale ![α, β] j)) := by
    intro j; fin_cases j
    · simpa [betaScale_fin2_0 hα₀.ne'] using hx
    · simpa [betaScale_fin2_1 hβ₀.ne'] using hy
  have hmain := multivariateMittagLeffler_eq_hankelLogPolarIntegral hvec_pos hvec_lt hprod_lt
    μ hε (by simpa [prod_fin2] using hη₁) (by simpa [prod_fin2] using hη₂) hz
  simpa [prod_fin2] using hmain

/-- **Lemma 2.1 (`\label{l2.1}`, Hankel contour form)**:
For $\eta < \min(\pi, \pi \alpha \beta)$,
$$E_{\alpha, \beta}(x, y; \mu) = \frac{1}{2\pi\mathrm{i}\alpha\beta}
  \int_{\omega(\varepsilon; \eta)} \mathrm{e}^{s^{1/(\alpha\beta)}}
  s^{\frac{\alpha+\beta+1-\mu}{\alpha\beta} - 1}
  \frac{1}{(s^{1/\alpha} - y)(s^{1/\beta} - x)}\,\mathrm{d}s.$$ -/
theorem twoVarMittagLeffler_eq_hankelContourIntegral {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαβ : α * β < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β) / 2 < η) (hη₂ : η < min π (π * (α * β)))
    {x y : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε β) (rescaledAngle η β))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε α) (rescaledAngle η α)) :
    twoVarMittagLeffler (α : ℂ) (β : ℂ) x y μ =
      (2 * (π : ℂ) * I * ((α * β : ℝ) : ℂ))⁻¹ *
        hankelContourIntegral ε η fun s : ℂ ↦
          Complex.exp (s ^ ((1 : ℂ) / ((α * β : ℝ) : ℂ))) *
            s ^ ((((α : ℂ) + (β : ℂ) + 1 - μ) / ((α * β : ℝ) : ℂ)) - 1) *
            (((s ^ ((1 : ℂ) / (α : ℂ)) - y) * (s ^ ((1 : ℂ) / (β : ℂ)) - x))⁻¹) := by
  rw [twoVarMittagLeffler_eq_multivariateMittagLeffler, ← ofReal_vec2]
  have hvec_pos : ∀ j : Fin 2, 0 < ![α, β] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 2, ![α, β] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 2, ![α, β] j) < 2 := by simpa [prod_fin2] using hαβ
  have hz : ∀ j : Fin 2, ![x, y] j ∈
      hankelLeftRegion (rescaledRadius ε (betaScale ![α, β] j))
        (rescaledAngle η (betaScale ![α, β] j)) := by
    intro j; fin_cases j
    · simpa [betaScale_fin2_0 hα₀.ne'] using hx
    · simpa [betaScale_fin2_1 hβ₀.ne'] using hy
  have hmain := multivariateMittagLeffler_eq_hankelContourIntegral hvec_pos hvec_lt hprod_lt
    μ hε (by simpa [prod_fin2] using hη₁) (by simpa [prod_fin2] using hη₂) hz
  rw [hmain]
  simp only [prod_fin2, sum_fin2, Complex.ofReal_add]
  congr 1; congr 1; ext w
  simp only [Fin.prod_univ_two, betaScale_fin2_0 hα₀.ne', betaScale_fin2_1 hβ₀.ne',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Lemma 2.2 (`\label{l2.2}`, log-polar form)**:
For $x \in \Omega^{(+)}(\varepsilon^{1/\beta}; \eta/\beta)$ and
$y \in \Omega^{(+)}(\varepsilon^{1/\alpha}; \eta/\alpha)$ with $x^{\beta/\alpha} \ne y$,
$y^{\alpha/\beta} \ne x$, and $\eta \le \pi \min(\alpha, \beta)$,
$$E_{\alpha, \beta}(x, y; \mu) =
  \frac{1}{\alpha}
    \frac{\mathrm{e}^{x^{1/\alpha}} x^{\frac{1+\beta-\mu}{\alpha}}}{x^{\beta/\alpha}-y} +
  \frac{1}{\beta}
    \frac{\mathrm{e}^{y^{1/\beta}} y^{\frac{1+\alpha-\mu}{\beta}}}{y^{\alpha/\beta}-x} +
  \frac{1}{2\pi\mathrm{i}\alpha\beta}
    \mathrm{hankelLogPolarIntegral}(\log \varepsilon, \eta, \dots).$$ -/
theorem twoVarMittagLeffler_eq_residue_add_hankelLogPolarIntegral {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαβ : α * β < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β) / 2 < η) (hη₂ : η ≤ min π (π * (α * β)))
    (hη_α : η ≤ π * α) (hη_β : η ≤ π * β)
    {x y : ℂ}
    (hx : x ∈ hankelRightRegion (rescaledRadius ε β) (rescaledAngle η β))
    (hy : y ∈ hankelRightRegion (rescaledRadius ε α) (rescaledAngle η α))
    (hpole_x : x ^ ((β : ℂ) / (α : ℂ)) ≠ y)
    (hpole_y : y ^ ((α : ℂ) / (β : ℂ)) ≠ x) :
    twoVarMittagLeffler (α : ℂ) (β : ℂ) x y μ =
      (1 / (α : ℂ)) *
          ((Complex.exp (x ^ ((1 : ℂ) / (α : ℂ))) * x ^ ((1 + (β : ℂ) - μ) / (α : ℂ))) /
            (x ^ ((β : ℂ) / (α : ℂ)) - y)) +
        (1 / (β : ℂ)) *
          ((Complex.exp (y ^ ((1 : ℂ) / (β : ℂ))) * y ^ ((1 + (α : ℂ) - μ) / (β : ℂ))) /
            (y ^ ((α : ℂ) / (β : ℂ)) - x)) +
        (2 * (π : ℂ) * I * ((α * β : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β] μ ![x, y]) := by
  rw [twoVarMittagLeffler_eq_multivariateMittagLeffler, ← ofReal_vec2]
  have hvec_pos : ∀ j : Fin 2, 0 < ![α, β] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 2, ![α, β] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 2, ![α, β] j) < 2 := by simpa [prod_fin2] using hαβ
  have hη_min : ∀ j : Fin 2, η ≤ π * betaScale ![α, β] j := by
    intro j; fin_cases j
    · simpa [betaScale_fin2_0 hα₀.ne'] using hη_β
    · simpa [betaScale_fin2_1 hβ₀.ne'] using hη_α
  have hz : ∀ j : Fin 2, ![x, y] j ∈
      hankelRightRegion (rescaledRadius ε (betaScale ![α, β] j))
        (rescaledAngle η (betaScale ![α, β] j)) := by
    intro j; fin_cases j
    · simpa [betaScale_fin2_0 hα₀.ne'] using hx
    · simpa [betaScale_fin2_1 hβ₀.ne'] using hy
  have hpoles : ∀ l i : Fin 2, i ≠ l →
      (![x, y] l) ^ ((![α, β] i : ℂ) / (![α, β] l : ℂ)) ≠ ![x, y] i := by
    intro l i hil
    fin_cases l <;> fin_cases i
    · exact absurd rfl hil
    · exact hpole_x
    · exact hpole_y
    · exact absurd rfl hil
  have hmain := multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral_all
    hvec_pos hvec_lt hprod_lt μ hε (by simpa [prod_fin2] using hη₁)
    (by simpa [prod_fin2] using hη₂) hη_min hz hpoles
  rw [hmain]
  simp only [Fin.sum_univ_two, multivariateResidueTerm_def, prod_fin2,
    gammaShift_fin2_0, gammaShift_fin2_1, Matrix.cons_val_zero, Matrix.cons_val_one]
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase0, herase1]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-! ### Section 3: Three-Variable Hankel Representations
(Lemmas 3.1 & 3.2, Eqs. (1.3), (3.12), (3.16)) -/

/-- **Lemma 3.1 (`\label{l3.1}`, log-polar form)**:
For $0 < \alpha, \beta, \gamma < 2$, $\alpha \beta \gamma < 2$,
$\frac{\pi \alpha \beta \gamma}{2} < \eta \le \min(\pi, \pi \alpha \beta \gamma)$,
$x \in \Omega^{(-)}(\varepsilon^{1/(\beta\gamma)}; \eta/(\beta\gamma))$,
$y \in \Omega^{(-)}(\varepsilon^{1/(\alpha\gamma)}; \eta/(\alpha\gamma))$, and
$z \in \Omega^{(-)}(\varepsilon^{1/(\alpha\beta)}; \eta/(\alpha\beta))$,
$$E_{\alpha, \beta, \gamma}(x, y, z; \mu) = \frac{1}{2\pi\mathrm{i}\alpha\beta\gamma}
  \mathrm{hankelLogPolarIntegral}(\log \varepsilon, \eta,
    K_3([\alpha, \beta, \gamma], \mu, [x, y, z])).$$ -/
theorem threeVarMittagLeffler_eq_hankelLogPolarIntegral {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    {x y z : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelLeftRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β))) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral (Real.log ε) η
          (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  rw [threeVarMittagLeffler_eq_multivariateMittagLeffler, ← ofReal_vec3]
  have hvec_pos : ∀ j : Fin 3, 0 < ![α, β, γ] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 3, ![α, β, γ] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 3, ![α, β, γ] j) < 2 := by simpa [prod_fin3] using hαβγ
  have hvec_z : ∀ j : Fin 3, ![x, y, z] j ∈
      hankelLeftRegion (rescaledRadius ε (betaScale ![α, β, γ] j))
        (rescaledAngle η (betaScale ![α, β, γ] j)) := by
    intro j; fin_cases j
    · simpa [betaScale_fin3_0 hα₀.ne'] using hx
    · simpa [betaScale_fin3_1 hβ₀.ne'] using hy
    · simpa [betaScale_fin3_2 hγ₀.ne'] using hz
  have hmain := multivariateMittagLeffler_eq_hankelLogPolarIntegral hvec_pos hvec_lt hprod_lt
    μ hε (by simpa [prod_fin3] using hη₁) (by simpa [prod_fin3] using hη₂) hvec_z
  simpa [prod_fin3] using hmain

/-- **Lemma 3.1 (`\label{l3.1}`, eqs. `\label{three-variable integral representation}`
& `\label{1.4}`)**:
For $\eta < \min(\pi, \pi \alpha \beta \gamma)$,
$$E_{\alpha, \beta, \gamma}(x, y, z; \mu) =
  \frac{1}{2\pi\mathrm{i}\alpha\beta\gamma}
  \int_{\omega(\varepsilon; \eta)}
  \frac{\mathrm{e}^{s^{1/(\alpha\beta\gamma)}}
        s^{\frac{\alpha+\beta+\gamma+1-\mu}{\alpha\beta\gamma} - 1}}
       {(s^{1/(\beta\gamma)} - x)(s^{1/(\alpha\gamma)} - y)
        (s^{1/(\alpha\beta)} - z)}\,\mathrm{d}s.$$ -/
theorem threeVarMittagLeffler_eq_hankelContourIntegral {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η < min π (π * (α * β * γ)))
    {x y z : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelLeftRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β))) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
        hankelContourIntegral ε η fun s : ℂ ↦
          (Complex.exp (s ^ ((1 : ℂ) / ((α * β * γ : ℝ) : ℂ))) *
            s ^ ((((α : ℂ) + (β : ℂ) + (γ : ℂ) + 1 - μ) / ((α * β * γ : ℝ) : ℂ)) - 1)) /
            ((s ^ ((1 : ℂ) / ((β * γ : ℝ) : ℂ)) - x) *
              (s ^ ((1 : ℂ) / ((α * γ : ℝ) : ℂ)) - y) *
              (s ^ ((1 : ℂ) / ((α * β : ℝ) : ℂ)) - z)) := by
  rw [threeVarMittagLeffler_eq_multivariateMittagLeffler, ← ofReal_vec3]
  have hvec_pos : ∀ j : Fin 3, 0 < ![α, β, γ] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 3, ![α, β, γ] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 3, ![α, β, γ] j) < 2 := by simpa [prod_fin3] using hαβγ
  have hvec_z : ∀ j : Fin 3, ![x, y, z] j ∈
      hankelLeftRegion (rescaledRadius ε (betaScale ![α, β, γ] j))
        (rescaledAngle η (betaScale ![α, β, γ] j)) := by
    intro j; fin_cases j
    · simpa [betaScale_fin3_0 hα₀.ne'] using hx
    · simpa [betaScale_fin3_1 hβ₀.ne'] using hy
    · simpa [betaScale_fin3_2 hγ₀.ne'] using hz
  have hmain := multivariateMittagLeffler_eq_hankelContourIntegral hvec_pos hvec_lt hprod_lt
    μ hε (by simpa [prod_fin3] using hη₁) (by simpa [prod_fin3] using hη₂) hvec_z
  rw [hmain]
  simp only [prod_fin3, sum_fin3, Complex.ofReal_add]
  congr 1; congr 1; ext w
  have hz2 : ![x, y, z] 2 = z := rfl
  simp only [Fin.prod_univ_three, betaScale_fin3_0 hα₀.ne', betaScale_fin3_1 hβ₀.ne',
    betaScale_fin3_2 hγ₀.ne', Matrix.cons_val_zero, Matrix.cons_val_one, hz2]

/-- Intermediate single-variable Hankel representation eq. `\label{1.3}`:
Under the change of variables $s = \zeta^{1/(\alpha\beta)}$ mapping $\omega(\varepsilon; \eta)$
onto $\omega(\varepsilon_\gamma; \eta_\gamma)$,
$$E_{\alpha, \beta, \gamma}(x, y, z; \mu) =
  \frac{1}{2\pi\mathrm{i}\gamma}
  \int_{\omega(\varepsilon_\gamma; \eta_\gamma)}
  \frac{\mathrm{e}^{s^{1/\gamma}} s^{\frac{\alpha+\beta+1-\mu}{\gamma}}}
       {(s^{\alpha/\gamma} - x)(s^{\beta/\gamma} - y)(s - z)}\,\mathrm{d}s.$$ -/
theorem threeVarMittagLeffler_eq_singleVar_hankelContourIntegral {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η < min π (π * (α * β * γ)))
    (hη_γ : η < π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelLeftRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β))) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (2 * (π : ℂ) * I * (γ : ℂ))⁻¹ *
        hankelContourIntegral (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)) fun s : ℂ ↦
          (Complex.exp (s ^ ((1 : ℂ) / (γ : ℂ))) *
            s ^ (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ))) /
            ((s ^ ((α : ℂ) / (γ : ℂ)) - x) *
              (s ^ ((β : ℂ) / (γ : ℂ)) - y) *
              (s - z)) := by
  rw [threeVarMittagLeffler_eq_hankelLogPolarIntegral hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂.le hx hy hz]
  have hαβ_pos : 0 < α * β := mul_pos hα₀ hβ₀
  have hαβℂ : ((α * β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαβ_pos.ne'
  have hη₀ : 0 < η := lt_trans (by positivity) hη₁
  have hηγ_pos : 0 < rescaledAngle η (α * β) := div_pos hη₀ hαβ_pos
  have hηγ_pi : rescaledAngle η (α * β) < π := (div_lt_iff₀ hαβ_pos).mpr hη_γ
  have hbranch : hankelContourIntegral (rescaledRadius ε (α * β)) (rescaledAngle η (α * β))
      (fun s : ℂ ↦ (Complex.exp (s ^ ((1 : ℂ) / (γ : ℂ))) *
        s ^ (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ))) /
        ((s ^ ((α : ℂ) / (γ : ℂ)) - x) * (s ^ ((β : ℂ) / (γ : ℂ)) - y) * (s - z))) =
      hankelLogBranchIntegral (rescaledRadius ε (α * β)) (rescaledAngle η (α * β))
        (fun w : ℂ ↦ (Complex.exp (Complex.exp (((1 : ℂ) / (γ : ℂ)) * w)) *
          Complex.exp ((((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ)) * w)) /
          ((Complex.exp (((α : ℂ) / (γ : ℂ)) * w) - x) *
            (Complex.exp (((β : ℂ) / (γ : ℂ)) * w) - y) * (Complex.exp w - z))) := by
    symm
    refine hankelLogBranchIntegral_eq_hankelContourIntegral hηγ_pos fun w hw ↦ ?_
    have hw_strip : -π < w.im ∧ w.im < π := by
      have habs : |w.im| < π := lt_of_le_of_lt hw hηγ_pi
      exact abs_lt.mp habs
    simp only [exp_cpow_eq_exp_mul hw_strip.1 hw_strip.2]
  rw [hbranch, hankelLogBranchIntegral_def]
  have hlog_εγ : Real.log (rescaledRadius ε (α * β)) = Real.log ε / (α * β) := by
    rw [rescaledRadius_def, Real.rpow_def_of_pos hε, Real.log_exp, mul_one_div]
  have hscale := hankelLogPolarIntegral_comp_mul_ofReal hαβ_pos (Real.log ε) η
    (fun w : ℂ ↦
      ((Complex.exp (Complex.exp (((1 : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ)))) *
          Complex.exp ((((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ)))) /
        ((Complex.exp (((α : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ))) - x) *
          (Complex.exp (((β : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ))) - y) *
          (Complex.exp (w / ((α * β : ℝ) : ℂ)) - z))) *
        Complex.exp (w / ((α * β : ℝ) : ℂ)))
  simp only [mul_div_cancel_left₀ _ hαβℂ] at hscale
  have hscale' :
      (hankelLogPolarIntegral (Real.log ε / (α * β)) (η / (α * β)) fun ζ ↦
        (Complex.exp (Complex.exp (((1 : ℂ) / (γ : ℂ)) * ζ)) *
            Complex.exp ((((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ)) * ζ)) /
          ((Complex.exp (((α : ℂ) / (γ : ℂ)) * ζ) - x) *
            (Complex.exp (((β : ℂ) / (γ : ℂ)) * ζ) - y) * (Complex.exp ζ - z)) *
          Complex.exp ζ) =
      (((α * β : ℝ) : ℂ))⁻¹ *
        hankelLogPolarIntegral (Real.log ε) η fun w ↦
          (Complex.exp (Complex.exp (((1 : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ)))) *
              Complex.exp ((((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ)) *
                (w / ((α * β : ℝ) : ℂ)))) /
            ((Complex.exp (((α : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ))) - x) *
              (Complex.exp (((β : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ))) - y) *
              (Complex.exp (w / ((α * β : ℝ) : ℂ)) - z)) *
            Complex.exp (w / ((α * β : ℝ) : ℂ)) := by
    rw [hscale, ← mul_assoc, inv_mul_cancel₀ hαβℂ, one_mul]
  rw [hlog_εγ, rescaledAngle_def, hscale']
  have hpref : (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ =
      (2 * (π : ℂ) * I * (γ : ℂ))⁻¹ * (((α * β : ℝ) : ℂ))⁻¹ := by
    have h1 : ((α * β * γ : ℝ) : ℂ) = ((α * β : ℝ) : ℂ) * (γ : ℂ) := by push_cast; ring
    rw [h1]
    ring
  rw [hpref, mul_assoc]
  refine congrArg (fun f ↦
    (2 * (π : ℂ) * I * (γ : ℂ))⁻¹ *
      ((((α * β : ℝ) : ℂ))⁻¹ * Complex.hankelLogPolarIntegral (Real.log ε) η f))
    (funext fun w ↦ ?_)
  rw [multivariateHankelKernel_def]
  rw [Complex.exp_add]
  have hαℂ : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
  have hβℂ : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₀.ne'
  have hγℂ : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₀.ne'
  have h_e1 : ((1 : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ)) =
      w / ((α * β * γ : ℝ) : ℂ) := by
    push_cast; field_simp [hαℂ, hβℂ, hγℂ]
  have h_e2 : (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ)) +
      w / ((α * β : ℝ) : ℂ) =
      (((α + β + γ : ℝ) + 1 - μ) / ((α * β * γ : ℝ) : ℂ)) * w := by
    push_cast; field_simp [hαℂ, hβℂ, hγℂ]; ring
  have h_d0 : ((α : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ)) =
      w / (betaScale ![α, β, γ] 0 : ℂ) := by
    rw [betaScale_fin3_0 hα₀.ne']; push_cast; field_simp [hαℂ, hβℂ, hγℂ]
  have h_d1 : ((β : ℂ) / (γ : ℂ)) * (w / ((α * β : ℝ) : ℂ)) =
      w / (betaScale ![α, β, γ] 1 : ℂ) := by
    rw [betaScale_fin3_1 hβ₀.ne']; push_cast; field_simp [hαℂ, hβℂ, hγℂ]
  have h_d2 : w / ((α * β : ℝ) : ℂ) = w / (betaScale ![α, β, γ] 2 : ℂ) := by
    rw [betaScale_fin3_2 hγ₀.ne']
  have hα2 : ![α, β, γ] 2 = γ := rfl
  have hz2 : ![x, y, z] 2 = z := rfl
  simp only [sum_fin3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, hα2, hz2]
  rw [h_e1, h_d0, h_d1, ← h_e2, Complex.exp_add, h_d2]
  ring

private lemma threeVarMittagLeffler_eq_mixed_subset {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    (S : Finset (Fin 3))
    {x y z : ℂ}
    (hz_right : ∀ l ∈ S, ![x, y, z] l ∈
      hankelRightRegion (rescaledRadius ε (betaScale ![α, β, γ] l))
        (rescaledAngle η (betaScale ![α, β, γ] l)))
    (hz_left : ∀ j ∉ S, ![x, y, z] j ∈
      hankelLeftRegion (rescaledRadius ε (betaScale ![α, β, γ] j))
        (rescaledAngle η (betaScale ![α, β, γ] j)))
    (hpoles : ∀ l ∈ S, ∀ i : Fin 3, i ≠ l →
      (![x, y, z] l) ^ ((![α, β, γ] i : ℂ) / (![α, β, γ] l : ℂ)) ≠ ![x, y, z] i) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (∑ l ∈ S, multivariateResidueTerm ![α, β, γ] μ ![x, y, z] l) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  rw [threeVarMittagLeffler_eq_multivariateMittagLeffler, ← ofReal_vec3]
  have hvec_pos : ∀ j : Fin 3, 0 < ![α, β, γ] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 3, ![α, β, γ] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 3, ![α, β, γ] j) < 2 := by simpa [prod_fin3] using hαβγ
  have hη_min : ∀ j : Fin 3, η ≤ π * betaScale ![α, β, γ] j := by
    intro j; fin_cases j
    · simpa [betaScale_fin3_0 hα₀.ne'] using hη_βγ
    · simpa [betaScale_fin3_1 hβ₀.ne'] using hη_αγ
    · simpa [betaScale_fin3_2 hγ₀.ne'] using hη_αβ
  have hmain := multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral
    hvec_pos hvec_lt hprod_lt μ hε (by simpa [prod_fin3] using hη₁)
    (by simpa [prod_fin3] using hη₂) hη_min S hz_right hz_left hpoles
  simpa [prod_fin3] using hmain

private lemma residue_term_fin3_0 (α β γ : ℝ) (μ x y z : ℂ) :
    multivariateResidueTerm ![α, β, γ] μ ![x, y, z] 0 =
      (1 / (α : ℂ)) *
        ((Complex.exp (x ^ ((1 : ℂ) / (α : ℂ))) *
            x ^ (((β : ℂ) + (γ : ℂ) + 1 - μ) / (α : ℂ))) /
          ((x ^ ((β : ℂ) / (α : ℂ)) - y) * (x ^ ((γ : ℂ) / (α : ℂ)) - z))) := by
  have herase0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  simp only [multivariateResidueTerm_def, gammaShift_fin3_0, herase0]
  rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add]
  rfl

private lemma residue_term_fin3_1 (α β γ : ℝ) (μ x y z : ℂ) :
    multivariateResidueTerm ![α, β, γ] μ ![x, y, z] 1 =
      (1 / (β : ℂ)) *
        ((Complex.exp (y ^ ((1 : ℂ) / (β : ℂ))) *
            y ^ (((α : ℂ) + (γ : ℂ) + 1 - μ) / (β : ℂ))) /
          ((y ^ ((α : ℂ) / (β : ℂ)) - x) * (y ^ ((γ : ℂ) / (β : ℂ)) - z))) := by
  have herase1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  simp only [multivariateResidueTerm_def, gammaShift_fin3_1, herase1]
  rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add]
  rfl

private lemma residue_term_fin3_2 (α β γ : ℝ) (μ x y z : ℂ) :
    multivariateResidueTerm ![α, β, γ] μ ![x, y, z] 2 =
      (1 / (γ : ℂ)) *
        ((Complex.exp (z ^ ((1 : ℂ) / (γ : ℂ))) *
            z ^ (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ))) /
          ((z ^ ((α : ℂ) / (γ : ℂ)) - x) * (z ^ ((β : ℂ) / (γ : ℂ)) - y))) := by
  have herase2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp only [multivariateResidueTerm_def, gammaShift_fin3_2, herase2]
  rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add]
  rfl

/-- Intermediate one-residue representation eq. `\label{3.12}`:
$x \in \Omega^{(-)}(\varepsilon_\alpha; \eta_\alpha)$,
$y \in \Omega^{(-)}(\varepsilon_\beta; \eta_\beta)$,
$z \in \Omega^{(+)}(\varepsilon_\gamma; \eta_\gamma)$ with $z^{\alpha/\gamma} \ne x$ and
$z^{\beta/\gamma} \ne y$. -/
theorem threeVarMittagLeffler_eq_one_residue_z {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelRightRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)))
    (hpole_zx : z ^ ((α : ℂ) / (γ : ℂ)) ≠ x)
    (hpole_zy : z ^ ((β : ℂ) / (γ : ℂ)) ≠ y) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (1 / (γ : ℂ)) *
          ((Complex.exp (z ^ ((1 : ℂ) / (γ : ℂ))) *
              z ^ (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ))) /
            ((z ^ ((α : ℂ) / (γ : ℂ)) - x) * (z ^ ((β : ℂ) / (γ : ℂ)) - y))) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  have hmain := threeVarMittagLeffler_eq_mixed_subset hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂ hη_βγ hη_αγ hη_αβ {2}
    (fun l hl ↦ by
      rw [Finset.mem_singleton.mp hl]
      simpa [betaScale_fin3_2 hγ₀.ne'] using hz)
    (fun j hj ↦ by
      fin_cases j
      · simpa [betaScale_fin3_0 hα₀.ne'] using hx
      · simpa [betaScale_fin3_1 hβ₀.ne'] using hy
      · exact absurd (Finset.mem_singleton_self 2) hj)
    (fun l hl i hil ↦ by
      rw [Finset.mem_singleton.mp hl] at hil ⊢
      fin_cases i
      · exact hpole_zx
      · exact hpole_zy
      · exact absurd rfl hil)
  rw [hmain, Finset.sum_singleton, residue_term_fin3_2]

/-- Remark 3.1 (part 1): $x \in \Omega^{(+)}(\varepsilon_\alpha; \eta_\alpha)$,
$y \in \Omega^{(-)}(\varepsilon_\beta; \eta_\beta)$,
$z \in \Omega^{(-)}(\varepsilon_\gamma; \eta_\gamma)$. -/
theorem threeVarMittagLeffler_eq_one_residue_x {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelRightRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelLeftRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)))
    (hpole_xy : x ^ ((β : ℂ) / (α : ℂ)) ≠ y)
    (hpole_xz : x ^ ((γ : ℂ) / (α : ℂ)) ≠ z) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (1 / (α : ℂ)) *
          ((Complex.exp (x ^ ((1 : ℂ) / (α : ℂ))) *
              x ^ (((β : ℂ) + (γ : ℂ) + 1 - μ) / (α : ℂ))) /
            ((x ^ ((β : ℂ) / (α : ℂ)) - y) * (x ^ ((γ : ℂ) / (α : ℂ)) - z))) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  have hmain := threeVarMittagLeffler_eq_mixed_subset hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂ hη_βγ hη_αγ hη_αβ {0}
    (fun l hl ↦ by
      rw [Finset.mem_singleton.mp hl]
      simpa [betaScale_fin3_0 hα₀.ne'] using hx)
    (fun j hj ↦ by
      fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · simpa [betaScale_fin3_1 hβ₀.ne'] using hy
      · simpa [betaScale_fin3_2 hγ₀.ne'] using hz)
    (fun l hl i hil ↦ by
      rw [Finset.mem_singleton.mp hl] at hil ⊢
      fin_cases i
      · exact absurd rfl hil
      · exact hpole_xy
      · exact hpole_xz)
  rw [hmain, Finset.sum_singleton, residue_term_fin3_0]

/-- Remark 3.1 (part 2): $x \in \Omega^{(-)}(\varepsilon_\alpha; \eta_\alpha)$,
$y \in \Omega^{(+)}(\varepsilon_\beta; \eta_\beta)$,
$z \in \Omega^{(-)}(\varepsilon_\gamma; \eta_\gamma)$. -/
theorem threeVarMittagLeffler_eq_one_residue_y {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelRightRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelLeftRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)))
    (hpole_yx : y ^ ((α : ℂ) / (β : ℂ)) ≠ x)
    (hpole_yz : y ^ ((γ : ℂ) / (β : ℂ)) ≠ z) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (1 / (β : ℂ)) *
          ((Complex.exp (y ^ ((1 : ℂ) / (β : ℂ))) *
              y ^ (((α : ℂ) + (γ : ℂ) + 1 - μ) / (β : ℂ))) /
            ((y ^ ((α : ℂ) / (β : ℂ)) - x) * (y ^ ((γ : ℂ) / (β : ℂ)) - z))) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  have hmain := threeVarMittagLeffler_eq_mixed_subset hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂ hη_βγ hη_αγ hη_αβ {1}
    (fun l hl ↦ by
      rw [Finset.mem_singleton.mp hl]
      simpa [betaScale_fin3_1 hβ₀.ne'] using hy)
    (fun j hj ↦ by
      fin_cases j
      · simpa [betaScale_fin3_0 hα₀.ne'] using hx
      · exact absurd (Finset.mem_singleton_self 1) hj
      · simpa [betaScale_fin3_2 hγ₀.ne'] using hz)
    (fun l hl i hil ↦ by
      rw [Finset.mem_singleton.mp hl] at hil ⊢
      fin_cases i
      · exact hpole_yx
      · exact absurd rfl hil
      · exact hpole_yz)
  rw [hmain, Finset.sum_singleton, residue_term_fin3_1]

/-- Intermediate two-residue representation eq. `\label{3.16}`:
$x \in \Omega^{(-)}(\varepsilon_\alpha; \eta_\alpha)$,
$y \in \Omega^{(+)}(\varepsilon_\beta; \eta_\beta)$,
$z \in \Omega^{(+)}(\varepsilon_\gamma; \eta_\gamma)$. -/
theorem threeVarMittagLeffler_eq_two_residues_yz {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelLeftRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelRightRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelRightRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)))
    (hpole_yx : y ^ ((α : ℂ) / (β : ℂ)) ≠ x)
    (hpole_yz : y ^ ((γ : ℂ) / (β : ℂ)) ≠ z)
    (hpole_zx : z ^ ((α : ℂ) / (γ : ℂ)) ≠ x)
    (hpole_zy : z ^ ((β : ℂ) / (γ : ℂ)) ≠ y) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (1 / (γ : ℂ)) *
          ((Complex.exp (z ^ ((1 : ℂ) / (γ : ℂ))) *
              z ^ (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ))) /
            ((z ^ ((α : ℂ) / (γ : ℂ)) - x) * (z ^ ((β : ℂ) / (γ : ℂ)) - y))) +
        (1 / (β : ℂ)) *
          ((Complex.exp (y ^ ((1 : ℂ) / (β : ℂ))) *
              y ^ (((α : ℂ) + (γ : ℂ) + 1 - μ) / (β : ℂ))) /
            ((y ^ ((α : ℂ) / (β : ℂ)) - x) * (y ^ ((γ : ℂ) / (β : ℂ)) - z))) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  have hmain := threeVarMittagLeffler_eq_mixed_subset hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂ hη_βγ hη_αγ hη_αβ {1, 2}
    (fun l hl ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · simpa [betaScale_fin3_1 hβ₀.ne'] using hy
      · rw [Finset.mem_singleton.mp hl2]
        simpa [betaScale_fin3_2 hγ₀.ne'] using hz)
    (fun j hj ↦ by
      fin_cases j
      · simpa [betaScale_fin3_0 hα₀.ne'] using hx
      · exact absurd (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hj
      · exact absurd (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hj)
    (fun l hl i hil ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · fin_cases i
        · exact hpole_yx
        · exact absurd rfl hil
        · exact hpole_yz
      · rw [Finset.mem_singleton.mp hl2] at hil ⊢
        fin_cases i
        · exact hpole_zx
        · exact hpole_zy
        · exact absurd rfl hil)
  rw [hmain, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    residue_term_fin3_1, residue_term_fin3_2]
  ring

/-- Remark 3.2 (part 1): $x \in \Omega^{(+)}(\varepsilon_\alpha; \eta_\alpha)$,
$y \in \Omega^{(+)}(\varepsilon_\beta; \eta_\beta)$,
$z \in \Omega^{(-)}(\varepsilon_\gamma; \eta_\gamma)$. -/
theorem threeVarMittagLeffler_eq_two_residues_xy {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelRightRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelRightRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelLeftRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)))
    (hpole_xy : x ^ ((β : ℂ) / (α : ℂ)) ≠ y)
    (hpole_xz : x ^ ((γ : ℂ) / (α : ℂ)) ≠ z)
    (hpole_yx : y ^ ((α : ℂ) / (β : ℂ)) ≠ x)
    (hpole_yz : y ^ ((γ : ℂ) / (β : ℂ)) ≠ z) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (1 / (α : ℂ)) *
          ((Complex.exp (x ^ ((1 : ℂ) / (α : ℂ))) *
              x ^ (((β : ℂ) + (γ : ℂ) + 1 - μ) / (α : ℂ))) /
            ((x ^ ((β : ℂ) / (α : ℂ)) - y) * (x ^ ((γ : ℂ) / (α : ℂ)) - z))) +
        (1 / (β : ℂ)) *
          ((Complex.exp (y ^ ((1 : ℂ) / (β : ℂ))) *
              y ^ (((α : ℂ) + (γ : ℂ) + 1 - μ) / (β : ℂ))) /
            ((y ^ ((α : ℂ) / (β : ℂ)) - x) * (y ^ ((γ : ℂ) / (β : ℂ)) - z))) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  have hmain := threeVarMittagLeffler_eq_mixed_subset hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂ hη_βγ hη_αγ hη_αβ {0, 1}
    (fun l hl ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl1
      · simpa [betaScale_fin3_0 hα₀.ne'] using hx
      · rw [Finset.mem_singleton.mp hl1]
        simpa [betaScale_fin3_1 hβ₀.ne'] using hy)
    (fun j hj ↦ by
      fin_cases j
      · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hj
      · exact absurd (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hj
      · simpa [betaScale_fin3_2 hγ₀.ne'] using hz)
    (fun l hl i hil ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl1
      · fin_cases i
        · exact absurd rfl hil
        · exact hpole_xy
        · exact hpole_xz
      · rw [Finset.mem_singleton.mp hl1] at hil ⊢
        fin_cases i
        · exact hpole_yx
        · exact absurd rfl hil
        · exact hpole_yz)
  rw [hmain, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    residue_term_fin3_0, residue_term_fin3_1]

/-- Remark 3.2 (part 2): $x \in \Omega^{(+)}(\varepsilon_\alpha; \eta_\alpha)$,
$y \in \Omega^{(-)}(\varepsilon_\beta; \eta_\beta)$,
$z \in \Omega^{(+)}(\varepsilon_\gamma; \eta_\gamma)$. -/
theorem threeVarMittagLeffler_eq_two_residues_xz {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelRightRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelLeftRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelRightRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)))
    (hpole_xy : x ^ ((β : ℂ) / (α : ℂ)) ≠ y)
    (hpole_xz : x ^ ((γ : ℂ) / (α : ℂ)) ≠ z)
    (hpole_zx : z ^ ((α : ℂ) / (γ : ℂ)) ≠ x)
    (hpole_zy : z ^ ((β : ℂ) / (γ : ℂ)) ≠ y) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (1 / (α : ℂ)) *
          ((Complex.exp (x ^ ((1 : ℂ) / (α : ℂ))) *
              x ^ (((β : ℂ) + (γ : ℂ) + 1 - μ) / (α : ℂ))) /
            ((x ^ ((β : ℂ) / (α : ℂ)) - y) * (x ^ ((γ : ℂ) / (α : ℂ)) - z))) +
        (1 / (γ : ℂ)) *
          ((Complex.exp (z ^ ((1 : ℂ) / (γ : ℂ))) *
              z ^ (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ))) /
            ((z ^ ((α : ℂ) / (γ : ℂ)) - x) * (z ^ ((β : ℂ) / (γ : ℂ)) - y))) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  have hmain := threeVarMittagLeffler_eq_mixed_subset hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂ hη_βγ hη_αγ hη_αβ {0, 2}
    (fun l hl ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · simpa [betaScale_fin3_0 hα₀.ne'] using hx
      · rw [Finset.mem_singleton.mp hl2]
        simpa [betaScale_fin3_2 hγ₀.ne'] using hz)
    (fun j hj ↦ by
      fin_cases j
      · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hj
      · simpa [betaScale_fin3_1 hβ₀.ne'] using hy
      · exact absurd (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hj)
    (fun l hl i hil ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · fin_cases i
        · exact absurd rfl hil
        · exact hpole_xy
        · exact hpole_xz
      · rw [Finset.mem_singleton.mp hl2] at hil ⊢
        fin_cases i
        · exact hpole_zx
        · exact hpole_zy
        · exact absurd rfl hil)
  rw [hmain, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    residue_term_fin3_0, residue_term_fin3_2]

/-- **Lemma 3.2 (`\label{l3.2}`, eqs. `\label{3.9}` and `\label{3.20}`, log-polar form)**:
For $x \in \Omega^{(+)}(\varepsilon_\alpha; \eta_\alpha)$,
$y \in \Omega^{(+)}(\varepsilon_\beta; \eta_\beta)$,
$z \in \Omega^{(+)}(\varepsilon_\gamma; \eta_\gamma)$ with pairwise distinct transformed poles and
$\eta \le \pi \min(\beta\gamma, \alpha\gamma, \alpha\beta)$,
$$E_{\alpha, \beta, \gamma}(x, y, z; \mu) =
  \frac{1}{\alpha}\frac{\mathrm{e}^{x^{1/\alpha}} x^{\frac{\beta+\gamma+1-\mu}{\alpha}}}
       {(x^{\beta/\alpha}-y)(x^{\gamma/\alpha}-z)} +
  \frac{1}{\beta}\frac{\mathrm{e}^{y^{1/\beta}} y^{\frac{\alpha+\gamma+1-\mu}{\beta}}}
       {(y^{\alpha/\beta}-x)(y^{\gamma/\beta}-z)} +
  \frac{1}{\gamma}
    \frac{\mathrm{e}^{z^{1/\gamma}} z^{\frac{\alpha+\beta+1-\mu}{\gamma}}}
         {(z^{\alpha/\gamma}-x)(z^{\beta/\gamma}-y)} +
  \frac{1}{2\pi\mathrm{i}\alpha\beta\gamma}
    \mathrm{hankelLogPolarIntegral}(\log \varepsilon, \eta, \dots).$$ -/
theorem threeVarMittagLeffler_eq_three_residues_add_hankelLogPolarIntegral {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (α * β * γ) / 2 < η) (hη₂ : η ≤ min π (π * (α * β * γ)))
    (hη_βγ : η ≤ π * (β * γ)) (hη_αγ : η ≤ π * (α * γ)) (hη_αβ : η ≤ π * (α * β))
    {x y z : ℂ}
    (hx : x ∈ hankelRightRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)))
    (hy : y ∈ hankelRightRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)))
    (hz : z ∈ hankelRightRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)))
    (hpole_xy : x ^ ((β : ℂ) / (α : ℂ)) ≠ y)
    (hpole_xz : x ^ ((γ : ℂ) / (α : ℂ)) ≠ z)
    (hpole_yx : y ^ ((α : ℂ) / (β : ℂ)) ≠ x)
    (hpole_yz : y ^ ((γ : ℂ) / (β : ℂ)) ≠ z)
    (hpole_zx : z ^ ((α : ℂ) / (γ : ℂ)) ≠ x)
    (hpole_zy : z ^ ((β : ℂ) / (γ : ℂ)) ≠ y) :
    threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) x y z μ =
      (1 / (α : ℂ)) *
          ((Complex.exp (x ^ ((1 : ℂ) / (α : ℂ))) *
              x ^ (((β : ℂ) + (γ : ℂ) + 1 - μ) / (α : ℂ))) /
            ((x ^ ((β : ℂ) / (α : ℂ)) - y) * (x ^ ((γ : ℂ) / (α : ℂ)) - z))) +
        (1 / (β : ℂ)) *
          ((Complex.exp (y ^ ((1 : ℂ) / (β : ℂ))) *
              y ^ (((α : ℂ) + (γ : ℂ) + 1 - μ) / (β : ℂ))) /
            ((y ^ ((α : ℂ) / (β : ℂ)) - x) * (y ^ ((γ : ℂ) / (β : ℂ)) - z))) +
        (1 / (γ : ℂ)) *
          ((Complex.exp (z ^ ((1 : ℂ) / (γ : ℂ))) *
              z ^ (((α : ℂ) + (β : ℂ) + 1 - μ) / (γ : ℂ))) /
            ((z ^ ((α : ℂ) / (γ : ℂ)) - x) * (z ^ ((β : ℂ) / (γ : ℂ)) - y))) +
        (2 * (π : ℂ) * I * ((α * β * γ : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η
            (multivariateHankelKernel ![α, β, γ] μ ![x, y, z]) := by
  have hmain := threeVarMittagLeffler_eq_mixed_subset hα₀ hα₂ hβ₀ hβ₂ hγ₀ hγ₂ hαβγ
    μ hε hη₁ hη₂ hη_βγ hη_αγ hη_αβ Finset.univ
    (fun l _ ↦ by
      fin_cases l
      · simpa [betaScale_fin3_0 hα₀.ne'] using hx
      · simpa [betaScale_fin3_1 hβ₀.ne'] using hy
      · simpa [betaScale_fin3_2 hγ₀.ne'] using hz)
    (fun j hj ↦ (hj (Finset.mem_univ j)).elim)
    (fun l _ i hil ↦ by
      fin_cases l <;> fin_cases i
      · exact absurd rfl hil
      · exact hpole_xy
      · exact hpole_xz
      · exact hpole_yx
      · exact absurd rfl hil
      · exact hpole_yz
      · exact hpole_zx
      · exact hpole_zy
      · exact absurd rfl hil)
  rw [hmain, Fin.sum_univ_three,
    residue_term_fin3_0, residue_term_fin3_1, residue_term_fin3_2]

end Papers.arxiv_2607_19103

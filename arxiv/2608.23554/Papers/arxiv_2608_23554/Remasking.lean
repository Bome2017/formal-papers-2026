module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.Setup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Remasking and Uniform Transition Semigroups, Jump Distributions, and Inflow Invariance

This module formalizes Appendix A (`appendix/remasking.tex`) and the single-coordinate transition,
jump distribution, and inflow invariance theory of Section 2.2 (`setting.tex`) and Appendix B
(`appendix/technical.tex`, `appendix/proofs_tech.tex`) of `arXiv:2608.23554v1`:

1. **Aggregated 3-state rate matrix $\mathcal{R}$ and $2 \times 2$ block $B$**: `remaskAggRate`,
`remaskSubmatrixB`, `remaskExpB`, and the matrix ODE
   $\frac{\mathrm{d}}{\mathrm{d}t} \exp(t B) = \exp(t B) B$.
2. **Jump distributions $\nu(t, b)$**:
   `uniformNu` ($\nu(t, b) = 1 / S$) and `remaskNu` (closed-form formula of Lemma 2), with
   nonnegativity and normalization $\sum_{b \in \mathcal{V}} \nu(t, b) = 1$.
3. **Single-coordinate transition probabilities**:
   `uniformTransition` and `remaskTransition` (Lemma 3), row-stochasticity, Chapman–Kolmogorov
   semigroup equations, Kolmogorov forward and backward differential equations, and the jump
   decomposition $\Pr(X_t^i = b \mid X_u^{-i} = x^{-i}) =
   \Pr(X_0^i = b \mid X_u^{-i} = x^{-i}) e^{-t} + \nu(t, b)(1 - e^{-t})$.
4. **Explicit leave-one-out sampling weights**:
   closed-form proportionality identities of Lemma 4 for $x_\ell^i \in [S]$,
   $x_\ell^i = \mathrm{REMASK}$, and $x_\ell^i = \mathrm{MASK}$, plus the uniform and masking
   ($p_M = 1$) specializations of Section 3.1.
5. **Probability inflow $\mathcal{F}(t, b)$ and conditional sum invariance**:
   Definition 3 (`coordInflow`), Lemma 6 (`uniformInflow`, `remaskInflow`, and
   $\nu(t, b) \ge \frac{1}{2} \mathcal{F}(t, b)$), and Lemma 7 (invariance of
   $\sum_{a \in \mathcal{V}} \mathcal{Q}(a, b) \Pr(X_t^i = a \mid \cdot) = \mathcal{F}(t, b)$
   under conditioning on $X_0^i = c$, on $X_u^{-i} = x^{-i}$, and under the estimated
   leave-one-out denoiser $\widehat{\Pr}$).

## Main declarations

- `Papers.arxiv_2608_23554.remaskAggRate`, `Papers.arxiv_2608_23554.remaskSubmatrixB`,
  `Papers.arxiv_2608_23554.remaskExpB`, `Papers.arxiv_2608_23554.exp_mul_remaskExpB`.
- `Papers.arxiv_2608_23554.uniformNu`, `Papers.arxiv_2608_23554.remaskNu`,
  `Papers.arxiv_2608_23554.sum_remaskNu`.
- `Papers.arxiv_2608_23554.uniformTransition`, `Papers.arxiv_2608_23554.remaskTransition`,
  `Papers.arxiv_2608_23554.remaskTransition_token_eq_nu`,
  `Papers.arxiv_2608_23554.remaskCondProb_eq_from_zero`,
  `Papers.arxiv_2608_23554.uniformCondProb_eq_from_zero`.
- `Papers.arxiv_2608_23554.remaskSamplingWeight`,
  `Papers.arxiv_2608_23554.remaskSamplingWeight_token`,
  `Papers.arxiv_2608_23554.remaskSamplingWeight_remask`,
  `Papers.arxiv_2608_23554.remaskSamplingWeight_mask`.
- `Papers.arxiv_2608_23554.coordInflow`, `Papers.arxiv_2608_23554.uniformInflow`,
  `Papers.arxiv_2608_23554.remaskInflow`,
  `Papers.arxiv_2608_23554.half_mul_remaskInflow_le_remaskNu`,
  `Papers.arxiv_2608_23554.sum_uniformQtok_mul_transition`,
  `Papers.arxiv_2608_23554.sum_remaskQtok_mul_transition`,
  `Papers.arxiv_2608_23554.sum_remaskQtok_mul_condProb`.

## Source correspondence

- `setting.tex`:
  - `\label{eq:def-nu}`, `\label{eq:pt-unif}` (lines 116–135):
    `uniformNu`, `remaskNu`, `remaskTransition_token_eq_nu`, `remaskCondProb_eq_from_zero`,
    `uniformCondProb_eq_from_zero`.
  - Lines 188–200: `uniformSamplingDist`, `maskSamplingDist`.
- `appendix/remasking.tex`:
  - `\label{lem:nu-remask}` and `\label{eq:matrix-exp}` (lines 3–66):
    `remaskAggRate`, `remaskSubmatrixB`, `remaskExpB`, `exp_mul_remaskExpB`, `remaskNu`,
    `remaskNu_eq_from_expB`, `sum_remaskNu`.
  - `\label{lem:cond-pr-remask}` (lines 68–87): `remaskTransition` and its case evaluation
    lemmas, `remaskTransition_mul`, `hasDerivAt_remaskTransition`.
  - `\label{lem:sampling-alg-exact-remask}` (lines 88–130): `remaskSamplingWeight`,
    `remaskSamplingWeight_token`, `remaskSamplingWeight_remask`, `remaskSamplingWeight_mask`.
- `appendix/technical.tex` & `appendix/proofs_tech.tex`:
  - `\label{eq:def-ftb}` (lines 48–54): `coordInflow`, `hasDerivAt_marginal_add_self_eq_inflow`.
  - `\label{lem:inflow-exact}` (lines 56–84): `uniformInflow`, `remaskInflow`,
    `coordInflow_uniform_eq`, `coordInflow_remask_eq`, `half_mul_remaskInflow_le_remaskNu`.
  - `\label{lem:sum-prob}` (lines 89–105, proved in `proofs_tech.tex` lines 120–145):
    `sum_uniformQtok_mul_transition`, `sum_uniformQtok_mul_condProb`,
    `sum_remaskQtok_mul_transition`, `sum_remaskQtok_mul_condProb`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Hyperbolic Sinc Function and 3-State Aggregated Matrix Exponential -/

section MatrixExp

/-- Continuous extension of $\frac{\sinh(\Delta \rho)}{\rho}$ at $\rho = 0$ (where $p_M = 1$):
equals $\Delta$ when $\rho = 0$ and $\frac{\sinh(\Delta \rho)}{\rho}$ when $\rho \neq 0$. -/
def sinhDiv (Δ ρ : ℝ) : ℝ :=
  if ρ = 0 then Δ else Real.sinh (Δ * ρ) / ρ

/-- Definitional unfolding of `sinhDiv`. -/
lemma sinhDiv_def (Δ ρ : ℝ) :
    sinhDiv Δ ρ = if ρ = 0 then Δ else Real.sinh (Δ * ρ) / ρ := rfl

@[simp, grind =]
lemma sinhDiv_zero_right (Δ : ℝ) : sinhDiv Δ 0 = Δ := by
  simp [sinhDiv]

@[simp, grind =]
lemma sinhDiv_of_ne_zero (Δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    sinhDiv Δ ρ = Real.sinh (Δ * ρ) / ρ := by
  simp [sinhDiv, hρ]

@[simp, grind =]
lemma sinhDiv_zero_left (ρ : ℝ) : sinhDiv 0 ρ = 0 := by
  by_cases hρ : ρ = 0 <;> simp [sinhDiv, hρ]

lemma mul_sq_sinhDiv (Δ ρ : ℝ) :
    ρ ^ 2 * sinhDiv Δ ρ = ρ * Real.sinh (Δ * ρ) := by
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · rw [sinhDiv_of_ne_zero Δ hρ]
    field_simp [hρ]

lemma hasDerivAt_sinhDiv (t ρ : ℝ) :
    HasDerivAt (fun s ↦ sinhDiv s ρ) (Real.cosh (t * ρ)) t := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp only [sinhDiv_zero_right, mul_zero, Real.cosh_zero]
    exact hasDerivAt_id t
  · have hfun : (fun s ↦ sinhDiv s ρ) = fun s ↦ Real.sinh (s * ρ) / ρ := by
      ext s; exact sinhDiv_of_ne_zero s hρ
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ s * ρ) ρ t := by
      simpa using (hasDerivAt_id t).mul_const ρ
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sinh (s * ρ)) (Real.cosh (t * ρ) * ρ) t :=
      HasDerivAt.sinh h1
    convert h2.div_const ρ using 1
    exact (mul_div_cancel_right₀ (Real.cosh (t * ρ)) hρ).symm

/-- Addition theorem for `sinhDiv`:
$\mathrm{sinhDiv}(u + v, \rho) = \mathrm{sinhDiv}(u, \rho) \cosh(v \rho) +
\cosh(u \rho) \mathrm{sinhDiv}(v, \rho)$. -/
theorem sinhDiv_add (u v ρ : ℝ) :
    sinhDiv (u + v) ρ =
      sinhDiv u ρ * Real.cosh (v * ρ) + Real.cosh (u * ρ) * sinhDiv v ρ := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp
  · simp only [sinhDiv_of_ne_zero _ hρ]
    rw [add_mul, Real.sinh_add]
    ring

/-- The 3-state aggregated rate matrix $\mathcal{R} = \begin{pmatrix} -1 & 1 - p_M & p_M \\
1 & -1 & 0 \\ 0 & 0 & 0 \end{pmatrix}$ on $\{[S], \mathrm{REMASK}, \mathrm{MASK}\}$ from the proof
of Lemma 2 (`appendix/remasking.tex`, line 18). -/
def remaskAggRate (pM : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, 1 - pM, pM], ![1, -1, 0], ![0, 0, 0]]

/-- The top-left $2 \times 2$ submatrix $B = \begin{pmatrix} -1 & 1 - p_M \\ 1 & -1 \end{pmatrix}$
of $\mathcal{R}$ (`appendix/remasking.tex`, line 26). -/
def remaskSubmatrixB (pM : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 1 - pM], ![1, -1]]

/-- The explicit matrix exponential $\exp(t B)$ of the top-left $2 \times 2$ block $B$, with
$\rho = \sqrt{1 - p_M}$ (`\label{eq:matrix-exp}`, `appendix/remasking.tex`, lines 31–45). -/
def remaskExpB (pM t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ρ := Real.sqrt (1 - pM)
  Real.exp (-t) • Matrix.of ![![Real.cosh (t * ρ), (1 - pM) * sinhDiv t ρ],
    ![sinhDiv t ρ, Real.cosh (t * ρ)]]

/-- Equation `\eqref{eq:matrix-exp}` (`appendix/remasking.tex`, lines 33–45):
for $0 \le p_M < 1$ with $\rho = \sqrt{1 - p_M} > 0$,
$e^t \exp(t B) = \cosh(t\rho) I + \frac{\sinh(t\rho)}{\rho}
\begin{pmatrix} 0 & 1 - p_M \\ 1 & 0 \end{pmatrix}$. -/
theorem exp_mul_remaskExpB {pM : ℝ} (hp1 : pM < 1) (t : ℝ) :
    let ρ := Real.sqrt (1 - pM)
    Real.exp t • remaskExpB pM t =
      Real.cosh (t * ρ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sinh (t * ρ) / ρ) • Matrix.of ![![0, 1 - pM], ![1, 0]] := by
  intro ρ
  have hρ : ρ ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hp1)).ne'
  have hexp : ∀ x : ℝ, Real.exp t * (Real.exp (-t) * x) = x := fun x ↦ by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [remaskExpB, ρ, sinhDiv_of_ne_zero t hρ, hexp]
  ring

end MatrixExp

/-! ### 2. Jump Distributions $\nu(t, b)$ and Lemma 2 -/

section JumpDistribution

/-- Single-coordinate jump distribution $\nu(t, b) = 1 / S$ of the uniform process
(`setting.tex`, line 128). -/
def uniformNu (S : ℕ) (_t : ℝ) (_b : Fin S) : ℝ :=
  (S : ℝ)⁻¹

/-- Definitional unfolding of `uniformNu`. -/
lemma uniformNu_def (S : ℕ) (t : ℝ) (b : Fin S) :
    uniformNu S t b = (S : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma uniformNu_apply (S : ℕ) (t : ℝ) (b : Fin S) :
    uniformNu S t b = (S : ℝ)⁻¹ := rfl

theorem sum_uniformNu (S : ℕ) [NeZero S] (t : ℝ) :
    ∑ b : Fin S, uniformNu S t b = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  simp [uniformNu, hS]

/-- Single-coordinate jump distribution $\nu(t, b)$ of the remasking process with parameter $p_M$
and $\rho = \sqrt{1 - p_M}$, as given in Lemma 2 (`\label{lem:nu-remask}`,
`appendix/remasking.tex`, lines 3–12). -/
def remaskNu (S : ℕ) (pM t : ℝ) (b : RemaskState S) : ℝ :=
  let ρ := Real.sqrt (1 - pM)
  (1 - Real.exp (-t))⁻¹ *
    match b with
    | .token _ => Real.exp (-t) / (S : ℝ) * (Real.cosh (t * ρ) - 1)
    | .remask => Real.exp (-t) * ρ * Real.sinh (t * ρ)
    | .mask => 1 - Real.exp (-t) * (Real.cosh (t * ρ) + ρ * Real.sinh (t * ρ))

/-- Definitional unfolding of `remaskNu`. -/
lemma remaskNu_def (S : ℕ) (pM t : ℝ) (b : RemaskState S) :
    let ρ := Real.sqrt (1 - pM)
    remaskNu S pM t b = (1 - Real.exp (-t))⁻¹ *
      match b with
      | .token _ => Real.exp (-t) / (S : ℝ) * (Real.cosh (t * ρ) - 1)
      | .remask => Real.exp (-t) * ρ * Real.sinh (t * ρ)
      | .mask => 1 - Real.exp (-t) * (Real.cosh (t * ρ) + ρ * Real.sinh (t * ρ)) := rfl

@[simp, grind =]
lemma remaskNu_token (S : ℕ) (pM t : ℝ) (a : Fin S) :
    remaskNu S pM t (.token a) =
      (1 - Real.exp (-t))⁻¹ *
        (Real.exp (-t) / (S : ℝ) * (Real.cosh (t * Real.sqrt (1 - pM)) - 1)) := rfl

@[simp, grind =]
lemma remaskNu_remask (S : ℕ) (pM t : ℝ) :
    remaskNu S pM t .remask =
      (1 - Real.exp (-t))⁻¹ *
        (Real.exp (-t) * Real.sqrt (1 - pM) * Real.sinh (t * Real.sqrt (1 - pM))) := rfl

@[simp, grind =]
lemma remaskNu_mask (S : ℕ) (pM t : ℝ) :
    remaskNu S pM t .mask =
      (1 - Real.exp (-t))⁻¹ *
        (1 - Real.exp (-t) *
          (Real.cosh (t * Real.sqrt (1 - pM)) +
            Real.sqrt (1 - pM) * Real.sinh (t * Real.sqrt (1 - pM)))) := rfl

/-- **Lemma 2 derivation from $\exp(t B)$** (`appendix/remasking.tex`,
lines 50–60): for $0 \le p_M \le 1$, $\nu(t, \mathrm{token}\, a) =
\frac{(\exp(t B))_{0, 0} - e^{-t}}{(1 - e^{-t}) S}$ and
$\nu(t, \mathrm{REMASK}) = \frac{(\exp(t B))_{0, 1}}{1 - e^{-t}}$. -/
theorem remaskNu_eq_from_expB (S : ℕ) {pM : ℝ} (hp1 : pM ≤ 1) (t : ℝ) (a : Fin S) :
    remaskNu S pM t (.token a) =
      (remaskExpB pM t 0 0 - Real.exp (-t)) / ((1 - Real.exp (-t)) * (S : ℝ)) ∧
    remaskNu S pM t .remask = remaskExpB pM t 0 1 / (1 - Real.exp (-t)) := by
  set ρ := Real.sqrt (1 - pM) with hρ_def
  have hρ_sq : 1 - pM = ρ ^ 2 := (Real.sq_sqrt (sub_nonneg.mpr hp1)).symm
  constructor
  · simp only [remaskNu_token, remaskExpB, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul, ← hρ_def]
    rw [div_mul_eq_div_div]
    ring
  · simp only [remaskNu_remask, remaskExpB, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ← hρ_def]
    rw [hρ_sq, mul_sq_sinhDiv t ρ]
    ring

/-- **Normalization of $\nu(t, \cdot)$ (`appendix/remasking.tex`, line 64)**:
$\nu(t, \mathrm{MASK}) + \nu(t, \mathrm{REMASK}) + \sum_{a \in [S]} \nu(t, \mathrm{token}\, a) = 1$
for all $t \neq 0$. -/
theorem sum_remaskNu (S : ℕ) [NeZero S] (pM : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∑ b : RemaskState S, remaskNu S pM t b = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  have hexp : 1 - Real.exp (-t) ≠ 0 := by
    intro h
    have h1 : Real.exp (-t) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact ht (neg_eq_zero.mp (Real.exp_injective h1))
  rw [sum_remaskState]
  simp only [remaskNu_token, remaskNu_remask, remaskNu_mask, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hS, hexp]
  ring

/-- At $p_M = 1$ (the masking process), $\nu(t, \mathrm{token}\, a) = 0$,
$\nu(t, \mathrm{REMASK}) = 0$, and $\nu(t, \mathrm{MASK}) = 1$ for $t \neq 0$. -/
theorem remaskNu_of_pM_eq_one (S : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (∀ a : Fin S, remaskNu S 1 t (.token a) = 0) ∧
      remaskNu S 1 t .remask = 0 ∧
      remaskNu S 1 t .mask = 1 := by
  have hexp : 1 - Real.exp (-t) ≠ 0 := by
    intro h
    have h1 : Real.exp (-t) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact ht (neg_eq_zero.mp (Real.exp_injective h1))
  refine ⟨fun a ↦ ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [inv_mul_cancel₀ hexp]

end JumpDistribution

/-! ### 3. Single-Coordinate Transition Probabilities and Lemma 3 -/

section Transitions

/-- Single-coordinate transition probability matrix $P_\Delta(a, b) = \Pr(X_\ell^i = b \mid
X_u^i = a)$ of the uniform process over an interval of length $\Delta = \ell - u \ge 0$. -/
def uniformTransition (S : ℕ) (Δ : ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun a b ↦
    Real.exp (-Δ) * (if a = b then 1 else 0) + (1 - Real.exp (-Δ)) * (S : ℝ)⁻¹

/-- Definitional unfolding of `uniformTransition`. -/
lemma uniformTransition_def (S : ℕ) (Δ : ℝ) :
    uniformTransition S Δ = Matrix.of fun a b ↦
      Real.exp (-Δ) * (if a = b then 1 else 0) + (1 - Real.exp (-Δ)) * (S : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma uniformTransition_apply (S : ℕ) (Δ : ℝ) (a b : Fin S) :
    uniformTransition S Δ a b =
      Real.exp (-Δ) * (if a = b then 1 else 0) + (1 - Real.exp (-Δ)) * (S : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma uniformTransition_zero (S : ℕ) :
    uniformTransition S 0 = 1 := by
  ext a b
  by_cases hab : a = b <;> simp [uniformTransition, Matrix.one_apply, hab]

theorem uniformTransition_nonneg (S : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (a b : Fin S) :
    0 ≤ uniformTransition S Δ a b := by
  rw [uniformTransition_apply]
  have hexp : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine add_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (mul_nonneg (by linarith) (by positivity))
  split_ifs <;> norm_num

theorem uniformTransition_pos (S : ℕ) [NeZero S] {Δ : ℝ} (hΔ : 0 < Δ) (a b : Fin S) :
    0 < uniformTransition S Δ a b := by
  rw [uniformTransition_apply]
  have hexp : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hS : 0 < (S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S)))
  have h1 : 0 ≤ Real.exp (-Δ) * (if a = b then 1 else 0) := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    split_ifs <;> norm_num
  linarith [mul_pos (sub_pos.mpr hexp) hS]

theorem sum_uniformTransition_row (S : ℕ) [NeZero S] (Δ : ℝ) (a : Fin S) :
    ∑ b : Fin S, uniformTransition S Δ a b = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  simp only [uniformTransition_apply, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ,
    ↓reduceIte, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hS]
  ring

/-- Chapman–Kolmogorov semigroup property for the uniform transition matrix:
$P_u P_v = P_{u + v}$. -/
theorem uniformTransition_mul (S : ℕ) [NeZero S] (u v : ℝ) :
    uniformTransition S u * uniformTransition S v = uniformTransition S (u + v) := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  ext a c
  simp only [Matrix.mul_apply, uniformTransition_apply]
  have h1 : (∑ b : Fin S,
      (Real.exp (-u) * (if a = b then 1 else 0) + (1 - Real.exp (-u)) * (S : ℝ)⁻¹) *
        (Real.exp (-v) * (if b = c then 1 else 0) + (1 - Real.exp (-v)) * (S : ℝ)⁻¹)) =
      Real.exp (-u) * Real.exp (-v) * (if a = c then 1 else 0) +
        (Real.exp (-u) * (1 - Real.exp (-v)) * (S : ℝ)⁻¹ +
          (1 - Real.exp (-u)) * Real.exp (-v) * (S : ℝ)⁻¹ +
          (S : ℝ) * ((1 - Real.exp (-u)) * (S : ℝ)⁻¹ * ((1 - Real.exp (-v)) * (S : ℝ)⁻¹))) := by
    simp_rw [add_mul, mul_add, sum_add_distrib]
    have ha : (∑ x : Fin S,
        Real.exp (-u) * (if a = x then 1 else 0) * (Real.exp (-v) * (if x = c then 1 else 0))) =
        Real.exp (-u) * Real.exp (-v) * (if a = c then 1 else 0) := by
      rw [sum_eq_single a]
      · simp
      · intro x _ hax; simp [hax.symm]
      · simp
    have hb : (∑ x : Fin S, Real.exp (-u) * (if a = x then 1 else 0) *
        ((1 - Real.exp (-v)) * (S : ℝ)⁻¹)) =
        Real.exp (-u) * (1 - Real.exp (-v)) * (S : ℝ)⁻¹ := by
      rw [sum_eq_single a]
      · simp [mul_assoc]
      · intro x _ hax; simp [hax.symm]
      · simp
    have hc : (∑ x : Fin S, (1 - Real.exp (-u)) * (S : ℝ)⁻¹ *
        (Real.exp (-v) * (if x = c then 1 else 0))) =
        (1 - Real.exp (-u)) * Real.exp (-v) * (S : ℝ)⁻¹ := by
      rw [sum_eq_single c]
      · simp; ring
      · intro x _ hxc; simp [hxc]
      · simp
    rw [ha, hb, hc]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, show -(u + v) = -u + -v by ring, Real.exp_add]
  field_simp [hS]
  ring

/-- Kolmogorov forward differential equation for `uniformTransition`:
$\frac{\mathrm{d}}{\mathrm{d}t} P_t(a, b) = (P_t Q)(a, b)$. -/
theorem hasDerivAt_uniformTransition (S : ℕ) [NeZero S] (t : ℝ) (a b : Fin S) :
    HasDerivAt (fun s ↦ uniformTransition S s a b)
      ((uniformTransition S t * coordRateMatrix (uniformQtok S)) a b) t := by
  rw [coordRateMatrix_eq_sub_one (sum_uniformQtok_row S)]
  have hrhs : (uniformTransition S t * (uniformQtok S - 1)) a b =
      -Real.exp (-t) * (if a = b then 1 else 0) + Real.exp (-t) * (S : ℝ)⁻¹ := by
    have hsum := sum_uniformTransition_row S t a
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
    simp only [uniformQtok_apply, ← sum_mul, hsum, one_mul]
    rw [uniformTransition_apply]
    ring
  rw [hrhs]
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h2 := (h1.mul_const (if a = b then (1 : ℝ) else 0)).add
    ((h1.const_sub 1).mul_const (S : ℝ)⁻¹)
  convert h2 using 1
  · ext s; simp [uniformTransition]
  · ring

/-- Single-coordinate transition probability matrix $\Pr(X_\ell^i = b \mid X_u^i = a)$ of the
remasking process over an interval of length $\Delta = \ell - u$, defined by the closed-form
expressions of Lemma 3 (`\label{lem:cond-pr-remask}`, `appendix/remasking.tex`, lines 68–84). -/
def remaskTransition (S : ℕ) (pM Δ : ℝ) : Matrix (RemaskState S) (RemaskState S) ℝ :=
  let ρ := Real.sqrt (1 - pM)
  Matrix.of fun a b ↦
    match a, b with
    | .token c, .token c' =>
        Real.exp (-Δ) * (if c = c' then 1 else 0) +
          Real.exp (-Δ) / (S : ℝ) * (Real.cosh (Δ * ρ) - 1)
    | .token _, .remask =>
        Real.exp (-Δ) * ρ * Real.sinh (Δ * ρ)
    | .token _, .mask =>
        1 - Real.exp (-Δ) * (Real.cosh (Δ * ρ) + ρ * Real.sinh (Δ * ρ))
    | .remask, .token _ =>
        Real.exp (-Δ) / (S : ℝ) * sinhDiv Δ ρ
    | .remask, .remask =>
        Real.exp (-Δ) * Real.cosh (Δ * ρ)
    | .remask, .mask =>
        1 - Real.exp (-Δ) * (Real.cosh (Δ * ρ) + sinhDiv Δ ρ)
    | .mask, .mask => 1
    | .mask, .token _ => 0
    | .mask, .remask => 0

/-- Definitional unfolding of `remaskTransition`. -/
lemma remaskTransition_def (S : ℕ) (pM Δ : ℝ) :
    let ρ := Real.sqrt (1 - pM)
    remaskTransition S pM Δ = Matrix.of fun a b ↦
      match a, b with
      | .token c, .token c' =>
          Real.exp (-Δ) * (if c = c' then 1 else 0) +
            Real.exp (-Δ) / (S : ℝ) * (Real.cosh (Δ * ρ) - 1)
      | .token _, .remask =>
          Real.exp (-Δ) * ρ * Real.sinh (Δ * ρ)
      | .token _, .mask =>
          1 - Real.exp (-Δ) * (Real.cosh (Δ * ρ) + ρ * Real.sinh (Δ * ρ))
      | .remask, .token _ =>
          Real.exp (-Δ) / (S : ℝ) * sinhDiv Δ ρ
      | .remask, .remask =>
          Real.exp (-Δ) * Real.cosh (Δ * ρ)
      | .remask, .mask =>
          1 - Real.exp (-Δ) * (Real.cosh (Δ * ρ) + sinhDiv Δ ρ)
      | .mask, .mask => 1
      | .mask, .token _ => 0
      | .mask, .remask => 0 := rfl

@[simp, grind =]
lemma remaskTransition_token_token (S : ℕ) (pM Δ : ℝ) (a b : Fin S) :
    remaskTransition S pM Δ (.token a) (.token b) =
      Real.exp (-Δ) * (if a = b then 1 else 0) +
        Real.exp (-Δ) / (S : ℝ) * (Real.cosh (Δ * Real.sqrt (1 - pM)) - 1) := rfl

@[simp, grind =]
lemma remaskTransition_token_remask (S : ℕ) (pM Δ : ℝ) (a : Fin S) :
    remaskTransition S pM Δ (.token a) .remask =
      Real.exp (-Δ) * Real.sqrt (1 - pM) * Real.sinh (Δ * Real.sqrt (1 - pM)) := rfl

@[simp, grind =]
lemma remaskTransition_token_mask (S : ℕ) (pM Δ : ℝ) (a : Fin S) :
    remaskTransition S pM Δ (.token a) .mask =
      1 - Real.exp (-Δ) *
        (Real.cosh (Δ * Real.sqrt (1 - pM)) +
          Real.sqrt (1 - pM) * Real.sinh (Δ * Real.sqrt (1 - pM))) := rfl

@[simp, grind =]
lemma remaskTransition_remask_token (S : ℕ) (pM Δ : ℝ) (b : Fin S) :
    remaskTransition S pM Δ .remask (.token b) =
      Real.exp (-Δ) / (S : ℝ) * sinhDiv Δ (Real.sqrt (1 - pM)) := rfl

@[simp, grind =]
lemma remaskTransition_remask_remask (S : ℕ) (pM Δ : ℝ) :
    remaskTransition S pM Δ .remask .remask =
      Real.exp (-Δ) * Real.cosh (Δ * Real.sqrt (1 - pM)) := rfl

@[simp, grind =]
lemma remaskTransition_remask_mask (S : ℕ) (pM Δ : ℝ) :
    remaskTransition S pM Δ .remask .mask =
      1 - Real.exp (-Δ) *
        (Real.cosh (Δ * Real.sqrt (1 - pM)) + sinhDiv Δ (Real.sqrt (1 - pM))) := rfl

@[simp, grind =]
lemma remaskTransition_mask_token (S : ℕ) (pM Δ : ℝ) (b : Fin S) :
    remaskTransition S pM Δ .mask (.token b) = 0 := rfl

@[simp, grind =]
lemma remaskTransition_mask_remask (S : ℕ) (pM Δ : ℝ) :
    remaskTransition S pM Δ .mask .remask = 0 := rfl

@[simp, grind =]
lemma remaskTransition_mask_mask (S : ℕ) (pM Δ : ℝ) :
    remaskTransition S pM Δ .mask .mask = 1 := rfl

/-- **Lemma 3 for $0 < p_M < 1$** (`appendix/remasking.tex`,
lines 68–84): when $\rho = \sqrt{1 - p_M} > 0$, the transitions from $\mathrm{REMASK}$ have the
literal $\frac{\sinh(\Delta \rho)}{\rho}$ form. -/
theorem remaskTransition_remask_of_lt_one (S : ℕ) {pM : ℝ} (hp1 : pM < 1) (Δ : ℝ) (b : Fin S) :
    let ρ := Real.sqrt (1 - pM)
    remaskTransition S pM Δ .remask (.token b) =
      Real.exp (-Δ) / (S : ℝ) * (Real.sinh (Δ * ρ) / ρ) ∧
    remaskTransition S pM Δ .remask .mask =
      1 - Real.exp (-Δ) * (Real.cosh (Δ * ρ) + Real.sinh (Δ * ρ) / ρ) := by
  intro ρ
  have hρ : ρ ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hp1)).ne'
  simp [ρ, sinhDiv_of_ne_zero Δ hρ]

@[simp, grind =]
theorem remaskTransition_zero (S : ℕ) (pM : ℝ) :
    remaskTransition S pM 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp [remaskTransition, Matrix.one_apply]

theorem sum_remaskTransition_row (S : ℕ) [NeZero S] (pM Δ : ℝ) (a : RemaskState S) :
    ∑ b : RemaskState S, remaskTransition S pM Δ a b = 1 := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  rw [sum_remaskState]
  cases a with
  | token c =>
    simp only [remaskTransition_token_token, remaskTransition_token_remask,
      remaskTransition_token_mask, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hS]
    ring
  | remask =>
    simp only [remaskTransition_remask_token, remaskTransition_remask_remask,
      remaskTransition_remask_mask, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hS]
    ring
  | mask =>
    simp

/-- Chapman–Kolmogorov semigroup property for `remaskTransition`:
$P_u P_v = P_{u + v}$ for $p_M \le 1$. -/
theorem remaskTransition_mul (S : ℕ) [NeZero S] {pM : ℝ} (hp1 : pM ≤ 1) (u v : ℝ) :
    remaskTransition S pM u * remaskTransition S pM v = remaskTransition S pM (u + v) := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  set ρ := Real.sqrt (1 - pM) with hρ_def
  have hρ_sq : 1 - pM = ρ ^ 2 := (Real.sq_sqrt (sub_nonneg.mpr hp1)).symm
  have hexp : Real.exp (-(u + v)) = Real.exp (-u) * Real.exp (-v) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcosh : Real.cosh ((u + v) * ρ) =
      Real.cosh (u * ρ) * Real.cosh (v * ρ) + Real.sinh (u * ρ) * Real.sinh (v * ρ) := by
    rw [add_mul, Real.cosh_add]
  have hsinh : Real.sinh ((u + v) * ρ) =
      Real.sinh (u * ρ) * Real.cosh (v * ρ) + Real.cosh (u * ρ) * Real.sinh (v * ρ) := by
    rw [add_mul, Real.sinh_add]
  have hsinhDiv : sinhDiv (u + v) ρ =
      sinhDiv u ρ * Real.cosh (v * ρ) + Real.cosh (u * ρ) * sinhDiv v ρ :=
    sinhDiv_add u v ρ
  have hmul_sinh : ρ * sinhDiv v ρ = Real.sinh (v * ρ) := by
    by_cases hρ : ρ = 0
    · simp [hρ]
    · rw [sinhDiv_of_ne_zero v hρ, mul_div_cancel₀ _ hρ]
  have hmul_sinh_u : ρ * sinhDiv u ρ = Real.sinh (u * ρ) := by
    by_cases hρ : ρ = 0
    · simp [hρ]
    · rw [sinhDiv_of_ne_zero u hρ, mul_div_cancel₀ _ hρ]
  ext a b
  rw [Matrix.mul_apply, sum_remaskState]
  cases a <;> cases b
  · rename_i c c'
    simp only [remaskTransition_token_token, remaskTransition_token_remask,
      remaskTransition_token_mask, remaskTransition_remask_token, remaskTransition_mask_token,
      ← hρ_def, mul_zero, add_zero]
    have hsum : (∑ x : Fin S,
        (Real.exp (-u) * (if c = x then 1 else 0) +
          Real.exp (-u) / (S : ℝ) * (Real.cosh (u * ρ) - 1)) *
        (Real.exp (-v) * (if x = c' then 1 else 0) +
          Real.exp (-v) / (S : ℝ) * (Real.cosh (v * ρ) - 1))) =
        Real.exp (-u) * Real.exp (-v) * (if c = c' then 1 else 0) +
          Real.exp (-u) * (Real.exp (-v) / (S : ℝ) * (Real.cosh (v * ρ) - 1)) +
          (Real.exp (-u) / (S : ℝ) * (Real.cosh (u * ρ) - 1)) * Real.exp (-v) +
          (S : ℝ) * ((Real.exp (-u) / (S : ℝ) * (Real.cosh (u * ρ) - 1)) *
            (Real.exp (-v) / (S : ℝ) * (Real.cosh (v * ρ) - 1))) := by
      simp_rw [add_mul, mul_add, sum_add_distrib]
      have ha : (∑ x : Fin S,
          Real.exp (-u) * (if c = x then 1 else 0) *
            (Real.exp (-v) * (if x = c' then 1 else 0))) =
          Real.exp (-u) * Real.exp (-v) * (if c = c' then 1 else 0) := by
        rw [sum_eq_single c]
        · simp
        · intro x _ hcx; simp [hcx.symm]
        · simp
      have hb : (∑ x : Fin S, Real.exp (-u) * (if c = x then 1 else 0) *
          (Real.exp (-v) / (S : ℝ) * (Real.cosh (v * ρ) - 1))) =
          Real.exp (-u) * (Real.exp (-v) / (S : ℝ) * (Real.cosh (v * ρ) - 1)) := by
        rw [sum_eq_single c]
        · simp
        · intro x _ hcx; simp [hcx.symm]
        · simp
      have hc : (∑ x : Fin S,
          Real.exp (-u) / (S : ℝ) * (Real.cosh (u * ρ) - 1) *
            (Real.exp (-v) * (if x = c' then 1 else 0))) =
          Real.exp (-u) / (S : ℝ) * (Real.cosh (u * ρ) - 1) * Real.exp (-v) := by
        rw [sum_eq_single c']
        · simp
        · intro x _ hxc; simp [hxc]
        · simp
      rw [ha, hb, hc]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, hexp, hcosh]
    have hterm : Real.exp (-u) * ρ * Real.sinh (u * ρ) * (Real.exp (-v) / (S : ℝ) * sinhDiv v ρ) =
        Real.exp (-u) * Real.exp (-v) / (S : ℝ) * Real.sinh (u * ρ) * (ρ * sinhDiv v ρ) := by ring
    rw [hterm, hmul_sinh]
    field_simp [hS]
    ring
  · rename_i c
    simp only [remaskTransition_token_token, remaskTransition_token_remask,
      remaskTransition_token_mask, remaskTransition_remask_remask, remaskTransition_mask_remask,
      ← hρ_def, mul_zero, add_zero, ← sum_mul, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ,
      ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsinh]
    field_simp [hS]
    ring
  · rename_i c
    simp only [remaskTransition_token_token, remaskTransition_token_remask,
      remaskTransition_token_mask, remaskTransition_remask_mask, remaskTransition_mask_mask,
      ← hρ_def, mul_one, ← sum_mul, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hcosh, hsinh]
    have hterm : Real.exp (-u) * ρ * Real.sinh (u * ρ) *
        (1 - Real.exp (-v) * (Real.cosh (v * ρ) + sinhDiv v ρ)) =
        Real.exp (-u) * ρ * Real.sinh (u * ρ) -
          Real.exp (-u) * Real.exp (-v) * ρ * Real.sinh (u * ρ) * Real.cosh (v * ρ) -
          Real.exp (-u) * Real.exp (-v) * Real.sinh (u * ρ) * (ρ * sinhDiv v ρ) := by ring
    rw [hterm, hmul_sinh]
    field_simp [hS]
    ring
  · rename_i c'
    simp only [remaskTransition_remask_token, remaskTransition_token_token,
      remaskTransition_remask_remask, remaskTransition_remask_mask, remaskTransition_mask_token,
      ← hρ_def, mul_zero, add_zero, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsinhDiv]
    field_simp [hS]
    ring
  · simp only [remaskTransition_remask_token, remaskTransition_token_remask,
      remaskTransition_remask_remask, remaskTransition_remask_mask, remaskTransition_mask_remask,
      ← hρ_def, mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hcosh]
    have hterm : (S : ℝ) * (Real.exp (-u) / (S : ℝ) * sinhDiv u ρ *
        (Real.exp (-v) * ρ * Real.sinh (v * ρ))) =
        Real.exp (-u) * Real.exp (-v) * (ρ * sinhDiv u ρ) * Real.sinh (v * ρ) := by
      field_simp [hS]
    rw [hterm, hmul_sinh_u]
    ring
  · simp only [remaskTransition_remask_token, remaskTransition_token_mask,
      remaskTransition_remask_remask, remaskTransition_remask_mask, remaskTransition_mask_mask,
      ← hρ_def, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hcosh, hsinhDiv]
    have hterm : (S : ℝ) * (Real.exp (-u) / (S : ℝ) * sinhDiv u ρ *
        (1 - Real.exp (-v) * (Real.cosh (v * ρ) + ρ * Real.sinh (v * ρ)))) =
        Real.exp (-u) * sinhDiv u ρ -
          Real.exp (-u) * Real.exp (-v) * sinhDiv u ρ * Real.cosh (v * ρ) -
          Real.exp (-u) * Real.exp (-v) * (ρ * sinhDiv u ρ) * Real.sinh (v * ρ) := by
      field_simp [hS]
      ring
    rw [hterm, hmul_sinh_u]
    ring
  · simp
  · simp
  · simp

/-- Kolmogorov forward differential equation for `remaskTransition`:
$\frac{\mathrm{d}}{\mathrm{d}t} P_t(a, b) = (P_t Q)(a, b)$ for $p_M \le 1$. -/
theorem hasDerivAt_remaskTransition (S : ℕ) [NeZero S] {pM : ℝ} (hp1 : pM ≤ 1)
    (t : ℝ) (a b : RemaskState S) :
    HasDerivAt (fun s ↦ remaskTransition S pM s a b)
      ((remaskTransition S pM t * coordRateMatrix (remaskQtok S pM)) a b) t := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  set ρ := Real.sqrt (1 - pM) with hρ_def
  have hρ_sq : 1 - pM = ρ ^ 2 := (Real.sq_sqrt (sub_nonneg.mpr hp1)).symm
  rw [coordRateMatrix_eq_sub_one (sum_remaskQtok_row S pM)]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hlin : HasDerivAt (fun s : ℝ ↦ s * ρ) ρ t := by
    simpa using (hasDerivAt_id t).mul_const ρ
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (s * ρ)) (Real.sinh (t * ρ) * ρ) t :=
    HasDerivAt.cosh hlin
  have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (s * ρ)) (Real.cosh (t * ρ) * ρ) t :=
    HasDerivAt.sinh hlin
  have hsinhDiv : HasDerivAt (fun s : ℝ ↦ sinhDiv s ρ) (Real.cosh (t * ρ)) t :=
    hasDerivAt_sinhDiv t ρ
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, sum_remaskState]
  cases a <;> cases b
  · rename_i c c'
    simp only [remaskTransition_token_token, remaskQtok_token_token, mul_zero, sum_const_zero,
      remaskTransition_token_remask, remaskQtok_remask_token, remaskTransition_token_mask,
      remaskQtok_mask_token, ← hρ_def, add_zero, zero_add]
    have hd := (hexp.mul_const (if c = c' then (1 : ℝ) else 0)).add
      ((hexp.div_const (S : ℝ)).mul (hcosh.sub_const 1))
    convert hd using 1
    ring
  · rename_i c
    simp only [remaskTransition_token_token, remaskQtok_token_remask,
      remaskTransition_token_remask, remaskQtok_remask_remask, mul_zero,
      remaskTransition_token_mask, remaskQtok_mask_remask, ← hρ_def, add_zero, ← sum_mul,
      sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hd := (hexp.mul_const ρ).mul hsinh
    convert hd using 1
    rw [hρ_sq]
    field_simp [hS]
    ring
  · rename_i c
    simp only [remaskTransition_token_token, remaskQtok_token_mask,
      remaskTransition_token_remask, remaskQtok_remask_mask, mul_zero,
      remaskTransition_token_mask, remaskQtok_mask_mask, ← hρ_def, mul_one, add_zero, ← sum_mul,
      sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hd := (hexp.mul (hcosh.add (hsinh.const_mul ρ))).const_sub 1
    convert hd using 1
    dsimp only [Pi.add_apply]
    have hpM : pM = 1 - ρ ^ 2 := by linarith
    rw [hpM]
    field_simp [hS]
    ring
  · rename_i c'
    simp only [remaskTransition_remask_token, remaskQtok_token_token, mul_zero, sum_const_zero,
      remaskTransition_remask_remask, remaskQtok_remask_token, remaskTransition_remask_mask,
      remaskQtok_mask_token, ← hρ_def, add_zero, zero_add]
    have hd := (hexp.div_const (S : ℝ)).mul hsinhDiv
    convert hd using 1
    ring
  · simp only [remaskTransition_remask_token, remaskQtok_token_remask,
      remaskTransition_remask_remask, remaskQtok_remask_remask, mul_zero,
      remaskTransition_remask_mask, remaskQtok_mask_remask, ← hρ_def, add_zero, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd := hexp.mul hcosh
    convert hd using 1
    have hmul : (S : ℝ) * (Real.exp (-t) / (S : ℝ) * sinhDiv t ρ * (1 - pM)) =
        Real.exp (-t) * (ρ ^ 2 * sinhDiv t ρ) := by
      rw [hρ_sq]
      field_simp [hS]
    rw [hmul, mul_sq_sinhDiv t ρ]
    ring
  · simp only [remaskTransition_remask_token, remaskQtok_token_mask,
      remaskTransition_remask_remask, remaskQtok_remask_mask, mul_zero,
      remaskTransition_remask_mask, remaskQtok_mask_mask, ← hρ_def, mul_one, add_zero, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd := (hexp.mul (hcosh.add hsinhDiv)).const_sub 1
    convert hd using 1
    dsimp only [Pi.add_apply]
    have hmul : (S : ℝ) * (Real.exp (-t) / (S : ℝ) * sinhDiv t ρ * pM) =
        Real.exp (-t) * sinhDiv t ρ - Real.exp (-t) * (ρ ^ 2 * sinhDiv t ρ) := by
      have hpM : pM = 1 - ρ ^ 2 := by linarith
      rw [hpM]
      field_simp [hS]
    rw [hmul, mul_sq_sinhDiv t ρ]
    ring
  · simp [hasDerivAt_const]
  · simp [hasDerivAt_const]
  · simp [hasDerivAt_const]

/-- **Single-coordinate jump decomposition for the remasking process**
(`appendix/remasking.tex`, lines 50–65, and `appendix/proofs_tech.tex`, line 125):
for any initial token $c \in [S]$, target state $b \in \mathcal{V}$, and time $t \neq 0$,
$\Pr(X_t^i = b \mid X_0^i = \mathrm{token}\, c) =
\mathbf{1}\{\mathrm{token}\, c = b\} e^{-t} + \nu(t, b)(1 - e^{-t})$. -/
theorem remaskTransition_token_eq_nu (S : ℕ) (pM : ℝ) {t : ℝ} (ht : t ≠ 0)
    (c : Fin S) (b : RemaskState S) :
    remaskTransition S pM t (.token c) b =
      (if RemaskState.token c = b then 1 else 0) * Real.exp (-t) +
        remaskNu S pM t b * (1 - Real.exp (-t)) := by
  have hexp : 1 - Real.exp (-t) ≠ 0 := by
    intro h
    have h1 : Real.exp (-t) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact ht (neg_eq_zero.mp (Real.exp_injective h1))
  have hcancel : ∀ x : ℝ, (1 - Real.exp (-t))⁻¹ * x * (1 - Real.exp (-t)) = x := fun x ↦ by
    rw [mul_right_comm, inv_mul_cancel₀ hexp, one_mul]
  cases b with
  | token c' =>
    simp only [remaskTransition_token_token, RemaskState.token.injEq, remaskNu_token]
    rw [hcancel, mul_comm (if c = c' then 1 else 0)]
  | remask =>
    simp only [remaskTransition_token_remask, reduceCtorEq, ↓reduceIte, zero_mul, zero_add,
      remaskNu_remask]
    rw [hcancel]
  | mask =>
    simp only [remaskTransition_token_mask, reduceCtorEq, ↓reduceIte, zero_mul, zero_add,
      remaskNu_mask]
    rw [hcancel]

/-- **Equation `\eqref{eq:pr-t-from-pr-0}` (`setting.tex`, line 123) for the remasking process**:
given any conditional distribution $p_0 : \mathrm{Fin}\, S \to \mathbb{R}$ of $X_0^i$ summing to
$1$, the induced time-$t$ conditional distribution
$p_t(b) = \sum_{c \in [S]} p_0(c) \Pr(X_t^i = b \mid X_0^i = \mathrm{token}\, c)$ satisfies
$p_t(b) = p_0(b) e^{-t} + \nu(t, b)(1 - e^{-t})$. -/
theorem remaskCondProb_eq_from_zero (S : ℕ) (pM : ℝ) {t : ℝ} (ht : t ≠ 0)
    {p0 : Fin S → ℝ} (hp0 : ∑ c : Fin S, p0 c = 1) (b : RemaskState S) :
    ∑ c : Fin S, p0 c * remaskTransition S pM t (.token c) b =
      (match b with | .token c => p0 c | _ => 0) * Real.exp (-t) +
        remaskNu S pM t b * (1 - Real.exp (-t)) := by
  simp_rw [remaskTransition_token_eq_nu S pM ht, mul_add, sum_add_distrib, ← sum_mul, hp0, one_mul]
  congr 1
  cases b with
  | token c' =>
    simp only [RemaskState.token.injEq]
    rw [sum_eq_single c']
    · simp
    · intro c _ hne; simp [hne]
    · simp
  | remask => simp
  | mask => simp

/-- **Equation `\eqref{eq:pt-unif}` (`setting.tex`, line 131) for the uniform process**:
given any conditional distribution $p_0 : \mathrm{Fin}\, S \to \mathbb{R}$ summing to $1$,
$\sum_{c \in [S]} p_0(c) \Pr(X_t^i = b \mid X_0^i = c) =
p_0(b) e^{-t} + \frac{1}{S}(1 - e^{-t})$. -/
theorem uniformCondProb_eq_from_zero (S : ℕ) (t : ℝ) {p0 : Fin S → ℝ}
    (hp0 : ∑ c : Fin S, p0 c = 1) (b : Fin S) :
    ∑ c : Fin S, p0 c * uniformTransition S t c b =
      p0 b * Real.exp (-t) + (S : ℝ)⁻¹ * (1 - Real.exp (-t)) := by
  simp_rw [uniformTransition_apply, mul_add, sum_add_distrib, ← sum_mul, hp0, one_mul]
  have h1 : (∑ c : Fin S, p0 c * (Real.exp (-t) * (if c = b then 1 else 0))) =
      p0 b * Real.exp (-t) := by
    rw [sum_eq_single b]
    · simp
    · intro c _ hne; simp [hne]
    · simp
  rw [h1]
  ring

end Transitions

/-! ### 4. Explicit Leave-One-Out Sampling Weights and Lemma 4 -/

section SamplingWeights

/-- The unnormalized leave-one-out sampling weight of Equation `\eqref{eq:sampling-alg}`
(`setting.tex`, line 176, and `appendix/remasking.tex`, line 93) for the remasking process:
$\Pr(X_\ell^i = x_\ell^i \mid X_u^i = b)
\left(\widehat{\Pr}(X_0^i = b \mid X_\ell^{-i} = x_\ell^{-i}) e^{-u} +
\nu(u, b)(1 - e^{-u})\right)$. -/
def remaskSamplingWeight (S : ℕ) (pM u Δ : ℝ) (p0Hat : Fin S → ℝ)
    (xEll : RemaskState S) (b : RemaskState S) : ℝ :=
  remaskTransition S pM Δ b xEll *
    ((match b with | .token c => p0Hat c | _ => 0) * Real.exp (-u) +
      remaskNu S pM u b * (1 - Real.exp (-u)))

/-- Definitional unfolding of `remaskSamplingWeight`. -/
lemma remaskSamplingWeight_def (S : ℕ) (pM u Δ : ℝ) (p0Hat : Fin S → ℝ)
    (xEll : RemaskState S) (b : RemaskState S) :
    remaskSamplingWeight S pM u Δ p0Hat xEll b =
      remaskTransition S pM Δ b xEll *
        ((match b with | .token c => p0Hat c | _ => 0) * Real.exp (-u) +
          remaskNu S pM u b * (1 - Real.exp (-u))) := rfl

private lemma one_sub_exp_neg_ne_zero {u : ℝ} (hu : u ≠ 0) :
    1 - Real.exp (-u) ≠ 0 := by
  intro h
  have h1 : Real.exp (-u) = Real.exp 0 := by rw [Real.exp_zero]; linarith
  exact hu (neg_eq_zero.mp (Real.exp_injective h1))

/-- **Lemma 4, Case 1 (`\label{lem:sampling-alg-exact-remask}`, `appendix/remasking.tex`,
lines 95–104)**: for $x_\ell^i = \mathrm{token}\, a$, the sampling weight equals $e^{-(u + \Delta)}$
times the closed-form proportionality expression of Lemma 4. -/
theorem remaskSamplingWeight_token (S : ℕ) (pM : ℝ)
    {u : ℝ} (hu : u ≠ 0) (Δ : ℝ) (p0Hat : Fin S → ℝ) (a : Fin S) (b : RemaskState S) :
    let ρ := Real.sqrt (1 - pM)
    remaskSamplingWeight S pM u Δ p0Hat (.token a) b =
      Real.exp (-(u + Δ)) *
        match b with
        | .token c =>
            (p0Hat c + (Real.cosh (u * ρ) - 1) / (S : ℝ)) *
              ((if c = a then 1 else 0) + (Real.cosh (Δ * ρ) - 1) / (S : ℝ))
        | .remask =>
            (S : ℝ)⁻¹ * Real.sinh (u * ρ) * Real.sinh (Δ * ρ)
        | .mask => 0 := by
  intro ρ
  have hexp_u : 1 - Real.exp (-u) ≠ 0 := one_sub_exp_neg_ne_zero hu
  have hcancel : ∀ x : ℝ, (1 - Real.exp (-u))⁻¹ * x * (1 - Real.exp (-u)) = x := fun x ↦ by
    rw [mul_right_comm, inv_mul_cancel₀ hexp_u, one_mul]
  have hexp_add : Real.exp (-(u + Δ)) = Real.exp (-u) * Real.exp (-Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  cases b with
  | token c =>
    simp only [remaskSamplingWeight, remaskTransition_token_token, remaskNu_token]
    rw [hcancel, hexp_add]
    ring
  | remask =>
    simp only [remaskSamplingWeight, remaskTransition_remask_token, zero_mul, zero_add,
      remaskNu_remask]
    rw [hcancel, hexp_add]
    have hmul : Real.exp (-Δ) / (S : ℝ) * sinhDiv Δ ρ *
        (Real.exp (-u) * ρ * Real.sinh (u * ρ)) =
        Real.exp (-u) * Real.exp (-Δ) * ((S : ℝ)⁻¹ * Real.sinh (u * ρ) * (ρ * sinhDiv Δ ρ)) := by
      ring
    rw [hmul]
    by_cases hρ : ρ = 0
    · simp [hρ]
    · rw [sinhDiv_of_ne_zero Δ hρ, mul_div_cancel₀ _ hρ]
  | mask =>
    simp [remaskSamplingWeight]

/-- **Lemma 4, Case 2 (`\label{lem:sampling-alg-exact-remask}`, `appendix/remasking.tex`,
lines 105–114)**: for $x_\ell^i = \mathrm{REMASK}$, the sampling weight equals $e^{-(u + \Delta)}$
times the closed-form proportionality expression of Lemma 4. -/
theorem remaskSamplingWeight_remask (S : ℕ) (pM : ℝ) {u : ℝ} (hu : u ≠ 0) (Δ : ℝ)
    (p0Hat : Fin S → ℝ) (b : RemaskState S) :
    let ρ := Real.sqrt (1 - pM)
    remaskSamplingWeight S pM u Δ p0Hat .remask b =
      Real.exp (-(u + Δ)) *
        match b with
        | .token c =>
            (p0Hat c + (Real.cosh (u * ρ) - 1) / (S : ℝ)) * (ρ * Real.sinh (Δ * ρ))
        | .remask =>
            ρ * Real.sinh (u * ρ) * Real.cosh (Δ * ρ)
        | .mask => 0 := by
  intro ρ
  have hexp_u : 1 - Real.exp (-u) ≠ 0 := one_sub_exp_neg_ne_zero hu
  have hcancel : ∀ x : ℝ, (1 - Real.exp (-u))⁻¹ * x * (1 - Real.exp (-u)) = x := fun x ↦ by
    rw [mul_right_comm, inv_mul_cancel₀ hexp_u, one_mul]
  have hexp_add : Real.exp (-(u + Δ)) = Real.exp (-u) * Real.exp (-Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  cases b with
  | token c =>
    simp only [remaskSamplingWeight, remaskTransition_token_remask, remaskNu_token]
    rw [hcancel, hexp_add]
    ring
  | remask =>
    simp only [remaskSamplingWeight, remaskTransition_remask_remask, zero_mul, zero_add,
      remaskNu_remask]
    rw [hcancel, hexp_add]
    ring
  | mask =>
    simp [remaskSamplingWeight]

/-- **Lemma 4, Case 3 (`\label{lem:sampling-alg-exact-remask}`, `appendix/remasking.tex`,
lines 115–124)**: for $x_\ell^i = \mathrm{MASK}$, the sampling weight equals the closed-form
expression of Lemma 4. -/
theorem remaskSamplingWeight_mask (S : ℕ) (pM : ℝ) {u : ℝ} (hu : u ≠ 0) (Δ : ℝ)
    (p0Hat : Fin S → ℝ) (b : RemaskState S) :
    let ρ := Real.sqrt (1 - pM)
    remaskSamplingWeight S pM u Δ p0Hat .mask b =
      match b with
      | .token c =>
          Real.exp (-u) * (p0Hat c + (Real.cosh (u * ρ) - 1) / (S : ℝ)) *
            (1 - Real.exp (-Δ) * (Real.cosh (Δ * ρ) + ρ * Real.sinh (Δ * ρ)))
      | .remask =>
          Real.exp (-u) * ρ * Real.sinh (u * ρ) *
            (1 - Real.exp (-Δ) * (Real.cosh (Δ * ρ) + sinhDiv Δ ρ))
      | .mask =>
          1 - Real.exp (-u) * (Real.cosh (u * ρ) + ρ * Real.sinh (u * ρ)) := by
  intro ρ
  have hexp_u : 1 - Real.exp (-u) ≠ 0 := one_sub_exp_neg_ne_zero hu
  have hcancel : ∀ x : ℝ, (1 - Real.exp (-u))⁻¹ * x * (1 - Real.exp (-u)) = x := fun x ↦ by
    rw [mul_right_comm, inv_mul_cancel₀ hexp_u, one_mul]
  cases b with
  | token c =>
    simp only [remaskSamplingWeight, remaskTransition_token_mask, remaskNu_token]
    rw [hcancel]
    ring
  | remask =>
    simp only [remaskSamplingWeight, remaskTransition_remask_mask, zero_mul, zero_add,
      remaskNu_remask]
    rw [hcancel]
    ring
  | mask =>
    simp only [remaskSamplingWeight, remaskTransition_mask_mask, one_mul, zero_mul, zero_add,
      remaskNu_mask]
    rw [hcancel]

/-- Explicit normalized sampling distribution $\widehat{\mu}_i(b)$ for the uniform process
(`setting.tex`, lines 189–192). -/
def uniformSamplingDist (S : ℕ) (u ℓ : ℝ) (p0Hat : Fin S → ℝ) (xEll b : Fin S) : ℝ :=
  ((if b = xEll then 1 else 0) * Real.exp (-(ℓ - u)) + (1 - Real.exp (-(ℓ - u))) / (S : ℝ)) *
    (p0Hat b * Real.exp (-u) + (1 - Real.exp (-u)) / (S : ℝ)) /
    (p0Hat xEll * Real.exp (-ℓ) + (1 - Real.exp (-ℓ)) / (S : ℝ))

/-- Definitional unfolding of `uniformSamplingDist`. -/
lemma uniformSamplingDist_def (S : ℕ) (u ℓ : ℝ) (p0Hat : Fin S → ℝ) (xEll b : Fin S) :
    uniformSamplingDist S u ℓ p0Hat xEll b =
      ((if b = xEll then 1 else 0) * Real.exp (-(ℓ - u)) + (1 - Real.exp (-(ℓ - u))) / (S : ℝ)) *
        (p0Hat b * Real.exp (-u) + (1 - Real.exp (-u)) / (S : ℝ)) /
        (p0Hat xEll * Real.exp (-ℓ) + (1 - Real.exp (-ℓ)) / (S : ℝ)) := rfl

/-- The uniform sampling distribution `uniformSamplingDist` is the normalized form of Equation
`\eqref{eq:sampling-alg}` (`setting.tex`, lines 176 and 189–192), and sums to $1$ over
$b \in [S]$. -/
theorem uniformSamplingDist_eq_and_sum (S : ℕ) [NeZero S] (u ℓ : ℝ) {p0Hat : Fin S → ℝ}
    (hp0 : ∑ b : Fin S, p0Hat b = 1) (xEll : Fin S)
    (hden : p0Hat xEll * Real.exp (-ℓ) + (1 - Real.exp (-ℓ)) / (S : ℝ) ≠ 0) :
    (∀ b : Fin S,
      uniformSamplingDist S u ℓ p0Hat xEll b =
        uniformTransition S (ℓ - u) b xEll *
          (p0Hat b * Real.exp (-u) + uniformNu S u b * (1 - Real.exp (-u))) /
          (p0Hat xEll * Real.exp (-ℓ) + (1 - Real.exp (-ℓ)) / (S : ℝ))) ∧
      ∑ b : Fin S, uniformSamplingDist S u ℓ p0Hat xEll b = 1 := by
  have hpoint : ∀ b : Fin S,
      uniformSamplingDist S u ℓ p0Hat xEll b =
        uniformTransition S (ℓ - u) b xEll *
          (p0Hat b * Real.exp (-u) + uniformNu S u b * (1 - Real.exp (-u))) /
          (p0Hat xEll * Real.exp (-ℓ) + (1 - Real.exp (-ℓ)) / (S : ℝ)) := by
    intro b
    simp only [uniformSamplingDist, uniformTransition_apply, uniformNu_apply]
    ring
  refine ⟨hpoint, ?_⟩
  have hsum_eq : (∑ b : Fin S, uniformSamplingDist S u ℓ p0Hat xEll b) =
      (∑ b : Fin S, uniformTransition S (ℓ - u) b xEll *
        (p0Hat b * Real.exp (-u) + uniformNu S u b * (1 - Real.exp (-u)))) /
      (p0Hat xEll * Real.exp (-ℓ) + (1 - Real.exp (-ℓ)) / (S : ℝ)) :=
    (sum_congr rfl fun b _ ↦ hpoint b).trans (sum_div _ _ _).symm
  rw [hsum_eq]
  refine (congrArg (· / _) ?_).trans (div_self hden)
  have hck : (∑ b : Fin S, uniformTransition S (ℓ - u) b xEll *
      (p0Hat b * Real.exp (-u) + uniformNu S u b * (1 - Real.exp (-u)))) =
      ∑ b : Fin S, ∑ c : Fin S,
        p0Hat c * uniformTransition S u c b * uniformTransition S (ℓ - u) b xEll := by
    refine sum_congr rfl fun b _ ↦ ?_
    rw [uniformNu_apply, ← uniformCondProb_eq_from_zero S u hp0 b, mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  rw [hck, sum_comm]
  have hmul : (∑ x : Fin S, ∑ y : Fin S,
      p0Hat x * uniformTransition S u x y * uniformTransition S (ℓ - u) y xEll) =
      ∑ x : Fin S, p0Hat x * (uniformTransition S u * uniformTransition S (ℓ - u)) x xEll := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  rw [hmul, uniformTransition_mul, show u + (ℓ - u) = ℓ by ring,
    uniformCondProb_eq_from_zero S ℓ hp0 xEll]
  ring

/-- Explicit normalized sampling distribution $\widehat{\mu}_i(b)$ for the masking process
($p_M = 1$) when $x_\ell^i = \mathrm{MASK}$ (`setting.tex`, lines 194–198). -/
def maskSamplingDist (S : ℕ) (u ℓ : ℝ) (p0Hat : Fin S → ℝ) (b : RemaskState S) : ℝ :=
  match b with
  | .token c => (Real.exp (-u) - Real.exp (-ℓ)) / (1 - Real.exp (-ℓ)) * p0Hat c
  | .remask => 0
  | .mask => (1 - Real.exp (-u)) / (1 - Real.exp (-ℓ))

/-- For the masking process ($p_M = 1$) with $x_\ell^i = \mathrm{MASK}$, normalizing the sampling
weight `remaskSamplingWeight S 1 u (ℓ - u) p0Hat .mask b` by $1 - e^{-\ell}$ yields the exact
formula of `setting.tex`, line 196. -/
theorem maskSamplingDist_eq_div (S : ℕ) {u ℓ : ℝ} (hu : u ≠ 0) (p0Hat : Fin S → ℝ)
    (b : RemaskState S) :
    remaskSamplingWeight S 1 u (ℓ - u) p0Hat .mask b / (1 - Real.exp (-ℓ)) =
      maskSamplingDist S u ℓ p0Hat b := by
  rw [remaskSamplingWeight_mask S 1 hu (ℓ - u) p0Hat b]
  have hexp : Real.exp (-u) * Real.exp (-(ℓ - u)) = Real.exp (-ℓ) := by
    rw [← Real.exp_add]; congr 1; ring
  cases b with
  | token c =>
    simp only [sub_self, Real.sqrt_zero, mul_zero, Real.cosh_zero, sub_self, zero_div, add_zero,
      Real.sinh_zero, maskSamplingDist]
    calc Real.exp (-u) * p0Hat c * (1 - Real.exp (-(ℓ - u)) * 1) / (1 - Real.exp (-ℓ))
        = (Real.exp (-u) - Real.exp (-u) * Real.exp (-(ℓ - u))) * p0Hat c /
            (1 - Real.exp (-ℓ)) := by ring
      _ = (Real.exp (-u) - Real.exp (-ℓ)) / (1 - Real.exp (-ℓ)) * p0Hat c := by
          rw [hexp]; ring
  | remask =>
    simp [maskSamplingDist]
  | mask =>
    simp [maskSamplingDist]

end SamplingWeights

/-! ### 5. Inflow $\mathcal{F}(t, b)$ and Lemmas 6 and 7 -/

section Inflow

variable {V : Type*}

/-- Definition 3 (`\label{eq:def-ftb}`, `appendix/technical.tex`, lines 48–54):
probability inflow $\mathcal{F}(t, b) = \sum_{a \in \mathcal{V}} \mathcal{Q}(a, b) \Pr(X_t^i = a)$.
-/
def coordInflow [Fintype V] (qtok : Matrix V V ℝ) (p : V → ℝ) (b : V) : ℝ :=
  ∑ a : V, qtok a b * p a

/-- Definitional unfolding of `coordInflow`. -/
lemma coordInflow_def [Fintype V] (qtok : Matrix V V ℝ) (p : V → ℝ) (b : V) :
    coordInflow qtok p b = ∑ a : V, qtok a b * p a := rfl

/-- **Equivalence of the two expressions in Definition 3**:
for any single-coordinate marginal $t \mapsto p_t$ evolving under the Kolmogorov forward equation
$\frac{\mathrm{d}}{\mathrm{d}t} p_t(b) = \sum_{a \in \mathcal{V}} p_t(a) Q(a, b)$ of a
row-stochastic table $\mathcal{Q}$,
$\frac{\mathrm{d}}{\mathrm{d}t} p_t(b) + p_t(b) = \sum_{a \in \mathcal{V}} \mathcal{Q}(a, b) p_t(a)
= \mathcal{F}(t, b)$. -/
theorem deriv_marginal_add_self_eq_coordInflow [Fintype V] [DecidableEq V]
    {qtok : Matrix V V ℝ} (hrow : ∀ a : V, ∑ c : V, qtok a c = 1) (p : V → ℝ) (b : V) :
    (∑ a : V, p a * coordRateMatrix qtok a b) + p b = coordInflow qtok p b := by
  rw [coordRateMatrix_eq_sub_one hrow, coordInflow]
  simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib]
  have h1 : ∑ a : V, p a * (1 : Matrix V V ℝ) a b = p b := by
    rw [sum_eq_single b]
    · simp
    · intro a _ hab; simp [Matrix.one_apply_ne hab]
    · simp
  rw [h1, sub_add_cancel]
  exact sum_congr rfl fun a _ ↦ mul_comm (p a) (qtok a b)

/-- Closed-form inflow $\mathcal{F}(t, b) = 1 / S$ of the uniform process (Lemma 6(1)). -/
def uniformInflow (S : ℕ) (_t : ℝ) (_b : Fin S) : ℝ :=
  (S : ℝ)⁻¹

/-- Definitional unfolding of `uniformInflow`. -/
lemma uniformInflow_def (S : ℕ) (t : ℝ) (b : Fin S) :
    uniformInflow S t b = (S : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma uniformInflow_apply (S : ℕ) (t : ℝ) (b : Fin S) :
    uniformInflow S t b = (S : ℝ)⁻¹ := rfl

/-- **Lemma 6(1) (`\label{lem:inflow-exact}`, `appendix/technical.tex`, line 61)**:
for the uniform process and any distribution $p$ on $[S]$ summing to $1$,
$\mathcal{F}(t, b) = 1 / S$ and $\nu(t, b) = \mathcal{F}(t, b)$. -/
theorem coordInflow_uniform_eq (S : ℕ) {p : Fin S → ℝ} (hp : ∑ a : Fin S, p a = 1)
    (t : ℝ) (b : Fin S) :
    coordInflow (uniformQtok S) p b = uniformInflow S t b ∧
      uniformNu S t b = uniformInflow S t b := by
  refine ⟨?_, rfl⟩
  simp only [coordInflow, uniformQtok_apply, ← mul_sum, hp, mul_one, uniformInflow]

/-- **Lemma 7 for the uniform process (`\label{lem:sum-prob}`, `appendix/technical.tex`,
lines 90–104)**: for any $c \in [S]$ and any conditional distribution $p$ on $[S]$ summing to $1$,
$\sum_{a \in [S]} \mathcal{Q}(a, b) \Pr(X_t^i = a \mid X_0^i = c) = \mathcal{F}(t, b)$ and
$\sum_{a \in [S]} \mathcal{Q}(a, b) p(a) = \mathcal{F}(t, b)$. -/
theorem sum_uniformQtok_mul_transition (S : ℕ) [NeZero S] (t : ℝ) (c b : Fin S) :
    ∑ a : Fin S, uniformQtok S a b * uniformTransition S t c a = uniformInflow S t b := by
  simp only [uniformQtok_apply, ← mul_sum, sum_uniformTransition_row, mul_one, uniformInflow]

theorem sum_uniformQtok_mul_condProb (S : ℕ) (t : ℝ) {p : Fin S → ℝ}
    (hp : ∑ a : Fin S, p a = 1) (b : Fin S) :
    ∑ a : Fin S, uniformQtok S a b * p a = uniformInflow S t b :=
  (coordInflow_uniform_eq S hp t b).1

/-- Closed-form inflow $\mathcal{F}(t, b)$ of the remasking process with parameter $p_M$ and initial
distribution supported on $[S]$ (Lemma 6(2), `\label{lem:inflow-exact}` and
`appendix/proofs_tech.tex`, line 135):
- for $b = \mathrm{token}\, a$: $\frac{e^{-t}}{S} \sqrt{1 - p_M} \sinh(t \sqrt{1 - p_M})$,
- for $b = \mathrm{REMASK}$: $(1 - p_M) e^{-t} \cosh(t \sqrt{1 - p_M})$,
- for $b = \mathrm{MASK}$:
  $p_M e^{-t} \cosh(t \sqrt{1 - p_M}) + 1 - e^{-t}(\cosh(t \sqrt{1 - p_M}) +
  \sqrt{1 - p_M}\sinh(t \sqrt{1 - p_M}))$. -/
def remaskInflow (S : ℕ) (pM t : ℝ) (b : RemaskState S) : ℝ :=
  let ρ := Real.sqrt (1 - pM)
  match b with
  | .token _ => Real.exp (-t) / (S : ℝ) * ρ * Real.sinh (t * ρ)
  | .remask => (1 - pM) * Real.exp (-t) * Real.cosh (t * ρ)
  | .mask =>
      pM * Real.exp (-t) * Real.cosh (t * ρ) +
        (1 - Real.exp (-t) * (Real.cosh (t * ρ) + ρ * Real.sinh (t * ρ)))

/-- Definitional unfolding of `remaskInflow`. -/
lemma remaskInflow_def (S : ℕ) (pM t : ℝ) (b : RemaskState S) :
    let ρ := Real.sqrt (1 - pM)
    remaskInflow S pM t b =
      match b with
      | .token _ => Real.exp (-t) / (S : ℝ) * ρ * Real.sinh (t * ρ)
      | .remask => (1 - pM) * Real.exp (-t) * Real.cosh (t * ρ)
      | .mask =>
          pM * Real.exp (-t) * Real.cosh (t * ρ) +
            (1 - Real.exp (-t) * (Real.cosh (t * ρ) + ρ * Real.sinh (t * ρ))) := rfl

@[simp, grind =]
lemma remaskInflow_token (S : ℕ) (pM t : ℝ) (a : Fin S) :
    remaskInflow S pM t (.token a) =
      Real.exp (-t) / (S : ℝ) * Real.sqrt (1 - pM) *
        Real.sinh (t * Real.sqrt (1 - pM)) := rfl

@[simp, grind =]
lemma remaskInflow_remask (S : ℕ) (pM t : ℝ) :
    remaskInflow S pM t .remask =
      (1 - pM) * Real.exp (-t) * Real.cosh (t * Real.sqrt (1 - pM)) := rfl

@[simp, grind =]
lemma remaskInflow_mask (S : ℕ) (pM t : ℝ) :
    remaskInflow S pM t .mask =
      pM * Real.exp (-t) * Real.cosh (t * Real.sqrt (1 - pM)) +
        (1 - Real.exp (-t) *
          (Real.cosh (t * Real.sqrt (1 - pM)) +
            Real.sqrt (1 - pM) * Real.sinh (t * Real.sqrt (1 - pM)))) := rfl

/-- **Lemma 7, Part 1 (`\label{lem:sum-prob}`,
`appendix/technical.tex`, line 94) for the remasking process**:
for every initial token $c \in [S]$, state $b \in \mathcal{V}$, and time $t \in \mathbb{R}$,
$\sum_{a \in \mathcal{V}} \mathcal{Q}(a, b) \Pr(X_t^i = a \mid X_0^i = \mathrm{token}\, c) =
\mathcal{F}(t, b)$ (independent of $c \in [S]$). -/
theorem sum_remaskQtok_mul_transition (S : ℕ) [NeZero S] (pM t : ℝ)
    (c : Fin S) (b : RemaskState S) :
    ∑ a : RemaskState S, remaskQtok S pM a b * remaskTransition S pM t (.token c) a =
      remaskInflow S pM t b := by
  have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  rw [sum_remaskState]
  cases b with
  | token b' =>
    simp only [remaskQtok_token_token, zero_mul, sum_const_zero, remaskQtok_remask_token,
      remaskTransition_token_remask, remaskQtok_mask_token, add_zero, zero_add, remaskInflow_token]
    ring
  | remask =>
    simp only [remaskQtok_token_remask, remaskTransition_token_token, remaskQtok_remask_remask,
      zero_mul, remaskQtok_mask_remask, add_zero, ← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ,
      ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, remaskInflow_remask]
    field_simp [hS]
    ring
  | mask =>
    simp only [remaskQtok_token_mask, remaskTransition_token_token, remaskQtok_remask_mask,
      zero_mul, add_zero, remaskQtok_mask_mask, remaskTransition_token_mask, one_mul, ← mul_sum,
      sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, remaskInflow_mask]
    field_simp [hS]
    ring

/-- **Lemma 6(2) (`\label{lem:inflow-exact}`, `appendix/technical.tex`, lines 62–64) and
Lemma 7, Parts 2 and 3 (`\label{lem:sum-prob}`,
`appendix/technical.tex`, lines 96–104) for the remasking process**:
for any initial or leave-one-out conditional distribution $p_0 : \mathrm{Fin}\, S \to \mathbb{R}$
(true $\Pr(X_0^i = \cdot \mid X_u^{-i} = x^{-i})$ or estimated
$\widehat{\Pr}(X_0^i = \cdot \mid X_u^{-i} = x^{-i})$) summing to $1$, the induced time-$t$
distribution $p_t(a) = \sum_{c \in [S]} p_0(c) \Pr(X_t^i = a \mid X_0^i = \mathrm{token}\, c)$
satisfies $\sum_{a \in \mathcal{V}} \mathcal{Q}(a, b) p_t(a) = \mathcal{F}(t, b)$. -/
theorem sum_remaskQtok_mul_condProb (S : ℕ) [NeZero S] (pM t : ℝ) {p0 : Fin S → ℝ}
    (hp0 : ∑ c : Fin S, p0 c = 1) (b : RemaskState S) :
    ∑ a : RemaskState S,
      remaskQtok S pM a b * (∑ c : Fin S, p0 c * remaskTransition S pM t (.token c) a) =
      remaskInflow S pM t b := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have hinner : ∀ c : Fin S,
      ∑ a : RemaskState S, remaskQtok S pM a b * (p0 c * remaskTransition S pM t (.token c) a) =
        p0 c * remaskInflow S pM t b := fun c ↦ by
    calc ∑ a : RemaskState S,
          remaskQtok S pM a b * (p0 c * remaskTransition S pM t (.token c) a)
        = p0 c * ∑ a : RemaskState S,
            remaskQtok S pM a b * remaskTransition S pM t (.token c) a := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ ↦ by ring
      _ = p0 c * remaskInflow S pM t b := by rw [sum_remaskQtok_mul_transition]
  simp_rw [hinner, ← sum_mul, hp0, one_mul]

/-- Alternative form of `sum_remaskQtok_mul_condProb` written directly in terms of the
Equation `\eqref{eq:pr-t-from-pr-0}` / `\eqref{eq:whpt-remask}` formula
$p_t(a) = p_0(a) e^{-t} + \nu(t, a)(1 - e^{-t})$ for $t \neq 0$. -/
theorem sum_remaskQtok_mul_nu_form (S : ℕ) [NeZero S] (pM : ℝ) {t : ℝ} (ht : t ≠ 0)
    {p0 : Fin S → ℝ} (hp0 : ∑ c : Fin S, p0 c = 1) (b : RemaskState S) :
    ∑ a : RemaskState S,
      remaskQtok S pM a b *
        ((match a with | .token c => p0 c | _ => 0) * Real.exp (-t) +
          remaskNu S pM t a * (1 - Real.exp (-t))) =
      remaskInflow S pM t b := by
  simp_rw [← remaskCondProb_eq_from_zero S pM ht hp0]
  exact sum_remaskQtok_mul_condProb S pM t hp0 b

private lemma mul_one_sub_exp_neg_sinh_le_two_sub_cosh {t ρ : ℝ} (ht : 0 ≤ t)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - Real.exp (-t)) * ρ * Real.sinh (t * ρ) ≤ 2 * (Real.cosh (t * ρ) - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp
  have hcosh_id : 2 * (Real.cosh (t * ρ) - 1) =
      (Real.exp (t * ρ) - 1) * (1 - Real.exp (-(t * ρ))) := by
    have hmul : Real.exp (t * ρ) * Real.exp (-(t * ρ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.cosh_eq]
    calc 2 * ((Real.exp (t * ρ) + Real.exp (-(t * ρ))) / 2 - 1)
        = (Real.exp (t * ρ) - 1) * (1 - Real.exp (-(t * ρ))) +
            (Real.exp (t * ρ) * Real.exp (-(t * ρ)) - 1) := by ring
      _ = (Real.exp (t * ρ) - 1) * (1 - Real.exp (-(t * ρ))) := by rw [hmul]; ring
  have key : ρ * (1 - Real.exp (-t)) * (Real.exp (t * ρ) + 1) ≤
      2 * (Real.exp (t * ρ) - 1) := by
    let q : ℝ → ℝ := fun r ↦ (Real.exp (t * r) - 1) / (r * (Real.exp (t * r) + 1))
    have hsinh_ge : ∀ u ≥ (0 : ℝ), u ≤ Real.sinh u := by
      intro u hu
      let s : ℝ → ℝ := fun z ↦ Real.sinh z - z
      have hscont : ContinuousOn s (Set.Ici 0) := by dsimp [s]; fun_prop
      have hsderiv : ∀ z ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt s (Real.cosh z - 1) z :=
        fun z _ ↦ (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
      have hsmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hscont
        (fun z hz ↦ (hsderiv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ by rw [(hsderiv z hz).deriv]; linarith [Real.one_le_cosh z])
      have h0 : s 0 ≤ s u := hsmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      dsimp [s] at h0
      rw [Real.sinh_zero] at h0
      linarith
    have hq_cont : ContinuousOn q (Set.Icc ρ 1) := by
      dsimp [q]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_of_lt_of_le hρ_pos hr.1
      have hexp_pos : 0 < Real.exp (t * r) + 1 := by linarith [Real.exp_pos (t * r)]
      exact (mul_pos hr_pos hexp_pos).ne'
    have hq_deriv : ∀ r ∈ interior (Set.Icc ρ 1),
        HasDerivAt q
          ((2 * Real.exp (t * r) * (t * r - Real.sinh (t * r))) /
            (r * (Real.exp (t * r) + 1)) ^ 2) r := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hρ_pos (interior_subset hr).1
      have hden : r * (Real.exp (t * r) + 1) ≠ 0 :=
        (mul_pos hr_pos (by linarith [Real.exp_pos (t * r)])).ne'
      have hlin : HasDerivAt (fun z : ℝ ↦ t * z) t r := by
        simpa using (hasDerivAt_id r).const_mul t
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (t * z)) (Real.exp (t * r) * t) r :=
        hlin.exp
      have hnum : HasDerivAt (fun z : ℝ ↦ Real.exp (t * z) - 1) (Real.exp (t * r) * t) r :=
        hexp.sub_const 1
      have hden_d : HasDerivAt (fun z : ℝ ↦ z * (Real.exp (t * z) + 1))
          (1 * (Real.exp (t * r) + 1) + r * (Real.exp (t * r) * t)) r :=
        (hasDerivAt_id r).mul (hexp.add_const 1)
      convert hnum.div hden_d hden using 1
      rw [Real.sinh_eq]
      have hinv : Real.exp (t * r) * Real.exp (-(t * r)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      congr 1
      symm
      calc Real.exp (t * r) * t * (r * (Real.exp (t * r) + 1)) -
            (Real.exp (t * r) - 1) * (1 * (Real.exp (t * r) + 1) + r * (Real.exp (t * r) * t))
          = 2 * Real.exp (t * r) *
              (t * r - (Real.exp (t * r) - Real.exp (-(t * r))) / 2) +
              (1 - Real.exp (t * r) * Real.exp (-(t * r))) := by ring
        _ = 2 * Real.exp (t * r) *
              (t * r - (Real.exp (t * r) - Real.exp (-(t * r))) / 2) := by rw [hinv]; ring
    have hq_anti := antitoneOn_of_deriv_nonpos (convex_Icc ρ 1) hq_cont
      (fun r hr ↦ (hq_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hq_deriv r hr).deriv]
        have hr_pos : 0 < r := lt_of_lt_of_le hρ_pos (interior_subset hr).1
        have hle := hsinh_ge (t * r) (mul_nonneg ht_pos.le hr_pos.le)
        refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
        nlinarith [Real.exp_pos (t * r)])
    have hq_ge : q 1 ≤ q ρ :=
      hq_anti (Set.left_mem_Icc.mpr hρ1) (Set.right_mem_Icc.mpr hρ1) hρ1
    dsimp [q] at hq_ge
    rw [mul_one, one_mul] at hq_ge
    have hhalf_le : (1 - Real.exp (-t)) / 2 ≤ (Real.exp t - 1) / (Real.exp t + 1) := by
      rw [div_le_div_iff₀ zero_lt_two (by linarith [Real.exp_pos t])]
      have hinv : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsq : 0 ≤ Real.exp (-t) * (Real.exp t - 1) ^ 2 :=
        mul_nonneg (Real.exp_pos (-t)).le (sq_nonneg _)
      nlinarith
    have hstep : (1 - Real.exp (-t)) / 2 ≤
        (Real.exp (t * ρ) - 1) / (ρ * (Real.exp (t * ρ) + 1)) :=
      hhalf_le.trans hq_ge
    have hden_pos : 0 < ρ * (Real.exp (t * ρ) + 1) :=
      mul_pos hρ_pos (by linarith [Real.exp_pos (t * ρ)])
    rw [div_le_div_iff₀ zero_lt_two hden_pos] at hstep
    linarith
  have hnonneg : 0 ≤ 1 - Real.exp (-(t * ρ)) := by
    have : Real.exp (-(t * ρ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hprod := mul_le_mul_of_nonneg_right key hnonneg
  have hid1 : (Real.exp (t * ρ) + 1) * (1 - Real.exp (-(t * ρ))) = 2 * Real.sinh (t * ρ) := by
    have hmul : Real.exp (t * ρ) * Real.exp (-(t * ρ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq]
    calc (Real.exp (t * ρ) + 1) * (1 - Real.exp (-(t * ρ)))
        = 2 * ((Real.exp (t * ρ) - Real.exp (-(t * ρ))) / 2) -
            (Real.exp (t * ρ) * Real.exp (-(t * ρ)) - 1) := by ring
      _ = 2 * ((Real.exp (t * ρ) - Real.exp (-(t * ρ))) / 2) := by rw [hmul]; ring
  calc (1 - Real.exp (-t)) * ρ * Real.sinh (t * ρ)
      = 2⁻¹ * (ρ * (1 - Real.exp (-t)) *
          ((Real.exp (t * ρ) + 1) * (1 - Real.exp (-(t * ρ))))) := by
        rw [hid1]; ring
    _ = 2⁻¹ * (ρ * (1 - Real.exp (-t)) * (Real.exp (t * ρ) + 1) *
          (1 - Real.exp (-(t * ρ)))) := by ring
    _ ≤ 2⁻¹ * (2 * (Real.exp (t * ρ) - 1) * (1 - Real.exp (-(t * ρ)))) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = (Real.exp (t * ρ) - 1) * (1 - Real.exp (-(t * ρ))) := by ring
    _ = 2 * (Real.cosh (t * ρ) - 1) := hcosh_id.symm

/-- **Inequality of Lemma 6 (`\label{lem:inflow-exact}`, `appendix/technical.tex`,
lines 66 and 80–83)**:
for the remasking process with $0 \le p_M$, time $t > 0$, and token $a \in [S]$,
$\frac{1}{2} \mathcal{F}(t, \mathrm{token}\, a) \le \nu(t, \mathrm{token}\, a)$
(i.e. $\nu(t, b) \gtrsim \mathcal{F}(t, b)$ with explicit constant $1/2$). -/
theorem half_mul_remaskInflow_le_remaskNu (S : ℕ) {pM t : ℝ}
    (hp0 : 0 ≤ pM) (ht : 0 < t) (a : Fin S) :
    2⁻¹ * remaskInflow S pM t (.token a) ≤ remaskNu S pM t (.token a) := by
  set ρ := Real.sqrt (1 - pM)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hexp_pos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [remaskInflow_token, remaskNu_token]
  have hle := mul_one_sub_exp_neg_sinh_le_two_sub_cosh ht.le hρ0 hρ1
  have hfac : 0 ≤ (1 - Real.exp (-t))⁻¹ * (Real.exp (-t) / (S : ℝ)) * 2⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hfac
  calc 2⁻¹ * (Real.exp (-t) / (S : ℝ) * ρ * Real.sinh (t * ρ))
      = (1 - Real.exp (-t))⁻¹ * (Real.exp (-t) / (S : ℝ)) * 2⁻¹ *
          ((1 - Real.exp (-t)) * ρ * Real.sinh (t * ρ)) := by
        field_simp [hexp_pos.ne']
    _ ≤ (1 - Real.exp (-t))⁻¹ * (Real.exp (-t) / (S : ℝ)) * 2⁻¹ *
          (2 * (Real.cosh (t * ρ) - 1)) := hmul
    _ = (1 - Real.exp (-t))⁻¹ * (Real.exp (-t) / (S : ℝ) * (Real.cosh (t * ρ) - 1)) := by
        ring

end Inflow

end Papers.arxiv_2608_23554

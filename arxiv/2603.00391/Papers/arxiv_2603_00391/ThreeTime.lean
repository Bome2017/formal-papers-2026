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

/-!
# Three-Time Perturbed Laguerre Weight: Auxiliary Quantities and Difference Equations

Formalizes Section 5 (through Section 5.1) of Lyu--Lyu (`arXiv:2603.00391v1`) for the
three-variable singularly perturbed Laguerre weight
`w(x; t₁, t₂, t₃) = x^α exp(-x - t₁/x - t₂/x^2 - t₃/x^3)` with `t₁, t₂ ≠ 0` and `t₃ > 0`,
obtained as the `m = 3` specialization of `GeneralM.lean`.

## Main declarations

* `tVec3`, `pderiv3_1`, `pderiv3_2`, `pderiv3_3`, `w3`, `P3`, `h3`, `D3`, `alpha3`, `beta3`,
  `p3`, `A3`, `B3`, `H3`, `tau3`, `rho3`, `R3`, `R3Star`, `R3Hat`, `r3`, `r3Star`, `r3Hat`:
  three-variable specialization and positivity/nonvanishing API.
* `A3_eq`, `B3_eq`: Lemma 5.1 (`\eqref{An-3}`–`\eqref{Bn-3}`).
* `alpha3_eq`, `s1_r3`, `s1_r3Star`, `s1_r3Hat`, `beta3_eq_sum`, `s2prime3_R3_prod`,
  `s2prime3_R3_R3Star_cross`, `s2prime3_R3_R3Hat_cross`, `s2prime3_z5_reduced`,
  `beta3_mul_R3Star_pred`, `beta3_mul_R3Hat_pred`, `beta3_eq`: Section 5.1 `(S_1)`/`(S_2')`
  identities and Lemma 5.2 (`\eqref{an}`, `\eqref{bn}`).
* `diffEq3_r3`, `diffEq3_r3Star`, `diffEq3_r3Hat`, `diffEq3_R3Star`, `diffEq3_R3Hat`,
  `diffEq3_R3`, `r3_zero`, `r3Star_zero`, `r3Hat_zero`, `R3_zero_eq`, `R3Star_zero_eq`,
  `R3Hat_zero_eq`: Proposition 5.3 (`\eqref{rn+1rnRn}`–`\eqref{difequ4}` and initial conditions).
* `alpha3_tendsto_zero`, `beta3_tendsto_zero`, `diffEq3_r3_tendsto_zero`,
  `diffEq3_r3Star_tendsto_zero`, `diffEq3_R3_tendsto_zero`, `diffEq3_R3Star_tendsto_zero`:
  `t₃ → 0⁺` reduction of `\eqref{an}`–`\eqref{rn+1*rn*Rn}` and `\eqref{difequ5}`–`\eqref{difequ6}`
  to `\eqref{alphanRn}`–`\eqref{Rnrndiffeq4}` (lines 1216–1218).
* `p3_eq_neg_sum`, `p3_eq_r_sub_beta3`: Lemma 5.4 (`\eqref{pn-3}`–`\eqref{p(n)3_2}`).

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Section 5 through
Section 5.1, lines 1041–1230): Lemma 5.1, Lemma 5.2, Proposition 5.3, Remark at lines
1216–1218, and Lemma 5.4 (see `ThreeTimePainleve.lean` for Sections 5.2–5.3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Filter Finset MeasureTheory Set
open scoped ContDiff Polynomial Topology

/-! ### Three-variable parameter vector, partial derivatives, and specialized definitions -/

/-- The three-variable parameter vector `![t₁, t₂, t₃] : Fin 3 → ℝ`. -/
def tVec3 (t₁ t₂ t₃ : ℝ) : Fin 3 → ℝ := ![t₁, t₂, t₃]

theorem tVec3_def (t₁ t₂ t₃ : ℝ) : tVec3 t₁ t₂ t₃ = ![t₁, t₂, t₃] := rfl
@[simp] theorem tVec3_zero (t₁ t₂ t₃ : ℝ) : tVec3 t₁ t₂ t₃ 0 = t₁ := rfl
@[simp] theorem tVec3_one (t₁ t₂ t₃ : ℝ) : tVec3 t₁ t₂ t₃ 1 = t₂ := rfl
@[simp] theorem tVec3_two (t₁ t₂ t₃ : ℝ) : tVec3 t₁ t₂ t₃ 2 = t₃ := rfl

private lemma tVec3_mk0 (t₁ t₂ t₃ : ℝ) (h : 0 < 3) : tVec3 t₁ t₂ t₃ ⟨0, h⟩ = t₁ := rfl
private lemma tVec3_mk1 (t₁ t₂ t₃ : ℝ) (h : 1 < 3) : tVec3 t₁ t₂ t₃ ⟨1, h⟩ = t₂ := rfl
private lemma tVec3_mk2 (t₁ t₂ t₃ : ℝ) (h : 2 < 3) : tVec3 t₁ t₂ t₃ ⟨2, h⟩ = t₃ := rfl

/-- When `0 < t₃`, `tVec3 t₁ t₂ t₃` lies in `ValidParam 3`. -/
theorem tVec3_mem_validParam (t₁ t₂ : ℝ) {t₃ : ℝ} (ht₃ : 0 < t₃) :
    tVec3 t₁ t₂ t₃ ∈ ValidParam 3 (by decide) := ht₃

/-- When `t₁ ≠ 0`, `t₂ ≠ 0`, and `0 < t₃`, all three entries of `tVec3 t₁ t₂ t₃` are nonzero. -/
theorem tVec3_ne_zero {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) :
    ∀ i : Fin 3, tVec3 t₁ t₂ t₃ i ≠ 0 := by
  intro i; fin_cases i <;> [exact ht₁; exact ht₂; exact ht₃.ne']

private lemma update_tVec3_zero (t₁ t₂ t₃ u : ℝ) :
    Function.update (tVec3 t₁ t₂ t₃) 0 u = tVec3 u t₂ t₃ := by ext i; fin_cases i <;> simp

private lemma update_tVec3_one (t₁ t₂ t₃ v : ℝ) :
    Function.update (tVec3 t₁ t₂ t₃) 1 v = tVec3 t₁ v t₃ := by ext i; fin_cases i <;> simp

private lemma update_tVec3_two (t₁ t₂ t₃ w : ℝ) :
    Function.update (tVec3 t₁ t₂ t₃) 2 w = tVec3 t₁ t₂ w := by ext i; fin_cases i <;> simp

/-- First partial derivative `∂_{t₁} f(t₁, t₂, t₃)` of a three-variable real function. -/
noncomputable def pderiv3_1 (f : ℝ → ℝ → ℝ → ℝ) (t₁ t₂ t₃ : ℝ) : ℝ :=
  deriv (fun u ↦ f u t₂ t₃) t₁
theorem pderiv3_1_def (f : ℝ → ℝ → ℝ → ℝ) (t₁ t₂ t₃ : ℝ) :
    pderiv3_1 f t₁ t₂ t₃ = deriv (fun u ↦ f u t₂ t₃) t₁ := rfl

/-- Second partial derivative `∂_{t₂} f(t₁, t₂, t₃)` of a three-variable real function. -/
noncomputable def pderiv3_2 (f : ℝ → ℝ → ℝ → ℝ) (t₁ t₂ t₃ : ℝ) : ℝ :=
  deriv (fun v ↦ f t₁ v t₃) t₂
theorem pderiv3_2_def (f : ℝ → ℝ → ℝ → ℝ) (t₁ t₂ t₃ : ℝ) :
    pderiv3_2 f t₁ t₂ t₃ = deriv (fun v ↦ f t₁ v t₃) t₂ := rfl

/-- Third partial derivative `∂_{t₃} f(t₁, t₂, t₃)` of a three-variable real function. -/
noncomputable def pderiv3_3 (f : ℝ → ℝ → ℝ → ℝ) (t₁ t₂ t₃ : ℝ) : ℝ :=
  deriv (fun w ↦ f t₁ t₂ w) t₃
theorem pderiv3_3_def (f : ℝ → ℝ → ℝ → ℝ) (t₁ t₂ t₃ : ℝ) :
    pderiv3_3 f t₁ t₂ t₃ = deriv (fun w ↦ f t₁ t₂ w) t₃ := rfl

/-- Identification of `pderiv3_1` with `partialDeriv 0` along `tVec3`. -/
theorem pderiv3_1_comp_tVec3 (F : (Fin 3 → ℝ) → ℝ) (t₁ t₂ t₃ : ℝ) :
    pderiv3_1 (fun u v w ↦ F (tVec3 u v w)) t₁ t₂ t₃ = partialDeriv 0 F (tVec3 t₁ t₂ t₃) := by
  simp only [pderiv3_1_def, partialDeriv_def, tVec3_zero, update_tVec3_zero]

/-- Identification of `pderiv3_2` with `partialDeriv 1` along `tVec3`. -/
theorem pderiv3_2_comp_tVec3 (F : (Fin 3 → ℝ) → ℝ) (t₁ t₂ t₃ : ℝ) :
    pderiv3_2 (fun u v w ↦ F (tVec3 u v w)) t₁ t₂ t₃ = partialDeriv 1 F (tVec3 t₁ t₂ t₃) := by
  simp only [pderiv3_2_def, partialDeriv_def, tVec3_one, update_tVec3_one]

/-- Identification of `pderiv3_3` with `partialDeriv 2` along `tVec3`. -/
theorem pderiv3_3_comp_tVec3 (F : (Fin 3 → ℝ) → ℝ) (t₁ t₂ t₃ : ℝ) :
    pderiv3_3 (fun u v w ↦ F (tVec3 u v w)) t₁ t₂ t₃ = partialDeriv 2 F (tVec3 t₁ t₂ t₃) := by
  simp only [pderiv3_3_def, partialDeriv_def, tVec3_two, update_tVec3_two]

/-- Three-variable perturbed Laguerre weight `w(x; t₁, t₂, t₃)`. -/
noncomputable def w3 (α t₁ t₂ t₃ x : ℝ) : ℝ := perturbedWeight 3 α (tVec3 t₁ t₂ t₃) x
theorem w3_def (α t₁ t₂ t₃ x : ℝ) : w3 α t₁ t₂ t₃ x = perturbedWeight 3 α (tVec3 t₁ t₂ t₃) x := rfl

/-- Explicit formula for `w3` on `0 < x`:
`w(x; t₁, t₂, t₃) = x ^ α * exp (-x - t₁/x - t₂/x^2 - t₃/x^3)`. -/
theorem w3_of_pos (α t₁ t₂ t₃ : ℝ) {x : ℝ} (hx : 0 < x) :
    w3 α t₁ t₂ t₃ x = x ^ α * Real.exp (-x - t₁ / x - t₂ / x ^ 2 - t₃ / x ^ 3) := by
  rw [w3_def, perturbedWeight_of_pos 3 α (tVec3 t₁ t₂ t₃) hx, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, tVec3_zero, tVec3_one, tVec3_two]; ring_nf

/-- Monic orthogonal polynomial `P_n(x; t₁, t₂, t₃)` for `w3`. -/
noncomputable def P3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ[X] := monicPoly 3 α (tVec3 t₁ t₂ t₃) n
theorem P3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) : P3 α t₁ t₂ t₃ n = monicPoly 3 α (tVec3 t₁ t₂ t₃) n := rfl

/-- Squared `L²`-norm `h_n(t₁, t₂, t₃)` for `w3`. -/
noncomputable def h3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := normSq 3 α (tVec3 t₁ t₂ t₃) n
theorem h3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) : h3 α t₁ t₂ t₃ n = normSq 3 α (tVec3 t₁ t₂ t₃) n := rfl

/-- Hankel determinant `D_n(t₁, t₂, t₃)` for `w3`. -/
noncomputable def D3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := hankelDet 3 α (tVec3 t₁ t₂ t₃) n
theorem D3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) : D3 α t₁ t₂ t₃ n = hankelDet 3 α (tVec3 t₁ t₂ t₃) n := rfl

/-- Diagonal recurrence coefficient `α_n(t₁, t₂, t₃)` for `w3`. -/
noncomputable def alpha3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := recAlpha 3 α (tVec3 t₁ t₂ t₃) n
theorem alpha3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    alpha3 α t₁ t₂ t₃ n = recAlpha 3 α (tVec3 t₁ t₂ t₃) n := rfl

/-- Off-diagonal recurrence coefficient `β_n(t₁, t₂, t₃)` for `w3`. -/
noncomputable def beta3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := recBeta 3 α (tVec3 t₁ t₂ t₃) n
theorem beta3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n = recBeta 3 α (tVec3 t₁ t₂ t₃) n := rfl

/-- Subleading coefficient `p(n, t₁, t₂, t₃)` for `w3`. -/
noncomputable def p3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := subleadingP 3 α (tVec3 t₁ t₂ t₃) n
theorem p3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    p3 α t₁ t₂ t₃ n = subleadingP 3 α (tVec3 t₁ t₂ t₃) n := rfl

/-- Ladder operator coefficient `A_n(z)` for `w3`. -/
noncomputable def A3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) (z : ℝ) : ℝ := paperA 3 α (tVec3 t₁ t₂ t₃) n z
theorem A3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) (z : ℝ) :
    A3 α t₁ t₂ t₃ n z = paperA 3 α (tVec3 t₁ t₂ t₃) n z := rfl

/-- Ladder operator coefficient `B_n(z)` for `w3`. -/
noncomputable def B3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) (z : ℝ) : ℝ := paperB 3 α (tVec3 t₁ t₂ t₃) n z
theorem B3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) (z : ℝ) :
    B3 α t₁ t₂ t₃ n z = paperB 3 α (tVec3 t₁ t₂ t₃) n z := rfl

/-- Weighted logarithmic Hankel derivative `H_n(t₁, t₂, t₃)` for `w3`. -/
noncomputable def H3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := logHankelDeriv 3 α (tVec3 t₁ t₂ t₃) n
theorem H3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    H3 α t₁ t₂ t₃ n = logHankelDeriv 3 α (tVec3 t₁ t₂ t₃) n := rfl

/-- Parameter ratio `τ := 2 t₂ / t₁` (Section 5, line 1062). -/
noncomputable def tau3 (t₁ t₂ : ℝ) : ℝ := 2 * t₂ / t₁
theorem tau3_def (t₁ t₂ : ℝ) : tau3 t₁ t₂ = 2 * t₂ / t₁ := rfl

/-- Parameter ratio `ρ := 3 t₃ / (2 t₂)` (Section 5, line 1062). -/
noncomputable def rho3 (t₂ t₃ : ℝ) : ℝ := 3 * t₃ / (2 * t₂)
theorem rho3_def (t₂ t₃ : ℝ) : rho3 t₂ t₃ = 3 * t₃ / (2 * t₂) := rfl

/-- Auxiliary quantity `R_n(t₁, t₂, t₃) = R_{n,1}` (Section 5, line 1065). -/
noncomputable def R3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := auxR 3 α (tVec3 t₁ t₂ t₃) n 0
theorem R3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) : R3 α t₁ t₂ t₃ n = auxR 3 α (tVec3 t₁ t₂ t₃) n 0 := rfl

/-- Auxiliary quantity `R_n^*(t₁, t₂, t₃) = R_{n,2}` (Section 5, line 1066). -/
noncomputable def R3Star (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := auxR 3 α (tVec3 t₁ t₂ t₃) n 1
theorem R3Star_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    R3Star α t₁ t₂ t₃ n = auxR 3 α (tVec3 t₁ t₂ t₃) n 1 := rfl

/-- Auxiliary quantity `\hat{R}_n(t₁, t₂, t₃) = R_{n,3}` (Section 5, line 1067). -/
noncomputable def R3Hat (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := auxR 3 α (tVec3 t₁ t₂ t₃) n 2
theorem R3Hat_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    R3Hat α t₁ t₂ t₃ n = auxR 3 α (tVec3 t₁ t₂ t₃) n 2 := rfl

/-- Auxiliary quantity `r_n(t₁, t₂, t₃) = r_{n,1}` (Section 5, line 1065). -/
noncomputable def r3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := auxr 3 α (tVec3 t₁ t₂ t₃) n 0
theorem r3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) : r3 α t₁ t₂ t₃ n = auxr 3 α (tVec3 t₁ t₂ t₃) n 0 := rfl

/-- Auxiliary quantity `r_n^*(t₁, t₂, t₃) = r_{n,2}` (Section 5, line 1066). -/
noncomputable def r3Star (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := auxr 3 α (tVec3 t₁ t₂ t₃) n 1
theorem r3Star_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    r3Star α t₁ t₂ t₃ n = auxr 3 α (tVec3 t₁ t₂ t₃) n 1 := rfl

/-- Auxiliary quantity `\hat{r}_n(t₁, t₂, t₃) = r_{n,3}` (Section 5, line 1067). -/
noncomputable def r3Hat (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ := auxr 3 α (tVec3 t₁ t₂ t₃) n 2
theorem r3Hat_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    r3Hat α t₁ t₂ t₃ n = auxr 3 α (tVec3 t₁ t₂ t₃) n 2 := rfl

private lemma auxR_mk0 (α t₁ t₂ t₃ : ℝ) (n : ℕ) (h : 0 < 3) :
    auxR 3 α (tVec3 t₁ t₂ t₃) n ⟨0, h⟩ = R3 α t₁ t₂ t₃ n := rfl
private lemma auxr_mk0 (α t₁ t₂ t₃ : ℝ) (n : ℕ) (h : 0 < 3) :
    auxr 3 α (tVec3 t₁ t₂ t₃) n ⟨0, h⟩ = r3 α t₁ t₂ t₃ n := rfl

/-! #### Parameter ratios, positivity, nonvanishing, and initial conditions -/

theorem tau3_ne_zero {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) : tau3 t₁ t₂ ≠ 0 := by
  rw [tau3_def]; exact div_ne_zero (mul_ne_zero two_ne_zero ht₂) ht₁

theorem rho3_ne_zero {t₂ t₃ : ℝ} (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) : rho3 t₂ t₃ ≠ 0 := by
  rw [rho3_def]; exact div_ne_zero (mul_ne_zero three_ne_zero ht₃.ne') (mul_ne_zero two_ne_zero ht₂)

theorem tau3_mul_rho3 (t₁ : ℝ) {t₂ : ℝ} (t₃ : ℝ) (ht₂ : t₂ ≠ 0) :
    tau3 t₁ t₂ * rho3 t₂ t₃ = 3 * t₃ / t₁ := by rw [tau3_def, rho3_def]; field_simp [ht₂]

theorem h3_pos (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) : 0 < h3 α t₁ t₂ t₃ n :=
  normSq_pos α (tVec3_mem_validParam t₁ t₂ ht₃) n

theorem D3_pos (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) : 0 < D3 α t₁ t₂ t₃ n :=
  hankelDet_pos α (tVec3_mem_validParam t₁ t₂ ht₃) n

theorem beta3_pos (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) : 0 < beta3 α t₁ t₂ t₃ n :=
  recBeta_pos α (tVec3_mem_validParam t₁ t₂ ht₃) hn

theorem beta3_ne_zero (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    beta3 α t₁ t₂ t₃ n ≠ 0 := (beta3_pos α t₁ t₂ t₃ ht₃ hn).ne'

theorem R3_pos_of_pos (α t₁ t₂ t₃ : ℝ) (ht₁ : 0 < t₁) (ht₃ : 0 < t₃) (n : ℕ) :
    0 < R3 α t₁ t₂ t₃ n := auxR_pos_of_pos α (tVec3_mem_validParam t₁ t₂ ht₃) n (i := 0) ht₁

theorem R3_neg_of_neg (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ < 0) (ht₃ : 0 < t₃) (n : ℕ) :
    R3 α t₁ t₂ t₃ n < 0 := auxR_neg_of_neg α (tVec3_mem_validParam t₁ t₂ ht₃) n (i := 0) ht₁

theorem R3_ne_zero (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    R3 α t₁ t₂ t₃ n ≠ 0 := auxR_ne_zero α (tVec3_mem_validParam t₁ t₂ ht₃) n (i := 0) ht₁

theorem R3Star_ne_zero (α t₁ t₂ t₃ : ℝ) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    R3Star α t₁ t₂ t₃ n ≠ 0 := auxR_ne_zero α (tVec3_mem_validParam t₁ t₂ ht₃) n (i := 1) ht₂

theorem R3Hat_pos (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) : 0 < R3Hat α t₁ t₂ t₃ n :=
  auxR_pos_of_pos α (tVec3_mem_validParam t₁ t₂ ht₃) n (i := 2) ht₃

@[simp] theorem r3_zero (α t₁ t₂ t₃ : ℝ) : r3 α t₁ t₂ t₃ 0 = 0 := rfl
@[simp] theorem r3Star_zero (α t₁ t₂ t₃ : ℝ) : r3Star α t₁ t₂ t₃ 0 = 0 := rfl
@[simp] theorem r3Hat_zero (α t₁ t₂ t₃ : ℝ) : r3Hat α t₁ t₂ t₃ 0 = 0 := rfl

/-- Initial condition for `R_0` (Proposition 5.3, line 1194). -/
theorem R3_zero_eq (α t₁ t₂ t₃ : ℝ) :
    R3 α t₁ t₂ t₃ 0 =
      t₁ * ((∫ y in Set.Ioi 0, w3 α t₁ t₂ t₃ y / y) / ∫ y in Set.Ioi 0, w3 α t₁ t₂ t₃ y) := by
  rw [R3_def, auxR_def, normSq_def, monicPoly_zero]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, Polynomial.eval_one, one_pow,
    pow_one, tVec3_zero, w3_def]; ring

/-- Initial condition for `R_0^*` (Proposition 5.3, line 1195). -/
theorem R3Star_zero_eq (α t₁ t₂ t₃ : ℝ) :
    R3Star α t₁ t₂ t₃ 0 =
      2 * t₂ * ((∫ y in Set.Ioi 0, w3 α t₁ t₂ t₃ y / y ^ 2) /
        ∫ y in Set.Ioi 0, w3 α t₁ t₂ t₃ y) := by
  rw [R3Star_def, auxR_def, normSq_def, monicPoly_zero]
  simp only [Fin.val_one, Nat.cast_one, Polynomial.eval_one, one_pow, one_mul, tVec3_one, w3_def]
  norm_num; ring

/-- Initial condition for `\hat{R}_0` (Proposition 5.3, line 1195). -/
theorem R3Hat_zero_eq (α t₁ t₂ t₃ : ℝ) :
    R3Hat α t₁ t₂ t₃ 0 =
      3 * t₃ * ((∫ y in Set.Ioi 0, w3 α t₁ t₂ t₃ y / y ^ 3) /
        ∫ y in Set.Ioi 0, w3 α t₁ t₂ t₃ y) := by
  rw [R3Hat_def, auxR_def, normSq_def, monicPoly_zero]
  simp only [Fin.val_two, Nat.cast_ofNat, Polynomial.eval_one, one_pow, one_mul, tVec3_two, w3_def]
  norm_num; ring

/-! ### Lemma 5.1: Laurent expansions of `A_n(z)` and `B_n(z)` -/

private lemma laurentCoeffR_3_zero (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    laurentCoeffR 3 α (tVec3 t₁ t₂ t₃) n 0 =
      R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n := by
  rw [laurentCoeffR_zero α (tVec3_ne_zero ht₁ ht₂ ht₃) n, Fin.sum_univ_three]; rfl

private lemma laurentCoeffR_3_one (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    laurentCoeffR 3 α (tVec3 t₁ t₂ t₃) n 1 =
      tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n + rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n := by
  rw [laurentCoeffR_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceLT, dite_true,
    lt_self_iff_false, dite_false, Nat.cast_zero, Nat.cast_one, zero_add, one_mul, add_zero,
    tau3_def, rho3_def, R3_def, R3Star_def]
  norm_num

private lemma laurentCoeffR_3_two (α t₁ t₂ t₃ : ℝ) (ht₂ : t₂ ≠ 0) (n : ℕ) :
    laurentCoeffR 3 α (tVec3 t₁ t₂ t₃) n 2 = tau3 t₁ t₂ * rho3 t₂ t₃ * R3 α t₁ t₂ t₃ n := by
  have h := laurentCoeffR_last (m := 3) (by decide) α (tVec3 t₁ t₂ t₃) n
  simp only [Nat.reduceSub, Nat.cast_ofNat, tVec3_mk2, tVec3_mk0] at h
  rw [h, tau3_mul_rho3 t₁ t₃ ht₂]; rfl

private lemma laurentCoeffr_3_zero (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    laurentCoeffr 3 α (tVec3 t₁ t₂ t₃) n 0 =
      r3 α t₁ t₂ t₃ n + r3Star α t₁ t₂ t₃ n + r3Hat α t₁ t₂ t₃ n := by
  rw [laurentCoeffr_zero α (tVec3_ne_zero ht₁ ht₂ ht₃) n, Fin.sum_univ_three]; rfl

private lemma laurentCoeffr_3_one (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    laurentCoeffr 3 α (tVec3 t₁ t₂ t₃) n 1 =
      tau3 t₁ t₂ * r3 α t₁ t₂ t₃ n + rho3 t₂ t₃ * r3Star α t₁ t₂ t₃ n := by
  rw [laurentCoeffr_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceLT, dite_true,
    lt_self_iff_false, dite_false, Nat.cast_zero, Nat.cast_one, zero_add, one_mul, add_zero,
    tau3_def, rho3_def, r3_def, r3Star_def]
  norm_num

private lemma laurentCoeffr_3_two (α t₁ t₂ t₃ : ℝ) (ht₂ : t₂ ≠ 0) (n : ℕ) :
    laurentCoeffr 3 α (tVec3 t₁ t₂ t₃) n 2 = tau3 t₁ t₂ * rho3 t₂ t₃ * r3 α t₁ t₂ t₃ n := by
  have h := laurentCoeffr_last (m := 3) (by decide) α (tVec3 t₁ t₂ t₃) n
  simp only [Nat.reduceSub, Nat.cast_ofNat, tVec3_mk2, tVec3_mk0] at h
  rw [h, tau3_mul_rho3 t₁ t₃ ht₂]; rfl

/-- **Lemma 5.1** (`\eqref{An-3}`): explicit Laurent expansion of `A_n(z)` for `m = 3`. -/
theorem A3_eq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃)
    (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    A3 α t₁ t₂ t₃ n z =
      1 / z + (R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) / z ^ 2 +
        (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n + rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n) / z ^ 3 +
        tau3 t₁ t₂ * rho3 t₂ t₃ * R3 α t₁ t₂ t₃ n / z ^ 4 := by
  rw [A3_def, paperA_laurent_generalM α (tVec3_mem_validParam t₁ t₂ ht₃)
      (tVec3_ne_zero ht₁ ht₂ ht₃) n hz,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    laurentCoeffR_3_zero α t₁ t₂ t₃ ht₁ ht₂ ht₃ n, laurentCoeffR_3_one α t₁ t₂ t₃ n,
    laurentCoeffR_3_two α t₁ t₂ t₃ ht₂ n]
  ring

/-- **Lemma 5.1** (`\eqref{Bn-3}`): explicit Laurent expansion of `B_n(z)` for `m = 3`. -/
theorem B3_eq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃)
    (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    B3 α t₁ t₂ t₃ n z =
      -(n : ℝ) / z + (r3 α t₁ t₂ t₃ n + r3Star α t₁ t₂ t₃ n + r3Hat α t₁ t₂ t₃ n) / z ^ 2 +
        (tau3 t₁ t₂ * r3 α t₁ t₂ t₃ n + rho3 t₂ t₃ * r3Star α t₁ t₂ t₃ n) / z ^ 3 +
        tau3 t₁ t₂ * rho3 t₂ t₃ * r3 α t₁ t₂ t₃ n / z ^ 4 := by
  rw [B3_def, paperB_laurent_generalM α (tVec3_mem_validParam t₁ t₂ ht₃)
      (tVec3_ne_zero ht₁ ht₂ ht₃) n hz,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    laurentCoeffr_3_zero α t₁ t₂ t₃ ht₁ ht₂ ht₃ n, laurentCoeffr_3_one α t₁ t₂ t₃ n,
    laurentCoeffr_3_two α t₁ t₂ t₃ ht₂ n]
  ring

/-! ### Section 5.1: `(S_1)`, `(S_2')`, Lemma 5.2, Proposition 5.3, and Lemma 5.4 -/

/-- `(S_1)` at `z^{-1}` (`\eqref{al-3}`) and **Lemma 5.2** (`\eqref{an}`):
`α_n = 2 n + 1 + α + R_n + R_n^* + \hat{R}_n`. -/
theorem alpha3_eq (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    alpha3 α t₁ t₂ t₃ n =
      2 * (n : ℝ) + 1 + α + R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n := by
  have h := recAlpha_eq_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n
  rw [Fin.sum_univ_three] at h
  change alpha3 α t₁ t₂ t₃ n =
    2 * (n : ℝ) + 1 + α + (R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) at h
  linarith

/-- `(S_1)` equation `\eqref{rn+1rn}`: `r_{n+1} + r_n = t₁ - α_n R_n`. -/
theorem s1_r3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    r3 α t₁ t₂ t₃ (n + 1) + r3 α t₁ t₂ t₃ n = t₁ - alpha3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n := by
  have h := s1_coeff_top_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n
  change r3 α t₁ t₂ t₃ (n + 1) + r3 α t₁ t₂ t₃ n +
    alpha3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n - t₁ = 0 at h
  linarith

/-- `(S_1)` equation `\eqref{rn+1*rn*}`: `r_{n+1}^* + r_n^* = τ R_n - α_n R_n^*`. -/
theorem s1_r3Star (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    r3Star α t₁ t₂ t₃ (n + 1) + r3Star α t₁ t₂ t₃ n =
      tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n - alpha3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n := by
  have h := s1_step_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) (tVec3_ne_zero ht₁ ht₂ ht₃) n 1
    (by decide)
  simp only [Fin.val_one, Nat.cast_one, Nat.sub_self, one_mul, tVec3_one, tVec3_mk0] at h
  change r3Star α t₁ t₂ t₃ (n + 1) + r3Star α t₁ t₂ t₃ n +
    alpha3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n -
    ((1 + 1 : ℝ) * t₂ * R3 α t₁ t₂ t₃ n) / t₁ = 0 at h
  rw [tau3_def]; linarith [show ((1 + 1 : ℝ) * t₂ * R3 α t₁ t₂ t₃ n) / t₁ =
    2 * t₂ / t₁ * R3 α t₁ t₂ t₃ n by ring]

/-- `(S_1)` equation `\eqref{hatrn+1hatrn}`:
`\hat{r}_{n+1} + \hat{r}_n = ρ R_n^* - α_n \hat{R}_n`. -/
theorem s1_r3Hat (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    r3Hat α t₁ t₂ t₃ (n + 1) + r3Hat α t₁ t₂ t₃ n =
      rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n - alpha3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n := by
  have h := s1_step_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) (tVec3_ne_zero ht₁ ht₂ ht₃) n 2
    (by decide)
  simp only [Fin.val_two, Nat.cast_ofNat, Nat.reduceSub, tVec3_two, tVec3_mk1] at h
  change r3Hat α t₁ t₂ t₃ (n + 1) + r3Hat α t₁ t₂ t₃ n +
    alpha3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n -
    ((2 + 1 : ℝ) * t₃ * R3Star α t₁ t₂ t₃ n) / (2 * t₂) = 0 at h
  rw [rho3_def]; linarith [show ((2 + 1 : ℝ) * t₃ * R3Star α t₁ t₂ t₃ n) / (2 * t₂) =
    3 * t₃ / (2 * t₂) * R3Star α t₁ t₂ t₃ n by ring]

/-- `(S_2')` at `z^{-2}` (`\eqref{bt-3}`):
`β_n = n (n + α) + r_n + r_n^* + \hat{r}_n + ∑_{j < n} (R_j + R_j^* + \hat{R}_j)`. -/
theorem beta3_eq_sum (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n =
      (n : ℝ) * ((n : ℝ) + α) + r3 α t₁ t₂ t₃ n + r3Star α t₁ t₂ t₃ n + r3Hat α t₁ t₂ t₃ n +
        ∑ j ∈ Finset.range n,
          (R3 α t₁ t₂ t₃ j + R3Star α t₁ t₂ t₃ j + R3Hat α t₁ t₂ t₃ j) := by
  have h := recBeta_eq_sum_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n
  rw [Fin.sum_univ_three] at h; simp only [Finset.sum_add_distrib]
  change beta3 α t₁ t₂ t₃ n = (n : ℝ) * ((n : ℝ) + α) +
    ((∑ j ∈ Finset.range n, R3 α t₁ t₂ t₃ j) + r3 α t₁ t₂ t₃ n +
      ((∑ j ∈ Finset.range n, R3Star α t₁ t₂ t₃ j) + r3Star α t₁ t₂ t₃ n) +
      ((∑ j ∈ Finset.range n, R3Hat α t₁ t₂ t₃ j) + r3Hat α t₁ t₂ t₃ n)) at h
  linarith

/-- `(S_2')` at `z^{-8}` (`\eqref{bnRnRn-1}`): `β_n R_n R_{n-1} = r_n (r_n - t₁)`. -/
theorem s2prime3_R3_prod (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) =
      r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) :=
  (s2prime_top_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n).symm

/-- `(S_2')` reduced equation `\eqref{bnRnRn-1*bnRn-1Rn*}`:
`β_n (R_n R_{n-1}^* + R_{n-1} R_n^*) = r_n^* (2 r_n - t₁)`. -/
theorem s2prime3_R3_R3Star_cross (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n *
        (R3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1) +
          R3 α t₁ t₂ t₃ (n - 1) * R3Star α t₁ t₂ t₃ n) =
      r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) := by
  have h7 := s2prime_high_generalM α (tVec3_mem_validParam t₁ t₂ ht₃)
    (tVec3_ne_zero ht₁ ht₂ ht₃) n (ℓ := 7) (by decide) (by decide)
  have hIcc : Finset.Icc (7 - (3 + 1)) (3 + 1) = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at h7
  simp only [Nat.reduceSub, Nat.reduceLT, dite_true, Nat.cast_ofNat, tVec3_mk1, tVec3_mk2,
    laurentCoeffR_3_one, laurentCoeffR_3_two α t₁ t₂ t₃ ht₂, laurentCoeffr_3_one,
    laurentCoeffr_3_two α t₁ t₂ t₃ ht₂] at h7
  have hτ : 2 * t₂ = tau3 t₁ t₂ * t₁ := by rw [tau3_def]; field_simp [ht₁]
  have hρ : 3 * t₃ = rho3 t₂ t₃ * (2 * t₂) := by rw [rho3_def]; field_simp [ht₂]
  rw [hρ, hτ] at h7
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have hfac : tau3 t₁ t₂ * rho3 t₂ t₃ ^ 2 ≠ 0 :=
    mul_ne_zero (tau3_ne_zero ht₁ ht₂) (pow_ne_zero 2 (rho3_ne_zero ht₂ ht₃))
  have heq : tau3 t₁ t₂ * rho3 t₂ t₃ ^ 2 *
      (beta3 α t₁ t₂ t₃ n * (R3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1) +
        R3 α t₁ t₂ t₃ (n - 1) * R3Star α t₁ t₂ t₃ n) -
      r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁)) = 0 := by
    change _ = beta3 α t₁ t₂ t₃ n * _ at h7
    linear_combination -h7 - 2 * tau3 t₁ t₂ ^ 2 * rho3 t₂ t₃ * h8
  linarith [(mul_eq_zero.mp heq).resolve_left hfac]

/-- `(S_2')` reduced equation `\eqref{RnhatRn-1hatRnRn-1Rn*Rn-1^*}`:
`τ β_n (R_n \hat{R}_{n-1} + \hat{R}_n R_{n-1}) + ρ β_n R_n^* R_{n-1}^*
  = ρ (r_n^*)^2 + 2 \hat{r}_n (τ r_n - t₂)`. -/
theorem s2prime3_R3_R3Hat_cross (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    tau3 t₁ t₂ * beta3 α t₁ t₂ t₃ n *
          (R3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1) +
            R3Hat α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1)) +
        rho3 t₂ t₃ * beta3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1) =
      rho3 t₂ t₃ * r3Star α t₁ t₂ t₃ n ^ 2 +
        2 * r3Hat α t₁ t₂ t₃ n * (tau3 t₁ t₂ * r3 α t₁ t₂ t₃ n - t₂) := by
  have h6 := s2prime_high_generalM α (tVec3_mem_validParam t₁ t₂ ht₃)
    (tVec3_ne_zero ht₁ ht₂ ht₃) n (ℓ := 6) (by decide) (by decide)
  have hIcc : Finset.Icc (6 - (3 + 1)) (3 + 1) = {2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at h6
  simp only [Nat.reduceSub, Nat.reduceLT, dite_true, Nat.cast_ofNat, Nat.cast_one, one_mul,
    tVec3_mk0, tVec3_mk1, tVec3_mk2, laurentCoeffR_3_zero α t₁ t₂ t₃ ht₁ ht₂ ht₃,
    laurentCoeffR_3_one, laurentCoeffR_3_two α t₁ t₂ t₃ ht₂,
    laurentCoeffr_3_zero α t₁ t₂ t₃ ht₁ ht₂ ht₃, laurentCoeffr_3_one,
    laurentCoeffr_3_two α t₁ t₂ t₃ ht₂] at h6
  have hτ : 2 * t₂ = tau3 t₁ t₂ * t₁ := by rw [tau3_def]; field_simp [ht₁]
  have hρ : 3 * t₃ = rho3 t₂ t₃ * (2 * t₂) := by rw [rho3_def]; field_simp [ht₂]
  rw [hρ, hτ] at h6
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have h7 := s2prime3_R3_R3Star_cross α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  set τ := tau3 t₁ t₂; set ρ := rho3 t₂ t₃; set β := beta3 α t₁ t₂ t₃ n
  have heq : ρ * (τ * β * (R3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1) +
        R3Hat α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1)) +
      ρ * β * R3Star α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1) -
      (ρ * r3Star α t₁ t₂ t₃ n ^ 2 +
        2 * r3Hat α t₁ t₂ t₃ n * (τ * r3 α t₁ t₂ t₃ n - t₂))) = 0 := by
    change _ = β * _ at h6
    linear_combination -h6 - (2 * τ * ρ + τ ^ 2) * h8 - 2 * τ * ρ * h7 +
      ρ * r3Hat α t₁ t₂ t₃ n * hτ
  linarith [(mul_eq_zero.mp heq).resolve_left (rho3_ne_zero ht₂ ht₃)]

/-- `(S_2')` reduced equation `\eqref{6t3hatrnrn*}`:
`β_n (τ (R_n + R_{n-1}) + R_{n-1}^* (R_n^* + \hat{R}_n) + R_n^* \hat{R}_{n-1})
  = (r_n^*)^2 - τ (2 n + α) r_n + 2 n t₂ + 2 \hat{r}_n r_n^*`. -/
theorem s2prime3_z5_reduced (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n *
        (tau3 t₁ t₂ * (R3 α t₁ t₂ t₃ n + R3 α t₁ t₂ t₃ (n - 1)) +
          R3Star α t₁ t₂ t₃ (n - 1) * (R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) +
          R3Star α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1)) =
      r3Star α t₁ t₂ t₃ n ^ 2 - tau3 t₁ t₂ * (2 * (n : ℝ) + α) * r3 α t₁ t₂ t₃ n +
        2 * (n : ℝ) * t₂ + 2 * r3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n := by
  have h5 := s2prime_m2_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) (tVec3_ne_zero ht₁ ht₂ ht₃) n
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h5
  simp only [Nat.reduceSub, Nat.reduceLT, dite_true, Nat.cast_ofNat, Nat.cast_one, one_mul,
    tVec3_mk0, tVec3_mk1, tVec3_mk2, auxR_mk0, auxr_mk0,
    laurentCoeffR_3_zero α t₁ t₂ t₃ ht₁ ht₂ ht₃, laurentCoeffR_3_one,
    laurentCoeffr_3_zero α t₁ t₂ t₃ ht₁ ht₂ ht₃, laurentCoeffr_3_one] at h5
  have hτ : 2 * t₂ = tau3 t₁ t₂ * t₁ := by rw [tau3_def]; field_simp [ht₁]
  have hρ : 3 * t₃ = rho3 t₂ t₃ * (2 * t₂) := by rw [rho3_def]; field_simp [ht₂]
  rw [← tau3_mul_rho3 t₁ t₃ ht₂, hρ] at h5
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have h7 := s2prime3_R3_R3Star_cross α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have h6 := s2prime3_R3_R3Hat_cross α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  set τ := tau3 t₁ t₂; set ρ := rho3 t₂ t₃; set β := beta3 α t₁ t₂ t₃ n
  have heq : ρ * (β * (τ * (R3 α t₁ t₂ t₃ n + R3 α t₁ t₂ t₃ (n - 1)) +
        R3Star α t₁ t₂ t₃ (n - 1) * (R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) +
        R3Star α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1)) -
      (r3Star α t₁ t₂ t₃ n ^ 2 - τ * (2 * (n : ℝ) + α) * r3 α t₁ t₂ t₃ n +
        2 * (n : ℝ) * t₂ + 2 * r3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n)) = 0 := by
    change _ = β * _ at h5
    linear_combination -h5 - 2 * τ * h8 - (τ + ρ) * h7 - h6 -
      (r3 α t₁ t₂ t₃ n + r3Star α t₁ t₂ t₃ n) * hτ
  linarith [(mul_eq_zero.mp heq).resolve_left (rho3_ne_zero ht₂ ht₃)]

/-- Elimination formula `\eqref{bnsRn-1}` for `β_n R_{n-1}^*`. -/
theorem beta3_mul_R3Star_pred (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1) =
      r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n -
        r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) * R3Star α t₁ t₂ t₃ n /
          R3 α t₁ t₂ t₃ n ^ 2 := by
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have h7 := s2prime3_R3_R3Star_cross α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  field_simp [hR]; linear_combination R3 α t₁ t₂ t₃ n * h7 - R3Star α t₁ t₂ t₃ n * h8

/-- Elimination formula `\eqref{Rh-3}` for `β_n \hat{R}_{n-1}`. -/
theorem beta3_mul_R3Hat_pred (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1) =
      1 / R3 α t₁ t₂ t₃ n *
          (r3Hat α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) +
            r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) *
              (R3Hat α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n)) +
        rho3 t₂ t₃ / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n) *
          (r3Star α t₁ t₂ t₃ n -
            r3 α t₁ t₂ t₃ n * (R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n)) *
          (r3Star α t₁ t₂ t₃ n +
            (t₁ - r3 α t₁ t₂ t₃ n) * (R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n)) := by
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have h6 := s2prime3_R3_R3Hat_cross α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hS := beta3_mul_R3Star_pred α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  have hτ : tau3 t₁ t₂ * t₁ = 2 * t₂ := by rw [tau3_def]; field_simp [ht₁]
  field_simp [hR, hτ0] at hS ⊢
  linear_combination R3 α t₁ t₂ t₃ n ^ 2 * h6 -
    tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n * h8 -
    rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n * hS + r3Hat α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n ^ 2 * hτ

/-- **Lemma 5.2** (`\eqref{bn}`): explicit expression for `β_n` in terms of the six auxiliary
quantities (valid for all `n : ℕ`, including `n = 0`). -/
theorem beta3_eq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n =
      1 / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n) *
          (1 - rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n)) *
          (r3Star α t₁ t₂ t₃ n -
            r3 α t₁ t₂ t₃ n * (R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n)) *
          (r3Star α t₁ t₂ t₃ n +
            (t₁ - r3 α t₁ t₂ t₃ n) * (R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n)) +
        2 * r3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n) +
        r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) / R3 α t₁ t₂ t₃ n ^ 2 *
          (1 - 2 * (R3Star α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n /
            (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n))) +
        (t₁ - 2 * r3 α t₁ t₂ t₃ n) / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n ^ 2) *
          (r3Hat α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n +
            R3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n) +
        ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r3 α t₁ t₂ t₃ n) / R3 α t₁ t₂ t₃ n := by
  have h5 := s2prime3_z5_reduced α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have hS := beta3_mul_R3Star_pred α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hH := beta3_mul_R3Hat_pred α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  have hτ : tau3 t₁ t₂ * t₁ = 2 * t₂ := by rw [tau3_def]; field_simp [ht₁]
  field_simp [hR, hτ0] at hS hH ⊢
  linear_combination tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n ^ 3 * h5 -
    tau3 t₁ t₂ ^ 2 * R3 α t₁ t₂ t₃ n ^ 2 * h8 -
    tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n * (R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) * hS -
    R3Star α t₁ t₂ t₃ n * hH - (n : ℝ) * tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n ^ 3 * hτ

/-- **Proposition 5.3** (`\eqref{rn+1rnRn}`): difference equation for `r_{n+1}`. -/
theorem diffEq3_r3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    r3 α t₁ t₂ t₃ (n + 1) =
      -r3 α t₁ t₂ t₃ n + t₁ -
        (2 * (n : ℝ) + 1 + α + R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) *
          R3 α t₁ t₂ t₃ n := by
  have h1 := s1_r3 α t₁ t₂ t₃ ht₃ n; rw [alpha3_eq α t₁ t₂ t₃ ht₃ n] at h1; linarith

/-- **Proposition 5.3** (`\eqref{rn+1*rn*Rn}`): difference equation for `r_{n+1}^*`. -/
theorem diffEq3_r3Star (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    r3Star α t₁ t₂ t₃ (n + 1) =
      -r3Star α t₁ t₂ t₃ n + tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n -
        (2 * (n : ℝ) + 1 + α + R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) *
          R3Star α t₁ t₂ t₃ n := by
  have h1 := s1_r3Star α t₁ t₂ t₃ ht₁ ht₂ ht₃ n; rw [alpha3_eq α t₁ t₂ t₃ ht₃ n] at h1; linarith

/-- **Proposition 5.3** (`\eqref{hatrn+1hatrnRn}`): difference equation for `\hat{r}_{n+1}`. -/
theorem diffEq3_r3Hat (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    r3Hat α t₁ t₂ t₃ (n + 1) =
      -r3Hat α t₁ t₂ t₃ n + rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n -
        (2 * (n : ℝ) + 1 + α + R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) *
          R3Hat α t₁ t₂ t₃ n := by
  have h1 := s1_r3Hat α t₁ t₂ t₃ ht₁ ht₂ ht₃ n; rw [alpha3_eq α t₁ t₂ t₃ ht₃ n] at h1; linarith

/-- **Proposition 5.3** (`\eqref{difequ6}`): difference equation for `R_n^*` (holds for all
`n : ℕ`, generalizing `1 ≤ n`; both sides vanish at `n = 0`). -/
theorem diffEq3_R3Star (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) * R3 α t₁ t₂ t₃ (n - 1) * R3Star α t₁ t₂ t₃ n =
      (r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) * R3 α t₁ t₂ t₃ (n - 1) +
        r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) * R3Star α t₁ t₂ t₃ (n - 1)) *
          R3 α t₁ t₂ t₃ n := by
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have h7 := s2prime3_R3_R3Star_cross α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  linear_combination R3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) * h7 -
    (R3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1) +
      R3 α t₁ t₂ t₃ (n - 1) * R3Star α t₁ t₂ t₃ n) * h8

/-- **Proposition 5.3** (`\eqref{difequ4}`): difference equation for `\hat{R}_n` (holds for all
`n : ℕ`, generalizing `1 ≤ n`; both sides vanish at `n = 0`). -/
theorem diffEq3_R3Hat (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    tau3 t₁ t₂ * r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) * R3 α t₁ t₂ t₃ (n - 1) ^ 2 *
        R3Hat α t₁ t₂ t₃ n =
      R3 α t₁ t₂ t₃ n *
        (rho3 t₂ t₃ *
            (r3Star α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) -
              r3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1)) *
            (r3Star α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) +
              (t₁ - r3 α t₁ t₂ t₃ n) * R3Star α t₁ t₂ t₃ (n - 1)) +
          tau3 t₁ t₂ * R3 α t₁ t₂ t₃ (n - 1) *
            (r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) * R3Hat α t₁ t₂ t₃ (n - 1) +
              (2 * r3 α t₁ t₂ t₃ n - t₁) * r3Hat α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1))) := by
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have h6 := s2prime3_R3_R3Hat_cross α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hS := diffEq3_R3Star α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hτ : tau3 t₁ t₂ * t₁ = 2 * t₂ := by rw [tau3_def]; field_simp [ht₁]
  linear_combination R3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) ^ 2 * h6 -
    R3 α t₁ t₂ t₃ (n - 1) *
      (tau3 t₁ t₂ * (R3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1) +
          R3Hat α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1)) +
        rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1)) * h8 -
    rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ (n - 1) * hS +
    r3Hat α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) ^ 2 * hτ

/-- **Proposition 5.3** (`\eqref{difequ5}`): difference equation for `R_n` (holds for all
`n : ℕ`, generalizing `1 ≤ n`; both sides vanish at `n = 0`). -/
theorem diffEq3_R3 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    R3 α t₁ t₂ t₃ n *
        ((r3Star α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) -
            r3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1)) *
          (r3Star α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) -
            (r3 α t₁ t₂ t₃ n - t₁) * R3Star α t₁ t₂ t₃ (n - 1)) *
          (rho3 t₂ t₃ / tau3 t₁ t₂ * R3Star α t₁ t₂ t₃ (n - 1) - R3 α t₁ t₂ t₃ (n - 1)) +
        (2 * r3 α t₁ t₂ t₃ n - t₁) *
          (r3Hat α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ (n - 1) +
            r3Star α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1)) * R3 α t₁ t₂ t₃ (n - 1) ^ 2 +
        r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) *
          (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ (n - 1) -
            2 * R3Star α t₁ t₂ t₃ (n - 1) * R3Hat α t₁ t₂ t₃ (n - 1)) * R3 α t₁ t₂ t₃ (n - 1) +
        ((2 * (n : ℝ) + α) * tau3 t₁ t₂ * r3 α t₁ t₂ t₃ n - 2 * (n : ℝ) * t₂ -
          2 * r3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n) * R3 α t₁ t₂ t₃ (n - 1) ^ 3) =
      tau3 t₁ t₂ * r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) * R3 α t₁ t₂ t₃ (n - 1) ^ 3 := by
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have h5 := s2prime3_z5_reduced α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hS := diffEq3_R3Star α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hH := diffEq3_R3Hat α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  field_simp [hτ0]
  linear_combination tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) ^ 3 * h5 -
    tau3 t₁ t₂ * R3 α t₁ t₂ t₃ (n - 1) ^ 2 *
      (tau3 t₁ t₂ * (R3 α t₁ t₂ t₃ n + R3 α t₁ t₂ t₃ (n - 1)) +
        R3Star α t₁ t₂ t₃ (n - 1) * (R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) +
        R3Star α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1)) * h8 -
    tau3 t₁ t₂ * R3 α t₁ t₂ t₃ (n - 1) *
      (R3Star α t₁ t₂ t₃ (n - 1) + R3Hat α t₁ t₂ t₃ (n - 1)) * hS -
    R3Star α t₁ t₂ t₃ (n - 1) * hH

/-- **Lemma 5.4** (`\eqref{pn-3}`):
`p(n, t₁, t₂, t₃) = -n (n + α) - ∑_{j < n} (R_j + R_j^* + \hat{R}_j)`. -/
theorem p3_eq_neg_sum (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    p3 α t₁ t₂ t₃ n =
      -(n : ℝ) * ((n : ℝ) + α) -
        ∑ j ∈ Finset.range n, (R3 α t₁ t₂ t₃ j + R3Star α t₁ t₂ t₃ j + R3Hat α t₁ t₂ t₃ j) := by
  have h := subleadingP_eq_neg_sum_auxR α (tVec3_mem_validParam t₁ t₂ ht₃) n
  simp_rw [Fin.sum_univ_three] at h; exact h

/-- **Lemma 5.4** (`\eqref{p(n)3_2}`): `p(n, t₁, t₂, t₃) = r_n + r_n^* + \hat{r}_n - β_n`. -/
theorem p3_eq_r_sub_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    p3 α t₁ t₂ t₃ n =
      r3 α t₁ t₂ t₃ n + r3Star α t₁ t₂ t₃ n + r3Hat α t₁ t₂ t₃ n - beta3 α t₁ t₂ t₃ n := by
  have h := subleadingP_eq_sum_auxr_sub_recBeta α (tVec3_mem_validParam t₁ t₂ ht₃) n
  rw [Fin.sum_univ_three] at h; exact h

/-! ### Remark (`t₃ → 0⁺` reduction of Section 5.1, lines 1216–1218) -/

private lemma rho3_tendsto_zero (t₂ : ℝ) :
    Tendsto (fun t₃ ↦ rho3 t₂ t₃) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t₃ : ℝ ↦ t₃) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [rho3_def] using (hid.const_mul 3).div_const (2 * t₂)

/-- **Remark** (lines 1216–1218): as `t₃ → 0⁺` (`\hat{R}_n → 0`), `\eqref{an}` reduces to
`\eqref{alphanRn}`. -/
theorem alpha3_tendsto_zero (α t₁ t₂ : ℝ) (n : ℕ) {α₀ R₀ R₀Star : ℝ}
    (hα : Tendsto (fun t₃ ↦ alpha3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 α₀))
    (hR : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀))
    (hRS : Tendsto (fun t₃ ↦ R3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀Star))
    (hRH : Tendsto (fun t₃ ↦ R3Hat α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 0)) :
    α₀ = 2 * (n : ℝ) + 1 + α + R₀ + R₀Star := by
  have hlim := (((tendsto_const_nhds (x := 2 * (n : ℝ) + 1 + α)).add hR).add hRS).add hRH
  rw [add_zero] at hlim
  exact tendsto_nhds_unique hα (hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t₃ (ht₃ : 0 < t₃)
    exact (alpha3_eq α t₁ t₂ t₃ ht₃ n).symm))

/-- **Remark** (lines 1216–1218): as `t₃ → 0⁺` (`\hat{R}_n → 0`, `\hat{r}_n → 0`), `\eqref{bn}`
reduces to `\eqref{betanRnrn}`. -/
theorem beta3_tendsto_zero (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (n : ℕ)
    {β₀ R₀ R₀Star r₀ r₀Star : ℝ} (hR₀ : R₀ ≠ 0)
    (hβ : Tendsto (fun t₃ ↦ beta3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 β₀))
    (hR : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀))
    (hRS : Tendsto (fun t₃ ↦ R3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀Star))
    (hRH : Tendsto (fun t₃ ↦ R3Hat α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto (fun t₃ ↦ r3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀))
    (hrS : Tendsto (fun t₃ ↦ r3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀Star))
    (hrH : Tendsto (fun t₃ ↦ r3Hat α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 0)) :
    β₀ = 1 / (tau3 t₁ t₂ * R₀) *
          (r₀Star - r₀ * (R₀Star / R₀)) * (r₀Star + (t₁ - r₀) * (R₀Star / R₀)) +
        r₀ * (t₁ - r₀) / R₀ ^ 2 + ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * r₀) / R₀ := by
  have hτR : tau3 t₁ t₂ * R₀ ≠ 0 := mul_ne_zero (tau3_ne_zero ht₁ ht₂) hR₀
  have hρ := rho3_tendsto_zero t₂
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div (hR.const_mul (tau3 t₁ t₂)) hτR).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hρ.mul hRS).div (hR.const_mul (tau3 t₁ t₂)) hτR))
  have h1' := (h1.mul (hrS.sub (hr.mul (hRS.div hR hR₀)))).mul
    (hrS.add (((tendsto_const_nhds (x := t₁)).sub hr).mul (hRS.div hR hR₀)))
  have h2 := ((hrH.const_mul 2).mul hrS).div (hR.const_mul (tau3 t₁ t₂)) hτR
  have h3 := ((hr.mul ((tendsto_const_nhds (x := t₁)).sub hr)).div (hR.pow 2)
      (pow_ne_zero 2 hR₀)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (((hRS.mul hRH).div (hR.const_mul (tau3 t₁ t₂)) hτR).const_mul 2))
  have h4 := (((tendsto_const_nhds (x := t₁)).sub (hr.const_mul 2)).div
    ((hR.pow 2).const_mul (tau3 t₁ t₂))
    (mul_ne_zero (tau3_ne_zero ht₁ ht₂) (pow_ne_zero 2 hR₀))).mul
    ((hrH.mul hRS).add (hRH.mul hrS))
  have h5 := ((tendsto_const_nhds (x := (n : ℝ) * t₁)).sub
    (hr.const_mul (2 * (n : ℝ) + α))).div hR hR₀
  have htot := (((h1'.add h2).add h3).add h4).add h5
  simp only [zero_mul, mul_zero, zero_div, sub_zero, add_zero, mul_one] at htot
  exact tendsto_nhds_unique hβ (htot.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t₃ (ht₃ : 0 < t₃)
    simp only [Pi.div_apply]
    exact (beta3_eq α t₁ t₂ t₃ ht₁ ht₂ ht₃ n).symm))

/-- **Remark** (lines 1216–1218): as `t₃ → 0⁺`, `\eqref{rn+1rnRn}` reduces to
`\eqref{Rnrndiffeq1}`. -/
theorem diffEq3_r3_tendsto_zero (α t₁ t₂ : ℝ) (n : ℕ) {R₀ R₀Star r₀ r_next : ℝ}
    (hR : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀))
    (hRS : Tendsto (fun t₃ ↦ R3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀Star))
    (hRH : Tendsto (fun t₃ ↦ R3Hat α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto (fun t₃ ↦ r3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀))
    (hrn : Tendsto (fun t₃ ↦ r3 α t₁ t₂ t₃ (n + 1)) (𝓝[>] 0) (𝓝 r_next)) :
    r_next = -r₀ + t₁ - (2 * (n : ℝ) + 1 + α + R₀ + R₀Star) * R₀ := by
  have h := (hr.neg.add (tendsto_const_nhds (x := t₁))).sub
    (((((tendsto_const_nhds (x := 2 * (n : ℝ) + 1 + α)).add hR).add hRS).add hRH).mul hR)
  rw [add_zero] at h
  exact tendsto_nhds_unique hrn (h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t₃ (ht₃ : 0 < t₃)
    exact (diffEq3_r3 α t₁ t₂ t₃ ht₃ n).symm))

/-- **Remark** (lines 1216–1218): as `t₃ → 0⁺`, `\eqref{rn+1*rn*Rn}` reduces to
`\eqref{Rnrndiffeq2}`. -/
theorem diffEq3_r3Star_tendsto_zero (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (n : ℕ)
    {R₀ R₀Star r₀Star rStar_next : ℝ}
    (hR : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀))
    (hRS : Tendsto (fun t₃ ↦ R3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀Star))
    (hRH : Tendsto (fun t₃ ↦ R3Hat α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 0))
    (hrS : Tendsto (fun t₃ ↦ r3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀Star))
    (hrSn : Tendsto (fun t₃ ↦ r3Star α t₁ t₂ t₃ (n + 1)) (𝓝[>] 0) (𝓝 rStar_next)) :
    rStar_next = -r₀Star + tau3 t₁ t₂ * R₀ - (2 * (n : ℝ) + 1 + α + R₀ + R₀Star) * R₀Star := by
  have h := (hrS.neg.add (hR.const_mul (tau3 t₁ t₂))).sub
    (((((tendsto_const_nhds (x := 2 * (n : ℝ) + 1 + α)).add hR).add hRS).add hRH).mul hRS)
  rw [add_zero] at h
  exact tendsto_nhds_unique hrSn (h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t₃ (ht₃ : 0 < t₃)
    exact (diffEq3_r3Star α t₁ t₂ t₃ ht₁ ht₂ ht₃ n).symm))

/-- **Remark** (lines 1216–1218): as `t₃ → 0⁺` (`\hat{R}_{n-1} → 0`, `\hat{r}_n → 0`),
`\eqref{difequ5}` reduces to `\eqref{Rnrndiffeq3}` whenever `R_{n-1}` has a nonzero limit. -/
theorem diffEq3_R3_tendsto_zero (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (n : ℕ)
    {R₀ R_prev R_prevStar r₀ r₀Star : ℝ} (hRp : R_prev ≠ 0)
    (hR : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀))
    (hRp_lim : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ (n - 1)) (𝓝[>] 0) (𝓝 R_prev))
    (hRSp : Tendsto (fun t₃ ↦ R3Star α t₁ t₂ t₃ (n - 1)) (𝓝[>] 0) (𝓝 R_prevStar))
    (hRHp : Tendsto (fun t₃ ↦ R3Hat α t₁ t₂ t₃ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto (fun t₃ ↦ r3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀))
    (hrS : Tendsto (fun t₃ ↦ r3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀Star))
    (hrH : Tendsto (fun t₃ ↦ r3Hat α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 0)) :
    R₀ * ((r₀Star ^ 2 / tau3 t₁ t₂ - (2 * (n : ℝ) + α) * r₀ + (n : ℝ) * t₁) * R_prev ^ 2 +
        r₀ * (t₁ - r₀) * R_prev +
        (r₀Star * (t₁ - 2 * r₀) * R_prev + r₀ * (r₀ - t₁) * R_prevStar) *
          (R_prevStar / tau3 t₁ t₂)) =
      r₀ * (r₀ - t₁) * R_prev ^ 2 := by
  have hρ := rho3_tendsto_zero t₂
  have h1 := (((hrS.mul hRp_lim).sub (hr.mul hRSp)).mul
    ((hrS.mul hRp_lim).sub ((hr.sub (tendsto_const_nhds (x := t₁))).mul hRSp))).mul
    (((hρ.div_const (tau3 t₁ t₂)).mul hRSp).sub hRp_lim)
  have h2 := (((hr.const_mul 2).sub (tendsto_const_nhds (x := t₁))).mul
    ((hrH.mul hRSp).add (hrS.mul hRHp))).mul (hRp_lim.pow 2)
  have h3 := ((hr.mul (hr.sub (tendsto_const_nhds (x := t₁)))).mul
    ((hRp_lim.const_mul (tau3 t₁ t₂)).sub ((hRSp.const_mul 2).mul hRHp))).mul hRp_lim
  have h4 := (((hr.const_mul ((2 * (n : ℝ) + α) * tau3 t₁ t₂)).sub
    (tendsto_const_nhds (x := 2 * (n : ℝ) * t₂))).sub
    ((hrH.const_mul 2).mul hrS)).mul (hRp_lim.pow 3)
  have hlhs := hR.mul (((h1.add h2).add h3).add h4)
  have hrhs := ((hr.const_mul (tau3 t₁ t₂)).mul ((tendsto_const_nhds (x := t₁)).sub hr)).mul
    (hRp_lim.pow 3)
  have heq := tendsto_nhds_unique (hlhs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t₃ (ht₃ : 0 < t₃)
    exact diffEq3_R3 α t₁ t₂ t₃ ht₁ ht₂ ht₃ n)) hrhs
  simp only [zero_mul, mul_zero, zero_div, zero_sub, sub_zero, add_zero] at heq
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  have hτ : tau3 t₁ t₂ * t₁ = 2 * t₂ := by rw [tau3_def]; field_simp [ht₁]
  field_simp [hτ0, hRp] at heq ⊢
  linear_combination -heq + (n : ℝ) * R_prev ^ 2 * R₀ * hτ

/-- **Remark** (lines 1216–1218): as `t₃ → 0⁺`, `\eqref{difequ6}` reduces to
`\eqref{Rnrndiffeq4}`. -/
theorem diffEq3_R3Star_tendsto_zero (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (n : ℕ)
    {R₀ R_prev R₀Star R_prevStar r₀ r₀Star : ℝ}
    (hR : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀))
    (hRp : Tendsto (fun t₃ ↦ R3 α t₁ t₂ t₃ (n - 1)) (𝓝[>] 0) (𝓝 R_prev))
    (hRS : Tendsto (fun t₃ ↦ R3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 R₀Star))
    (hRSp : Tendsto (fun t₃ ↦ R3Star α t₁ t₂ t₃ (n - 1)) (𝓝[>] 0) (𝓝 R_prevStar))
    (hr : Tendsto (fun t₃ ↦ r3 α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀))
    (hrS : Tendsto (fun t₃ ↦ r3Star α t₁ t₂ t₃ n) (𝓝[>] 0) (𝓝 r₀Star)) :
    r₀ * (r₀ - t₁) * R_prev * R₀Star =
      (r₀Star * (2 * r₀ - t₁) * R_prev + r₀ * (t₁ - r₀) * R_prevStar) * R₀ := by
  have hl := ((hr.mul (hr.sub (tendsto_const_nhds (x := t₁)))).mul hRp).mul hRS
  have hrr := (((hrS.mul ((hr.const_mul 2).sub (tendsto_const_nhds (x := t₁)))).mul hRp).add
    ((hr.mul ((tendsto_const_nhds (x := t₁)).sub hr)).mul hRSp)).mul hR
  exact tendsto_nhds_unique (hl.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t₃ (ht₃ : 0 < t₃)
    exact diffEq3_R3Star α t₁ t₂ t₃ ht₁ ht₂ ht₃ n)) hrr

end Papers.arxiv_2603_00391

end

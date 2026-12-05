module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_05123.IDMDefs

/-!
# Dark-Bright and Anti-Dark-Bright Solitons of the Defocusing IDM System

This module formalizes the discrete dark-bright and stationary anti-dark-bright solitons of the
two-component defocusing Integrable Discrete Manakov (IDM) system for `arXiv:2606.05123v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.dbSigma`, `dbOmega`, `dbPhaseFactor`, `dbCosTheta`, `dbSinTheta`,
  `dbDenomSign`, `dbCoeffC1`, `dbCoeffC`: dark-bright parameters, phase identities
  (`norm_dbPhaseFactor`, `sq_dbCosTheta_add_I_mul_dbSinTheta`), and interaction coefficient
  equivalence and sign criteria (`dbCoeffC1_eq_dbCoeffC`, `dbCoeffC_pos_iff`, `dbCoeffC_neg_iff`).
* `Papers.arxiv_2606_05123.dbHirotaG1`, `dbHirotaG2`, `dbHirotaF`, `dbSol1`, `dbSol2`,
  `idmDarkBrightH1a_dbHirota`, `idmDarkBrightH1b_dbHirota`, `idmDarkBrightH2_dbHirota`,
  `isDefocusingIDMAt_dbSol`, `isDefocusingIDM_dbSol`: exact second-order Hirota solution.
* `Papers.arxiv_2606_05123.dbRegularCompact1`, `dbRegularCompact2`,
  `dbSol1_eq_dbRegularCompact1`, `dbSol2_eq_dbRegularCompact2`, `dbSol2_eq_neg_dbRegularCompact2`,
  `isDefocusingIDM_dbRegularCompact`, `moving_regular_darkBright_nonvacuity`: regular `c > 0`
  hyperbolic `tanh`/`cosh` dark-bright solitons.
* `Papers.arxiv_2606_05123.dbSingularCompact1`, `dbSingularCompact2`,
  `dbSol_eq_dbSingularCompact_of_pos`, `dbSol_eq_dbSingularCompact_of_neg`,
  `isDefocusingIDMAt_dbSingularCompact`, `isDefocusingIDM_dbSingularCompact_stationary`,
  `fig6_stationary_antiDarkBright_nonvacuity`: singular `c < 0` `coth`/`sinh` solutions and
  lattice-regular stationary (`l = 0`) anti-dark-bright solitons.

## Source correspondence

* `paper.tex:831-844`: defocusing IDM system overview.
* `paper.tex:923-998`: dark-bright Hirota series and rational solution.
* `paper.tex:1000-1016`: regular `c > 0` compact `tanh`/`cosh` dark-bright solitons.
* `paper.tex:1023-1039`: singular `c < 0`
  `coth`/`sinh` solutions, stationary lattice-regular anti-dark-bright solitons, and Figure 6.

## Formalization Notes

* `paper.tex:980` (`arXiv:2606.05123v1`) prints `+c |a|^2 e^{2 i θ} e^{2(k n - σ t)}` for
  `g_n^{(1,2)}`, whereas `paper.tex:994` uses `-`. Disproved for `+` at
  `ρ = 7/10, k = 2/5, l = 0, a = 1, ε = 1` by `not_dbHirotaG1Printed_hirota_and_idm`.
* `paper.tex:1032` (`arXiv:2606.05123v1`) states stationary (`σ = 0`) lattice regularity on `ℤ`
  under `ξ₀ / k ∈ ℝ \ ℕ` instead of `ξ₀ / k ∈ ℝ \ ℤ` (`∀ n : ℤ, (n : ℝ) ≠ -ξ₀ / k`). Disproved at
  `ρ = 7/10, k = 33/20, l = 0, ξ₀ = -2 k` by
  `stationary_antiDarkBright_nat_exclusion_counterexample`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex Filter

/-! ### Phase-gauge symmetry and local congruence for the IDM system -/

/-- Multiplying the second component by a unit-modulus constant preserves `IsDefocusingIDMAt`. -/
theorem isDefocusingIDMAt_const_mul_right {q₁ q₂ : ℤ → ℝ → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    {n : ℤ} {t : ℝ} (hq : IsDefocusingIDMAt q₁ q₂ n t) :
    IsDefocusingIDMAt q₁ (fun m s ↦ u * q₂ m s) n t := by
  rw [isDefocusingIDMAt_iff] at hq ⊢
  rcases hq with ⟨hd₁, hd₂, heq₁, heq₂⟩
  have hd₂' := hd₂.hasDerivAt.const_mul u
  have hnorm : ‖u * q₂ n t‖ = ‖q₂ n t‖ := by rw [norm_mul, hu, one_mul]
  refine ⟨hd₁, hd₂'.differentiableAt, by simpa only [hnorm] using heq₁, ?_⟩
  rw [hd₂'.deriv, hnorm]; linear_combination u * heq₂

/-- Negating the second component preserves `IsDefocusingIDMAt`. -/
theorem isDefocusingIDMAt_neg_right {q₁ q₂ : ℤ → ℝ → ℂ} {n : ℤ} {t : ℝ}
    (hq : IsDefocusingIDMAt q₁ q₂ n t) : IsDefocusingIDMAt q₁ (fun m s ↦ -q₂ m s) n t := by
  simpa only [neg_one_mul] using isDefocusingIDMAt_const_mul_right (u := -1) (by simp) hq

/-- Negating the second component preserves `IsDefocusingIDM`. -/
theorem isDefocusingIDM_neg_right {q₁ q₂ : ℤ → ℝ → ℂ} (hq : IsDefocusingIDM q₁ q₂) :
    IsDefocusingIDM q₁ (fun m s ↦ -q₂ m s) := by
  rw [isDefocusingIDM_iff] at hq ⊢; exact fun n t ↦ isDefocusingIDMAt_neg_right (hq n t)

private lemma isDefocusingIDMAt_congr {p₁ p₂ q₁ q₂ : ℤ → ℝ → ℂ} {n : ℤ} {t : ℝ}
    (hp : IsDefocusingIDMAt p₁ p₂ n t) (h₁ : q₁ n =ᶠ[nhds t] p₁ n) (h₂ : q₂ n =ᶠ[nhds t] p₂ n)
    (h₁m : q₁ (n - 1) t = p₁ (n - 1) t) (h₁p : q₁ (n + 1) t = p₁ (n + 1) t)
    (h₂m : q₂ (n - 1) t = p₂ (n - 1) t) (h₂p : q₂ (n + 1) t = p₂ (n + 1) t) :
    IsDefocusingIDMAt q₁ q₂ n t := by
  rw [isDefocusingIDMAt_iff] at hp ⊢
  rcases hp with ⟨hdp₁, hdp₂, heq₁, heq₂⟩
  have hdq₁ := hdp₁.hasDerivAt.congr_of_eventuallyEq h₁
  have hdq₂ := hdp₂.hasDerivAt.congr_of_eventuallyEq h₂
  rw [h₁.self_of_nhds, h₂.self_of_nhds, h₁m, h₁p, h₂m, h₂p, hdq₁.deriv, hdq₂.deriv]
  exact ⟨hdq₁.differentiableAt, hdq₂.differentiableAt, heq₁, heq₂⟩

/-! ### Dark-bright soliton dispersion parameters, phase factor, and interaction coefficient -/

/-- Envelope velocity parameter `σ = 2(1 - ρ²) sinh k sin l` of a discrete dark-bright soliton. -/
noncomputable def dbSigma (ρ k l : ℝ) : ℝ := 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin l

@[simp] theorem dbSigma_apply (ρ k l : ℝ) :
    dbSigma ρ k l = 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin l := by rfl

/-- Vanishing of `dbSigma ρ k 0` in the stationary case `l = 0`. -/
theorem dbSigma_zero_right (ρ k : ℝ) : dbSigma ρ k 0 = 0 := by simp

/-- Carrier frequency parameter `ω = -2(1 - ρ²) cosh k cos l` of the bright component. -/
noncomputable def dbOmega (ρ k l : ℝ) : ℝ := -2 * (1 - ρ ^ 2) * Real.cosh k * Real.cos l

@[simp] theorem dbOmega_apply (ρ k l : ℝ) :
    dbOmega ρ k l = -2 * (1 - ρ ^ 2) * Real.cosh k * Real.cos l := by rfl

/-- Dark-component phase factor
`e^{2 i θ} = (sinh² k - sin² l + 2 i sinh k sin l) / (sinh² k + sin² l)`. -/
noncomputable def dbPhaseFactor (k l : ℝ) : ℂ :=
  (((Real.sinh k ^ 2 - Real.sin l ^ 2 : ℝ) : ℂ) +
    2 * I * ((Real.sinh k * Real.sin l : ℝ) : ℂ)) / ((Real.sinh k ^ 2 + Real.sin l ^ 2 : ℝ) : ℂ)

@[simp] theorem dbPhaseFactor_apply (k l : ℝ) :
    dbPhaseFactor k l = (((Real.sinh k ^ 2 - Real.sin l ^ 2 : ℝ) : ℂ) +
      2 * I * ((Real.sinh k * Real.sin l : ℝ) : ℂ)) /
      ((Real.sinh k ^ 2 + Real.sin l ^ 2 : ℝ) : ℂ) := by rfl

/-- Half-angle cosine `cos θ = sinh k / √(sinh² k + sin² l)` of the dark-component phase shift. -/
noncomputable def dbCosTheta (k l : ℝ) : ℝ :=
  Real.sinh k / Real.sqrt (Real.sinh k ^ 2 + Real.sin l ^ 2)

@[simp] theorem dbCosTheta_apply (k l : ℝ) :
    dbCosTheta k l = Real.sinh k / Real.sqrt (Real.sinh k ^ 2 + Real.sin l ^ 2) := by rfl

/-- Half-angle sine `sin θ = sin l / √(sinh² k + sin² l)` of the dark-component phase shift. -/
noncomputable def dbSinTheta (k l : ℝ) : ℝ :=
  Real.sin l / Real.sqrt (Real.sinh k ^ 2 + Real.sin l ^ 2)

@[simp] theorem dbSinTheta_apply (k l : ℝ) :
    dbSinTheta k l = Real.sin l / Real.sqrt (Real.sinh k ^ 2 + Real.sin l ^ 2) := by rfl

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

private lemma sinh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.sinh x < 0 := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : x < -x)]

private lemma sinh_eq_zero_iff {x : ℝ} : Real.sinh x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.sinh_zero]⟩
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · linarith [sinh_neg_of_neg hlt]
  · rfl
  · linarith [sinh_pos_of_pos hgt]

private lemma sinh_ne_zero_of_ne_zero {k : ℝ} (hk : k ≠ 0) : Real.sinh k ≠ 0 :=
  mt sinh_eq_zero_iff.mp hk

private lemma sinh_sq_add_sin_sq_pos {k : ℝ} (hk : k ≠ 0) (l : ℝ) :
    0 < Real.sinh k ^ 2 + Real.sin l ^ 2 := by
  have := sinh_ne_zero_of_ne_zero hk; positivity

/-- Pythagorean identity `cos² θ + sin² θ = 1` for `dbCosTheta` and `dbSinTheta` when `k ≠ 0`. -/
theorem dbCosTheta_sq_add_dbSinTheta_sq {k l : ℝ} (hk : k ≠ 0) :
    dbCosTheta k l ^ 2 + dbSinTheta k l ^ 2 = 1 := by
  have hD := sinh_sq_add_sin_sq_pos hk l
  simp only [dbCosTheta_apply, dbSinTheta_apply, div_pow, Real.sq_sqrt hD.le]; field_simp [hD.ne']

/-- Squaring `cos θ + i sin θ` recovers `dbPhaseFactor k l` when `k ≠ 0`. -/
theorem sq_dbCosTheta_add_I_mul_dbSinTheta {k l : ℝ} (hk : k ≠ 0) :
    ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2 = dbPhaseFactor k l := by
  have hD := sinh_sq_add_sin_sq_pos hk l
  have hre : dbCosTheta k l ^ 2 - dbSinTheta k l ^ 2 =
      (Real.sinh k ^ 2 - Real.sin l ^ 2) / (Real.sinh k ^ 2 + Real.sin l ^ 2) := by
    simp only [dbCosTheta_apply, dbSinTheta_apply, div_pow, Real.sq_sqrt hD.le]; ring
  have him : 2 * (dbCosTheta k l * dbSinTheta k l) =
      2 * (Real.sinh k * Real.sin l) / (Real.sinh k ^ 2 + Real.sin l ^ 2) := by
    simp only [dbCosTheta_apply, dbSinTheta_apply]
    rw [show 2 * (Real.sinh k / Real.sqrt (Real.sinh k ^ 2 + Real.sin l ^ 2) *
        (Real.sin l / Real.sqrt (Real.sinh k ^ 2 + Real.sin l ^ 2))) =
      2 * (Real.sinh k * Real.sin l) / Real.sqrt (Real.sinh k ^ 2 + Real.sin l ^ 2) ^ 2 by ring,
      Real.sq_sqrt hD.le]
  calc ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2
      = ((dbCosTheta k l ^ 2 - dbSinTheta k l ^ 2 : ℝ) : ℂ) +
          I * ((2 * (dbCosTheta k l * dbSinTheta k l) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_ofNat]
        linear_combination (dbSinTheta k l : ℂ) ^ 2 * I_sq
    _ = dbPhaseFactor k l := by
        rw [hre, him, dbPhaseFactor_apply]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

private lemma ofReal_add_I_mul_ofReal_eq_mk (x y : ℝ) : (x : ℂ) + I * (y : ℂ) = ⟨x, y⟩ := by
  apply Complex.ext <;> simp

/-- Unit-modulus property `‖dbPhaseFactor k l‖ = 1` when `k ≠ 0`. -/
theorem norm_dbPhaseFactor {k l : ℝ} (hk : k ≠ 0) : ‖dbPhaseFactor k l‖ = 1 := by
  have hsq : ‖(dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ofReal_add_I_mul_ofReal_eq_mk, Complex.normSq_mk, ← sq, ← sq]
    exact dbCosTheta_sq_add_dbSinTheta_sq hk
  have hn : ‖(dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)‖ = 1 := by
    nlinarith [norm_nonneg ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ))]
  rw [← sq_dbCosTheta_add_I_mul_dbSinTheta hk, norm_pow, hn, one_pow]

/-- Sign-determining denominator `ρ² - (1 - ρ²)(sinh² k + sin² l)` of the interaction
coefficient. -/
noncomputable def dbDenomSign (ρ k l : ℝ) : ℝ :=
  ρ ^ 2 - (1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2)

@[simp] theorem dbDenomSign_apply (ρ k l : ℝ) :
    dbDenomSign ρ k l = ρ ^ 2 - (1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) := by rfl

/-- Double-angle form of the dark-bright interaction coefficient `c`. -/
noncomputable def dbCoeffC1 (ρ k l : ℝ) : ℝ :=
  (Real.sinh k ^ 2 + Real.sin l ^ 2) / (2 * Real.sinh k ^ 2) *
    (1 / (2 * ρ ^ 2 + (1 - ρ ^ 2) * (Real.cos (2 * l) - Real.cosh (2 * k))))

@[simp] theorem dbCoeffC1_apply (ρ k l : ℝ) :
    dbCoeffC1 ρ k l = (Real.sinh k ^ 2 + Real.sin l ^ 2) / (2 * Real.sinh k ^ 2) *
      (1 / (2 * ρ ^ 2 + (1 - ρ ^ 2) * (Real.cos (2 * l) - Real.cosh (2 * k)))) := by rfl

/-- Compact form `c = 1 / (4 cos² θ [ρ² - (1 - ρ²)(sinh² k + sin² l)])` of the interaction
coefficient. -/
noncomputable def dbCoeffC (ρ k l : ℝ) : ℝ := 1 / (4 * dbCosTheta k l ^ 2 * dbDenomSign ρ k l)

@[simp] theorem dbCoeffC_apply (ρ k l : ℝ) :
    dbCoeffC ρ k l = 1 / (4 * dbCosTheta k l ^ 2 * dbDenomSign ρ k l) := by rfl

private lemma cosh_two_mul_eq (k : ℝ) : Real.cosh (2 * k) = 1 + 2 * Real.sinh k ^ 2 := by
  rw [Real.cosh_two_mul, Real.cosh_sq]; ring

/-- Equivalence of `dbCoeffC1` and `dbCoeffC` when `k ≠ 0`. -/
theorem dbCoeffC1_eq_dbCoeffC {ρ k l : ℝ} (hk : k ≠ 0) : dbCoeffC1 ρ k l = dbCoeffC ρ k l := by
  have hsh := sinh_ne_zero_of_ne_zero hk
  have hD := sinh_sq_add_sin_sq_pos hk l
  have hden2 : 2 * ρ ^ 2 + (1 - ρ ^ 2) * (Real.cos (2 * l) - Real.cosh (2 * k)) =
      2 * dbDenomSign ρ k l := by
    rw [Real.cos_two_mul, Real.cos_sq', cosh_two_mul_eq, dbDenomSign_apply]; ring
  rw [dbCoeffC1_apply, hden2, dbCoeffC_apply, dbCosTheta_apply, div_pow, Real.sq_sqrt hD.le]
  have hDne := hD.ne'; field_simp [hsh, hDne]; ring

private lemma dbCosTheta_sq_pos {k l : ℝ} (hk : k ≠ 0) : 0 < dbCosTheta k l ^ 2 := by
  have hne : dbCosTheta k l ≠ 0 := div_ne_zero (sinh_ne_zero_of_ne_zero hk)
    (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk l)).ne'
  positivity

/-- Positivity criterion `0 < dbCoeffC ρ k l ↔ 0 < dbDenomSign ρ k l` when `k ≠ 0`. -/
theorem dbCoeffC_pos_iff {ρ k l : ℝ} (hk : k ≠ 0) :
    0 < dbCoeffC ρ k l ↔ 0 < dbDenomSign ρ k l := by
  rw [dbCoeffC_apply, one_div_pos]
  exact mul_pos_iff_of_pos_left (mul_pos (by norm_num) (dbCosTheta_sq_pos hk))

/-- Negativity criterion `dbCoeffC ρ k l < 0 ↔ dbDenomSign ρ k l < 0` when `k ≠ 0`. -/
theorem dbCoeffC_neg_iff {ρ k l : ℝ} (hk : k ≠ 0) :
    dbCoeffC ρ k l < 0 ↔ dbDenomSign ρ k l < 0 := by
  rw [dbCoeffC_apply, one_div_neg]
  have hc : 0 < 4 * dbCosTheta k l ^ 2 := mul_pos (by norm_num) (dbCosTheta_sq_pos hk)
  constructor <;> intro h <;> nlinarith

/-- Nonvanishing of `dbCoeffC ρ k l` when `k ≠ 0` and `dbDenomSign ρ k l ≠ 0`. -/
theorem dbCoeffC_ne_zero {ρ k l : ℝ} (hk : k ≠ 0) (hden : dbDenomSign ρ k l ≠ 0) :
    dbCoeffC ρ k l ≠ 0 := by
  rw [dbCoeffC_apply]
  exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (dbCosTheta_sq_pos hk).ne') hden)

/-! ### Exact second-order Hirota functions and rational dark-bright IDM solutions -/

/-- Dark-component Hirota numerator `g_n^{(1)}(t) = 1 - ε² c ‖a‖² e^{2 i θ} e^{2(k n - σ t)}`. -/
noncomputable def dbHirotaG1 (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 - ((ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 : ℝ) : ℂ) * dbPhaseFactor k l *
    ((Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) : ℝ) : ℂ)

@[simp] theorem dbHirotaG1_apply (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbHirotaG1 ρ k l a ε n t = 1 - ((ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 : ℝ) : ℂ) *
      dbPhaseFactor k l * ((Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) : ℝ) : ℂ) := by rfl

/-- Bright-component Hirota numerator `g_n^{(2)}(t) = ε a e^{k n - σ t + i(l n - ω t)}`. -/
noncomputable def dbHirotaG2 (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  (ε : ℂ) * a * Complex.exp (((k * (n : ℝ) - dbSigma ρ k l * t : ℝ) : ℂ) +
    I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ))

@[simp] theorem dbHirotaG2_apply (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbHirotaG2 ρ k l a ε n t = (ε : ℂ) * a *
      Complex.exp (((k * (n : ℝ) - dbSigma ρ k l * t : ℝ) : ℂ) +
        I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) := by rfl

/-- Real Hirota denominator `f_n(t) = 1 + ε² c ‖a‖² e^{2(k n - σ t)}`. -/
noncomputable def dbHirotaF (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t))

@[simp] theorem dbHirotaF_apply (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbHirotaF ρ k l a ε n t =
      1 + ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) := by
  rfl

/-- Dark component `q_n^{(1)}(t)` of the rational dark-bright IDM soliton (`k₀ = 0`). -/
noncomputable def dbSol1 (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  idmDarkBrightAnsatz1 ρ 0 (dbHirotaG1 ρ k l a ε) (dbHirotaF ρ k l a ε) n t

@[simp] theorem dbSol1_apply (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbSol1 ρ k l a ε n t =
      idmDarkBrightAnsatz1 ρ 0 (dbHirotaG1 ρ k l a ε) (dbHirotaF ρ k l a ε) n t := by rfl

/-- Bright component `q_n^{(2)}(t)` of the rational dark-bright IDM soliton. -/
noncomputable def dbSol2 (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  idmDarkBrightAnsatz2 (dbHirotaG2 ρ k l a ε) (dbHirotaF ρ k l a ε) n t

@[simp] theorem dbSol2_apply (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbSol2 ρ k l a ε n t =
      idmDarkBrightAnsatz2 (dbHirotaG2 ρ k l a ε) (dbHirotaF ρ k l a ε) n t := by rfl

private lemma hasDerivAt_exp_two_env (ρ k l : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * s)))
      (-2 * dbSigma ρ k l * Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (k * (n : ℝ) - dbSigma ρ k l * s))
      (-2 * dbSigma ρ k l) t :=
    (((hasDerivAt_id t).const_mul (dbSigma ρ k l)).const_sub (k * (n : ℝ)) |>.const_mul
      2).congr_deriv (by ring)
  exact hlin.exp.congr_deriv (by ring)

private lemma hasDerivAt_dbHirotaF (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (dbHirotaF ρ k l a ε n) (-2 * dbSigma ρ k l * (ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2) *
      Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t))) t :=
  (((hasDerivAt_exp_two_env ρ k l n t).const_mul (ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2)).const_add
    1 |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by rw [dbHirotaF_apply])).congr_deriv
    (by ring)

private lemma hasDerivAt_dbHirotaG1 (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (dbHirotaG1 ρ k l a ε n)
      (((2 * dbSigma ρ k l * (ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2) : ℝ) : ℂ) *
        dbPhaseFactor k l * ((Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) : ℝ) : ℂ)) t := by
  have hmul := (HasDerivAt.ofReal_comp (hasDerivAt_exp_two_env ρ k l n t)).const_mul
    (((ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 : ℝ) : ℂ) * dbPhaseFactor k l)
  refine ((hmul.const_sub 1).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rw [dbHirotaG1_apply])).congr_deriv ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring

private lemma hasDerivAt_dbHirotaG2 (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (dbHirotaG2 ρ k l a ε n)
      (-((dbSigma ρ k l : ℂ) + I * (dbOmega ρ k l : ℂ)) * dbHirotaG2 ρ k l a ε n t) t := by
  have hr1 : HasDerivAt (fun s : ℝ ↦ k * (n : ℝ) - dbSigma ρ k l * s) (-dbSigma ρ k l) t :=
    (((hasDerivAt_id t).const_mul (dbSigma ρ k l)).const_sub (k * (n : ℝ))).congr_deriv (by ring)
  have hr2 : HasDerivAt (fun s : ℝ ↦ l * (n : ℝ) - dbOmega ρ k l * s) (-dbOmega ρ k l) t :=
    (((hasDerivAt_id t).const_mul (dbOmega ρ k l)).const_sub (l * (n : ℝ))).congr_deriv (by ring)
  have hlin : HasDerivAt (fun s : ℝ ↦ ((k * (n : ℝ) - dbSigma ρ k l * s : ℝ) : ℂ) +
      I * ((l * (n : ℝ) - dbOmega ρ k l * s : ℝ) : ℂ))
      (-((dbSigma ρ k l : ℂ) + I * (dbOmega ρ k l : ℂ))) t :=
    ((HasDerivAt.ofReal_comp hr1).add ((HasDerivAt.ofReal_comp hr2).const_mul I)).congr_deriv
      (by simp only [Complex.ofReal_neg]; ring)
  refine ((hlin.cexp.const_mul ((ε : ℂ) * a)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rw [dbHirotaG2_apply])).congr_deriv ?_
  rw [dbHirotaG2_apply]; ring

private lemma exp_two_env_shift_add (ρ k l : ℝ) (n : ℤ) (t : ℝ) :
    Real.exp (2 * (k * ((n + 1 : ℤ) : ℝ) - dbSigma ρ k l * t)) =
      Real.exp (2 * k) * Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) := by
  push_cast; rw [← Real.exp_add]; ring_nf

private lemma exp_two_env_shift_sub (ρ k l : ℝ) (n : ℤ) (t : ℝ) :
    Real.exp (2 * (k * ((n - 1 : ℤ) : ℝ) - dbSigma ρ k l * t)) =
      Real.exp (-(2 * k)) * Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) := by
  push_cast; rw [← Real.exp_add]; ring_nf

private lemma exp_two_add_exp_neg_two_eq (k : ℝ) :
    Real.exp (2 * k) + Real.exp (-(2 * k)) = 2 + 4 * Real.sinh k ^ 2 := by
  rw [show Real.exp (2 * k) + Real.exp (-(2 * k)) = 2 * Real.cosh (2 * k) by
    rw [Real.cosh_eq]; ring, cosh_two_mul_eq]; ring

/-- Exact vanishing of `idmDarkBrightH1a` on `(dbHirotaG1, dbHirotaF)` at `k₀ = 0` when `k ≠ 0`. -/
theorem idmDarkBrightH1a_dbHirota (ρ : ℝ) {k : ℝ} (hk : k ≠ 0) (l : ℝ) (a : ℂ) (ε : ℝ)
    (n : ℤ) (t : ℝ) :
    idmDarkBrightH1a ρ 0 (dbHirotaG1 ρ k l a ε) (dbHirotaF ρ k l a ε) n t = 0 := by
  rw [idmDarkBrightH1a_apply, scalarHirotaH1_apply, (hasDerivAt_dbHirotaG1 ρ k l a ε n t).deriv,
    (hasDerivAt_dbHirotaF ρ k l a ε n t).deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Real.cos_zero,
    Complex.ofReal_one, dbHirotaG1_apply, dbHirotaF_apply, exp_two_env_shift_add,
    exp_two_env_shift_sub]
  let A : ℝ := ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2
  let E : ℝ := Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t))
  let u : ℂ := dbPhaseFactor k l
  have hexp_prod : (Real.exp (2 * k) : ℂ) * (Real.exp (-(2 * k)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hexp_sum : (Real.exp (2 * k) : ℂ) + (Real.exp (-(2 * k)) : ℂ) =
      2 + 4 * (Real.sinh k : ℂ) ^ 2 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal (exp_two_add_exp_neg_two_eq k)
  have hphase : I * (Real.sin l : ℂ) * (u + 1) + (Real.sinh k : ℂ) * (1 - u) = 0 := by
    have hD : ((Real.sinh k ^ 2 + Real.sin l ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sinh_sq_add_sin_sq_pos hk l).ne'
    dsimp [u]; rw [dbPhaseFactor_apply]; field_simp [hD]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination 2 * (Real.sinh k : ℂ) * (Real.sin l : ℂ) ^ 2 * I_sq
  change I * ((((2 * dbSigma ρ k l * A : ℝ) : ℂ) * u * (E : ℂ)) * ((1 + A * E : ℝ) : ℂ) -
      ((-2 * dbSigma ρ k l * A * E : ℝ) : ℂ) * (1 - (A : ℂ) * u * (E : ℂ))) +
    ((1 - ρ ^ 2 : ℝ) : ℂ) *
      ((1 - (A : ℂ) * u * ((Real.exp (2 * k) * E : ℝ) : ℂ)) *
          ((1 + A * (Real.exp (-(2 * k)) * E) : ℝ) : ℂ) +
        (1 - (A : ℂ) * u * ((Real.exp (-(2 * k)) * E : ℝ) : ℂ)) *
          ((1 + A * (Real.exp (2 * k) * E) : ℝ) : ℂ) -
        2 * 1 * (1 - (A : ℂ) * u * (E : ℂ)) * ((1 + A * E : ℝ) : ℂ)) = 0
  rw [dbSigma_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination
    -2 * ((1 - (ρ : ℂ) ^ 2) * (A : ℂ) ^ 2 * u * (E : ℂ) ^ 2) * hexp_prod +
    ((1 - (ρ : ℂ) ^ 2) * (A : ℂ) * (E : ℂ) * (1 - u)) * hexp_sum +
    4 * ((1 - (ρ : ℂ) ^ 2) * (Real.sinh k : ℂ) * (A : ℂ) * (E : ℂ)) * hphase

private lemma cexp_add_I_decomp (x y : ℝ) :
    Complex.exp ((x : ℂ) + I * (y : ℂ)) =
      ((Real.cosh x + Real.sinh x : ℝ) : ℂ) * ((Real.cos y : ℂ) + I * (Real.sin y : ℂ)) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm I, Complex.exp_mul_I, ← Real.cosh_add_sinh]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- Exact vanishing of `idmDarkBrightH1b` on `(dbHirotaG2, dbHirotaF)`. -/
theorem idmDarkBrightH1b_dbHirota (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmDarkBrightH1b ρ (dbHirotaG2 ρ k l a ε) (dbHirotaF ρ k l a ε) n t = 0 := by
  rw [idmDarkBrightH1b_apply, (hasDerivAt_dbHirotaG2 ρ k l a ε n t).deriv,
    (hasDerivAt_dbHirotaF ρ k l a ε n t).deriv]
  have hg_shift : ∀ d : ℤ, dbHirotaG2 ρ k l a ε (n + d) t =
      Complex.exp (((k * (d : ℝ) : ℝ) : ℂ) + I * ((l * (d : ℝ) : ℝ) : ℂ)) *
        dbHirotaG2 ρ k l a ε n t := fun d ↦ by
    simp only [dbHirotaG2_apply, Int.cast_add]
    rw [show (((k * ((n : ℝ) + (d : ℝ)) - dbSigma ρ k l * t : ℝ) : ℂ) +
        I * ((l * ((n : ℝ) + (d : ℝ)) - dbOmega ρ k l * t : ℝ) : ℂ)) =
      (((k * (d : ℝ) : ℝ) : ℂ) + I * ((l * (d : ℝ) : ℝ) : ℂ)) +
        (((k * (n : ℝ) - dbSigma ρ k l * t : ℝ) : ℂ) +
          I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]; ring,
      Complex.exp_add]; ring
  have hsub : n - 1 = n + (-1 : ℤ) := by omega
  rw [hg_shift 1, hsub, hg_shift (-1), ← hsub]
  simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg]
  rw [dbHirotaF_apply, dbHirotaF_apply, dbHirotaF_apply, exp_two_env_shift_add,
    exp_two_env_shift_sub, cexp_add_I_decomp k l, cexp_add_I_decomp (-k) (-l)]
  have he_pos : (Real.exp (2 * k) : ℂ) = ((Real.cosh k : ℂ) + (Real.sinh k : ℂ)) ^ 2 := by
    have h : Real.exp (2 * k) = (Real.cosh k + Real.sinh k) ^ 2 := by
      rw [Real.cosh_add_sinh, sq, ← Real.exp_add]; ring_nf
    simpa only [Complex.ofReal_pow, Complex.ofReal_add] using congrArg Complex.ofReal h
  have he_neg : (Real.exp (-(2 * k)) : ℂ) = ((Real.cosh k : ℂ) - (Real.sinh k : ℂ)) ^ 2 := by
    have h : Real.exp (-(2 * k)) = (Real.cosh k - Real.sinh k) ^ 2 := by
      rw [Real.cosh_sub_sinh, sq, ← Real.exp_add]; ring_nf
    simpa only [Complex.ofReal_pow, Complex.ofReal_sub] using congrArg Complex.ofReal h
  have hhyp : (Real.cosh k : ℂ) ^ 2 - (Real.sinh k : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cosh_sq_sub_sinh_sq k)
  simp only [Real.cosh_neg, Real.sinh_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [he_pos, he_neg, dbSigma_apply, dbOmega_apply]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  let G := dbHirotaG2 ρ k l a ε n t
  let A : ℂ := (ε : ℂ) ^ 2 * (dbCoeffC ρ k l : ℂ) * (‖a‖ : ℂ) ^ 2
  let E : ℂ := (Real.exp (2 * (k * (n : ℝ) -
    2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin l * t)) : ℂ)
  linear_combination
    G * ((1 - (ρ : ℂ) ^ 2) * A * E *
      (2 * (Real.cosh k : ℂ) * (Real.cos l : ℂ) -
        2 * I * (Real.sinh k : ℂ) * (Real.sin l : ℂ))) * hhyp +
    G * (2 * (1 - (ρ : ℂ) ^ 2) * (Real.cosh k : ℂ) * (Real.cos l : ℂ) * (1 + A * E)) * I_sq

/-- Exact vanishing of `idmDarkBrightH2` on `(dbHirotaG1, dbHirotaG2, dbHirotaF)` whenever
`k ≠ 0` and `dbDenomSign ρ k l ≠ 0`. -/
theorem idmDarkBrightH2_dbHirota {ρ k l : ℝ} (hk : k ≠ 0) (hden : dbDenomSign ρ k l ≠ 0)
    (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmDarkBrightH2 ρ (dbHirotaG1 ρ k l a ε) (dbHirotaG2 ρ k l a ε) (dbHirotaF ρ k l a ε) n t =
      0 := by
  have hsh := sinh_ne_zero_of_ne_zero hk
  have hD := sinh_sq_add_sin_sq_pos hk l
  have hg2_norm : ‖dbHirotaG2 ρ k l a ε n t‖ ^ 2 =
      ε ^ 2 * ‖a‖ ^ 2 * Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) := by
    have hexp2 : Real.exp (k * (n : ℝ) - dbSigma ρ k l * t) ^ 2 =
        Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) := by rw [sq, ← Real.exp_add]; ring_nf
    rw [dbHirotaG2_apply, Complex.exp_add, ← Complex.ofReal_exp, mul_comm I, norm_mul, norm_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow,
      mul_pow, sq_abs, hexp2]
  have hre : (dbPhaseFactor k l).re =
      (Real.sinh k ^ 2 - Real.sin l ^ 2) / (Real.sinh k ^ 2 + Real.sin l ^ 2) := by
    have hz : dbPhaseFactor k l =
        (((Real.sinh k ^ 2 - Real.sin l ^ 2) / (Real.sinh k ^ 2 + Real.sin l ^ 2) : ℝ) : ℂ) +
          I * ((2 * (Real.sinh k * Real.sin l) / (Real.sinh k ^ 2 + Real.sin l ^ 2) : ℝ) : ℂ) := by
      rw [dbPhaseFactor_apply]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [hz, ofReal_add_I_mul_ofReal_eq_mk]
  let r : ℝ := ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t))
  have hg1_norm : ‖dbHirotaG1 ρ k l a ε n t‖ ^ 2 = 1 - 2 * r * (dbPhaseFactor k l).re + r ^ 2 := by
    have hu2 : (dbPhaseFactor k l).re * (dbPhaseFactor k l).re +
        (dbPhaseFactor k l).im * (dbPhaseFactor k l).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_dbPhaseFactor hk, one_pow]
    have hz : dbHirotaG1 ρ k l a ε n t =
        ⟨1 - r * (dbPhaseFactor k l).re, -(r * (dbPhaseFactor k l).im)⟩ := by
      rw [dbHirotaG1_apply]; dsimp only [r]
      apply Complex.ext <;>
        simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im] <;> ring
    rw [← Complex.normSq_eq_norm_sq, hz, Complex.normSq_mk]; linear_combination r ^ 2 * hu2
  rw [idmDarkBrightH2_apply, hg2_norm, hg1_norm, hre]
  dsimp only [r]
  rw [dbHirotaF_apply, dbHirotaF_apply, dbHirotaF_apply, exp_two_env_shift_add,
    exp_two_env_shift_sub]
  have hexp_prod : Real.exp (2 * k) * Real.exp (-(2 * k)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_sum := exp_two_add_exp_neg_two_eq k
  have hDne := hD.ne'
  have hc_val : dbCoeffC ρ k l =
      (Real.sinh k ^ 2 + Real.sin l ^ 2) / (4 * Real.sinh k ^ 2 * dbDenomSign ρ k l) := by
    rw [dbCoeffC_apply, dbCosTheta_apply, div_pow, Real.sq_sqrt hD.le]; field_simp [hsh, hDne]
  rw [hc_val]; field_simp [hsh, hDne, hden]; rw [dbDenomSign_apply]
  let E := Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t))
  linear_combination
    -(1 - ρ ^ 2) * E ^ 2 * ε ^ 4 * ‖a‖ ^ 4 * (Real.sinh k ^ 2 + Real.sin l ^ 2) ^ 2 * hexp_prod -
    4 * (1 - ρ ^ 2) * E * ε ^ 2 * ‖a‖ ^ 2 * Real.sinh k ^ 2 * (Real.sinh k ^ 2 + Real.sin l ^ 2) *
      (ρ ^ 2 - (1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2)) * hexp_sum

/-- Pointwise satisfaction of `IsDefocusingIDMAt` by `(dbSol1, dbSol2)` wherever `dbHirotaF` is
nonzero at `n - 1, n, n + 1`. -/
theorem isDefocusingIDMAt_dbSol {ρ k l : ℝ} (hk : k ≠ 0) (hden : dbDenomSign ρ k l ≠ 0)
    {a : ℂ} {ε : ℝ} {n : ℤ} {t : ℝ} (hfm : dbHirotaF ρ k l a ε (n - 1) t ≠ 0)
    (hfn : dbHirotaF ρ k l a ε n t ≠ 0) (hfp : dbHirotaF ρ k l a ε (n + 1) t ≠ 0) :
    IsDefocusingIDMAt (dbSol1 ρ k l a ε) (dbSol2 ρ k l a ε) n t :=
  isDefocusingIDMAt_darkBrightAnsatz (hasDerivAt_dbHirotaG1 ρ k l a ε n t).differentiableAt
    (hasDerivAt_dbHirotaG2 ρ k l a ε n t).differentiableAt
    (hasDerivAt_dbHirotaF ρ k l a ε n t).differentiableAt hfm hfn hfp
    (idmDarkBrightH1a_dbHirota ρ hk l a ε n t) (idmDarkBrightH1b_dbHirota ρ k l a ε n t)
    (idmDarkBrightH2_dbHirota hk hden a ε n t)

/-- Strict positivity `0 < dbHirotaF ρ k l a ε n t` globally on `ℤ × ℝ` when `k ≠ 0` and
`0 < dbDenomSign ρ k l` (`c > 0`). -/
theorem dbHirotaF_pos {ρ k l : ℝ} (hk : k ≠ 0) (hden : 0 < dbDenomSign ρ k l)
    (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : 0 < dbHirotaF ρ k l a ε n t := by
  rw [dbHirotaF_apply]
  have hc : 0 < dbCoeffC ρ k l := (dbCoeffC_pos_iff hk).mpr hden
  have : 0 ≤ ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 *
      Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) := by positivity
  linarith

/-- Global satisfaction of `IsDefocusingIDM` on `ℤ × ℝ` by `(dbSol1, dbSol2)` in the regular
`c > 0` regime (`k ≠ 0` and `0 < dbDenomSign ρ k l`). -/
theorem isDefocusingIDM_dbSol {ρ k l : ℝ} (hk : k ≠ 0) (hden : 0 < dbDenomSign ρ k l)
    (a : ℂ) (ε : ℝ) : IsDefocusingIDM (dbSol1 ρ k l a ε) (dbSol2 ρ k l a ε) := by
  rw [isDefocusingIDM_iff]
  exact fun n t ↦ isDefocusingIDMAt_dbSol hk hden.ne' (dbHirotaF_pos hk hden a ε (n - 1) t).ne'
    (dbHirotaF_pos hk hden a ε n t).ne' (dbHirotaF_pos hk hden a ε (n + 1) t).ne'

/-! ### Source-errata counterexample for the `+c ‖a‖²` sign in the second-order numerator -/

/-- Unrepaired dark-component numerator with `+ε² c ‖a‖² e^{2 i θ} e^{2(k n - σ t)}`. -/
noncomputable def dbHirotaG1Printed (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 + ((ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 : ℝ) : ℂ) * dbPhaseFactor k l *
    ((Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) : ℝ) : ℂ)

@[simp] theorem dbHirotaG1Printed_apply (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbHirotaG1Printed ρ k l a ε n t = 1 + ((ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 : ℝ) : ℂ) *
      dbPhaseFactor k l * ((Real.exp (2 * (k * (n : ℝ) - dbSigma ρ k l * t)) : ℝ) : ℂ) := by rfl

/-- Unrepaired first IDM component associated with `dbHirotaG1Printed`. -/
noncomputable def dbSol1Printed (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  idmDarkBrightAnsatz1 ρ 0 (dbHirotaG1Printed ρ k l a ε) (dbHirotaF ρ k l a ε) n t

@[simp] theorem dbSol1Printed_apply (ρ k l : ℝ) (a : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbSol1Printed ρ k l a ε n t =
      idmDarkBrightAnsatz1 ρ 0 (dbHirotaG1Printed ρ k l a ε) (dbHirotaF ρ k l a ε) n t := by rfl

private lemma sinh_two_fifths_sq_le : Real.sinh (2 / 5 : ℝ) ^ 2 ≤ 64 / 225 := by
  have he_neg : (3 / 5 : ℝ) ≤ Real.exp (-(2 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(2 / 5 : ℝ))]
  have he_pos : Real.exp (2 / 5 : ℝ) ≤ 5 / 3 := by
    have hprod : Real.exp (2 / 5 : ℝ) * Real.exp (-(2 / 5 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (2 / 5 : ℝ)]
  have hsh_pos : 0 < Real.sinh (2 / 5 : ℝ) := sinh_pos_of_pos (by norm_num)
  have hsh_le : Real.sinh (2 / 5 : ℝ) ≤ 8 / 15 := by rw [Real.sinh_eq]; linarith
  nlinarith

/-- At `ρ = 7/10, k = 2/5, l = 0, a = 1, ε = 1`, replacing `-` in `dbHirotaG1` by `+`
(`dbHirotaG1Printed`) violates both `idmDarkBrightH2 = 0` and `IsDefocusingIDM`. -/
theorem not_dbHirotaG1Printed_hirota_and_idm :
    0 < (7 / 10 : ℝ) ∧ (7 / 10 : ℝ) < 1 ∧ 0 < dbDenomSign (7 / 10) (2 / 5) 0 ∧
      idmDarkBrightH2 (7 / 10) (dbHirotaG1Printed (7 / 10) (2 / 5) 0 1 1)
        (dbHirotaG2 (7 / 10) (2 / 5) 0 1 1) (dbHirotaF (7 / 10) (2 / 5) 0 1 1) 0 0 ≠ 0 ∧
      ¬ IsDefocusingIDM (dbSol1Printed (7 / 10) (2 / 5) 0 1 1)
          (dbSol2 (7 / 10) (2 / 5) 0 1 1) := by
  have hk : (2 / 5 : ℝ) ≠ 0 := by norm_num
  have hden : 0 < dbDenomSign (7 / 10) (2 / 5) 0 := by
    rw [dbDenomSign_apply, Real.sin_zero]; nlinarith [sinh_two_fifths_sq_le]
  have hc : 0 < dbCoeffC (7 / 10) (2 / 5) 0 := (dbCoeffC_pos_iff hk).mpr hden
  have hsh := sinh_ne_zero_of_ne_zero hk
  have hpf0 : dbPhaseFactor (2 / 5) 0 = 1 := by
    rw [dbPhaseFactor_apply, Real.sin_zero]
    have hr : (Real.sinh (2 / 5 : ℝ) ^ 2 - 0 ^ 2) / (Real.sinh (2 / 5 : ℝ) ^ 2 + 0 ^ 2) = 1 := by
      field_simp [hsh]; ring
    simp only [mul_zero, Complex.ofReal_zero, add_zero, ← Complex.ofReal_div, hr,
      Complex.ofReal_one]
  refine ⟨by norm_num, by norm_num, hden, ?_, ?_⟩
  · have hH2_true := idmDarkBrightH2_dbHirota hk hden.ne' (1 : ℂ) 1 0 0
    have hg1p : dbHirotaG1Printed (7 / 10) (2 / 5) 0 1 1 0 0 =
        ((1 + dbCoeffC (7 / 10) (2 / 5) 0 : ℝ) : ℂ) := by rw [dbHirotaG1Printed_apply, hpf0]; simp
    have hg1 : dbHirotaG1 (7 / 10) (2 / 5) 0 1 1 0 0 =
        ((1 - dbCoeffC (7 / 10) (2 / 5) 0 : ℝ) : ℂ) := by rw [dbHirotaG1_apply, hpf0]; simp
    have hdiff : idmDarkBrightH2 (7 / 10) (dbHirotaG1Printed (7 / 10) (2 / 5) 0 1 1)
          (dbHirotaG2 (7 / 10) (2 / 5) 0 1 1) (dbHirotaF (7 / 10) (2 / 5) 0 1 1) 0 0 -
        idmDarkBrightH2 (7 / 10) (dbHirotaG1 (7 / 10) (2 / 5) 0 1 1)
          (dbHirotaG2 (7 / 10) (2 / 5) 0 1 1) (dbHirotaF (7 / 10) (2 / 5) 0 1 1) 0 0 =
        -4 * (7 / 10 : ℝ) ^ 2 * dbCoeffC (7 / 10) (2 / 5) 0 := by
      rw [idmDarkBrightH2_apply, idmDarkBrightH2_apply, hg1p, hg1, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
    rw [hH2_true, sub_zero] at hdiff; rw [hdiff]; nlinarith
  · intro hidm
    have hq1_eq : dbSol1Printed (7 / 10) (2 / 5) 0 1 1 = planeWaveAL (7 / 10) 0 := by
      ext m s
      rw [dbSol1Printed_apply, idmDarkBrightAnsatz1_apply, scalarHirotaAnsatz_apply]
      have hg_eq : dbHirotaG1Printed (7 / 10) (2 / 5) 0 1 1 m s =
          (dbHirotaF (7 / 10) (2 / 5) 0 1 1 m s : ℂ) := by
        rw [dbHirotaG1Printed_apply, dbHirotaF_apply, hpf0]
        simp only [Complex.ofReal_add, Complex.ofReal_mul, mul_one, Complex.ofReal_one]
      rw [hg_eq, div_self (Complex.ofReal_ne_zero.mpr (dbHirotaF_pos hk hden 1 1 m s).ne'), mul_one]
    have h00 := (isDefocusingIDM_iff _ _).mp hidm 0 0
    rw [isDefocusingIDMAt_iff, hq1_eq] at h00
    rcases h00 with ⟨_, _, heq1, _⟩
    have hpw0 : ∀ m : ℤ, planeWaveAL (7 / 10) 0 m 0 = (7 / 10 : ℂ) := fun m ↦ by
      simp [planeWaveAL_apply]
    have hnorm_pw : ‖planeWaveAL (7 / 10) 0 0 0‖ ^ 2 = (7 / 10 : ℝ) ^ 2 := by
      rw [norm_planeWaveAL, sq_abs]
    rw [(hasDerivAt_planeWaveAL (7 / 10) 0 0 0).deriv, hnorm_pw, hpw0 (0 + 1), hpw0 (0 - 1),
      hpw0 0, planeWaveDispersion_apply, Real.cos_zero] at heq1
    have hq2_ne : ‖dbSol2 (7 / 10) (2 / 5) 0 1 1 0 0‖ ≠ 0 := by
      rw [norm_ne_zero_iff, dbSol2_apply, idmDarkBrightAnsatz2_apply,
        show dbHirotaG2 (7 / 10) (2 / 5) 0 1 1 0 0 = 1 by simp [dbHirotaG2_apply]]
      exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr (dbHirotaF_pos hk hden 1 1 0 0).ne')
    have hsq_pos : 0 < ‖dbSol2 (7 / 10) (2 / 5) 0 1 1 0 0‖ ^ 2 := sq_pos_of_ne_zero hq2_ne
    have hzero : ((7 / 5 : ℝ) : ℂ) * ((‖dbSol2 (7 / 10) (2 / 5) 0 1 1 0 0‖ ^ 2 : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat] at heq1 ⊢
      linear_combination -heq1 + ((7 / 5 : ℂ) * (1 - (7 / 10 : ℂ) ^ 2)) * I_sq
    have hreal : (7 / 5 : ℝ) * ‖dbSol2 (7 / 10) (2 / 5) 0 1 1 0 0‖ ^ 2 = 0 := by
      simpa only [← Complex.ofReal_mul, Complex.ofReal_eq_zero] using hzero
    linarith

/-! ### Shared exponential-to-hyperbolic helpers for compact soliton forms -/

private lemma planeWaveAL_zero_eq (ρ : ℝ) (n : ℤ) (t : ℝ) :
    planeWaveAL ρ 0 n t = (ρ : ℂ) * Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) := by
  rw [planeWaveAL_apply, planeWaveDispersion_apply, Real.cos_zero]
  congr 2; simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]; ring

private lemma one_add_exp_two_mul (z : ℝ) :
    1 + Real.exp (2 * z) = 2 * Real.exp z * Real.cosh z := by
  rw [Real.cosh_eq, show Real.exp (2 * z) = Real.exp z * Real.exp z by rw [← Real.exp_add]; ring_nf]
  have h1 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -h1

private lemma one_sub_exp_two_mul (z : ℝ) :
    1 - Real.exp (2 * z) = -2 * Real.exp z * Real.sinh z := by
  rw [Real.sinh_eq, show Real.exp (2 * z) = Real.exp z * Real.exp z by rw [← Real.exp_add]; ring_nf]
  have h1 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -h1

private lemma inv_two_mul_sqrt_inv_four_mul {cθ B : ℝ} (hcθ : cθ ≠ 0) (hB : 0 < B) :
    1 / (2 * Real.sqrt (1 / (4 * cθ ^ 2 * B))) = |cθ| * Real.sqrt B := by
  have habs_pos : 0 < |cθ| := abs_pos.mpr hcθ
  have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hsq : (1 / (2 * |cθ| * Real.sqrt B)) ^ 2 = 1 / (4 * cθ ^ 2 * B) := by
    rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hB.le]; ring
  rw [← hsq, Real.sqrt_sq (by positivity)]; field_simp [habs_pos.ne', hsqrtB_pos.ne']

private lemma exp_two_shift_log {s : ℝ} (hs : 0 < s) (X : ℝ) :
    s ^ 2 * Real.exp (2 * X) = Real.exp (2 * (X + Real.log s)) := by
  rw [show 2 * (X + Real.log s) = (Real.log s + Real.log s) + 2 * X by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hs]; ring

private lemma amp_div_two_exp_mul {c an ε X H : ℝ} (hc : 0 < c) (ha : 0 < an) (hε : 0 < ε) :
    ε * an * Real.exp X / (2 * Real.exp (X + Real.log (ε * an * Real.sqrt c)) * H) =
      1 / (2 * Real.sqrt c) / H := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have he : Real.exp (X + Real.log (ε * an * Real.sqrt c)) =
      Real.exp X * (ε * an * Real.sqrt c) := by rw [Real.exp_add, Real.exp_log (by positivity)]
  rw [he, show ε * an * Real.exp X / (2 * (Real.exp X * (ε * an * Real.sqrt c)) * H) =
      (ε * an * Real.exp X) / (ε * an * Real.exp X) * (1 / (2 * Real.sqrt c)) / H by ring,
    div_self (by positivity), one_mul]

private lemma dbSol2_unit_phase_decomp {ρ k l : ℝ} {a : ℂ} (ha : a ≠ 0) (ε : ℝ) (n : ℤ) (t : ℝ) :
    dbSol2 ρ k l a ε n t =
      (a / (‖a‖ : ℂ)) * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) *
        ((ε * ‖a‖ * Real.exp (k * (n : ℝ) - dbSigma ρ k l * t) /
          dbHirotaF ρ k l a ε n t : ℝ) : ℂ) := by
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have ha_split : a = (a / (‖a‖ : ℂ)) * (‖a‖ : ℂ) := by field_simp [hna]
  rw [dbSol2_apply, idmDarkBrightAnsatz2_apply, dbHirotaG2_apply, Complex.exp_add,
    ← Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination (ε : ℂ) * (Real.exp (k * (n : ℝ) - dbSigma ρ k l * t) : ℂ) *
    Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) /
    (dbHirotaF ρ k l a ε n t : ℂ) * ha_split

private lemma phase_num_decomp {cθ sθ : ℝ} (hth : cθ ^ 2 + sθ ^ 2 = 1) (z : ℝ) :
    (1 - ((cθ : ℂ) + I * (sθ : ℂ)) ^ 2 * (Real.exp (2 * z) : ℂ) =
      -2 * (Real.exp z : ℂ) * ((cθ : ℂ) + I * (sθ : ℂ)) *
        ((cθ : ℂ) * (Real.sinh z : ℂ) + I * (sθ : ℂ) * (Real.cosh z : ℂ))) ∧
    (1 + ((cθ : ℂ) + I * (sθ : ℂ)) ^ 2 * (Real.exp (2 * z) : ℂ) =
      2 * (Real.exp z : ℂ) * ((cθ : ℂ) + I * (sθ : ℂ)) *
        ((cθ : ℂ) * (Real.cosh z : ℂ) + I * (sθ : ℂ) * (Real.sinh z : ℂ))) := by
  have h2z : (Real.exp (2 * z) : ℂ) = (Real.exp z : ℂ) ^ 2 := by
    have h : Real.exp (2 * z) = Real.exp z ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    simpa only [Complex.ofReal_pow] using congrArg Complex.ofReal h
  have hsh : (Real.sinh z : ℂ) = ((Real.exp z : ℂ) - (Real.exp (-z) : ℂ)) / 2 := by
    rw [Real.sinh_eq]; simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  have hch : (Real.cosh z : ℂ) = ((Real.exp z : ℂ) + (Real.exp (-z) : ℂ)) / 2 := by
    rw [Real.cosh_eq]; simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  have he_inv : (Real.exp z : ℂ) * (Real.exp (-z) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hthC : (cθ : ℂ) ^ 2 + (sθ : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal hth
  rw [h2z, hsh, hch]
  constructor <;> linear_combination
    -he_inv - (Real.exp z : ℂ) * (Real.exp (-z) : ℂ) * hthC +
    (Real.exp z : ℂ) * (Real.exp (-z) : ℂ) * (sθ : ℂ) ^ 2 * I_sq

/-! ### Regular dark-bright solitons in the `c > 0` regime (`tanh` / `cosh` compact form) -/

/-- Compact hyperbolic `tanh` dark component of the regular (`c > 0`) discrete dark-bright
soliton. -/
noncomputable def dbRegularCompact1 (ρ k l ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  -I * (ρ : ℂ) * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
    Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
    ((dbSinTheta k l : ℂ) -
      I * (dbCosTheta k l : ℂ) * (Real.tanh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℂ))

@[simp] theorem dbRegularCompact1_apply (ρ k l ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    dbRegularCompact1 ρ k l ξ₀ n t =
      -I * (ρ : ℂ) * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
        Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
        ((dbSinTheta k l : ℂ) -
          I * (dbCosTheta k l : ℂ) * (Real.tanh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℂ)) := by
  rfl

/-- Compact hyperbolic `cosh` bright component of the regular (`c > 0`) discrete dark-bright
soliton with unit phase `u_a = e^{i arg a}`. -/
noncomputable def dbRegularCompact2 (ρ k l : ℝ) (u_a : ℂ) (ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  u_a * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) * (dbCosTheta k l : ℂ) *
    ((Real.sqrt (dbDenomSign ρ k l) /
      Real.cosh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℝ) : ℂ)

@[simp] theorem dbRegularCompact2_apply (ρ k l : ℝ) (u_a : ℂ) (ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    dbRegularCompact2 ρ k l u_a ξ₀ n t =
      u_a * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) *
        (dbCosTheta k l : ℂ) * ((Real.sqrt (dbDenomSign ρ k l) /
          Real.cosh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℝ) : ℂ) := by rfl

/-- Exact equality `dbSol1 = dbRegularCompact1` in the `c > 0` regime under `ξ₀ = log(ε ‖a‖ √c)`. -/
theorem dbSol1_eq_dbRegularCompact1 {ρ k l : ℝ} (hk : k ≠ 0) (hden : 0 < dbDenomSign ρ k l)
    {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    dbSol1 ρ k l a ε n t =
      dbRegularCompact1 ρ k l (Real.log (ε * ‖a‖ * Real.sqrt (dbCoeffC ρ k l))) n t := by
  let ξ₀ : ℝ := Real.log (ε * ‖a‖ * Real.sqrt (dbCoeffC ρ k l))
  let X : ℝ := k * (n : ℝ) - dbSigma ρ k l * t
  let z : ℝ := X + ξ₀
  have hc : 0 < dbCoeffC ρ k l := (dbCoeffC_pos_iff hk).mpr hden
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hcoeff : ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) = Real.exp (2 * z) := by
    dsimp [z, ξ₀]
    rw [← exp_two_shift_log (s := ε * ‖a‖ * Real.sqrt (dbCoeffC ρ k l)) (by positivity) X,
      mul_pow, mul_pow, Real.sq_sqrt hc.le]; ring
  have hg1 : dbHirotaG1 ρ k l a ε n t =
      1 - ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2 * (Real.exp (2 * z) : ℂ) := by
    rw [dbHirotaG1_apply, ← sq_dbCosTheta_add_I_mul_dbSinTheta hk]
    have hC := congrArg Complex.ofReal hcoeff; rw [Complex.ofReal_mul] at hC
    change 1 - ((ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 : ℝ) : ℂ) *
        ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2 * (Real.exp (2 * X) : ℂ) = _
    linear_combination -((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2 * hC
  have hf : (dbHirotaF ρ k l a ε n t : ℂ) = 2 * (Real.exp z : ℂ) * (Real.cosh z : ℂ) := by
    rw [dbHirotaF_apply]
    change ((1 + ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) : ℝ) : ℂ) = _
    rw [hcoeff, one_add_exp_two_mul]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hquot : dbHirotaG1 ρ k l a ε n t / (dbHirotaF ρ k l a ε n t : ℂ) =
      -I * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
        ((dbSinTheta k l : ℂ) - I * (dbCosTheta k l : ℂ) * (Real.tanh z : ℂ)) := by
    rw [hg1, hf, (phase_num_decomp (dbCosTheta_sq_add_dbSinTheta_sq hk) z).1,
      Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
    have hezC : (Real.exp z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos z).ne'
    have hchC : (Real.cosh z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos z).ne'
    field_simp [hezC, hchC]
    linear_combination
      -((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) * (dbCosTheta k l : ℂ) *
        (Real.sinh z : ℂ) * I_sq
  rw [dbSol1_apply, idmDarkBrightAnsatz1_apply, scalarHirotaAnsatz_apply, planeWaveAL_zero_eq,
    hquot, dbRegularCompact1_apply]; ring

private lemma dbSol2_regular_abs_eq {ρ k l : ℝ} (hk : k ≠ 0) (hden : 0 < dbDenomSign ρ k l)
    {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    dbSol2 ρ k l a ε n t =
      (a / (‖a‖ : ℂ)) * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) *
        ((|dbCosTheta k l| : ℝ) : ℂ) *
        ((Real.sqrt (dbDenomSign ρ k l) /
          Real.cosh (k * (n : ℝ) - dbSigma ρ k l * t +
            Real.log (ε * ‖a‖ * Real.sqrt (dbCoeffC ρ k l))) : ℝ) : ℂ) := by
  let ξ₀ : ℝ := Real.log (ε * ‖a‖ * Real.sqrt (dbCoeffC ρ k l))
  let X : ℝ := k * (n : ℝ) - dbSigma ρ k l * t
  have hc : 0 < dbCoeffC ρ k l := (dbCoeffC_pos_iff hk).mpr hden
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hf_eq : dbHirotaF ρ k l a ε n t = 2 * Real.exp (X + ξ₀) * Real.cosh (X + ξ₀) := by
    rw [dbHirotaF_apply]
    change 1 + ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) = _
    rw [show ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) = Real.exp (2 * (X + ξ₀)) by
      dsimp [ξ₀]; rw [← exp_two_shift_log (by positivity) X, mul_pow, mul_pow, Real.sq_sqrt hc.le]
      ring, one_add_exp_two_mul]
  have hcθ_ne : dbCosTheta k l ≠ 0 := div_ne_zero (sinh_ne_zero_of_ne_zero hk)
    (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk l)).ne'
  have hamp : ε * ‖a‖ * Real.exp X / dbHirotaF ρ k l a ε n t =
      |dbCosTheta k l| * (Real.sqrt (dbDenomSign ρ k l) / Real.cosh (X + ξ₀)) := by
    rw [hf_eq, amp_div_two_exp_mul hc hna hε, dbCoeffC_apply,
      inv_two_mul_sqrt_inv_four_mul hcθ_ne hden, mul_div_assoc]
  rw [dbSol2_unit_phase_decomp ha]
  change (a / (‖a‖ : ℂ)) * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) *
      ((ε * ‖a‖ * Real.exp X / dbHirotaF ρ k l a ε n t : ℝ) : ℂ) = _
  rw [hamp, Complex.ofReal_mul]; ring

/-- Exact equality `dbSol2 = dbRegularCompact2` for `0 < k` in the `c > 0` regime under
`ξ₀ = log(ε ‖a‖ √c)`. -/
theorem dbSol2_eq_dbRegularCompact2 {ρ k l : ℝ} (hk : 0 < k) (hden : 0 < dbDenomSign ρ k l)
    {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    dbSol2 ρ k l a ε n t = dbRegularCompact2 ρ k l (a / (‖a‖ : ℂ))
      (Real.log (ε * ‖a‖ * Real.sqrt (dbCoeffC ρ k l))) n t := by
  rw [dbSol2_regular_abs_eq hk.ne' hden ha hε, dbRegularCompact2_apply, abs_of_pos]
  rw [dbCosTheta_apply]
  exact div_pos (sinh_pos_of_pos hk) (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk.ne' l))

/-- Exact relation `dbSol2 = -dbRegularCompact2` for `k < 0` in the `c > 0` regime under
`ξ₀ = log(ε ‖a‖ √c)`. -/
theorem dbSol2_eq_neg_dbRegularCompact2 {ρ k l : ℝ} (hk : k < 0) (hden : 0 < dbDenomSign ρ k l)
    {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    dbSol2 ρ k l a ε n t = -dbRegularCompact2 ρ k l (a / (‖a‖ : ℂ))
      (Real.log (ε * ‖a‖ * Real.sqrt (dbCoeffC ρ k l))) n t := by
  rw [dbSol2_regular_abs_eq hk.ne hden ha hε, dbRegularCompact2_apply]
  have hcθ_neg : dbCosTheta k l < 0 := by
    rw [dbCosTheta_apply]
    exact div_neg_of_neg_of_pos (sinh_neg_of_neg hk)
      (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk.ne l))
  rw [abs_of_neg hcθ_neg, Complex.ofReal_neg]; ring

/-- Global satisfaction of `IsDefocusingIDM` on `ℤ × ℝ` by `(dbRegularCompact1, dbRegularCompact2)`
for all `k ≠ 0`, `0 < dbDenomSign ρ k l`, `‖u_a‖ = 1`, and `ξ₀ ∈ ℝ`. -/
theorem isDefocusingIDM_dbRegularCompact {ρ k l : ℝ} (hk : k ≠ 0) (hden : 0 < dbDenomSign ρ k l)
    {u_a : ℂ} (hu : ‖u_a‖ = 1) (ξ₀ : ℝ) :
    IsDefocusingIDM (dbRegularCompact1 ρ k l ξ₀) (dbRegularCompact2 ρ k l u_a ξ₀) := by
  have hsqrt_pos : 0 < Real.sqrt (dbCoeffC ρ k l) :=
    Real.sqrt_pos.mpr ((dbCoeffC_pos_iff hk).mpr hden)
  let ε : ℝ := Real.exp ξ₀ / Real.sqrt (dbCoeffC ρ k l)
  have hε : 0 < ε := div_pos (Real.exp_pos ξ₀) hsqrt_pos
  have hua_ne : u_a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hlog : Real.log (ε * ‖u_a‖ * Real.sqrt (dbCoeffC ρ k l)) = ξ₀ := by
    dsimp [ε]; rw [hu, mul_one, div_mul_cancel₀ _ hsqrt_pos.ne', Real.log_exp]
  have hu_div : u_a / (‖u_a‖ : ℂ) = u_a := by rw [hu, Complex.ofReal_one, div_one]
  have h1 : dbRegularCompact1 ρ k l ξ₀ = dbSol1 ρ k l u_a ε := by
    ext m s; rw [dbSol1_eq_dbRegularCompact1 hk hden hua_ne hε m s, hlog]
  have hidm := isDefocusingIDM_dbSol hk hden u_a ε
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · have h2 : dbRegularCompact2 ρ k l u_a ξ₀ = fun m s ↦ -dbSol2 ρ k l u_a ε m s := by
      ext m s; rw [dbSol2_eq_neg_dbRegularCompact2 hk_neg hden hua_ne hε m s, hlog, hu_div, neg_neg]
    rw [h1, h2]; exact isDefocusingIDM_neg_right hidm
  · have h2 : dbRegularCompact2 ρ k l u_a ξ₀ = dbSol2 ρ k l u_a ε := by
      ext m s; rw [dbSol2_eq_dbRegularCompact2 hk_pos hden hua_ne hε m s, hlog, hu_div]
    rw [h1, h2]; exact hidm

/-- Joint non-vacuity check for a moving (`dbSigma > 0`) regular `c > 0` dark-bright soliton at
`ρ = 9/10, k = 2/5, l = π/6, u_a = 1, ξ₀ = 0`. -/
theorem moving_regular_darkBright_nonvacuity :
    0 < (9 / 10 : ℝ) ∧ (9 / 10 : ℝ) < 1 ∧ 0 < dbSigma (9 / 10) (2 / 5) (Real.pi / 6) ∧
      0 < dbDenomSign (9 / 10) (2 / 5) (Real.pi / 6) ∧
      IsDefocusingIDM (dbRegularCompact1 (9 / 10) (2 / 5) (Real.pi / 6) 0)
        (dbRegularCompact2 (9 / 10) (2 / 5) (Real.pi / 6) 1 0) := by
  have hsh_pos : 0 < Real.sinh (2 / 5 : ℝ) := sinh_pos_of_pos (by norm_num)
  have hsig : 0 < dbSigma (9 / 10) (2 / 5) (Real.pi / 6) := by
    rw [dbSigma_apply, Real.sin_pi_div_six]; linarith
  have hden : 0 < dbDenomSign (9 / 10) (2 / 5) (Real.pi / 6) := by
    rw [dbDenomSign_apply, Real.sin_pi_div_six]; nlinarith [sinh_two_fifths_sq_le]
  exact ⟨by norm_num, by norm_num, hsig, hden,
    isDefocusingIDM_dbRegularCompact (by norm_num) hden norm_one 0⟩

/-! ### Singular and stationary anti-dark-bright solitons in the `c < 0` regime -/

/-- Compact hyperbolic `coth` (`1 / tanh`) first component in the `c < 0` regime. -/
noncomputable def dbSingularCompact1 (ρ k l ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  -I * (ρ : ℂ) * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
    Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
    ((dbSinTheta k l : ℂ) -
      I * (dbCosTheta k l : ℂ) / (Real.tanh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℂ))

@[simp] theorem dbSingularCompact1_apply (ρ k l ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    dbSingularCompact1 ρ k l ξ₀ n t =
      -I * (ρ : ℂ) * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
        Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) * ((dbSinTheta k l : ℂ) -
          I * (dbCosTheta k l : ℂ) /
            (Real.tanh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℂ)) := by rfl

/-- Compact hyperbolic `sinh` second component in the `c < 0` regime. -/
noncomputable def dbSingularCompact2 (ρ k l : ℝ) (u_a : ℂ) (ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  u_a * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) * (dbCosTheta k l : ℂ) *
    ((Real.sqrt ((1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) - ρ ^ 2) /
      Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℝ) : ℂ)

@[simp] theorem dbSingularCompact2_apply (ρ k l : ℝ) (u_a : ℂ) (ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    dbSingularCompact2 ρ k l u_a ξ₀ n t =
      u_a * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) *
        (dbCosTheta k l : ℂ) *
        ((Real.sqrt ((1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) - ρ ^ 2) /
          Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℝ) : ℂ) := by rfl

/-- Equivalence between `dbSingularCompact1` and the `cosh(... + i θ) / sinh(...)` quotient form
wherever `Real.sinh (k * n - dbSigma ρ k l * t + ξ₀) ≠ 0`. -/
theorem dbSingularCompact1_eq_cosh_div_sinh {ρ k l ξ₀ : ℝ} {n : ℤ} {t : ℝ}
    (hsh : Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) ≠ 0) :
    dbSingularCompact1 ρ k l ξ₀ n t =
      -(ρ : ℂ) * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
        Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
        (((dbCosTheta k l : ℂ) * (Real.cosh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℂ) +
          I * (dbSinTheta k l : ℂ) * (Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℂ)) /
          (Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) : ℂ)) := by
  let z : ℝ := k * (n : ℝ) - dbSigma ρ k l * t + ξ₀
  have hinner : -I * ((dbSinTheta k l : ℂ) - I * (dbCosTheta k l : ℂ) / (Real.tanh z : ℂ)) =
      -(((dbCosTheta k l : ℂ) * (Real.cosh z : ℂ) +
        I * (dbSinTheta k l : ℂ) * (Real.sinh z : ℂ)) / (Real.sinh z : ℂ)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
    have hshC : (Real.sinh z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh
    have hchC : (Real.cosh z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos z).ne'
    field_simp [hshC, hchC]; linear_combination (dbCosTheta k l : ℂ) * (Real.cosh z : ℂ) * I_sq
  rw [dbSingularCompact1_apply]
  change -I * (ρ : ℂ) * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
      Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
      ((dbSinTheta k l : ℂ) - I * (dbCosTheta k l : ℂ) / (Real.tanh z : ℂ)) = _
  linear_combination (ρ : ℂ) * ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
    Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) * hinner

private lemma dbSol1_eq_dbSingularCompact1_aux {ρ k l : ℝ} (hk : k ≠ 0)
    (hden : dbDenomSign ρ k l < 0) {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) {n : ℤ} {t : ℝ}
    (hsh : Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t +
      Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) ≠ 0) :
    dbSol1 ρ k l a ε n t =
      dbSingularCompact1 ρ k l (Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) n t := by
  let ξ₀ : ℝ := Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)
  let X : ℝ := k * (n : ℝ) - dbSigma ρ k l * t
  let z : ℝ := X + ξ₀
  have hc_neg : dbCoeffC ρ k l < 0 := (dbCoeffC_neg_iff hk).mpr hden
  have habs_c : |dbCoeffC ρ k l| = -dbCoeffC ρ k l := abs_of_neg hc_neg
  have habs_pos : 0 < |dbCoeffC ρ k l| := abs_pos.mpr hc_neg.ne
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hcoeff : ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) = -Real.exp (2 * z) := by
    dsimp [z, ξ₀]
    rw [← exp_two_shift_log (s := ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|) (by positivity) X,
      mul_pow, mul_pow, Real.sq_sqrt habs_pos.le, habs_c]; ring
  have hg1 : dbHirotaG1 ρ k l a ε n t =
      1 + ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2 * (Real.exp (2 * z) : ℂ) := by
    rw [dbHirotaG1_apply, ← sq_dbCosTheta_add_I_mul_dbSinTheta hk]
    have hC := congrArg Complex.ofReal hcoeff; rw [Complex.ofReal_mul, Complex.ofReal_neg] at hC
    change 1 - ((ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 : ℝ) : ℂ) *
        ((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2 * (Real.exp (2 * X) : ℂ) = _
    linear_combination -((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) ^ 2 * hC
  have hf : (dbHirotaF ρ k l a ε n t : ℂ) = -2 * (Real.exp z : ℂ) * (Real.sinh z : ℂ) := by
    rw [dbHirotaF_apply]
    change ((1 + ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) : ℝ) : ℂ) = _
    rw [hcoeff, ← sub_eq_add_neg, one_sub_exp_two_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hquot : dbHirotaG1 ρ k l a ε n t / (dbHirotaF ρ k l a ε n t : ℂ) =
      -((dbCosTheta k l : ℂ) + I * (dbSinTheta k l : ℂ)) *
        (((dbCosTheta k l : ℂ) * (Real.cosh z : ℂ) +
          I * (dbSinTheta k l : ℂ) * (Real.sinh z : ℂ)) / (Real.sinh z : ℂ)) := by
    rw [hg1, hf, (phase_num_decomp (dbCosTheta_sq_add_dbSinTheta_sq hk) z).2]
    have hshC : (Real.sinh z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh
    have hezC : (Real.exp z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos z).ne'
    field_simp [hshC, hezC]
  rw [dbSol1_apply, idmDarkBrightAnsatz1_apply, scalarHirotaAnsatz_apply, planeWaveAL_zero_eq,
    hquot, dbSingularCompact1_eq_cosh_div_sinh hsh]; ring

private lemma dbSol2_singular_abs_eq {ρ k l : ℝ} (hk : k ≠ 0) (hden : dbDenomSign ρ k l < 0)
    {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    dbSol2 ρ k l a ε n t =
      -(a / (‖a‖ : ℂ)) * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) *
        ((|dbCosTheta k l| : ℝ) : ℂ) *
        ((Real.sqrt ((1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) - ρ ^ 2) /
          Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t +
            Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) : ℝ) : ℂ) := by
  let ξ₀ : ℝ := Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)
  let X : ℝ := k * (n : ℝ) - dbSigma ρ k l * t
  have hc_neg : dbCoeffC ρ k l < 0 := (dbCoeffC_neg_iff hk).mpr hden
  have habs_c : |dbCoeffC ρ k l| = -dbCoeffC ρ k l := abs_of_neg hc_neg
  have habs_pos : 0 < |dbCoeffC ρ k l| := abs_pos.mpr hc_neg.ne
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hf_eq : dbHirotaF ρ k l a ε n t = 2 * Real.exp (X + ξ₀) * (-Real.sinh (X + ξ₀)) := by
    rw [dbHirotaF_apply]
    change 1 + ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) = _
    rw [show ε ^ 2 * dbCoeffC ρ k l * ‖a‖ ^ 2 * Real.exp (2 * X) = -Real.exp (2 * (X + ξ₀)) by
      dsimp [ξ₀]
      rw [← exp_two_shift_log (by positivity) X, mul_pow, mul_pow, Real.sq_sqrt habs_pos.le, habs_c]
      ring, ← sub_eq_add_neg, one_sub_exp_two_mul]; ring
  have hcθ_ne : dbCosTheta k l ≠ 0 := div_ne_zero (sinh_ne_zero_of_ne_zero hk)
    (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk l)).ne'
  have hnegB : 0 < (1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) - ρ ^ 2 := by
    rw [dbDenomSign_apply] at hden; linarith
  have habs_val : |dbCoeffC ρ k l| =
      1 / (4 * dbCosTheta k l ^ 2 *
        ((1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) - ρ ^ 2)) := by
    rw [habs_c, dbCoeffC_apply, dbDenomSign_apply]
    have hBne : ρ ^ 2 - (1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) ≠ 0 := by linarith
    have hBne' := hnegB.ne'; field_simp [hcθ_ne, hBne, hBne']; ring
  have hamp : ε * ‖a‖ * Real.exp X / dbHirotaF ρ k l a ε n t =
      -(|dbCosTheta k l| *
        (Real.sqrt ((1 - ρ ^ 2) * (Real.sinh k ^ 2 + Real.sin l ^ 2) - ρ ^ 2) /
          Real.sinh (X + ξ₀))) := by
    rw [hf_eq, amp_div_two_exp_mul habs_pos hna hε, div_neg, habs_val,
      inv_two_mul_sqrt_inv_four_mul hcθ_ne hnegB, mul_div_assoc]
  rw [dbSol2_unit_phase_decomp ha]
  change (a / (‖a‖ : ℂ)) * Complex.exp (I * ((l * (n : ℝ) - dbOmega ρ k l * t : ℝ) : ℂ)) *
      ((ε * ‖a‖ * Real.exp X / dbHirotaF ρ k l a ε n t : ℝ) : ℂ) = _
  rw [hamp, Complex.ofReal_neg, Complex.ofReal_mul]; ring

/-- Exact relation `(dbSol1, dbSol2) = (dbSingularCompact1, -dbSingularCompact2)` for `0 < k` in
the `c < 0` regime under `ξ₀ = log(ε ‖a‖ √|c|)` wherever `Real.sinh` is nonzero. -/
theorem dbSol_eq_dbSingularCompact_of_pos {ρ k l : ℝ} (hk : 0 < k) (hden : dbDenomSign ρ k l < 0)
    {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) {n : ℤ} {t : ℝ}
    (hsh : Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t +
      Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) ≠ 0) :
    dbSol1 ρ k l a ε n t =
        dbSingularCompact1 ρ k l (Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) n t ∧
      dbSol2 ρ k l a ε n t =
        -dbSingularCompact2 ρ k l (a / (‖a‖ : ℂ))
          (Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) n t := by
  refine ⟨dbSol1_eq_dbSingularCompact1_aux hk.ne' hden ha hε hsh, ?_⟩
  rw [dbSol2_singular_abs_eq hk.ne' hden ha hε, dbSingularCompact2_apply]
  have hcθ_pos : 0 < dbCosTheta k l := by
    rw [dbCosTheta_apply]
    exact div_pos (sinh_pos_of_pos hk) (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk.ne' l))
  rw [abs_of_pos hcθ_pos]; ring

/-- Exact relation `(dbSol1, dbSol2) = (dbSingularCompact1, dbSingularCompact2)` for `k < 0` in
the `c < 0` regime under `ξ₀ = log(ε ‖a‖ √|c|)` wherever `Real.sinh` is nonzero. -/
theorem dbSol_eq_dbSingularCompact_of_neg {ρ k l : ℝ} (hk : k < 0) (hden : dbDenomSign ρ k l < 0)
    {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) {n : ℤ} {t : ℝ}
    (hsh : Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t +
      Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) ≠ 0) :
    dbSol1 ρ k l a ε n t =
        dbSingularCompact1 ρ k l (Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) n t ∧
      dbSol2 ρ k l a ε n t =
        dbSingularCompact2 ρ k l (a / (‖a‖ : ℂ))
          (Real.log (ε * ‖a‖ * Real.sqrt |dbCoeffC ρ k l|)) n t := by
  refine ⟨dbSol1_eq_dbSingularCompact1_aux hk.ne hden ha hε hsh, ?_⟩
  rw [dbSol2_singular_abs_eq hk.ne hden ha hε, dbSingularCompact2_apply]
  have hcθ_neg : dbCosTheta k l < 0 := by
    rw [dbCosTheta_apply]
    exact div_neg_of_neg_of_pos (sinh_neg_of_neg hk)
      (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk.ne l))
  rw [abs_of_neg hcθ_neg, Complex.ofReal_neg]; ring

private lemma continuousAt_sinh_env (ρ k l ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    ContinuousAt (fun s : ℝ ↦ Real.sinh (k * (n : ℝ) - dbSigma ρ k l * s + ξ₀)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * (n : ℝ) - dbSigma ρ k l * s + ξ₀)
      (-dbSigma ρ k l) t :=
    ((((hasDerivAt_id t).const_mul (dbSigma ρ k l)).const_sub (k * (n : ℝ))).add_const
      ξ₀).congr_deriv (by ring)
  have hneg : HasDerivAt (fun s : ℝ ↦ -(k * (n : ℝ) - dbSigma ρ k l * s + ξ₀))
      (dbSigma ρ k l) t := (HasDerivAt.neg hlin).congr_deriv (by ring)
  exact (((hlin.exp.sub hneg.exp).div_const 2).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp only [Real.sinh_eq, Pi.sub_apply])).continuousAt

/-- Pointwise satisfaction of `IsDefocusingIDMAt` by `(dbSingularCompact1, dbSingularCompact2)` in
the `c < 0` regime wherever `Real.sinh` is nonzero at `n - 1, n, n + 1`. -/
theorem isDefocusingIDMAt_dbSingularCompact {ρ k l : ℝ} (hk : k ≠ 0) (hden : dbDenomSign ρ k l < 0)
    {u_a : ℂ} (hu : ‖u_a‖ = 1) {ξ₀ : ℝ} {n : ℤ} {t : ℝ}
    (hshm : Real.sinh (k * ((n - 1 : ℤ) : ℝ) - dbSigma ρ k l * t + ξ₀) ≠ 0)
    (hshn : Real.sinh (k * (n : ℝ) - dbSigma ρ k l * t + ξ₀) ≠ 0)
    (hshp : Real.sinh (k * ((n + 1 : ℤ) : ℝ) - dbSigma ρ k l * t + ξ₀) ≠ 0) :
    IsDefocusingIDMAt (dbSingularCompact1 ρ k l ξ₀) (dbSingularCompact2 ρ k l u_a ξ₀) n t := by
  have hc_neg : dbCoeffC ρ k l < 0 := (dbCoeffC_neg_iff hk).mpr hden
  have habs_c : |dbCoeffC ρ k l| = -dbCoeffC ρ k l := abs_of_neg hc_neg
  have habs_pos : 0 < |dbCoeffC ρ k l| := abs_pos.mpr hc_neg.ne
  have hsqrt_pos : 0 < Real.sqrt |dbCoeffC ρ k l| := Real.sqrt_pos.mpr habs_pos
  let ε : ℝ := Real.exp ξ₀ / Real.sqrt |dbCoeffC ρ k l|
  have hε : 0 < ε := div_pos (Real.exp_pos ξ₀) hsqrt_pos
  have hua_ne : u_a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hlog : Real.log (ε * ‖u_a‖ * Real.sqrt |dbCoeffC ρ k l|) = ξ₀ := by
    dsimp [ε]; rw [hu, mul_one, div_mul_cancel₀ _ hsqrt_pos.ne', Real.log_exp]
  have hu_div : u_a / (‖u_a‖ : ℂ) = u_a := by rw [hu, Complex.ofReal_one, div_one]
  have hf_ne : ∀ {m : ℤ} {s : ℝ},
      Real.sinh (k * (m : ℝ) - dbSigma ρ k l * s + ξ₀) ≠ 0 → dbHirotaF ρ k l u_a ε m s ≠ 0 := by
    intro m s hsh
    rw [dbHirotaF_apply, show ε ^ 2 * dbCoeffC ρ k l * ‖u_a‖ ^ 2 *
        Real.exp (2 * (k * (m : ℝ) - dbSigma ρ k l * s)) =
        -Real.exp (2 * (k * (m : ℝ) - dbSigma ρ k l * s + ξ₀)) by
      rw [← hlog, ← exp_two_shift_log (by positivity) _, mul_pow, mul_pow, Real.sq_sqrt habs_pos.le,
        habs_c]; ring, ← sub_eq_add_neg, one_sub_exp_two_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne') hsh
  have hidm_sol := isDefocusingIDMAt_dbSol (a := u_a) (ε := ε) hk hden.ne
    (hf_ne hshm) (hf_ne hshn) (hf_ne hshp)
  have hev_sh := (continuousAt_sinh_env ρ k l ξ₀ n t).eventually_ne hshn
  have h1_pt : ∀ {m : ℤ} {s : ℝ}, Real.sinh (k * (m : ℝ) - dbSigma ρ k l * s + ξ₀) ≠ 0 →
      dbSingularCompact1 ρ k l ξ₀ m s = dbSol1 ρ k l u_a ε m s := fun hs ↦ by
    rw [dbSol1_eq_dbSingularCompact1_aux hk hden hua_ne hε (by rwa [hlog]), hlog]
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · have h2_pt : ∀ (m : ℤ) (s : ℝ), dbSingularCompact2 ρ k l u_a ξ₀ m s = dbSol2 ρ k l u_a ε m s :=
      fun m s ↦ by
        rw [dbSol2_singular_abs_eq hk hden hua_ne hε, hlog, hu_div, dbSingularCompact2_apply,
          dbCosTheta_apply, abs_of_neg (div_neg_of_neg_of_pos (sinh_neg_of_neg hk_neg)
            (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk l))), Complex.ofReal_neg]; ring
    exact isDefocusingIDMAt_congr hidm_sol (hev_sh.mono fun _ hs ↦ h1_pt hs)
      (Eventually.of_forall fun s ↦ h2_pt n s) (h1_pt hshm) (h1_pt hshp) (h2_pt _ t) (h2_pt _ t)
  · have h2_pt : ∀ (m : ℤ) (s : ℝ),
        dbSingularCompact2 ρ k l u_a ξ₀ m s = -dbSol2 ρ k l u_a ε m s := fun m s ↦ by
      rw [dbSol2_singular_abs_eq hk hden hua_ne hε, hlog, hu_div, dbSingularCompact2_apply,
        dbCosTheta_apply, abs_of_pos (div_pos (sinh_pos_of_pos hk_pos)
          (Real.sqrt_pos.mpr (sinh_sq_add_sin_sq_pos hk l)))]; ring
    exact isDefocusingIDMAt_congr (isDefocusingIDMAt_neg_right hidm_sol)
      (hev_sh.mono fun _ hs ↦ h1_pt hs) (Eventually.of_forall fun s ↦ h2_pt n s)
      (h1_pt hshm) (h1_pt hshp) (h2_pt _ t) (h2_pt _ t)

/-- Equivalence between `∀ n : ℤ, (n : ℝ) ≠ -ξ₀ / k` and `ξ₀ / k ∉ Set.range Int.cast`. -/
theorem forall_int_ne_neg_div_iff_notMem_range {k ξ₀ : ℝ} :
    (∀ n : ℤ, (n : ℝ) ≠ -ξ₀ / k) ↔ ξ₀ / k ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rw [neg_div]
  exact ⟨fun h ⟨m, hm⟩ ↦ h (-m) (by push_cast; linarith),
    fun h n hn ↦ h ⟨-n, by push_cast; linarith⟩⟩

/-- Global satisfaction of `IsDefocusingIDM` on `ℤ × ℝ` by the stationary (`l = 0`)
anti-dark-bright soliton whenever `k ≠ 0`, `dbDenomSign ρ k 0 < 0`, `‖u_a‖ = 1`, and
`∀ n : ℤ, (n : ℝ) ≠ -ξ₀ / k`. -/
theorem isDefocusingIDM_dbSingularCompact_stationary {ρ k : ℝ} (hk : k ≠ 0)
    (hden : dbDenomSign ρ k 0 < 0) {u_a : ℂ} (hu : ‖u_a‖ = 1) {ξ₀ : ℝ}
    (hlat : ∀ n : ℤ, (n : ℝ) ≠ -ξ₀ / k) :
    IsDefocusingIDM (dbSingularCompact1 ρ k 0 ξ₀) (dbSingularCompact2 ρ k 0 u_a ξ₀) := by
  have hsh_all : ∀ (m : ℤ) (s : ℝ), Real.sinh (k * (m : ℝ) - dbSigma ρ k 0 * s + ξ₀) ≠ 0 := by
    intro m s h0
    rw [dbSigma_zero_right, zero_mul, sub_zero, sinh_eq_zero_iff] at h0
    exact hlat m (by field_simp [hk]; linarith)
  rw [isDefocusingIDM_iff]
  exact fun n t ↦ isDefocusingIDMAt_dbSingularCompact hk hden hu
    (hsh_all (n - 1) t) (hsh_all n t) (hsh_all (n + 1) t)

/-- Set-exclusion formulation of `isDefocusingIDM_dbSingularCompact_stationary` under
`ξ₀ / k ∉ Set.range Int.cast`. -/
theorem isDefocusingIDM_dbSingularCompact_of_div_notMem_int {ρ k : ℝ} (hk : k ≠ 0)
    (hden : dbDenomSign ρ k 0 < 0) {u_a : ℂ} (hu : ‖u_a‖ = 1) {ξ₀ : ℝ}
    (hlat : ξ₀ / k ∉ Set.range (Int.cast : ℤ → ℝ)) :
    IsDefocusingIDM (dbSingularCompact1 ρ k 0 ξ₀) (dbSingularCompact2 ρ k 0 u_a ξ₀) :=
  isDefocusingIDM_dbSingularCompact_stationary hk hden hu
    (forall_int_ne_neg_div_iff_notMem_range.mpr hlat)

/-! ### Source-errata counterexample (`ℝ \ ℕ` vs `ℝ \ ℤ`) and Figure 6 non-vacuity check -/

private lemma dbDenomSign_fig6_neg : dbDenomSign (7 / 10) (33 / 20) 0 < 0 := by
  have he_half : (73 / 40 : ℝ) ≤ Real.exp (33 / 40 : ℝ) := by
    linarith [Real.add_one_le_exp (33 / 40 : ℝ)]
  have he_pos : (73 / 40 : ℝ) ^ 2 ≤ Real.exp (33 / 20 : ℝ) := by
    rw [show (33 / 20 : ℝ) = 33 / 40 + 33 / 40 by norm_num, Real.exp_add, ← sq]; nlinarith
  have he_neg : Real.exp (-(33 / 20 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsh_gt_one : 1 < Real.sinh (33 / 20 : ℝ) := by rw [Real.sinh_eq]; nlinarith
  rw [dbDenomSign_apply, Real.sin_zero]; nlinarith

/-- Counterexample to `ξ₀ / k ∈ ℝ \ ℕ`: at `ρ = 7/10, k = 33/20, l = 0, u_a = 1, ξ₀ = -2 k`, one
has `ξ₀ / k = -2 ∉ Set.range Nat.cast` and `dbDenomSign ρ k 0 < 0`, yet `Real.sinh` vanishes at
`n = 2 ∈ ℕ` for all times and `(dbSingularCompact1, dbSingularCompact2)` fails `IsDefocusingIDM`. -/
theorem stationary_antiDarkBright_nat_exclusion_counterexample :
    0 < (7 / 10 : ℝ) ∧ (7 / 10 : ℝ) < 1 ∧ dbDenomSign (7 / 10) (33 / 20) 0 < 0 ∧
      (-2 * (33 / 20 : ℝ)) / (33 / 20 : ℝ) ∉ Set.range (Nat.cast : ℕ → ℝ) ∧
      (∀ t : ℝ, Real.sinh ((33 / 20 : ℝ) * ((2 : ℕ) : ℝ) -
        dbSigma (7 / 10) (33 / 20) 0 * t + (-2 * (33 / 20 : ℝ))) = 0) ∧
      ¬ IsDefocusingIDM (dbSingularCompact1 (7 / 10) (33 / 20) 0 (-2 * (33 / 20)))
          (dbSingularCompact2 (7 / 10) (33 / 20) 0 1 (-2 * (33 / 20))) := by
  refine ⟨by norm_num, by norm_num, dbDenomSign_fig6_neg, ?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩; linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro t
    rw [dbSigma_zero_right, zero_mul, sub_zero,
      show (33 / 20 : ℝ) * ((2 : ℕ) : ℝ) + -2 * (33 / 20 : ℝ) = 0 by norm_num, Real.sinh_zero]
  · intro hidm
    have h10 := (isDefocusingIDM_iff _ _).mp hidm 1 0
    rw [isDefocusingIDMAt_iff] at h10
    rcases h10 with ⟨_, _, heq1, _⟩
    let k : ℝ := 33 / 20
    have hk_pos : 0 < k := by dsimp [k]; norm_num
    have hsh_pos : 0 < Real.sinh k := sinh_pos_of_pos hk_pos
    have hch_pos : 0 < Real.cosh k := Real.cosh_pos k
    have hcθ : dbCosTheta k 0 = 1 := by
      rw [dbCosTheta_apply, Real.sin_zero, show Real.sinh k ^ 2 + 0 ^ 2 = Real.sinh k ^ 2 by ring,
        Real.sqrt_sq hsh_pos.le, div_self hsh_pos.ne']
    have hsθ : dbSinTheta k 0 = 0 := by simp [dbSinTheta_apply]
    have hq1_fn : dbSingularCompact1 (7 / 10) k 0 (-2 * k) 1 =
        fun s : ℝ ↦ ((7 / 10 * Real.cosh k / Real.sinh k : ℝ) : ℂ) *
          Complex.exp (((51 / 50 : ℝ) : ℂ) * I * (s : ℂ)) := by
      ext s
      have harg : k * ((1 : ℤ) : ℝ) - dbSigma (7 / 10) k 0 * s + -2 * k = -k := by
        rw [dbSigma_zero_right, Int.cast_one]; ring
      have hsh_neg : Real.sinh (k * ((1 : ℤ) : ℝ) - dbSigma (7 / 10) k 0 * s + -2 * k) ≠ 0 := by
        rw [harg, Real.sinh_neg]; exact neg_ne_zero.mpr hsh_pos.ne'
      rw [dbSingularCompact1_eq_cosh_div_sinh hsh_neg, hcθ, hsθ, harg, Real.cosh_neg,
        Real.sinh_neg, show (2 : ℂ) * I * ((1 - (7 / 10 : ℝ) ^ 2 : ℝ) : ℂ) * (s : ℂ) =
          ((51 / 50 : ℝ) : ℂ) * I * (s : ℂ) by
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
          Complex.ofReal_ofNat]; ring]
      have hshC : (Real.sinh k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
      simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, one_mul,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hshC]; ring
    have hnorm_sum : ‖dbSingularCompact1 (7 / 10) k 0 (-2 * k) 1 0‖ ^ 2 +
        ‖dbSingularCompact2 (7 / 10) k 0 1 (-2 * k) 1 0‖ ^ 2 = 1 := by
      have h1 : ‖dbSingularCompact1 (7 / 10) k 0 (-2 * k) 1 0‖ ^ 2 =
          (7 / 10 : ℝ) ^ 2 * Real.cosh k ^ 2 / Real.sinh k ^ 2 := by
        rw [congrFun hq1_fn 0]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]; ring
      have h2 : ‖dbSingularCompact2 (7 / 10) k 0 1 (-2 * k) 1 0‖ ^ 2 =
          ((1 - (7 / 10 : ℝ) ^ 2) * Real.sinh k ^ 2 - (7 / 10 : ℝ) ^ 2) / Real.sinh k ^ 2 := by
        rw [dbSingularCompact2_apply, hcθ, dbSigma_zero_right, Real.sin_zero,
          show k * ((1 : ℤ) : ℝ) - 0 * 0 + -2 * k = -k by push_cast; ring, Real.sinh_neg]
        simp only [Int.cast_one, mul_zero, sub_zero, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, one_mul, Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
        have hBpos : 0 ≤ (1 - (7 / 10 : ℝ) ^ 2) * (Real.sinh k ^ 2 + 0 ^ 2) - (7 / 10 : ℝ) ^ 2 := by
          have := dbDenomSign_fig6_neg; rw [dbDenomSign_apply, Real.sin_zero] at this
          dsimp [k]; linarith
        rw [div_pow, Real.sq_sqrt hBpos]; ring
      rw [h1, h2]; field_simp [hsh_pos.ne']; rw [Real.cosh_sq k]; ring
    have hd1 : HasDerivAt (dbSingularCompact1 (7 / 10) k 0 (-2 * k) 1)
        (((7 / 10 * Real.cosh k / Real.sinh k : ℝ) : ℂ) * (((51 / 50 : ℝ) : ℂ) * I)) 0 := by
      rw [hq1_fn]
      have hlin : HasDerivAt (fun s : ℝ ↦ ((51 / 50 : ℝ) : ℂ) * I * (s : ℂ))
          (((51 / 50 : ℝ) : ℂ) * I) 0 := by
        simpa [mul_one] using
          (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).const_mul (((51 / 50 : ℝ) : ℂ) * I)
      exact (hlin.cexp.const_mul (((7 / 10 * Real.cosh k / Real.sinh k : ℝ) : ℂ))).congr_deriv
        (by simp [mul_comm])
    rw [hnorm_sum, hd1.deriv] at heq1
    have hzero : ((-((7 / 10 * Real.cosh k / Real.sinh k) * (51 / 50)) : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_one, sub_self, mul_zero, add_zero, Complex.ofReal_neg,
        Complex.ofReal_mul] at heq1 ⊢
      linear_combination heq1 -
        (((7 / 10 * Real.cosh k / Real.sinh k : ℝ) : ℂ) * ((51 / 50 : ℝ) : ℂ)) * I_sq
    have hreal := Complex.ofReal_eq_zero.mp hzero
    have hpos : 0 < (7 / 10 * Real.cosh k / Real.sinh k) * (51 / 50) := by positivity
    linarith

/-- Joint non-vacuity and global solution check for the Figure 6 stationary anti-dark-bright
soliton parameters `ρ = 7/10, k = 33/20, l = 0, a = e^{i π/4}, ξ₀ = -k / 2`. -/
theorem fig6_stationary_antiDarkBright_nonvacuity :
    0 < (7 / 10 : ℝ) ∧ (7 / 10 : ℝ) < 1 ∧ dbDenomSign (7 / 10) (33 / 20) 0 < 0 ∧
      (∀ n : ℤ, (n : ℝ) ≠ -(-(33 / 20 : ℝ) / 2) / (33 / 20 : ℝ)) ∧
      (∀ (n : ℤ) (t : ℝ),
        Real.sinh ((33 / 20 : ℝ) * (n : ℝ) - dbSigma (7 / 10) (33 / 20) 0 * t +
          (-(33 / 20 : ℝ) / 2)) ≠ 0) ∧
      IsDefocusingIDM (dbSingularCompact1 (7 / 10) (33 / 20) 0 (-(33 / 20) / 2))
        (dbSingularCompact2 (7 / 10) (33 / 20) 0
          (Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))) (-(33 / 20) / 2)) := by
  have hlat : ∀ n : ℤ, (n : ℝ) ≠ -(-(33 / 20 : ℝ) / 2) / (33 / 20 : ℝ) := by
    intro n hn
    have h2n : (2 * n : ℤ) = (1 : ℤ) := by
      exact_mod_cast (by push_cast; linarith : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
    omega
  have hsh : ∀ (n : ℤ) (t : ℝ),
      Real.sinh ((33 / 20 : ℝ) * (n : ℝ) - dbSigma (7 / 10) (33 / 20) 0 * t +
        (-(33 / 20 : ℝ) / 2)) ≠ 0 := fun n t h0 ↦ by
    rw [dbSigma_zero_right, zero_mul, sub_zero, sinh_eq_zero_iff] at h0
    exact hlat n (by linarith)
  have hu : ‖Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
  exact ⟨by norm_num, by norm_num, dbDenomSign_fig6_neg, hlat, hsh,
    isDefocusingIDM_dbSingularCompact_stationary (by norm_num) dbDenomSign_fig6_neg hu hlat⟩

end Papers.arxiv_2606_05123

end

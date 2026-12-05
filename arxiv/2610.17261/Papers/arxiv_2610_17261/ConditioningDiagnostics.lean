module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Kocvara, "Failure Modes of
   Interior-Point SDP Solvers on Moment--SOS Hierarchies", arXiv:2610.17261,
   https://arxiv.org/abs/2610.17261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_17261.SpectralDiagnostics

/-!
# Effective Condition Number, Precision Budget, Objective Amplification, and Spectral Imbalance

This module formalizes the composite conditioning and objective-accuracy diagnostics for
interior-point SDP relaxations of polynomial optimization problems:

1. **Effective condition number and precision budget**: `effCondNumber hX hS` (`κ_eff = κ(X_+) ·
   κ(S_+)`), lower and rank-one bounds, and the heuristic decimal precision budget
   `heurDigitsBudget hX hS p` (`d_heur = p - log₁₀ κ(X_+) - log₁₀ κ(S_+)`).
2. **Normalized objective error and amplification factor**: `normObjError B hX fComp fRef`,
   `objAmpFactor B hX fRef`, and the factorization `|f_comp - f_ref| / |f_ref| = η_obj · C`,
   together with a `Fin 2` witness showing `100%` relative error at `η_obj = 10⁻⁷`.
3. **Spectral imbalance ratio**: `spectralImbalance hX hS` (`r = κ(S_+) / κ(X_+)`), the identity
   `κ_eff = κ(X_+)² · r`, and a `Fin 3` witness separating dual-dominated vs. balanced
   ill-conditioning at identical `κ_eff = 10⁸` and `d_heur(16) = 8`.

## Main declarations

`effCondNumber`, `one_le_effCondNumber`, `effCondNumber_eq_right_of_rank_one`,
`heurDigitsBudget`, `heurDigitsBudget_eq_sub_logb_effCondNumber`, `normObjError`, `objAmpFactor`,
`abs_sub_div_eq_normObjError_mul_objAmpFactor`, `spectralImbalance`,
`effCondNumber_eq_sq_mul_spectralImbalance`, `spectralImbalance_eq_right_of_rank_one`,
`dualDominated_vs_balanced_witness_finThree`, `objective_amplification_witness_finTwo`.

## Source correspondence

Corresponds to `coap.tex` (Sections 1, 3.4, 3.5, 3.6):
- , : `effCondNumber`, `one_le_effCondNumber`,
  `effCondNumber_eq_right_of_rank_one`, `heurDigitsBudget`,
  `heurDigitsBudget_eq_sub_logb_effCondNumber`.
- , : `normObjError`, `objAmpFactor`,
  `abs_sub_div_eq_normObjError_mul_objAmpFactor`, `objective_amplification_witness_finTwo`.
- , : `spectralImbalance`,
  `effCondNumber_eq_sq_mul_spectralImbalance`, `spectralImbalance_eq_right_of_rank_one`,
  `dualDominated_vs_balanced_witness_finThree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_17261

section EffectiveCondAndDiagnostics

/-- Effective condition number `κ_eff = κ(X_+) · κ(S_+)` (`eq:keff`). -/
noncomputable def effCondNumber {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) : ℝ :=
  posPartCond hX * posPartCond hS

/-- Definitional expansion of `effCondNumber`. -/
theorem effCondNumber_def {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) :
    effCondNumber hX hS = posPartCond hX * posPartCond hS := rfl

/-- `effCondNumber hX hS` is always nonnegative. -/
theorem effCondNumber_nonneg {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) : 0 ≤ effCondNumber hX hS :=
  mul_nonneg (posPartCond_nonneg hX) (posPartCond_nonneg hS)

/-- Symmetry of `effCondNumber` in `X` and `S`. -/
theorem effCondNumber_comm {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) :
    effCondNumber hX hS = effCondNumber hS hX := mul_comm _ _

/-- When `0 < spectralMaxEig hX` and `0 < spectralMaxEig hS`, `1 ≤ effCondNumber hX hS`. -/
theorem one_le_effCondNumber {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} {hS : S.IsHermitian}
    (hXpos : 0 < spectralMaxEig hX) (hSpos : 0 < spectralMaxEig hS) :
    1 ≤ effCondNumber hX hS :=
  one_le_mul_of_one_le_of_one_le (one_le_posPartCond hXpos) (one_le_posPartCond hSpos)

/-- When `0 < spectralMaxEig hX` and `0 < spectralMaxEig hS`, `0 < effCondNumber hX hS`. -/
theorem effCondNumber_pos {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} {hS : S.IsHermitian}
    (hXpos : 0 < spectralMaxEig hX) (hSpos : 0 < spectralMaxEig hS) :
    0 < effCondNumber hX hS :=
  zero_lt_one.trans_le (one_le_effCondNumber hXpos hSpos)

/-- When `posNumRank hX = 1`, `effCondNumber hX hS = posPartCond hS`. -/
theorem effCondNumber_eq_right_of_rank_one {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} (hS : S.IsHermitian) (hrank : posNumRank hX = 1) :
    effCondNumber hX hS = posPartCond hS := by
  rw [effCondNumber_def, posPartCond_eq_one_of_rank_one hrank, one_mul]

/-- Heuristic decimal-digit precision budget `d_heur = p - log₁₀ κ(X_+) - log₁₀ κ(S_+)`. -/
noncomputable def heurDigitsBudget {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) (p : ℝ) : ℝ :=
  p - Real.logb 10 (posPartCond hX) - Real.logb 10 (posPartCond hS)

/-- Definitional expansion of `heurDigitsBudget`. -/
theorem heurDigitsBudget_def {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) (p : ℝ) :
    heurDigitsBudget hX hS p = p - Real.logb 10 (posPartCond hX) - Real.logb 10 (posPartCond hS) :=
  rfl

/-- Symmetry of `heurDigitsBudget` in `X` and `S`. -/
theorem heurDigitsBudget_comm {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) (p : ℝ) :
    heurDigitsBudget hX hS p = heurDigitsBudget hS hX p := by
  rw [heurDigitsBudget_def, heurDigitsBudget_def]; ring

/-- When `0 < posPartCond hX` and `0 < posPartCond hS`, `heurDigitsBudget hX hS p =
p - Real.logb 10 (effCondNumber hX hS)`. -/
theorem heurDigitsBudget_eq_sub_logb_effCondNumber {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} {hS : S.IsHermitian} (p : ℝ)
    (hXc : 0 < posPartCond hX) (hSc : 0 < posPartCond hS) :
    heurDigitsBudget hX hS p = p - Real.logb 10 (effCondNumber hX hS) := by
  rw [heurDigitsBudget_def, effCondNumber_def, Real.logb_mul hXc.ne' hSc.ne']; ring

/-- When `0 < spectralMaxEig hX` and `0 < spectralMaxEig hS`, `heurDigitsBudget hX hS p ≤ p`. -/
theorem heurDigitsBudget_le {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} {hS : S.IsHermitian} (p : ℝ)
    (hXpos : 0 < spectralMaxEig hX) (hSpos : 0 < spectralMaxEig hS) :
    heurDigitsBudget hX hS p ≤ p := by
  rw [heurDigitsBudget_eq_sub_logb_effCondNumber p (posPartCond_pos hXpos) (posPartCond_pos hSpos)]
  linarith [Real.logb_nonneg (b := 10) (by norm_num) (one_le_effCondNumber hXpos hSpos)]

/-- Normalized objective error `η_obj = |f_comp - f_ref| / (‖B‖_F · λ_max(X_+))`. -/
noncomputable def normObjError {m : ℕ} (B : Matrix.SymmFrobenius (Fin m))
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsHermitian) (fComp fRef : ℝ) : ℝ :=
  |fComp - fRef| / (‖B‖ * spectralMaxEig hX)

/-- Definitional expansion of `normObjError`. -/
theorem normObjError_def {m : ℕ} (B : Matrix.SymmFrobenius (Fin m))
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsHermitian) (fComp fRef : ℝ) :
    normObjError B hX fComp fRef = |fComp - fRef| / (‖B‖ * spectralMaxEig hX) := rfl

/-- Objective error amplification factor `C = (‖B‖_F · λ_max(X_+)) / |f_ref|` (`eq:C`). -/
noncomputable def objAmpFactor {m : ℕ} (B : Matrix.SymmFrobenius (Fin m))
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsHermitian) (fRef : ℝ) : ℝ :=
  (‖B‖ * spectralMaxEig hX) / |fRef|

/-- Definitional expansion of `objAmpFactor`. -/
theorem objAmpFactor_def {m : ℕ} (B : Matrix.SymmFrobenius (Fin m))
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsHermitian) (fRef : ℝ) :
    objAmpFactor B hX fRef = (‖B‖ * spectralMaxEig hX) / |fRef| := rfl

/-- Nonnegativity of `normObjError` when `0 ≤ spectralMaxEig hX`. -/
theorem normObjError_nonneg {m : ℕ} (B : Matrix.SymmFrobenius (Fin m))
    {X : Matrix (Fin m) (Fin m) ℝ} {hX : X.IsHermitian} (hnn : 0 ≤ spectralMaxEig hX)
    (fComp fRef : ℝ) : 0 ≤ normObjError B hX fComp fRef :=
  div_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg B) hnn)

/-- Nonnegativity of `objAmpFactor` when `0 ≤ spectralMaxEig hX`. -/
theorem objAmpFactor_nonneg {m : ℕ} (B : Matrix.SymmFrobenius (Fin m))
    {X : Matrix (Fin m) (Fin m) ℝ} {hX : X.IsHermitian} (hnn : 0 ≤ spectralMaxEig hX)
    (fRef : ℝ) : 0 ≤ objAmpFactor B hX fRef :=
  div_nonneg (mul_nonneg (norm_nonneg B) hnn) (abs_nonneg _)

/-- Relative-error factorization `|f_comp - f_ref| / |f_ref| = η_obj · C` (`sec:objective`). -/
theorem abs_sub_div_eq_normObjError_mul_objAmpFactor {m : ℕ} (B : Matrix.SymmFrobenius (Fin m))
    {X : Matrix (Fin m) (Fin m) ℝ} {hX : X.IsHermitian} {fComp fRef : ℝ}
    (hfRef : fRef ≠ 0) (hB : B ≠ 0) (hXpos : 0 < spectralMaxEig hX) :
    |fComp - fRef| / |fRef| = normObjError B hX fComp fRef * objAmpFactor B hX fRef := by
  have hscale : ‖B‖ * spectralMaxEig hX ≠ 0 := (mul_pos (norm_pos_iff.mpr hB) hXpos).ne'
  rw [normObjError_def, objAmpFactor_def, div_mul_div_cancel₀ hscale,
    div_eq_div_iff (abs_ne_zero.mpr hfRef) (abs_ne_zero.mpr hfRef)]

/-- Spectral imbalance ratio `r = κ(S_+) / κ(X_+)` (`eq:ratio`). -/
noncomputable def spectralImbalance {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) : ℝ :=
  posPartCond hS / posPartCond hX

/-- Definitional expansion of `spectralImbalance`. -/
theorem spectralImbalance_def {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) :
    spectralImbalance hX hS = posPartCond hS / posPartCond hX := rfl

/-- `spectralImbalance hX hS` is always nonnegative. -/
theorem spectralImbalance_nonneg {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) : 0 ≤ spectralImbalance hX hS :=
  div_nonneg (posPartCond_nonneg hS) (posPartCond_nonneg hX)

/-- When `0 < posPartCond hX`, `κ_eff = κ(X_+)² · r`. -/
theorem effCondNumber_eq_sq_mul_spectralImbalance {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} (hS : S.IsHermitian) (hXc : 0 < posPartCond hX) :
    effCondNumber hX hS = posPartCond hX ^ 2 * spectralImbalance hX hS := by
  rw [effCondNumber_def, spectralImbalance_def, sq, mul_assoc, mul_div_cancel₀ _ hXc.ne']

/-- When `posNumRank hX = 1`, `spectralImbalance hX hS = posPartCond hS` (`sec:imbalance`). -/
theorem spectralImbalance_eq_right_of_rank_one {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} (hS : S.IsHermitian) (hrank : posNumRank hX = 1) :
    spectralImbalance hX hS = posPartCond hS := by
  rw [spectralImbalance_def, posPartCond_eq_one_of_rank_one hrank, div_one]

/-- Concrete `Fin 3` witness comparing a dual-dominated rank-1 primal configuration `(X₁, S₁)`
against a balanced primal-dual ill-conditioned configuration `(X₂, S₂)`: both have
`κ_eff = 10⁸` and `d_heur(16) = 8`, while `r(X₁, S₁) = 10⁸ > 1 = r(X₂, S₂)`. -/
theorem dualDominated_vs_balanced_witness_finThree :
    let X₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let S₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, (10 : ℝ) ^ (-8 : ℤ)]
    let X₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-4 : ℤ), 1]
    let S₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-4 : ℤ), 1]
    let hX₁ : X₁.IsHermitian := Matrix.isHermitian_diagonal _
    let hS₁ : S₁.IsHermitian := Matrix.isHermitian_diagonal _
    let hX₂ : X₂.IsHermitian := Matrix.isHermitian_diagonal _
    let hS₂ : S₂.IsHermitian := Matrix.isHermitian_diagonal _
    X₁.PosSemidef ∧ S₁.PosSemidef ∧ X₁ * S₁ = 0 ∧ IsNumStrictComp hX₁ hS₁ ∧
      posNumRank hX₁ = 1 ∧ posPartCond hX₁ = 1 ∧ posPartCond hS₁ = (10 : ℝ) ^ (8 : ℕ) ∧
      effCondNumber hX₁ hS₁ = (10 : ℝ) ^ (8 : ℕ) ∧
      spectralImbalance hX₁ hS₁ = (10 : ℝ) ^ (8 : ℕ) ∧
      heurDigitsBudget hX₁ hS₁ 16 = 8 ∧
      X₂.PosDef ∧ S₂.PosDef ∧
      posPartCond hX₂ = (10 : ℝ) ^ (4 : ℕ) ∧ posPartCond hS₂ = (10 : ℝ) ^ (4 : ℕ) ∧
      effCondNumber hX₂ hS₂ = (10 : ℝ) ^ (8 : ℕ) ∧ spectralImbalance hX₂ hS₂ = 1 ∧
      heurDigitsBudget hX₂ hS₂ 16 = 8 ∧
      effCondNumber hX₁ hS₁ = effCondNumber hX₂ hS₂ ∧
      spectralImbalance hX₂ hS₂ < spectralImbalance hX₁ hS₁ := by
  dsimp only
  set dX₁ : Fin 3 → ℝ := ![1, 0, 0]
  set dS₁ : Fin 3 → ℝ := ![0, 1, (10 : ℝ) ^ (-8 : ℤ)]
  set dX₂ : Fin 3 → ℝ := ![1, (10 : ℝ) ^ (-4 : ℤ), 1]
  set X₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal dX₁
  set S₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal dS₁
  set X₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal dX₂
  have hX₁ : X₁.IsHermitian := Matrix.isHermitian_diagonal _
  have hS₁ : S₁.IsHermitian := Matrix.isHermitian_diagonal _
  have hX₂ : X₂.IsHermitian := Matrix.isHermitian_diagonal _
  have hX₁_psd : X₁.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dX₁]
  have hS₁_psd : S₁.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dS₁]
  have hX₁S₁ : X₁ * S₁ = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [dX₁, dS₁]
  have hX₂_pd : X₂.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dX₂]
  have hmaxX₁ : spectralMaxEig hX₁ = 1 :=
    spectralMaxEig_diagonal_eq_one (by decide) hX₁ (fun i ↦ by fin_cases i <;> norm_num [dX₁]) 0 rfl
  have hmaxS₁ : spectralMaxEig hS₁ = 1 :=
    spectralMaxEig_diagonal_eq_one (by decide) hS₁ (fun i ↦ by fin_cases i <;> norm_num [dS₁]) 1 rfl
  have hmaxX₂ : spectralMaxEig hX₂ = 1 :=
    spectralMaxEig_diagonal_eq_one (by decide) hX₂ (fun i ↦ by fin_cases i <;> norm_num [dX₂]) 0 rfl
  have hrankX₁ : posNumRank hX₁ = 1 := by
    refine (posNumRank_diagonal_of_max_one hmaxX₁ (s := {0}) ?_).trans (Finset.card_singleton 0)
    ext i; fin_cases i <;> simp [dX₁]; norm_num
  have hrankS₁ : posNumRank hS₁ = 2 := by
    refine (posNumRank_diagonal_of_max_one hmaxS₁ (s := {1, 2}) ?_).trans (by decide)
    ext i; fin_cases i <;> simp [dS₁] <;> norm_num
  have hsc₁ : IsNumStrictComp hX₁ hS₁ := by rw [isNumStrictComp_iff, hrankX₁, hrankS₁]
  have hcondX₁ : posPartCond hX₁ = 1 := posPartCond_eq_one_of_rank_one hrankX₁
  have hcondS₁ : posPartCond hS₁ = (10 : ℝ) ^ (8 : ℕ) := by
    rw [posPartCond_diagonal_of_max_one hmaxS₁ (μ := (10 : ℝ) ^ (-8 : ℤ)) (by norm_num)
      (fun i hi ↦ by
        fin_cases i
        · exfalso; norm_num [dS₁] at hi
        · norm_num [dS₁]
        · norm_num [dS₁]) 2 1 (by norm_num [dS₁]) rfl]
    norm_num
  have hcondX₂ : posPartCond hX₂ = (10 : ℝ) ^ (4 : ℕ) := by
    rw [posPartCond_diagonal_of_max_one hmaxX₂ (μ := (10 : ℝ) ^ (-4 : ℤ)) (by norm_num)
      (fun i _ ↦ by fin_cases i <;> norm_num [dX₂]) 1 0 (by norm_num [dX₂]) rfl]
    norm_num
  have hkeff₁ : effCondNumber hX₁ hS₁ = (10 : ℝ) ^ (8 : ℕ) := by
    rw [effCondNumber_eq_right_of_rank_one hS₁ hrankX₁, hcondS₁]
  have hratio₁ : spectralImbalance hX₁ hS₁ = (10 : ℝ) ^ (8 : ℕ) := by
    rw [spectralImbalance_eq_right_of_rank_one hS₁ hrankX₁, hcondS₁]
  have hlog8 : Real.logb 10 ((10 : ℝ) ^ (8 : ℕ)) = 8 := by
    rw [Real.logb_pow 10 10 8, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hbud₁ : heurDigitsBudget hX₁ hS₁ 16 = 8 := by
    rw [heurDigitsBudget_eq_sub_logb_effCondNumber 16 (hcondX₁ ▸ one_pos)
      (hcondS₁ ▸ by positivity), hkeff₁, hlog8]; norm_num
  have hkeff₂ : effCondNumber hX₂ hX₂ = (10 : ℝ) ^ (8 : ℕ) := by
    rw [effCondNumber_def, hcondX₂]; norm_num
  have hratio₂ : spectralImbalance hX₂ hX₂ = 1 := by
    rw [spectralImbalance_def, hcondX₂]; norm_num
  have hbud₂ : heurDigitsBudget hX₂ hX₂ 16 = 8 := by
    rw [heurDigitsBudget_eq_sub_logb_effCondNumber 16 (hcondX₂ ▸ by positivity)
      (hcondX₂ ▸ by positivity), hkeff₂, hlog8]; norm_num
  refine ⟨hX₁_psd, hS₁_psd, hX₁S₁, hsc₁, hrankX₁, hcondX₁, hcondS₁, hkeff₁, hratio₁, hbud₁,
    hX₂_pd, hX₂_pd, hcondX₂, hcondX₂, hkeff₂, hratio₂, hbud₂, hkeff₁.trans hkeff₂.symm, ?_⟩
  rw [hratio₁, hratio₂]; norm_num

/-- Concrete `Fin 2` objective-error amplification witness (`eq:C`): with `B = symmSingle 0 0`
(`‖B‖_F = 1`), `X = diag(10⁵, 0)`, `f_ref = -10⁻²`, and `f_comp = -2 · 10⁻²`, a normalized
error `η_obj = 10⁻⁷` is amplified by `C = 10⁷` to `100%` relative objective error. -/
theorem objective_amplification_witness_finTwo :
    let B : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(10 : ℝ) ^ (5 : ℕ), 0]
    let hX : X.IsHermitian := Matrix.isHermitian_diagonal _
    let fRef : ℝ := -((10 : ℝ) ^ (-2 : ℤ))
    let fComp : ℝ := -2 * (10 : ℝ) ^ (-2 : ℤ)
    ‖B‖ = 1 ∧ spectralMaxEig hX = (10 : ℝ) ^ (5 : ℕ) ∧
      normObjError B hX fComp fRef = (10 : ℝ) ^ (-7 : ℤ) ∧
      objAmpFactor B hX fRef = (10 : ℝ) ^ (7 : ℕ) ∧
      |fComp - fRef| / |fRef| = 1 ∧
      |fComp - fRef| / |fRef| = normObjError B hX fComp fRef * objAmpFactor B hX fRef := by
  dsimp only
  set B : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  set d : Fin 2 → ℝ := ![(10 : ℝ) ^ (5 : ℕ), 0]
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hX : X.IsHermitian := Matrix.isHermitian_diagonal _
  set fRef : ℝ := -((10 : ℝ) ^ (-2 : ℤ))
  set fComp : ℝ := -2 * (10 : ℝ) ^ (-2 : ℤ)
  have hB_norm : ‖B‖ = 1 := by
    have hsq : ‖B‖ ^ 2 = 1 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.toMatrix_symmSingle_self,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg B]
  have hmax : spectralMaxEig hX = (10 : ℝ) ^ (5 : ℕ) := by
    have h1 := isGreatest_spectrum_spectralMaxEig hX (by decide)
    rw [_root_.spectrum_diagonal] at h1
    exact h1.unique ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num [d]⟩
  have hXpos : 0 < spectralMaxEig hX := by rw [hmax]; positivity
  exact ⟨hB_norm, hmax, by rw [normObjError_def, hB_norm, hmax]; norm_num [fComp, fRef],
    by rw [objAmpFactor_def, hB_norm, hmax]; norm_num [fRef],
    by norm_num [fComp, fRef],
    abs_sub_div_eq_normObjError_mul_objAmpFactor B (by norm_num [fRef])
      (Matrix.SymmFrobenius.symmSingle_ne_zero 0 0) hXpos⟩

end EffectiveCondAndDiagnostics

end Papers.arxiv_2610_17261

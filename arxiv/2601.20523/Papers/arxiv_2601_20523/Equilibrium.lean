module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiyan Wang, Melinda Wang, "Necessary and
   Sufficient Conditions for Existence of a Unique Solution to Gamma Moment Closure for the
   Stochastic Ricker Equation", arXiv:2601.20523, https://arxiv.org/abs/2601.20523. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20523.Auxiliary
public import Papers.arxiv_2601_20523.Closure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Feasible Positive Equilibria of the Gamma-Ricker Moment-Closure System

This module bridges the Gamma moment-closure map (`Closure.lean`) and the scalar auxiliary
function analysis (`Auxiliary.lean`) to establish under standard Lean axioms the exact necessary
and sufficient condition $v < (2 - e^{-r})^2$ for existence and uniqueness of a feasible positive
equilibrium $(\mu, s)$ with $\mu > 0$ and $s > 0$.

## Main declarations

* `Papers.arxiv_2601_20523.IsFeasibleEquilibrium`,
  `Papers.arxiv_2601_20523.isFeasibleEquilibrium_def`,
  `Papers.arxiv_2601_20523.isFeasibleEquilibrium_iff`:
  predicate asserting positivity $\mu > 0$, $s > 0$ and fixed-point invariance under
  `closureMap r v`.
* `Papers.arxiv_2601_20523.closureMean_eq_self_iff`,
  `Papers.arxiv_2601_20523.closureMean_eq_self_iff_eqMean_eqVar`,
  `Papers.arxiv_2601_20523.closureVar_eq_self_iff`,
  `Papers.arxiv_2601_20523.isFeasibleEquilibrium_of_auxFunc_eq_zero`,
  `Papers.arxiv_2601_20523.feasible_equilibrium_iff_auxFunc`,
  `Papers.arxiv_2601_20523.isFeasibleEquilibrium_iff_exists_auxFunc`:
  reduction of positive fixed points of `closureMap r v` to positive roots of `auxFunc · r v` and
  explicit coordinate reconstruction via `eqMeanFromZ` and `eqVarFromZ`.
* `Papers.arxiv_2601_20523.exists_feasible_equilibrium_of_lt_noiseThreshold`:
  existence of a feasible root $z > 0$ with $\ln(1 + z) < r$ and a corresponding feasible
  equilibrium whenever $v < \mathrm{noiseThreshold}\, r$.
* `Papers.arxiv_2601_20523.feasible_equilibrium_at_most_one`,
  `Papers.arxiv_2601_20523.auxFunc_eq_zero_unique`:
  global uniqueness of the positive root of `auxFunc · r v` and at-most-one feasible equilibrium
  for all $r > 0$ and $v > 1$.
* `Papers.arxiv_2601_20523.exists_feasible_equilibrium_iff`,
  `Papers.arxiv_2601_20523.existsUnique_feasible_equilibrium_iff`,
  `Papers.arxiv_2601_20523.not_exists_feasible_equilibrium_of_four_le`:
  necessary and sufficient threshold $v < (2 - e^{-r})^2$ for existence and uniqueness of a
  feasible equilibrium, together with non-existence for $v \ge 4$.

## Source correspondence

* `1-26-26-ricker.tex` (Section 3):
  - Feasible positive equilibria: `IsFeasibleEquilibrium`, `isFeasibleEquilibrium_def`,
    `isFeasibleEquilibrium_iff`.
  - : `closureMean_eq_self_iff`, `closureMean_eq_self_iff_eqMean_eqVar`,
    `closureVar_eq_self_iff`, `isFeasibleEquilibrium_of_auxFunc_eq_zero`,
    `feasible_equilibrium_iff_auxFunc`, `isFeasibleEquilibrium_iff_exists_auxFunc`.
  - : `exists_feasible_equilibrium_of_lt_noiseThreshold`.
  - : `feasible_equilibrium_at_most_one`, `auxFunc_eq_zero_unique`.
  - : `exists_feasible_equilibrium_iff`, `existsUnique_feasible_equilibrium_iff`,
    `not_exists_feasible_equilibrium_of_four_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20523

/-! ### Feasible equilibria and reduction to the auxiliary function -/

/-- A mean--variance pair `(μ, s)` is a feasible equilibrium of `closureMap r v` if `0 < μ`,
`0 < s`, and `closureMap r v (μ, s) = (μ, s)`. -/
def IsFeasibleEquilibrium (r v μ s : ℝ) : Prop :=
  0 < μ ∧ 0 < s ∧ closureMap r v (μ, s) = (μ, s)

/-- Definitional equality for `IsFeasibleEquilibrium`. -/
theorem isFeasibleEquilibrium_def (r v μ s : ℝ) :
    IsFeasibleEquilibrium r v μ s = (0 < μ ∧ 0 < s ∧ closureMap r v (μ, s) = (μ, s)) :=
  rfl

/-- Characterization of `IsFeasibleEquilibrium` in terms of `closureMean` and `closureVar`. -/
@[simp, grind =]
theorem isFeasibleEquilibrium_iff (r v μ s : ℝ) :
    IsFeasibleEquilibrium r v μ s ↔
      0 < μ ∧ 0 < s ∧ closureMean r μ s = μ ∧ closureVar r v μ s = s := by
  rw [isFeasibleEquilibrium_def, closureMap_apply, Prod.mk.injEq]

/-- For `0 < r`, `0 < μ`, and `0 < s`, the mean fixed-point equation `closureMean r μ s = μ` holds
if and only if `(gammaShape μ s + 1) * Real.log (1 + r * gammaScale μ s) = r`. -/
theorem closureMean_eq_self_iff {r μ s : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hs : 0 < s) :
    closureMean r μ s = μ ↔
      (gammaShape μ s + 1) * Real.log (1 + r * gammaScale μ s) = r := by
  have hb : 0 < 1 + r * gammaScale μ s := by
    have hmul : 0 < r * gammaScale μ s := mul_pos hr (gammaScale_pos hμ hs)
    linarith
  have hpow : 0 < (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1) :=
    Real.rpow_pos_of_pos hb _
  rw [closureMean_def]
  constructor
  · intro h
    have h1 : Real.exp r * μ = μ * (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1) := by
      have h' := congrArg (· * (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1)) h
      rw [mul_assoc, div_mul_cancel₀ _ hpow.ne'] at h'
      exact h'
    have h2 : (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1) = Real.exp r :=
      mul_left_cancel₀ hμ.ne' (by linarith)
    have hlog := congrArg Real.log h2
    rwa [Real.log_rpow hb, Real.log_exp] at hlog
  · intro h
    have h2 : (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1) = Real.exp r := by
      rw [Real.rpow_def_of_pos hb, mul_comm, h]
    rw [h2]
    field_simp [(Real.exp_pos r).ne']

/-- For `0 < r`, `0 < μ`, and `0 < s`, the mean fixed-point equation `closureMean r μ s = μ` holds
if and only if `μ = eqMeanFromZ (r * gammaScale μ s) r` and
`s = eqVarFromZ (r * gammaScale μ s) r`. -/
theorem closureMean_eq_self_iff_eqMean_eqVar {r μ s : ℝ} (hr : 0 < r) (hμ : 0 < μ)
    (hs : 0 < s) :
    closureMean r μ s = μ ↔
      μ = eqMeanFromZ (r * gammaScale μ s) r ∧ s = eqVarFromZ (r * gammaScale μ s) r := by
  set z := r * gammaScale μ s with hz_def
  have hz : 0 < z := mul_pos hr (gammaScale_pos hμ hs)
  have hlog : 0 < Real.log (1 + z) := Real.log_pos (by linarith)
  have hshape : gammaShape μ s = μ * r / z := by
    rw [hz_def, gammaShape_def, gammaScale_def]
    field_simp [hr.ne', hμ.ne', hs.ne']
  rw [closureMean_eq_self_iff hr hμ hs, ← hz_def, hshape]
  constructor
  · intro h
    have h1 : (μ * r + z) * Real.log (1 + z) = r * z := by
      calc
        (μ * r + z) * Real.log (1 + z)
            = ((μ * r / z + 1) * z) * Real.log (1 + z) := by
                field_simp [hz.ne']
        _ = ((μ * r / z + 1) * Real.log (1 + z)) * z := by ring
        _ = r * z := by rw [h]
    have h2 : μ * (r * Real.log (1 + z)) = z * (r - Real.log (1 + z)) := by
      linear_combination h1
    have hμeq : μ = eqMeanFromZ z r := by
      rw [eqMeanFromZ_def, eq_div_iff (mul_ne_zero hr.ne' hlog.ne')]
      exact h2
    have hseq : s = eqVarFromZ z r := by
      rw [eqVarFromZ_def, ← hμeq, hz_def, gammaScale_def]
      field_simp [hr.ne', hμ.ne']
    exact ⟨hμeq, hseq⟩
  · rintro ⟨hμeq, _⟩
    rw [eqMeanFromZ_def] at hμeq
    have h1 : μ * (r * Real.log (1 + z)) = z * (r - Real.log (1 + z)) := by
      rw [hμeq, div_mul_cancel₀ _ (mul_ne_zero hr.ne' hlog.ne')]
    have h2 : (μ * r + z) * Real.log (1 + z) = r * z := by
      linear_combination h1
    calc
      (μ * r / z + 1) * Real.log (1 + z)
          = ((μ * r + z) * Real.log (1 + z)) / z := by field_simp [hz.ne']
      _ = (r * z) / z := by rw [h2]
      _ = r := mul_div_cancel_right₀ r hz.ne'

/-- At a mean fixed point `closureMean r μ s = μ` with `0 < r`, `0 < v`, `0 < μ`, and `0 < s`,
the variance fixed-point equation `closureVar r v μ s = s` holds if and only if
`auxFunc (r * gammaScale μ s) r v = 0`. -/
theorem closureVar_eq_self_iff {r v μ s : ℝ} (hr : 0 < r) (hv : 0 < v) (hμ : 0 < μ)
    (hs : 0 < s) (hmean : closureMean r μ s = μ) :
    closureVar r v μ s = s ↔ auxFunc (r * gammaScale μ s) r v = 0 := by
  set z := r * gammaScale μ s with hz_def
  have hz : 0 < z := mul_pos hr (gammaScale_pos hμ hs)
  have hb1 : 0 < 1 + z := by linarith
  have hb2 : 0 < 1 + 2 * z := by linarith
  have hlog1 : 0 < Real.log (1 + z) := Real.log_pos (by linarith)
  have had : (gammaShape μ s + 1) * Real.log (1 + z) = r := by
    rw [hz_def]
    exact (closureMean_eq_self_iff hr hμ hs).mp hmean
  have hpow1_eq : (1 + z) ^ (gammaShape μ s + 1) = Real.exp r := by
    rw [Real.rpow_def_of_pos hb1, mul_comm, had]
  have hpow2_eq : (1 + z) ^ (2 * (gammaShape μ s + 1)) = Real.exp (2 * r) := by
    calc
      (1 + z) ^ (2 * (gammaShape μ s + 1))
          = ((1 + z) ^ (gammaShape μ s + 1)) ^ 2 := by
              rw [← Real.rpow_two, ← Real.rpow_mul hb1.le]
              congr 1
              ring
      _ = Real.exp r ^ 2 := by rw [hpow1_eq]
      _ = Real.exp (2 * r) := by rw [← Real.exp_nat_mul]; norm_num
  have hvar_eq :
      closureVar r v μ s =
        v * Real.exp (2 * r) * ((μ ^ 2 + s) / (1 + 2 * z) ^ (gammaShape μ s + 2)) - μ ^ 2 := by
    rw [closureVar_def, ← hz_def, hpow2_eq, mul_assoc (2 : ℝ) r (gammaScale μ s), ← hz_def]
    have hexp_ne : Real.exp (2 * r) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  have hden_pos : 0 < (1 + 2 * z) ^ (gammaShape μ s + 2) := Real.rpow_pos_of_pos hb2 _
  have hms_pos : 0 < μ ^ 2 + s := add_pos (sq_pos_of_pos hμ) hs
  have hshape2 : gammaShape μ s + 2 = r / Real.log (1 + z) + 1 := by
    field_simp [hlog1.ne']
    linarith
  rw [hvar_eq, auxFunc_def]
  calc
    v * Real.exp (2 * r) * ((μ ^ 2 + s) / (1 + 2 * z) ^ (gammaShape μ s + 2)) - μ ^ 2 = s
      ↔ v * Real.exp (2 * r) *
          ((μ ^ 2 + s) / (1 + 2 * z) ^ (gammaShape μ s + 2)) = μ ^ 2 + s := by
            constructor <;> intro h <;> linarith
    _ ↔ v * Real.exp (2 * r) = (1 + 2 * z) ^ (gammaShape μ s + 2) := by
          constructor
          · intro h
            have h1 : v * Real.exp (2 * r) * (μ ^ 2 + s) =
                (1 + 2 * z) ^ (gammaShape μ s + 2) * (μ ^ 2 + s) := by
              calc
                v * Real.exp (2 * r) * (μ ^ 2 + s)
                    = (v * Real.exp (2 * r) *
                        ((μ ^ 2 + s) / (1 + 2 * z) ^ (gammaShape μ s + 2))) *
                        (1 + 2 * z) ^ (gammaShape μ s + 2) := by field_simp [hden_pos.ne']
                _ = (μ ^ 2 + s) * (1 + 2 * z) ^ (gammaShape μ s + 2) := by rw [h]
                _ = (1 + 2 * z) ^ (gammaShape μ s + 2) * (μ ^ 2 + s) := by ring
            exact mul_right_cancel₀ hms_pos.ne' h1
          · intro h
            rw [← h]
            field_simp [hv.ne', (Real.exp_pos (2 * r)).ne']
    _ ↔ Real.log (v * Real.exp (2 * r)) = Real.log ((1 + 2 * z) ^ (gammaShape μ s + 2)) :=
          ⟨fun h ↦ congrArg Real.log h,
            fun h ↦ Real.log_injOn_pos (mul_pos hv (Real.exp_pos (2 * r))) hden_pos h⟩
    _ ↔ (r / Real.log (1 + z) + 1) * Real.log (1 + 2 * z) - 2 * r - Real.log v = 0 := by
          rw [Real.log_mul hv.ne' (Real.exp_pos (2 * r)).ne', Real.log_exp, Real.log_rpow hb2,
            hshape2]
          constructor <;> intro h <;> linarith

/-- If `0 < r`, `0 < v`, `0 < z`, `Real.log (1 + z) < r`, and `auxFunc z r v = 0`, then
`(eqMeanFromZ z r, eqVarFromZ z r)` is a feasible equilibrium of `closureMap r v`. -/
theorem isFeasibleEquilibrium_of_auxFunc_eq_zero {r v z : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hz : 0 < z) (hlog : Real.log (1 + z) < r) (hroot : auxFunc z r v = 0) :
    IsFeasibleEquilibrium r v (eqMeanFromZ z r) (eqVarFromZ z r) := by
  have hμ : 0 < eqMeanFromZ z r := (eqMeanFromZ_pos_iff hz hr).mpr hlog
  have hs : 0 < eqVarFromZ z r := (eqVarFromZ_pos_iff hz hr).mpr hlog
  have hz_eq : r * gammaScale (eqMeanFromZ z r) (eqVarFromZ z r) = z := by
    rw [gammaScale_def, eqVarFromZ_def]
    field_simp [hr.ne', hμ.ne']
  have hmean : closureMean r (eqMeanFromZ z r) (eqVarFromZ z r) = eqMeanFromZ z r := by
    rw [closureMean_eq_self_iff_eqMean_eqVar hr hμ hs, hz_eq]
    exact ⟨rfl, rfl⟩
  have hvar : closureVar r v (eqMeanFromZ z r) (eqVarFromZ z r) = eqVarFromZ z r := by
    rw [closureVar_eq_self_iff hr hv hμ hs hmean, hz_eq]
    exact hroot
  exact (isFeasibleEquilibrium_iff r v (eqMeanFromZ z r) (eqVarFromZ z r)).mpr
    ⟨hμ, hs, hmean, hvar⟩

/-- Equivalence between positive fixed points of `closureMap r v` and positive roots of
`auxFunc · r v`: for `0 < r`, `1 < v`, `0 < μ`, and `0 < s`, `closureMap r v (μ, s) = (μ, s)` if
and only if there exists `z > 0` with `auxFunc z r v = 0`, `μ = eqMeanFromZ z r`, and
`s = eqVarFromZ z r`. -/
theorem feasible_equilibrium_iff_auxFunc {r v μ s : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hμ : 0 < μ) (hs : 0 < s) :
    closureMap r v (μ, s) = (μ, s) ↔
      ∃ z > 0, auxFunc z r v = 0 ∧ μ = eqMeanFromZ z r ∧ s = eqVarFromZ z r := by
  have hv_pos : 0 < v := zero_lt_one.trans hv
  constructor
  · intro hmap
    rw [closureMap_apply, Prod.mk.injEq] at hmap
    obtain ⟨hmean, hvar⟩ := hmap
    refine ⟨r * gammaScale μ s, mul_pos hr (gammaScale_pos hμ hs), ?_, ?_⟩
    · exact (closureVar_eq_self_iff hr hv_pos hμ hs hmean).mp hvar
    · exact (closureMean_eq_self_iff_eqMean_eqVar hr hμ hs).mp hmean
  · rintro ⟨z, hz, hroot, hμeq, hseq⟩
    have hlog : Real.log (1 + z) < r := by
      rw [← eqMeanFromZ_pos_iff hz hr, ← hμeq]
      exact hμ
    have hfeas := isFeasibleEquilibrium_of_auxFunc_eq_zero hr hv_pos hz hlog hroot
    rw [← hμeq, ← hseq] at hfeas
    exact ((isFeasibleEquilibrium_def r v μ s).mp hfeas).2.2

/-- Equivalence between `IsFeasibleEquilibrium r v μ s` and existence of a feasible positive root
`z` of `auxFunc · r v` reconstructing `(μ, s)`. -/
theorem isFeasibleEquilibrium_iff_exists_auxFunc {r v μ s : ℝ} (hr : 0 < r) (hv : 1 < v) :
    IsFeasibleEquilibrium r v μ s ↔
      ∃ z > 0, Real.log (1 + z) < r ∧ auxFunc z r v = 0 ∧
        μ = eqMeanFromZ z r ∧ s = eqVarFromZ z r := by
  constructor
  · intro hfeas
    rw [isFeasibleEquilibrium_def] at hfeas
    obtain ⟨hμ, hs, hmap⟩ := hfeas
    obtain ⟨z, hz, hroot, hμeq, hseq⟩ :=
      (feasible_equilibrium_iff_auxFunc hr hv hμ hs).mp hmap
    have hlog : Real.log (1 + z) < r := by
      rw [← eqMeanFromZ_pos_iff hz hr, ← hμeq]
      exact hμ
    exact ⟨z, hz, hlog, hroot, hμeq, hseq⟩
  · rintro ⟨z, hz, hlog, hroot, hμeq, hseq⟩
    rw [hμeq, hseq]
    exact isFeasibleEquilibrium_of_auxFunc_eq_zero hr (zero_lt_one.trans hv) hz hlog hroot

/-! ### Existence, uniqueness, and necessary and sufficient threshold condition -/

/-- If `0 < r`, `1 < v`, and `v < noiseThreshold r`, then `auxFunc · r v` has a positive root `z`
satisfying `Real.log (1 + z) < r`, and `(eqMeanFromZ z r, eqVarFromZ z r)` is a feasible
equilibrium of `closureMap r v`. -/
theorem exists_feasible_equilibrium_of_lt_noiseThreshold {r v : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hcond : v < noiseThreshold r) :
    ∃ z > 0, Real.log (1 + z) < r ∧ auxFunc z r v = 0 ∧
      IsFeasibleEquilibrium r v (eqMeanFromZ z r) (eqVarFromZ z r) := by
  obtain ⟨z, hz_pos, hz_lt, hroot⟩ := exists_auxFunc_eq_zero_lt_zMin hr hv hcond
  have hlog : Real.log (1 + z) < r := (log_one_add_lt_iff_lt_zMin (by linarith)).mpr hz_lt
  have hfeas :=
    isFeasibleEquilibrium_of_auxFunc_eq_zero hr (zero_lt_one.trans hv) hz_pos hlog hroot
  exact ⟨z, hz_pos, hlog, hroot, hfeas⟩

/-- For every `0 < r` and `1 < v`, `closureMap r v` possesses at most one feasible equilibrium. -/
theorem feasible_equilibrium_at_most_one {r v μ₁ s₁ μ₂ s₂ : ℝ} (hr : 0 < r) (hv : 1 < v)
    (h₁ : IsFeasibleEquilibrium r v μ₁ s₁) (h₂ : IsFeasibleEquilibrium r v μ₂ s₂) :
    (μ₁, s₁) = (μ₂, s₂) := by
  obtain ⟨z₁, hz₁_pos, _, hz₁_root, hμ₁, hs₁⟩ :=
    (isFeasibleEquilibrium_iff_exists_auxFunc hr hv).mp h₁
  obtain ⟨z₂, hz₂_pos, _, hz₂_root, hμ₂, hs₂⟩ :=
    (isFeasibleEquilibrium_iff_exists_auxFunc hr hv).mp h₂
  obtain ⟨_, _, huniq⟩ := existsUnique_auxFunc_eq_zero hr hv
  have hz_eq : z₁ = z₂ :=
    (huniq z₁ ⟨hz₁_pos, hz₁_root⟩).trans (huniq z₂ ⟨hz₂_pos, hz₂_root⟩).symm
  rw [hμ₁, hs₁, hμ₂, hs₂, hz_eq]

/-- For every `0 < r` and `1 < v`, `auxFunc · r v` has a unique positive root and `closureMap r v`
possesses at most one feasible equilibrium. -/
theorem auxFunc_eq_zero_unique {r v : ℝ} (hr : 0 < r) (hv : 1 < v) :
    (∃! z : ℝ, 0 < z ∧ auxFunc z r v = 0) ∧
      (∀ μ₁ s₁ μ₂ s₂ : ℝ,
        IsFeasibleEquilibrium r v μ₁ s₁ → IsFeasibleEquilibrium r v μ₂ s₂ →
          (μ₁, s₁) = (μ₂, s₂)) :=
  ⟨existsUnique_auxFunc_eq_zero hr hv,
    fun _ _ _ _ h₁ h₂ ↦ feasible_equilibrium_at_most_one hr hv h₁ h₂⟩

/-- Necessary and sufficient condition for existence of a feasible equilibrium: for `0 < r` and
`1 < v`, `closureMap r v` has a feasible equilibrium if and only if `v < noiseThreshold r`. -/
theorem exists_feasible_equilibrium_iff {r v : ℝ} (hr : 0 < r) (hv : 1 < v) :
    (∃ μ s : ℝ, IsFeasibleEquilibrium r v μ s) ↔ v < noiseThreshold r := by
  constructor
  · rintro ⟨μ, s, hfeas⟩
    by_contra hnot
    have hge : noiseThreshold r ≤ v := not_lt.mp hnot
    obtain ⟨z, hz_pos, hlog, hroot, _, _⟩ :=
      (isFeasibleEquilibrium_iff_exists_auxFunc hr hv).mp hfeas
    have hz_ge : zMin r ≤ z :=
      zMin_le_of_auxFunc_eq_zero_of_noiseThreshold_le hr hv hge hz_pos hroot
    have hz_lt : z < zMin r := (log_one_add_lt_iff_lt_zMin (by linarith)).mp hlog
    linarith
  · intro hcond
    obtain ⟨z, _, _, _, hfeas⟩ := exists_feasible_equilibrium_of_lt_noiseThreshold hr hv hcond
    exact ⟨eqMeanFromZ z r, eqVarFromZ z r, hfeas⟩

/-- Necessary and sufficient condition for existence of a unique feasible equilibrium: for `0 < r`
and `1 < v`, `closureMap r v` has a unique feasible equilibrium if and only if
`v < noiseThreshold r`. -/
theorem existsUnique_feasible_equilibrium_iff {r v : ℝ} (hr : 0 < r) (hv : 1 < v) :
    (∃! p : ℝ × ℝ, IsFeasibleEquilibrium r v p.1 p.2) ↔ v < noiseThreshold r := by
  constructor
  · rintro ⟨p, hp, _⟩
    exact (exists_feasible_equilibrium_iff hr hv).mp ⟨p.1, p.2, hp⟩
  · intro hcond
    obtain ⟨μ, s, hfeas⟩ := (exists_feasible_equilibrium_iff hr hv).mpr hcond
    refine ⟨(μ, s), hfeas, fun q hq ↦ ?_⟩
    exact feasible_equilibrium_at_most_one hr hv hq hfeas

/-- If `0 < r` and `4 ≤ v`, then `closureMap r v` has no feasible equilibrium. -/
theorem not_exists_feasible_equilibrium_of_four_le {r v : ℝ} (hr : 0 < r) (hv : 4 ≤ v) :
    ¬ ∃ μ s : ℝ, IsFeasibleEquilibrium r v μ s := by
  have hv1 : 1 < v := by linarith
  rw [exists_feasible_equilibrium_iff hr hv1]
  exact not_lt_noiseThreshold_of_four_le hr.le hv

end Papers.arxiv_2601_20523

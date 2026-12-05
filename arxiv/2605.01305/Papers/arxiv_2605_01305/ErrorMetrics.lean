module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Discrete Error Metrics and Empirical Convergence Rate

Formalization of the discrete maximum-norm error, discrete $\ell_2$ norm, relative discrete $L_2$
error, and empirical temporal convergence rate from Section 3 (`\label{sec5}`) of Himanshu Kumar
Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for
Nonlinear Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`,
<https://arxiv.org/abs/2605.01305>), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2605.01305».maxNormError` (`maxNormError_def`, `maxNormError_nonneg`,
  `le_maxNormError`, `maxNormError_le_iff`).
* `Papers.«arxiv-2605.01305».discreteL2Norm` (`discreteL2Norm_def`, `discreteL2Norm_nonneg`,
  `discreteL2Norm_eq_zero_iff`).
* `Papers.«arxiv-2605.01305».relL2Error` (`relL2Error_def`, `relL2Error_nonneg`,
  `relL2Error_eq_zero_iff`).
* `Papers.«arxiv-2605.01305».temporalConvergenceRate` (`temporalConvergenceRate_def`,
  `temporalConvergenceRate_power`, `temporalConvergenceRate_graded_optimal`).

## Source correspondence

* `arXiv_preprint.tex`, Section 3 (`\label{sec5}`,
  lines 1085–1093): discrete $L_\infty$, relative $L_2$, and empirical temporal convergence rate
  definitions.
-/

namespace Papers.arxiv_2605_01305

public section

open scoped BigOperators

section ErrorMetrics

/-- Discrete maximum-norm error $E_\infty(K) = \max_{1 \le k \le K} \max_{x \in S}
|u_{\mathrm{approx}}(k, x) - u_{\mathrm{exact}}(k, x)|$ (`arXiv:2605.01305`, Section 3). -/
noncomputable def maxNormError {ι : Type*} {K : ℕ} (hK : 1 ≤ K) (S : Finset ι)
    (hS : S.Nonempty) (uApprox uExact : ℕ → ι → ℝ) : ℝ :=
  (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) fun k ↦
    S.sup' hS fun x ↦ |uApprox k x - uExact k x|

/-- Definitional unfolding of `maxNormError`. -/
theorem maxNormError_def {ι : Type*} {K : ℕ} (hK : 1 ≤ K) (S : Finset ι)
    (hS : S.Nonempty) (uApprox uExact : ℕ → ι → ℝ) :
    maxNormError hK S hS uApprox uExact =
      (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) fun k ↦
        S.sup' hS fun x ↦ |uApprox k x - uExact k x| := by rfl

/-- Nonnegativity of `maxNormError`. -/
theorem maxNormError_nonneg {ι : Type*} {K : ℕ} (hK : 1 ≤ K) (S : Finset ι)
    (hS : S.Nonempty) (uApprox uExact : ℕ → ι → ℝ) :
    0 ≤ maxNormError hK S hS uApprox uExact := by
  have ⟨x, hx⟩ := hS
  have h1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have hx_le : |uApprox 1 x - uExact 1 x| ≤ S.sup' hS fun y ↦ |uApprox 1 y - uExact 1 y| :=
    Finset.le_sup' (fun y ↦ |uApprox 1 y - uExact 1 y|) hx
  exact (abs_nonneg _).trans (hx_le.trans (Finset.le_sup'
    (fun k ↦ S.sup' hS fun y ↦ |uApprox k y - uExact k y|) h1))

/-- Every pointwise residual $|u_{\mathrm{approx}}(k, x) - u_{\mathrm{exact}}(k, x)|$
($1 \le k \le K$, $x \in S$) is bounded above by `maxNormError`. -/
theorem le_maxNormError {ι : Type*} {K : ℕ} (hK : 1 ≤ K) (S : Finset ι) (hS : S.Nonempty)
    (uApprox uExact : ℕ → ι → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {x : ι} (hx : x ∈ S) :
    |uApprox k x - uExact k x| ≤ maxNormError hK S hS uApprox uExact :=
  (Finset.le_sup' (fun y ↦ |uApprox k y - uExact k y|) hx).trans
    (Finset.le_sup' (fun j ↦ S.sup' hS fun y ↦ |uApprox j y - uExact j y|)
      (Finset.mem_Icc.mpr ⟨hk1, hkK⟩))

/-- Equivalence characterizing `maxNormError ≤ M` as uniform pointwise error $\le M$. -/
theorem maxNormError_le_iff {ι : Type*} {K : ℕ} (hK : 1 ≤ K) (S : Finset ι) (hS : S.Nonempty)
    (uApprox uExact : ℕ → ι → ℝ) {M : ℝ} :
    maxNormError hK S hS uApprox uExact ≤ M ↔
      ∀ k, 1 ≤ k → k ≤ K → ∀ x ∈ S, |uApprox k x - uExact k x| ≤ M := by
  rw [maxNormError_def, Finset.sup'_le_iff]
  constructor
  · intro h k hk1 hkK x hx
    exact (Finset.sup'_le_iff hS _).mp (h k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)) x hx
  · intro h k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.sup'_le hS _ fun x hx ↦ h k hk'.1 hk'.2 x hx

/-- Discrete spatial $\ell_2$ norm $\|u\|_2 = \sqrt{\sum_{x \in S} u(x)^2}$ (`arXiv:2605.01305`,
Section 3). -/
noncomputable def discreteL2Norm {ι : Type*} (S : Finset ι) (u : ι → ℝ) : ℝ :=
  Real.sqrt (∑ x ∈ S, (u x) ^ 2)

/-- Definitional unfolding of `discreteL2Norm`. -/
theorem discreteL2Norm_def {ι : Type*} (S : Finset ι) (u : ι → ℝ) :
    discreteL2Norm S u = Real.sqrt (∑ x ∈ S, (u x) ^ 2) := by rfl

/-- Nonnegativity of `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {ι : Type*} (S : Finset ι) (u : ι → ℝ) :
    0 ≤ discreteL2Norm S u :=
  Real.sqrt_nonneg _

/-- `discreteL2Norm S u = 0` holds if and only if $u$ vanishes identically on $S$. -/
theorem discreteL2Norm_eq_zero_iff {ι : Type*} (S : Finset ι) (u : ι → ℝ) :
    discreteL2Norm S u = 0 ↔ ∀ x ∈ S, u x = 0 := by
  rw [discreteL2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact forall₂_congr fun _ _ ↦ sq_eq_zero_iff

/-- Relative discrete $L_2$ error $E_2 = \|\tilde{v} - v\|_2 / \|v\|_2$ (`arXiv:2605.01305`,
Section 3). -/
noncomputable def relL2Error {ι : Type*} (S : Finset ι) (uApprox uExact : ι → ℝ) : ℝ :=
  discreteL2Norm S (fun x ↦ uApprox x - uExact x) / discreteL2Norm S uExact

/-- Definitional unfolding of `relL2Error`. -/
theorem relL2Error_def {ι : Type*} (S : Finset ι) (uApprox uExact : ι → ℝ) :
    relL2Error S uApprox uExact =
      discreteL2Norm S (fun x ↦ uApprox x - uExact x) / discreteL2Norm S uExact := by rfl

/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg {ι : Type*} (S : Finset ι) (uApprox uExact : ι → ℝ) :
    0 ≤ relL2Error S uApprox uExact :=
  div_nonneg (discreteL2Norm_nonneg S _) (discreteL2Norm_nonneg S _)

/-- When $u_{\mathrm{exact}}$ does not vanish identically on $S$, `relL2Error` vanishes if and
only if $u_{\mathrm{approx}}$ agrees with $u_{\mathrm{exact}}$ on $S$. -/
theorem relL2Error_eq_zero_iff {ι : Type*} (S : Finset ι) (uApprox uExact : ι → ℝ)
    (hExact : ∃ x ∈ S, uExact x ≠ 0) :
    relL2Error S uApprox uExact = 0 ↔ ∀ x ∈ S, uApprox x = uExact x := by
  have hnorm_ne : discreteL2Norm S uExact ≠ 0 := by
    intro h0
    obtain ⟨x, hxS, hxne⟩ := hExact
    exact hxne ((discreteL2Norm_eq_zero_iff S uExact).mp h0 x hxS)
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left hnorm_ne, discreteL2Norm_eq_zero_iff]
  exact forall₂_congr fun _ _ ↦ sub_eq_zero

/-- Empirical temporal convergence rate $\mathrm{rate}_j = \log_2\bigl(E_j(K) / E_j(2K)\bigr)$
(`arXiv:2605.01305`, Section 3, Eq. `(1091)`). -/
noncomputable def temporalConvergenceRate (E : ℕ → ℝ) (K : ℕ) : ℝ :=
  Real.log (E K / E (2 * K)) / Real.log 2

/-- Definitional unfolding of `temporalConvergenceRate`. -/
theorem temporalConvergenceRate_def (E : ℕ → ℝ) (K : ℕ) :
    temporalConvergenceRate E K = Real.log (E K / E (2 * K)) / Real.log 2 := by rfl

/-- Exact order recovery: for any power-law error $E(K) = C (T / K)^p$ with $C, T > 0$,
`temporalConvergenceRate E K = p`. -/
theorem temporalConvergenceRate_power {C T p : ℝ} (hC : 0 < C) (hT : 0 < T)
    {E : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hEK : E K = C * (T / (K : ℝ)) ^ p)
    (hE2K : E (2 * K) = C * (T / ((2 * K : ℕ) : ℝ)) ^ p) :
    temporalConvergenceRate E K = p := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2K_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by push_cast; positivity
  have hTK_pos : 0 < T / (K : ℝ) := div_pos hT hK_pos
  have hT2K_pos : 0 < T / ((2 * K : ℕ) : ℝ) := div_pos hT h2K_pos
  have hdiv : E K / E (2 * K) = (2 : ℝ) ^ p := by
    rw [hEK, hE2K, mul_div_mul_left _ _ hC.ne', ← Real.div_rpow hTK_pos.le hT2K_pos.le]
    have hratio : (T / (K : ℝ)) / (T / ((2 * K : ℕ) : ℝ)) = 2 := by
      push_cast
      field_simp [hT.ne', hK_pos.ne']
    rw [hratio]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [temporalConvergenceRate_def, hdiv, Real.log_rpow zero_lt_two]
  field_simp [hlog2_ne]

/-- Optimal graded temporal convergence rate: under optimal grading $\gamma \ge 2 / \upsilon$,
an asymptotic error $E(K) = C (T / K)^{\min(\gamma\upsilon, 2)}$ yields exact rate $2$. -/
theorem temporalConvergenceRate_graded_optimal {C T γ υ : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hυ0 : 0 < υ) (hγ_opt : 2 / υ ≤ γ)
    {E : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hEK : E K = C * (T / (K : ℝ)) ^ min (γ * υ) 2)
    (hE2K : E (2 * K) = C * (T / ((2 * K : ℕ) : ℝ)) ^ min (γ * υ) 2) :
    temporalConvergenceRate E K = 2 := by
  have hmin : min (γ * υ) 2 = 2 := min_eq_right (by linarith [(div_le_iff₀ hυ0).mp hγ_opt])
  rw [hmin] at hEK hE2K
  exact temporalConvergenceRate_power hC hT hK hEK hE2K

end ErrorMetrics

end

end Papers.arxiv_2605_01305

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2608_13164.Eigenproblem
import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Eigenvalue Roots of the MCV Problem

This module formalizes the real-variable root analysis of Mátyás Szücs and Tamás Fülöp, *Exact
analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat conduction
with heat-transfer boundary condition* (`arXiv:2608.13164v1`, Section III item 2 and
Appendix A.2), verified under standard Lean axioms:

* Real-axis root function `realRootFn`, compatibility with `omegaTranscendental` on `ℝ \ {0}`,
  evenness, `C^∞` regularity, and explicit derivative formulas.
* Sign-change localization of local extrema (`exists_deriv_eq_zero_of_sign_change`) and real
  eigenvalue roots (`exists_realRoot_of_sign_change`) corresponding to the bisection procedure in
  Appendix A.2.
* Fixed-parameter absolute bound on real roots (`realRoot_abs_le`) for `Bi > 0` and `|ε| < 1`.
* Unbounded proliferation of positive real roots near the Fourier limit `\hat{τ} → 0⁺`
  (`exists_many_realRoots_near_fourier`).

## Main declarations

* `Papers.arxiv_2608_13164.realRootFn`, `realRootFn_def`, `realRootFn_apply`
* `Papers.arxiv_2608_13164.omegaTranscendental_ofReal`, `realRootFn_even`, `realRootFn_zero`
* `Papers.arxiv_2608_13164.exists_deriv_eq_zero_of_sign_change`, `exists_realRoot_of_sign_change`
* `Papers.arxiv_2608_13164.realRoot_abs_le`, `exists_many_realRoots_near_fourier`

## Source correspondence

* `mcv-dual.tex`, Section III (`sec:eigenvalues`), eqs. `ftp:omega`–`eq:tr-eq-ome-param` and
  item 2 (lines 1640–1711)
* `mcv-dual.tex`, Appendix A.2 (`Real eigenvalues`, lines 1833–1846)

## Formalization Notes

None in the real-root properties formalized in this module.
-/

public section

namespace Papers.arxiv_2608_13164

open Set

/-! ### Appendix A.2: Real eigenvalues -/

/-- Real-variable transcendental root function
`f(ω) = (1 - ε \cos ω) - \mathrm{Bi} (1 + ε) \mathrm{sinc}\,ω` (`mcv-dual.tex`, eq. `ftp:omega`
and Appendix A.2). -/
@[nolint defsWithUnderscore]
noncomputable def realRootFn (Bi ε ω : ℝ) : ℝ :=
  (1 - ε * Real.cos ω) - Bi * (1 + ε) * Real.sinc ω

/-- Unapplied function definition of `realRootFn`. -/
theorem realRootFn_def (Bi ε : ℝ) :
    realRootFn Bi ε = fun ω ↦ (1 - ε * Real.cos ω) - Bi * (1 + ε) * Real.sinc ω := by
  rfl

/-- Evaluation formula for `realRootFn`. -/
@[simp]
theorem realRootFn_apply (Bi ε ω : ℝ) :
    realRootFn Bi ε ω = (1 - ε * Real.cos ω) - Bi * (1 + ε) * Real.sinc ω := by
  rfl

/-- Restriction of `omegaTranscendental Bi ε` to nonzero real arguments coincides with
`realRootFn Bi ε`. -/
theorem omegaTranscendental_ofReal (Bi ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    omegaTranscendental Bi ε (ω : ℂ) = ((realRootFn Bi ε ω : ℝ) : ℂ) := by
  rw [omegaTranscendental_apply, realRootFn_apply, Real.sinc_of_ne_zero hω]
  push_cast
  simp

/-- Even symmetry `realRootFn Bi ε (-ω) = realRootFn Bi ε ω`. -/
theorem realRootFn_even (Bi ε ω : ℝ) : realRootFn Bi ε (-ω) = realRootFn Bi ε ω := by
  simp [realRootFn_apply, Real.cos_neg, Real.sinc_neg]

/-- Value of `realRootFn` at the origin `ω = 0`. -/
theorem realRootFn_zero (Bi ε : ℝ) : realRootFn Bi ε 0 = 1 - Bi - ε * (1 + Bi) := by
  simp [realRootFn_apply]
  ring

/-- `realRootFn Bi ε` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_realRootFn (Bi ε : ℝ) : ContDiff ℝ ⊤ (realRootFn Bi ε) := by
  rw [realRootFn_def]
  exact (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).sub
    (contDiff_const.mul PaperLib.Real.contDiff_sinc)

/-- `realRootFn Bi ε` is everywhere differentiable on `ℝ`. -/
theorem differentiable_realRootFn (Bi ε : ℝ) : Differentiable ℝ (realRootFn Bi ε) :=
  (contDiff_realRootFn Bi ε).differentiable (by simp)

/-- `realRootFn Bi ε` is continuous on `ℝ`. -/
theorem continuous_realRootFn (Bi ε : ℝ) : Continuous (realRootFn Bi ε) :=
  (differentiable_realRootFn Bi ε).continuous

/-- Derivative `deriv (realRootFn Bi ε)` is continuous on `ℝ`. -/
theorem continuous_deriv_realRootFn (Bi ε : ℝ) : Continuous (deriv (realRootFn Bi ε)) :=
  (contDiff_realRootFn Bi ε).continuous_deriv (by simp)

/-- Exact derivative of `realRootFn Bi ε` at any nonzero real argument `ω`. -/
theorem hasDerivAt_realRootFn_of_ne_zero (Bi ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    HasDerivAt (realRootFn Bi ε)
      (ε * Real.sin ω - Bi * (1 + ε) * ((ω * Real.cos ω - Real.sin ω) / ω ^ 2)) ω := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - ε * Real.cos y) (ε * Real.sin ω) ω :=
    (((Real.hasDerivAt_cos ω).const_mul ε).const_sub 1).congr_deriv (by ring)
  have hd_sinc : HasDerivAt (fun y : ℝ ↦ Real.sin y / y)
      ((ω * Real.cos ω - Real.sin ω) / ω ^ 2) ω :=
    ((Real.hasDerivAt_sin ω).div (hasDerivAt_id ω) hω).congr_deriv (by simp [mul_comm])
  have hd := hd1.fun_sub (hd_sinc.const_mul (Bi * (1 + ε)))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hω] with y hy
  simp only [realRootFn_apply, Real.sinc_of_ne_zero hy]

/-- Formula for `deriv (realRootFn Bi ε) ω` at any nonzero `ω`. -/
theorem deriv_realRootFn_of_ne_zero (Bi ε : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    deriv (realRootFn Bi ε) ω =
      ε * Real.sin ω - Bi * (1 + ε) * ((ω * Real.cos ω - Real.sin ω) / ω ^ 2) :=
  (hasDerivAt_realRootFn_of_ne_zero Bi ε hω).deriv

/-- Derivative of `realRootFn Bi ε` vanishes at `ω = 0`. -/
theorem deriv_realRootFn_zero (Bi ε : ℝ) : deriv (realRootFn Bi ε) 0 = 0 := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - ε * Real.cos y) 0 0 := by
    simpa using ((Real.hasDerivAt_cos 0).const_mul ε).const_sub 1
  have hd_sinc : HasDerivAt Real.sinc 0 0 := by
    have hdiff := (PaperLib.Real.contDiff_sinc.differentiable (by simp) 0).hasDerivAt
    simpa [PaperLib.Real.deriv_sinc_zero] using hdiff
  have hd := hd1.fun_sub (hd_sinc.const_mul (Bi * (1 + ε)))
  simpa [realRootFn_def] using hd.deriv

/-- A sign change of `deriv (realRootFn Bi ε)` on `[a, b]` locates a local extremum
`ω_loc ∈ (a, b)` where `deriv (realRootFn Bi ε) ω_loc = 0` (`mcv-dual.tex`, Appendix A.2). -/
theorem exists_deriv_eq_zero_of_sign_change (Bi ε : ℝ) {a b : ℝ} (hab : a < b)
    (hsign : deriv (realRootFn Bi ε) a * deriv (realRootFn Bi ε) b < 0) :
    ∃ ω_loc ∈ Ioo a b, deriv (realRootFn Bi ε) ω_loc = 0 := by
  rcases mul_neg_iff.mp hsign with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
  · exact intermediate_value_Ioo' hab.le (continuous_deriv_realRootFn Bi ε).continuousOn
      ⟨hb_neg, ha_pos⟩
  · exact intermediate_value_Ioo hab.le (continuous_deriv_realRootFn Bi ε).continuousOn
      ⟨ha_neg, hb_pos⟩

/-- A sign change of `realRootFn Bi ε` on `[ω₁, ω₂]` locates a real root `ω ∈ (ω₁, ω₂)`
(`mcv-dual.tex`, Appendix A.2). -/
theorem exists_realRoot_of_sign_change (Bi ε : ℝ) {ω₁ ω₂ : ℝ} (hω : ω₁ < ω₂)
    (hsign : realRootFn Bi ε ω₁ * realRootFn Bi ε ω₂ < 0) :
    ∃ ω ∈ Ioo ω₁ ω₂, realRootFn Bi ε ω = 0 := by
  rcases mul_neg_iff.mp hsign with ⟨h1_pos, h2_neg⟩ | ⟨h1_neg, h2_pos⟩
  · exact intermediate_value_Ioo' hω.le (continuous_realRootFn Bi ε).continuousOn ⟨h2_neg, h1_pos⟩
  · exact intermediate_value_Ioo hω.le (continuous_realRootFn Bi ε).continuousOn ⟨h1_neg, h2_pos⟩

/-- Fixed-parameter upper bound on all real roots of `realRootFn Bi ε` when `Bi > 0` and
`|ε| < 1`. -/
theorem realRoot_abs_le {Bi ε ω : ℝ} (hBi : 0 < Bi) (hε : |ε| < 1)
    (hroot : realRootFn Bi ε ω = 0) : |ω| ≤ Bi * (1 + ε) / (1 - |ε|) := by
  have h1ε : 0 < 1 - |ε| := sub_pos.mpr hε
  have h1pe : 0 < 1 + ε := by linarith [(abs_lt.mp hε).1]
  by_cases hω : ω = 0
  · subst hω; simp only [abs_zero]; positivity
  · have heq : 1 - ε * Real.cos ω = Bi * (1 + ε) * (Real.sin ω / ω) := by
      have h0 := hroot
      rw [realRootFn_apply, Real.sinc_of_ne_zero hω] at h0
      linarith
    have hlow : 1 - |ε| ≤ 1 - ε * Real.cos ω := by
      have hle : ε * Real.cos ω ≤ |ε| := (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_cos_le_one ω)
      linarith
    have hdiv : Real.sin ω / ω ≤ 1 / |ω| := by
      calc Real.sin ω / ω ≤ |Real.sin ω / ω| := le_abs_self _
        _ = |Real.sin ω| / |ω| := abs_div _ _
        _ ≤ 1 / |ω| := div_le_div_of_nonneg_right (Real.abs_sin_le_one ω) (abs_nonneg ω)
    have hupp : 1 - |ε| ≤ Bi * (1 + ε) / |ω| := by
      calc 1 - |ε| ≤ 1 - ε * Real.cos ω := hlow
        _ = Bi * (1 + ε) * (Real.sin ω / ω) := heq
        _ ≤ Bi * (1 + ε) * (1 / |ω|) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = Bi * (1 + ε) / |ω| := by ring
    exact (le_div_iff₀ h1ε).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ (abs_pos.mpr hω)).mp hupp)

/-- Unbounded proliferation of positive real roots in the near-Fourier limit `\hat{τ} → 0⁺`:
for any `Bi > 0` and `N : ℕ`, there exists `\hat{τ} > 0` such that
`realRootFn Bi (epsParam \hat{τ} Bi)` has at least `N` distinct positive roots
(`mcv-dual.tex`, Section III, item 2). -/
theorem exists_many_realRoots_near_fourier {Bi : ℝ} (hBi : 0 < Bi) (N : ℕ) :
    ∃ τHat : ℝ, 0 < τHat ∧ ∃ S : Finset ℝ,
      S.card = N ∧ ∀ ω ∈ S, 0 < ω ∧ realRootFn Bi (epsParam τHat Bi) ω = 0 := by
  let δ : ℝ := min (Real.pi / 4) (Bi / ((2 * (N : ℝ) + 1) * Real.pi ^ 2))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hBi (mul_pos hNpos (sq_pos_of_pos hpi)))
  have hδ_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le : δ ≤ Bi / ((2 * (N : ℝ) + 1) * Real.pi ^ 2) := min_le_right _ _
  have hδ_pi2 : δ ≤ Real.pi / 2 := hδ_pi4.trans (by linarith)
  have hsin_low : 2 / Real.pi * δ ≤ Real.sin δ := Real.mul_le_sin hδ_pos.le hδ_pi2
  have hsin_pos : 0 < Real.sin δ := lt_of_lt_of_le (by positivity) hsin_low
  have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
  let M : ℝ := Bi * Real.sin δ / ((2 * (N : ℝ) + 1) * Real.pi)
  have hM_pos : 0 < M := div_pos (mul_pos hBi hsin_pos) (mul_pos hNpos hpi)
  have h1cos : 1 - Real.cos δ ≤ M / 4 := by
    have hcos_id : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (δ / 2)]
    have hsin_half : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := δ / 2))
    have hsq : 1 - Real.cos δ ≤ δ ^ 2 / 2 := by linarith
    have h1 : δ ^ 2 / 2 ≤ (Bi / ((2 * (N : ℝ) + 1) * Real.pi ^ 2)) * δ / 2 := by
      have hsq' : δ * δ ≤ (Bi / ((2 * (N : ℝ) + 1) * Real.pi ^ 2)) * δ :=
        mul_le_mul_of_nonneg_right hδ_le hδ_pos.le
      linarith [show δ ^ 2 = δ * δ by ring]
    have h2 : (Bi / ((2 * (N : ℝ) + 1) * Real.pi ^ 2)) * δ / 2 =
        Bi * (2 / Real.pi * δ) / ((2 * (N : ℝ) + 1) * Real.pi) / 4 := by
      field_simp; ring
    have h3 : Bi * (2 / Real.pi * δ) / ((2 * (N : ℝ) + 1) * Real.pi) / 4 ≤ M / 4 := by
      dsimp [M]; gcongr
    linarith
  let τHat : ℝ := min (1 / (2 * Bi ^ 2)) (M / (8 * Bi ^ 2))
  have hτ_pos : 0 < τHat :=
    lt_min (one_div_pos.mpr (by positivity)) (div_pos hM_pos (by positivity))
  let ε : ℝ := epsParam τHat Bi
  have hτBi_le : τHat * Bi ^ 2 ≤ 1 / 2 := by
    have h := min_le_left (1 / (2 * Bi ^ 2)) (M / (8 * Bi ^ 2))
    calc τHat * Bi ^ 2 ≤ (1 / (2 * Bi ^ 2)) * Bi ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = 1 / 2 := by field_simp
  have hτBi_M : τHat * Bi ^ 2 ≤ M / 8 := by
    have h := min_le_right (1 / (2 * Bi ^ 2)) (M / (8 * Bi ^ 2))
    calc τHat * Bi ^ 2 ≤ (M / (8 * Bi ^ 2)) * Bi ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = M / 8 := by field_simp
  have hden_gt : 1 < 1 + τHat * Bi ^ 2 := by linarith [mul_pos hτ_pos (sq_pos_of_pos hBi)]
  have hε_pos : 0 < ε := by
    dsimp [ε]; rw [epsParam_apply]; exact div_pos (by linarith) (by linarith)
  have hε_lt : ε < 1 := (epsParam_bounds hτ_pos hBi).2
  have h1mε : 1 - ε ≤ M / 4 := by
    have hid : 1 - ε = 2 * (τHat * Bi ^ 2) / (1 + τHat * Bi ^ 2) := by
      dsimp [ε]; rw [epsParam_apply]; field_simp; ring
    rw [hid]
    calc 2 * (τHat * Bi ^ 2) / (1 + τHat * Bi ^ 2) ≤ 2 * (τHat * Bi ^ 2) :=
          div_le_self (by positivity) hden_gt.le
      _ ≤ 2 * (M / 8) := by linarith
      _ = M / 4 := by ring
  have h_ex : ∀ k : Fin N, ∃ ω ∈ Ioo (2 * ((k.1 + 1 : ℕ) : ℝ) * Real.pi)
      (2 * ((k.1 + 1 : ℕ) : ℝ) * Real.pi + δ), realRootFn Bi ε ω = 0 := by
    intro k
    let a : ℝ := 2 * ((k.1 + 1 : ℕ) : ℝ) * Real.pi
    let b : ℝ := a + δ
    have ha_pos : realRootFn Bi ε a = 1 - ε := by
      have ha_nat : a = ((2 * (k.1 + 1) : ℕ) : ℝ) * Real.pi := by dsimp [a]; push_cast; ring
      have hcos_a : Real.cos a = 1 := by
        rw [ha_nat, Real.cos_nat_mul_pi, pow_mul]
        norm_num
      have hsin_a : Real.sin a = 0 := by
        rw [ha_nat, Real.sin_nat_mul_pi]
      have ha_ne : a ≠ 0 := by positivity
      rw [realRootFn_apply, Real.sinc_of_ne_zero ha_ne, hcos_a, hsin_a, zero_div, mul_zero,
        sub_zero, mul_one]
    have hb_le : b ≤ (2 * (N : ℝ) + 1) * Real.pi := by
      have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.2
      dsimp [b, a]; nlinarith
    have hb_neg : realRootFn Bi ε b ≤ -(M / 2) := by
      have hcos_b : Real.cos b = Real.cos δ := by
        have h := Real.cos_add_int_mul_two_pi δ (k.1 + 1 : ℤ)
        push_cast at h
        simpa [b, a, add_comm, mul_comm, mul_left_comm, mul_assoc] using h
      have hsin_b : Real.sin b = Real.sin δ := by
        have h := Real.sin_add_int_mul_two_pi δ (k.1 + 1 : ℤ)
        push_cast at h
        simpa [b, a, add_comm, mul_comm, mul_left_comm, mul_assoc] using h
      have hb_ne : b ≠ 0 := by positivity
      have h1 : 1 - ε * Real.cos δ ≤ M / 2 := by
        have h2 : (1 - ε) * Real.cos δ ≤ M / 4 :=
          (mul_le_of_le_one_right (by linarith) hcos_le).trans h1mε
        linarith
      have h2 : M ≤ Bi * (1 + ε) * (Real.sin δ / b) := by
        have hdiv : 1 / ((2 * (N : ℝ) + 1) * Real.pi) ≤ 1 / b :=
          one_div_le_one_div_of_le (by positivity) hb_le
        calc M = Bi * 1 * Real.sin δ * (1 / ((2 * (N : ℝ) + 1) * Real.pi)) := by
              dsimp [M]; ring
          _ ≤ Bi * (1 + ε) * Real.sin δ * (1 / b) := by
              gcongr; linarith
          _ = Bi * (1 + ε) * (Real.sin δ / b) := by ring
      rw [realRootFn_apply, Real.sinc_of_ne_zero hb_ne, hcos_b, hsin_b]
      linarith
    have hsign : realRootFn Bi ε a * realRootFn Bi ε b < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    exact exists_realRoot_of_sign_change Bi ε (show a < b by change a < a + δ; linarith) hsign
  choose r hr_mem hr_zero using h_ex
  have hr_lt : ∀ {i j : Fin N}, i < j → r i < r j := fun {i j} hij_lt ↦ by
    have h1 := (hr_mem i).2
    have h2 := (hr_mem j).1
    have hij_nat : (i.1 + 1 : ℕ) + 1 ≤ j.1 + 1 := Nat.succ_le_of_lt (Nat.succ_lt_succ hij_lt)
    have hij_real : ((i.1 + 1 : ℕ) : ℝ) + 1 ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hij_nat
    have hgap : 2 * ((i.1 + 1 : ℕ) : ℝ) * Real.pi + δ < 2 * ((j.1 + 1 : ℕ) : ℝ) * Real.pi := by
      nlinarith
    linarith
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hr_lt h).ne
    · rfl
    · exact absurd hij.symm (hr_lt h).ne
  refine ⟨τHat, hτ_pos, Finset.image r Finset.univ, by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin], fun ω hω ↦ ?_⟩
  rcases Finset.mem_image.mp hω with ⟨k, -, rfl⟩
  exact ⟨lt_trans (by positivity) (hr_mem k).1, hr_zero k⟩

end Papers.arxiv_2608_13164

end

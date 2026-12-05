module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.WholeLineReduction

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lagrangian Characteristics, Same-Data Sign Comparison, and Inviscid Blowup

Formalizes the inviscid Lagrangian analysis of Rishad Shahmurov, *"Vorticity-Response Blowup in
Axisymmetric Models"* (`arXiv:2604.09949`):

1. Forward integration along characteristics for the inviscid (`\nu = 0`) complex Riccati model
   (`\sigma = c^2`) and real two-channel model (`\sigma = -c^2`), yielding exact solution and
   Jacobian formulas.
2. Constructive Lagrangian synthesis: given smooth compactly supported initial data on an open
   time interval containing `0` where the denominators stay nonzero (or positive in the real
   two-channel case), the Jacobian integral produces a smooth family of global diffeomorphisms
   and `C^\infty` solutions of the Riccati, velocity-gradient, and 1D Hou--Li models.
3. Same-data sign comparison: for identical smooth nonnegative compactly supported swirling data
   `q_0 = c f`, `u_0 = f`, the standard sign `\sigma = c^2` is globally classical for all finite
   times while the reversed sign `\sigma = -c^2` blows up at `T_* = (2 c \|f\|_\infty)^{-1}`.
4. Exact inviscid blowup time `T_* = (\max\{\|a_{+,0}\|_\infty, \|a_{-,0}\|_\infty\})^{-1}` and
   amplitude divergence for nonnegative smooth compactly supported two-channel data.

## Main declarations

* `Papers.arxiv_2604_09949.IsCharacteristicFlow`: characteristic ODE flow predicate
  `\partial_t X(t, \xi) = V(t, X(t, \xi))` with `X(0, \xi) = \xi`.
* `Papers.arxiv_2604_09949.lagrangian_pos_riccati`,
  `Papers.arxiv_2604_09949.lagrangian_neg_channels_values`,
  `Papers.arxiv_2604_09949.lagrangian_neg_channels`: forward characteristic formulas for the
  inviscid complex Riccati and real two-channel systems.
* `Papers.arxiv_2604_09949.exists_inviscid_complexRiccati_of_lagrangian`,
  `Papers.arxiv_2604_09949.exists_inviscid_pos_houLi_of_lagrangian`,
  `Papers.arxiv_2604_09949.exists_inviscid_twoChannel_of_lagrangian`,
  `Papers.arxiv_2604_09949.exists_inviscid_neg_houLi_of_lagrangian`: constructive Lagrangian
  existence of `C^\infty` inviscid solutions and recovery of `(u, q, V)` and `(u, \psi, \omega)`.
* `Papers.arxiv_2604_09949.sameData_pos_denom_norm_sq`,
  `Papers.arxiv_2604_09949.sameData_pos_global`,
  `Papers.arxiv_2604_09949.sameData_neg_blowup`: same-data global regularity versus exact
  finite-time blowup under sign reversal.
* `Papers.arxiv_2604_09949.inviscid_cone_blowup`: exact inviscid blowup time and amplitude
  divergence for nonnegative compactly supported two-channel data.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* `thm:lagrangian` (`(eq:lag-pos)`, `(eq:lag-neg)`, `(eq:jac-neg)`) -- `IsCharacteristicFlow`,
  `lagrangian_pos_riccati`, `lagrangian_neg_channels`,
  `exists_inviscid_complexRiccati_of_lagrangian`, `exists_inviscid_twoChannel_of_lagrangian`.
* `cor:samedata` (`(eq:samedata)--(eq:samedataT)`) -- `sameData_pos_denom_norm_sq`,
  `sameData_pos_global`, `sameData_neg_blowup`.
* `thm:main` (inviscid case `\nu = 0`, `(eq:amplitude-blowup)`, `(eq:exactT)`) --
  `inviscid_cone_blowup`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Interval

section CharacteristicFlow

/-- Characteristic flow `X(t, \xi)` solving `\partial_t X(t, \xi) = V(t, X(t, \xi))` for `t \in T`
with initial condition `X(0, \xi) = \xi`, using time-first coordinates `X t \xi`. -/
def IsCharacteristicFlow (V : ℝ → ℝ → ℝ) (T : Set ℝ) (X : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ ξ, HasDerivAt (fun s ↦ X s ξ) (V t (X t ξ)) t) ∧ ∀ ξ, X 0 ξ = ξ

/-- Characterization of `IsCharacteristicFlow`. -/
@[simp] theorem isCharacteristicFlow_iff (V : ℝ → ℝ → ℝ) (T : Set ℝ) (X : ℝ → ℝ → ℝ) :
    IsCharacteristicFlow V T X ↔
      (∀ t ∈ T, ∀ ξ, HasDerivAt (fun s ↦ X s ξ) (V t (X t ξ)) t) ∧ ∀ ξ, X 0 ξ = ξ := by rfl

private lemma hasDerivAt_along_characteristic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} {V X : ℝ → ℝ → ℝ} {t ξ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, X t ξ))
    (hX : HasDerivAt (fun s ↦ X s ξ) (V t (X t ξ)) t) :
    HasDerivAt (fun s ↦ f s (X s ξ))
      (timeDeriv f t (X t ξ) + V t (X t ξ) • spaceDeriv f t (X t ξ)) t := by
  have hpair : HasDerivAt (fun s ↦ (s, X s ξ)) (1, V t (X t ξ)) t := by
    simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk hX.hasFDerivAt).hasDerivAt
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hpair
  have hvec : ((1 : ℝ), V t (X t ξ)) = ((1 : ℝ), (0 : ℝ)) + V t (X t ξ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hft : fderiv ℝ (Function.uncurry f) (t, X t ξ) (1, 0) = timeDeriv f t (X t ξ) := by
    have h1 := (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (X t ξ))).hasDerivAt
    simpa [Function.comp_def, timeDeriv_def] using h1.deriv.symm
  have hfx : fderiv ℝ (Function.uncurry f) (t, X t ξ) (0, 1) = spaceDeriv f t (X t ξ) := by
    have h2 := (hf.hasFDerivAt.comp (X t ξ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (X t ξ))).hasDerivAt
    simpa [Function.comp_def, spaceDeriv_def] using h2.deriv.symm
  change HasDerivAt (Function.uncurry f ∘ fun s ↦ (s, X s ξ)) _ t
  convert hcomp using 1
  rw [hvec, map_add, map_smul, hft, hfx]

private lemma eq_of_hasDerivAt_zero_Icc {h : ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, HasDerivAt h 0 s) : h t = h 0 := by
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
    (f := fun s ↦ h s - h 0) (f' := fun _ ↦ 0)
    (fun s hs ↦ ((hh s hs).sub_const (h 0)).continuousAt.continuousWithinAt)
    (fun s hs ↦ ((hh s (Ico_subset_Icc_self hs)).sub_const (h 0)).hasDerivWithinAt)
    (sub_self (h 0)) (fun _ _ ↦ by simp) t ⟨ht0, le_rfl⟩
  exact sub_eq_zero.mp hzero

private lemma riccati_complex_ode_eq {y : ℝ → ℂ} {t : ℝ}
    (hy : ∀ s ∈ Icc 0 t, HasDerivAt y (y s ^ 2) s) :
    ∀ s ∈ Icc 0 t,
      (1 - (s : ℂ) * y 0) * y s = y 0 ∧
      1 - (s : ℂ) * y 0 ≠ 0 ∧
      y s = y 0 / (1 - (s : ℂ) * y 0) := by
  let g : ℝ → ℂ := fun s ↦ (1 - (s : ℂ) * y 0) * y s - y 0
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun s hs ↦ (hy s hs).continuousAt.continuousWithinAt)
  have hg_deriv : ∀ s ∈ Icc 0 t, HasDerivAt g (y s * g s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * y 0) (-y 0) s := by
      simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub
        (((hasDerivAt_id s).ofReal_comp).mul_const (y 0))
    convert (hlin.fun_mul (hy s hs)).sub_const (y 0) using 1
    dsimp only [g]; ring
  have hg_zero : ∀ s ∈ Icc 0 t, g s = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [g])
      (fun s hs ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  intro s hs
  have heq : (1 - (s : ℂ) * y 0) * y s = y 0 := sub_eq_zero.mp (hg_zero s hs)
  have hne : 1 - (s : ℂ) * y 0 ≠ 0 := by
    intro h0
    have hy0 : y 0 = 0 := by simpa [h0] using heq.symm
    simp [hy0] at h0
  exact ⟨heq, hne, eq_div_iff hne |>.mpr (by rw [mul_comm]; exact heq)⟩

private lemma riccati_real_ode_eq {y : ℝ → ℝ} {t : ℝ}
    (hy : ∀ s ∈ Icc 0 t, HasDerivAt y (y s ^ 2) s) :
    ∀ s ∈ Icc 0 t,
      (1 - s * y 0) * y s = y 0 ∧ 1 - s * y 0 ≠ 0 ∧ y s = y 0 / (1 - s * y 0) := by
  have hyC : ∀ s ∈ Icc 0 t, HasDerivAt (fun r ↦ (y r : ℂ)) ((y s : ℂ) ^ 2) s := fun s hs ↦ by
    simpa [Complex.ofReal_pow] using (hy s hs).ofReal_comp
  intro s hs
  obtain ⟨heqC, hneC, -⟩ := riccati_complex_ode_eq hyC s hs
  have heq : (1 - s * y 0) * y s = y 0 := by exact_mod_cast heqC
  have hne : 1 - s * y 0 ≠ 0 := fun h0 ↦ hneC (by exact_mod_cast h0)
  exact ⟨heq, hne, eq_div_iff hne |>.mpr (by rw [mul_comm]; exact heq)⟩

private lemma hasDerivAt_spaceDeriv_flow {V X : ℝ → ℝ → ℝ} {T : Set ℝ} {t ξ : ℝ}
    (hflow : IsCharacteristicFlow V T X) (ht : t ∈ T)
    (hX : ContDiffAt ℝ 2 (Function.uncurry X) (t, ξ))
    (hV : DifferentiableAt ℝ (V t) (X t ξ)) :
    HasDerivAt (fun s ↦ spaceDeriv X s ξ) (spaceDeriv V t (X t ξ) * spaceDeriv X t ξ) t := by
  have hF_fderiv : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry X)) (t, ξ) :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hts_diff : DifferentiableAt ℝ (fun s ↦ spaceDeriv X s ξ) t := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, ξ)
      hF_fderiv.hasFDerivAt).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t ξ)
    refine (h1.hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hX.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with s hs
    have hsp := ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp ξ
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s ξ)).hasDerivAt
    simpa [Function.comp_def, spaceDeriv_def] using hsp.deriv
  have hX_sp : DifferentiableAt ℝ (X t) ξ :=
    (hX.differentiableAt (by norm_num)).comp ξ
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t ξ).differentiableAt
  have htime_eq : timeDeriv X t = fun η ↦ V t (X t η) := funext fun η ↦ by
    rw [timeDeriv_def]; exact (hflow.1 t ht η).deriv
  have hcomp : spaceDeriv (timeDeriv X) t ξ = spaceDeriv V t (X t ξ) * spaceDeriv X t ξ := by
    rw [spaceDeriv_def, htime_eq]
    simpa [Function.comp_def, spaceDeriv_def] using (hV.hasDerivAt.comp ξ hX_sp.hasDerivAt).deriv
  have hderiv := hts_diff.hasDerivAt
  rw [← timeDeriv_def, timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv hX, hcomp] at hderiv
  exact hderiv

private lemma hasDerivAt_real_channel_along {a V X : ℝ → ℝ → ℝ} {T : Set ℝ} {t ξ : ℝ}
    (hflow : IsCharacteristicFlow V T X) (hsub : Icc 0 t ⊆ T)
    (hpde : ∀ s ∈ T, ∀ x, timeDeriv a s x + V s x * spaceDeriv a s x = a s x ^ 2)
    (ha : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry a) (s, X s ξ)) :
    ∀ s ∈ Icc 0 t, HasDerivAt (fun r ↦ a r (X r ξ)) (a s (X s ξ) ^ 2) s := fun s hs ↦ by
  have hch := hasDerivAt_along_characteristic (ha s hs) (hflow.1 s (hsub hs) ξ)
  convert hch using 1
  rw [smul_eq_mul, hpde s (hsub hs) (X s ξ)]

/-- **Forward Lagrangian integration for the inviscid complex Riccati model (`\sigma = c^2`)**:
Along any characteristic flow `X` of an inviscid solution `(Z, V)`, the complex variable satisfies
`(1 - t Z(0, \xi)) Z(t, X(t, \xi)) = Z(0, \xi)` with nonzero denominator `1 - t Z(0, \xi) \ne 0`,
explicit formula `Z(t, X(t, \xi)) = Z(0, \xi) / (1 - t Z(0, \xi))`, and Jacobian
`\partial_\xi X(t, \xi) = |1 - t Z(0, \xi)|^{-2}`. -/
theorem lagrangian_pos_riccati {T : Set ℝ} {Z : ℝ → ℝ → ℂ} {V X : ℝ → ℝ → ℝ}
    (hsol : IsComplexRiccatiModel 0 T Z V) (hflow : IsCharacteristicFlow V T X)
    {t : ℝ} (ht0 : 0 ≤ t) (hsub : Icc 0 t ⊆ T) (ξ : ℝ)
    (hZ : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry Z) (s, X s ξ))
    (hX : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 2 (Function.uncurry X) (s, ξ))
    (hV : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (V s) (X s ξ)) :
    (1 - (t : ℂ) * Z 0 ξ) * Z t (X t ξ) = Z 0 ξ ∧
      1 - (t : ℂ) * Z 0 ξ ≠ 0 ∧
      Z t (X t ξ) = Z 0 ξ / (1 - (t : ℂ) * Z 0 ξ) ∧
      deriv (X t) ξ = (‖1 - (t : ℂ) * Z 0 ξ‖ ^ 2)⁻¹ := by
  have hsol' := (isComplexRiccatiModel_iff 0 T Z V).mp hsol
  have hy : ∀ s ∈ Icc 0 t, HasDerivAt (fun r ↦ Z r (X r ξ)) (Z s (X s ξ) ^ 2) s := fun s hs ↦ by
    have hch := hasDerivAt_along_characteristic (hZ s hs) (hflow.1 s (hsub hs) ξ)
    have hpde := (hsol'.1 s (hsub hs) (X s ξ)).1
    convert hch using 1
    rw [Complex.real_smul, hpde]
    simp
  have hric := riccati_complex_ode_eq hy
  have hZ0 : Z 0 (X 0 ξ) = Z 0 ξ := by rw [hflow.2 ξ]
  obtain ⟨heq, hne, hdiv⟩ := hric t ⟨ht0, le_rfl⟩
  rw [hZ0] at heq hne hdiv
  refine ⟨heq, hne, hdiv, ?_⟩
  let a : ℝ := (Z 0 ξ).re
  let b : ℝ := (Z 0 ξ).im
  let φ : ℝ → ℝ := fun s ↦ (1 - s * a) ^ 2 + (s * b) ^ 2
  have hφ_eq : ∀ s : ℝ, φ s = ‖(1 : ℂ) - (s : ℂ) * Z 0 ξ‖ ^ 2 := fun s ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [φ, a, b, sq]
  let h : ℝ → ℝ := fun s ↦ φ s * spaceDeriv X s ξ
  have hh_deriv : ∀ s ∈ Icc 0 t, HasDerivAt h 0 s := fun s hs ↦ by
    have hφ_d : HasDerivAt φ (-2 * (a * (1 - s * a) - s * b ^ 2)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r * a) ^ 2) (2 * (1 - s * a) * (-a)) s := by
        simpa [pow_one] using (((hasDerivAt_const s (1 : ℝ)).fun_sub
          ((hasDerivAt_id s).mul_const a)).fun_pow 2)
      have h2 : HasDerivAt (fun r : ℝ ↦ (r * b) ^ 2) (2 * (s * b) * b) s := by
        simpa [pow_one] using (((hasDerivAt_id s).mul_const b).fun_pow 2)
      convert h1.fun_add h2 using 1; ring
    have hJ_d : HasDerivAt (fun r ↦ spaceDeriv X r ξ)
        (2 * (Z s (X s ξ)).re * spaceDeriv X s ξ) s := by
      have hJ := hasDerivAt_spaceDeriv_flow hflow (hsub hs) (hX s hs) (hV s hs)
      rw [(hsol'.1 s (hsub hs) (X s ξ)).2] at hJ
      exact hJ
    obtain ⟨hs_eq, -, -⟩ := hric s hs
    rw [hZ0] at hs_eq
    have hre_id : φ s * (Z s (X s ξ)).re = a * (1 - s * a) - s * b ^ 2 := by
      have hconj := congrArg (fun w : ℂ ↦ (starRingEnd ℂ (1 - (s : ℂ) * Z 0 ξ) * w).re) hs_eq
      have hnorm : starRingEnd ℂ (1 - (s : ℂ) * Z 0 ξ) * (1 - (s : ℂ) * Z 0 ξ) =
          ((φ s : ℝ) : ℂ) := by
        rw [hφ_eq s, Complex.conj_mul']
        norm_cast
      have hmul : (starRingEnd ℂ (1 - (s : ℂ) * Z 0 ξ) *
          ((1 - (s : ℂ) * Z 0 ξ) * Z s (X s ξ))).re = φ s * (Z s (X s ξ)).re := by
        rw [← mul_assoc, hnorm]; simp
      rw [hmul] at hconj; rw [hconj]; simp [a, b]; ring
    convert hφ_d.fun_mul hJ_d using 1
    linear_combination -2 * spaceDeriv X s ξ * hre_id
  have hJ0 : spaceDeriv X 0 ξ = 1 := by
    rw [spaceDeriv_def, show X 0 = id from funext hflow.2, deriv_id ξ]
  have hprod : ‖(1 : ℂ) - (t : ℂ) * Z 0 ξ‖ ^ 2 * deriv (X t) ξ = 1 := by
    rw [← hφ_eq t, ← spaceDeriv_def]
    simpa [h, φ, hJ0] using eq_of_hasDerivAt_zero_Icc ht0 hh_deriv
  exact eq_inv_of_mul_eq_one_right hprod

/-- **Forward channel values along characteristics (`\sigma = -c^2`, `\nu = 0`)**:
Under differentiability of the two channels along a single characteristic, both denominators stay
nonzero and each channel obeys the explicit scalar Riccati formula. -/
theorem lagrangian_neg_channels_values {T : Set ℝ} {aPos aNeg V X : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel 0 T aPos aNeg V) (hflow : IsCharacteristicFlow V T X)
    {t : ℝ} (ht0 : 0 ≤ t) (hsub : Icc 0 t ⊆ T) (ξ : ℝ)
    (hp : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry aPos) (s, X s ξ))
    (hn : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry aNeg) (s, X s ξ)) :
    1 - t * aPos 0 ξ ≠ 0 ∧
      1 - t * aNeg 0 ξ ≠ 0 ∧
      aPos t (X t ξ) = aPos 0 ξ / (1 - t * aPos 0 ξ) ∧
      aNeg t (X t ξ) = aNeg 0 ξ / (1 - t * aNeg 0 ξ) := by
  have hsol' := (isTwoChannelModel_iff 0 T aPos aNeg V).mp hsol
  have hyp := hasDerivAt_real_channel_along hflow hsub
    (fun s hs x ↦ by simpa using (hsol'.1 s hs x).1) hp
  have hyn := hasDerivAt_real_channel_along hflow hsub
    (fun s hs x ↦ by simpa using (hsol'.1 s hs x).2.1) hn
  obtain ⟨-, hnep, hdivp⟩ := riccati_real_ode_eq hyp t ⟨ht0, le_rfl⟩
  obtain ⟨-, hnen, hdivn⟩ := riccati_real_ode_eq hyn t ⟨ht0, le_rfl⟩
  rw [hflow.2 ξ] at hnep hdivp hnen hdivn
  exact ⟨hnep, hnen, hdivp, hdivn⟩

/-- **Forward Lagrangian integration for the inviscid two-channel model (`\sigma = -c^2`)**:
Along any characteristic flow `X` of an inviscid two-channel solution `(a_+, a_-, V)`, both
denominators `1 - t a_{\pm, 0}(\xi)` remain nonzero, each channel obeys
`a_\pm(t, X(t, \xi)) = a_{\pm, 0}(\xi) / (1 - t a_{\pm, 0}(\xi))`, and the Jacobian is
`\partial_\xi X(t, \xi) = ((1 - t a_{+, 0}(\xi)) (1 - t a_{-, 0}(\xi)))^{-1}`. -/
theorem lagrangian_neg_channels {T : Set ℝ} {aPos aNeg V X : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel 0 T aPos aNeg V) (hflow : IsCharacteristicFlow V T X)
    {t : ℝ} (ht0 : 0 ≤ t) (hsub : Icc 0 t ⊆ T) (ξ : ℝ)
    (hp : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry aPos) (s, X s ξ))
    (hn : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry aNeg) (s, X s ξ))
    (hX : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 2 (Function.uncurry X) (s, ξ))
    (hV : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (V s) (X s ξ)) :
    1 - t * aPos 0 ξ ≠ 0 ∧
      1 - t * aNeg 0 ξ ≠ 0 ∧
      aPos t (X t ξ) = aPos 0 ξ / (1 - t * aPos 0 ξ) ∧
      aNeg t (X t ξ) = aNeg 0 ξ / (1 - t * aNeg 0 ξ) ∧
      deriv (X t) ξ = ((1 - t * aPos 0 ξ) * (1 - t * aNeg 0 ξ))⁻¹ := by
  have hsol' := (isTwoChannelModel_iff 0 T aPos aNeg V).mp hsol
  have hyp := hasDerivAt_real_channel_along hflow hsub
    (fun s hs x ↦ by simpa using (hsol'.1 s hs x).1) hp
  have hyn := hasDerivAt_real_channel_along hflow hsub
    (fun s hs x ↦ by simpa using (hsol'.1 s hs x).2.1) hn
  have hricp := riccati_real_ode_eq hyp
  have hricn := riccati_real_ode_eq hyn
  obtain ⟨-, hnep, hdivp⟩ := hricp t ⟨ht0, le_rfl⟩
  obtain ⟨-, hnen, hdivn⟩ := hricn t ⟨ht0, le_rfl⟩
  rw [hflow.2 ξ] at hnep hdivp hnen hdivn
  refine ⟨hnep, hnen, hdivp, hdivn, ?_⟩
  let p₀ : ℝ := aPos 0 ξ
  let n₀ : ℝ := aNeg 0 ξ
  let h : ℝ → ℝ := fun s ↦ (1 - s * p₀) * (1 - s * n₀) * spaceDeriv X s ξ
  have hh_deriv : ∀ s ∈ Icc 0 t, HasDerivAt h 0 s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r * p₀) (-p₀) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).mul_const p₀)
    have h2 : HasDerivAt (fun r : ℝ ↦ 1 - r * n₀) (-n₀) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).mul_const n₀)
    have hJ : HasDerivAt (fun r ↦ spaceDeriv X r ξ)
        ((aPos s (X s ξ) + aNeg s (X s ξ)) * spaceDeriv X s ξ) s := by
      have hJ0 := hasDerivAt_spaceDeriv_flow hflow (hsub hs) (hX s hs) (hV s hs)
      rw [(hsol'.1 s (hsub hs) (X s ξ)).2.2] at hJ0
      exact hJ0
    obtain ⟨heqp, -, -⟩ := hricp s hs
    obtain ⟨heqn, -, -⟩ := hricn s hs
    rw [hflow.2 ξ] at heqp heqn
    convert (h1.fun_mul h2).fun_mul hJ using 1
    dsimp only [p₀, n₀]
    linear_combination -((1 - s * aNeg 0 ξ) * spaceDeriv X s ξ * heqp +
      (1 - s * aPos 0 ξ) * spaceDeriv X s ξ * heqn)
  have hJ0 : spaceDeriv X 0 ξ = 1 := by
    rw [spaceDeriv_def, show X 0 = id from funext hflow.2, deriv_id ξ]
  have hprod : (1 - t * aPos 0 ξ) * (1 - t * aNeg 0 ξ) * deriv (X t) ξ = 1 := by
    rw [← spaceDeriv_def]
    simpa [h, p₀, n₀, hJ0] using eq_of_hasDerivAt_zero_Icc ht0 hh_deriv
  exact eq_inv_of_mul_eq_one_right hprod

end CharacteristicFlow

section LagrangianSynthesis

private def shearEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, a * p.1 + b * p.2)
  invFun q := (q.1, (q.2 - a * q.1) / b)
  map_add' p q := by ext <;> simp; ring
  map_smul' r p := by ext <;> simp; ring
  left_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  right_inv q := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma exists_compactSupport_radius {E : Type*} [Zero E] {f : ℝ → E}
    (hf : HasCompactSupport f) : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ, R ≤ |ξ| → f ξ = 0 := by
  obtain ⟨C, hC⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0 + 1, by positivity, fun ξ hξ ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hle : |ξ| ≤ C := by simpa [Metric.mem_closedBall, Real.dist_eq] using hC hmem
  linarith [le_max_left C 0]

private def lagrangianMap (J : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..ξ, J t η

private def lagrangianInv (J : ℝ → ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  Function.invFun (lagrangianMap J t)

private def lagrangianVel (J : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  timeDeriv (lagrangianMap J) t (lagrangianInv J t x)

private lemma contDiffOn_timeDeriv_infty {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (timeDeriv f)) (I ×ˢ univ) := by
  have hopen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  intro p hp
  have hfat : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) p := hf.contDiffAt (hopen.mem_nhds hp)
  have hclm : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (1, 0)) p :=
    (hfat.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  refine (hclm.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hopen.mem_nhds hp] with q hq
  have hq_diff := (hf.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
  have h1 := (hq_diff.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).hasDerivAt
  rw [Function.uncurry_apply_pair, timeDeriv_def]
  simpa [Function.comp_def] using h1.deriv

private lemma lagrangianFlow_properties {I : Set ℝ} (hI : IsOpen I)
    {J : ℝ → ℝ → ℝ}
    (hJ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry J) (I ×ˢ univ))
    (hJ_pos : ∀ t ∈ I, ∀ ξ, 0 < J t ξ)
    (hJ_zero : ∀ ξ, J 0 ξ = 1)
    (hJ_one : ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ I, ∀ ξ, R ≤ |ξ| → J t ξ = 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (lagrangianMap J)) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (lagrangianInv J)) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (lagrangianVel J)) (I ×ˢ univ) ∧
      IsCharacteristicFlow (lagrangianVel J) I (lagrangianMap J) ∧
      (∀ t ∈ I, ∀ ξ, HasDerivAt (lagrangianMap J t) (J t ξ) ξ) ∧
      (∀ t ∈ I, StrictMono (lagrangianMap J t) ∧ Function.Bijective (lagrangianMap J t)) ∧
      (∀ t ∈ I, (∀ x, lagrangianMap J t (lagrangianInv J t x) = x) ∧
        (∀ ξ, lagrangianInv J t (lagrangianMap J t ξ) = ξ)) ∧
      (∀ t ∈ I, lagrangianVel J t 0 = 0 ∧
        ∀ x, spaceDeriv (lagrangianVel J) t x =
          timeDeriv J t (lagrangianInv J t x) / J t (lagrangianInv J t x)) ∧
      (∀ t ∈ I, ∃ B, ∀ x, |lagrangianVel J t x| ≤ B) := by
  have hopen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hJ_cont : ∀ t ∈ I, Continuous (J t) := fun t ht ↦
    hJ_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun η ↦ ⟨ht, mem_univ η⟩)
  have hX_deriv : ∀ t ∈ I, ∀ ξ, HasDerivAt (lagrangianMap J t) (J t ξ) ξ := fun t ht ξ ↦
    intervalIntegral.integral_hasDerivAt_right ((hJ_cont t ht).intervalIntegrable 0 ξ)
      ((hJ_cont t ht).stronglyMeasurableAtFilter volume (𝓝 ξ)) (hJ_cont t ht).continuousAt
  have hX_mono : ∀ t ∈ I, StrictMono (lagrangianMap J t) := fun t ht ↦
    strictMono_of_deriv_pos fun ξ ↦ by rw [(hX_deriv t ht ξ).deriv]; exact hJ_pos t ht ξ
  obtain ⟨R, hR0, hR⟩ := hJ_one
  have hX_tail_pos : ∀ t ∈ I, ∀ ξ, R ≤ ξ →
      lagrangianMap J t ξ = lagrangianMap J t R + (ξ - R) := fun t ht ξ hξ ↦ by
    have hsplit : lagrangianMap J t ξ = lagrangianMap J t R + ∫ η in R..ξ, J t η :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hJ_cont t ht).intervalIntegrable 0 R) ((hJ_cont t ht).intervalIntegrable R ξ)).symm
    have htail : ∫ η in R..ξ, J t η = ξ - R := by
      have hcongr : ∫ η in R..ξ, J t η = ∫ _ in R..ξ, (1 : ℝ) :=
        intervalIntegral.integral_congr fun η hη ↦ by
          rw [uIcc_of_le hξ] at hη
          exact hR t ht η (by rw [abs_of_nonneg (hR0.trans hη.1)]; exact hη.1)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hsplit, htail]
  have hX_tail_neg : ∀ t ∈ I, ∀ ξ, ξ ≤ -R →
      lagrangianMap J t ξ = lagrangianMap J t (-R) + (ξ + R) := fun t ht ξ hξ ↦ by
    have hsplit : lagrangianMap J t ξ = lagrangianMap J t (-R) + ∫ η in (-R)..ξ, J t η :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hJ_cont t ht).intervalIntegrable 0 (-R)) ((hJ_cont t ht).intervalIntegrable (-R) ξ)).symm
    have htail : ∫ η in (-R)..ξ, J t η = ξ + R := by
      have hcongr : ∫ η in (-R)..ξ, J t η = ∫ _ in (-R)..ξ, (1 : ℝ) :=
        intervalIntegral.integral_congr fun η hη ↦ by
          rw [uIcc_of_ge hξ] at hη
          exact hR t ht η (by rw [abs_of_nonpos (by linarith [hη.2, hR0])]; linarith [hη.2])
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    rw [hsplit, htail]
  have hX_bij : ∀ t ∈ I, Function.Bijective (lagrangianMap J t) := fun t ht ↦ by
    refine ⟨(hX_mono t ht).injective, fun y ↦ ?_⟩
    let a : ℝ := min (-R) (y - lagrangianMap J t (-R) - R)
    let b : ℝ := max R (y - lagrangianMap J t R + R)
    have haR : a ≤ -R := min_le_left _ _
    have hbR : R ≤ b := le_max_left _ _
    have hab : a ≤ b := by linarith
    have hXa : lagrangianMap J t a ≤ y := by
      rw [hX_tail_neg t ht a haR]; linarith [min_le_right (-R) (y - lagrangianMap J t (-R) - R)]
    have hXb : y ≤ lagrangianMap J t b := by
      rw [hX_tail_pos t ht b hbR]; linarith [le_max_right R (y - lagrangianMap J t R + R)]
    have hXcont : ContinuousOn (lagrangianMap J t) (Icc a b) :=
      (continuous_iff_continuousAt.mpr fun ξ ↦ (hX_deriv t ht ξ).continuousAt).continuousOn
    obtain ⟨ξ, -, hξ⟩ := intermediate_value_Icc hab hXcont ⟨hXa, hXb⟩
    exact ⟨ξ, hξ⟩
  have hInv : ∀ t ∈ I, (∀ x, lagrangianMap J t (lagrangianInv J t x) = x) ∧
      (∀ ξ, lagrangianInv J t (lagrangianMap J t ξ) = ξ) := fun t ht ↦
    ⟨Function.rightInverse_invFun (hX_bij t ht).2, Function.leftInverse_invFun (hX_bij t ht).1⟩
  have hX_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (lagrangianMap J)) (I ×ˢ univ) := by
    have hscale : ∀ p : ℝ × ℝ, Function.uncurry (lagrangianMap J) p =
        p.2 * ∫ s in (0 : ℝ)..1, J p.1 (p.2 * s) := fun p ↦ by
      change ∫ η in (0 : ℝ)..p.2, J p.1 η = _
      simpa [smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left (f := J p.1) (a := (0 : ℝ)) (b := 1) p.2).symm
    let G : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ J p.1 (p.2 * s)
    have hG_smooth :
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) ((I ×ˢ univ) ×ˢ [[(0 : ℝ), 1]]) := by
      have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 * q.2)) :=
        (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
      exact hJ_smooth.comp hmap.contDiffOn (fun q hq ↦ ⟨hq.1.1, mem_univ _⟩)
    exact (contDiffOn_snd.mul (hG_smooth.parametric_intervalIntegral hopen)).congr
      fun p _ ↦ hscale p
  have hξ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (lagrangianInv J)) (I ×ˢ univ) := by
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, lagrangianMap J p.1 p.2)
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, lagrangianInv J p.1 p.2)
    have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ (I ×ˢ univ) := contDiffOn_fst.prodMk hX_smooth
    have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (I ×ˢ univ) := by
      rintro ⟨t, x⟩ ⟨ht, -⟩
      set ξ : ℝ := lagrangianInv J t x
      have hmem : (t, ξ) ∈ I ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ ξ⟩
      have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ (t, ξ) := hΦ_smooth.contDiffAt (hopen.mem_nhds hmem)
      have hX_at : DifferentiableAt ℝ (Function.uncurry (lagrangianMap J)) (t, ξ) :=
        (hX_smooth.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
      let a : ℝ := timeDeriv (lagrangianMap J) t ξ
      let b : ℝ := J t ξ
      let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := shearEquiv a b (hJ_pos t ht ξ).ne'
      have hΦ_fderiv : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t, ξ) := by
        have hXt : fderiv ℝ (Function.uncurry (lagrangianMap J)) (t, ξ) (1, 0) = a := by
          have h1 := (hX_at.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t ξ)).hasDerivAt
          simpa [Function.comp_def, timeDeriv_def, a] using h1.deriv.symm
        have hXξ : fderiv ℝ (Function.uncurry (lagrangianMap J)) (t, ξ) (0, 1) = b := by
          have h2 := (hX_at.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (𝕜 := ℝ) t ξ)).hasDerivAt
          simpa [Function.comp_def, (hX_deriv t ht ξ).deriv] using h2.deriv.symm
        have hX_fd : HasFDerivAt (Function.uncurry (lagrangianMap J))
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (t, ξ) := by
          refine hX_at.hasFDerivAt.congr_fderiv ?_
          apply ContinuousLinearMap.ext; rintro ⟨dt, dξ⟩
          have hv : (dt, dξ) = dt • ((1 : ℝ), (0 : ℝ)) + dξ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          change fderiv ℝ (Function.uncurry (lagrangianMap J)) (t, ξ) (dt, dξ) = a * dt + b * dξ
          rw [hv, map_add, map_smul, map_smul, hXt, hXξ]; simp [smul_eq_mul, mul_comm]
        have h1_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (t, ξ) :=
          hasFDerivAt_fst.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨dt, dξ⟩; rfl)
        exact (h1_fd.prodMk hX_fd).congr_fderiv
          (by apply ContinuousLinearMap.ext; rintro ⟨dt, dξ⟩; rfl)
      have hleft : ∀ᶠ q in 𝓝 (t, ξ), Ψ (Φ q) = q := by
        filter_upwards [hopen.mem_nhds hmem] with q hq
        exact Prod.ext rfl ((hInv q.1 hq.1).2 q.2)
      have hΦ_eq : Φ (t, ξ) = (t, x) := Prod.ext rfl ((hInv t ht).1 x)
      have huniq := (hΦ_at.hasStrictFDerivAt hΦ_fderiv (by simp)).localInverse_unique hleft
      have hloc := hΦ_at.to_localInverse hΦ_fderiv (by simp)
      rw [hΦ_eq] at huniq hloc
      exact (hloc.congr_of_eventuallyEq huniq).contDiffWithinAt
    exact contDiff_snd.comp_contDiffOn hΨ_smooth
  have hXt_smooth := contDiffOn_timeDeriv_infty hI hX_smooth
  have hV_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (lagrangianVel J)) (I ×ˢ univ) :=
    hXt_smooth.comp (contDiffOn_fst.prodMk hξ_smooth) (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
  have hflow : IsCharacteristicFlow (lagrangianVel J) I (lagrangianMap J) := by
    refine ⟨fun t ht ξ ↦ ?_, fun ξ ↦ ?_⟩
    · have hX_diff : DifferentiableAt ℝ (fun s ↦ lagrangianMap J s ξ) t :=
        ((hX_smooth.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ ξ⟩)).differentiableAt
          (by simp)).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t ξ).differentiableAt
      have hV_eq : lagrangianVel J t (lagrangianMap J t ξ) = timeDeriv (lagrangianMap J) t ξ := by
        dsimp only [lagrangianVel]; rw [(hInv t ht).2 ξ]
      rw [hV_eq, timeDeriv_def]
      exact hX_diff.hasDerivAt
    · simp only [lagrangianMap]
      rw [intervalIntegral.integral_congr fun η _ ↦ hJ_zero η,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hV_props : ∀ t ∈ I, lagrangianVel J t 0 = 0 ∧
      ∀ x, spaceDeriv (lagrangianVel J) t x =
        timeDeriv J t (lagrangianInv J t x) / J t (lagrangianInv J t x) := fun t ht ↦ by
    have hξ0 : lagrangianInv J t 0 = 0 := by
      have hX0 : lagrangianMap J t 0 = 0 := intervalIntegral.integral_same
      simpa [hX0] using (hInv t ht).2 0
    have hV0 : lagrangianVel J t 0 = 0 := by
      have hconst : (fun s ↦ lagrangianMap J s 0) = fun _ ↦ (0 : ℝ) :=
        funext fun _ ↦ intervalIntegral.integral_same
      dsimp only [lagrangianVel]
      rw [hξ0, timeDeriv_def, hconst, deriv_const]
    refine ⟨hV0, fun x ↦ ?_⟩
    set ξ : ℝ := lagrangianInv J t x
    have hXξ : lagrangianMap J t ξ = x := (hInv t ht).1 x
    have hV_at : DifferentiableAt ℝ (lagrangianVel J t) (lagrangianMap J t ξ) := by
      rw [hXξ]
      exact ((hV_smooth.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
        (by simp)).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
    have hcomp_eq : (fun η ↦ lagrangianVel J t (lagrangianMap J t η)) =
        timeDeriv (lagrangianMap J) t := funext fun η ↦ by
      dsimp only [lagrangianVel]; rw [(hInv t ht).2 η]
    have hLHS : deriv (fun η ↦ lagrangianVel J t (lagrangianMap J t η)) ξ =
        spaceDeriv (lagrangianVel J) t x * J t ξ := by
      have h := (hV_at.hasDerivAt.comp ξ (hX_deriv t ht ξ)).deriv
      rw [hXξ] at h
      simpa [Function.comp_def, spaceDeriv_def] using h
    have hX2 : ContDiffAt ℝ 2 (Function.uncurry (lagrangianMap J)) (t, ξ) :=
      (hX_smooth.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ ξ⟩)).of_le (by simp)
    have hRHS : deriv (timeDeriv (lagrangianMap J) t) ξ = timeDeriv J t ξ := by
      rw [← spaceDeriv_def, ← timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv hX2,
        timeDeriv_def, timeDeriv_def]
      have hev : (fun s ↦ spaceDeriv (lagrangianMap J) s ξ) =ᶠ[𝓝 t] fun s ↦ J s ξ := by
        filter_upwards [hI.mem_nhds ht] with s hs
        rw [spaceDeriv_def, (hX_deriv s hs ξ).deriv]
      exact hev.deriv_eq
    exact eq_div_iff (hJ_pos t ht ξ).ne' |>.mpr (by rw [← hLHS, hcomp_eq, hRHS])
  have hV_bdd : ∀ t ∈ I, ∃ B, ∀ x, |lagrangianVel J t x| ≤ B := fun t ht ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hXt_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun η ↦ ⟨ht, mem_univ η⟩)).continuousOn (s := Icc (-R) R))
    refine ⟨B, fun x ↦ ?_⟩
    set ξ : ℝ := lagrangianInv J t x
    change |timeDeriv (lagrangianMap J) t ξ| ≤ B
    by_cases hhi : R ≤ ξ
    · have hev : (fun s ↦ lagrangianMap J s ξ) =ᶠ[𝓝 t] fun s ↦ lagrangianMap J s R + (ξ - R) := by
        filter_upwards [hI.mem_nhds ht] with s hs; exact hX_tail_pos s hs ξ hhi
      have heq : timeDeriv (lagrangianMap J) t ξ = timeDeriv (lagrangianMap J) t R := by
        rw [timeDeriv_def, hev.deriv_eq, deriv_add_const, timeDeriv_def]
      rw [heq]; simpa [Real.norm_eq_abs] using hB R ⟨by linarith, le_rfl⟩
    · by_cases hlo : ξ ≤ -R
      · have hev : (fun s ↦ lagrangianMap J s ξ) =ᶠ[𝓝 t]
            fun s ↦ lagrangianMap J s (-R) + (ξ + R) := by
          filter_upwards [hI.mem_nhds ht] with s hs; exact hX_tail_neg s hs ξ hlo
        have heq : timeDeriv (lagrangianMap J) t ξ = timeDeriv (lagrangianMap J) t (-R) := by
          rw [timeDeriv_def, hev.deriv_eq, deriv_add_const, timeDeriv_def]
        rw [heq]; simpa [Real.norm_eq_abs] using hB (-R) ⟨le_rfl, by linarith⟩
      · simpa [Real.norm_eq_abs] using hB ξ ⟨le_of_not_ge hlo, le_of_not_ge hhi⟩
  exact ⟨hX_smooth, hξ_smooth, hV_smooth, hflow, hX_deriv,
    fun t ht ↦ ⟨hX_mono t ht, hX_bij t ht⟩, hInv, hV_props, hV_bdd⟩

private lemma hasCompactSupport_of_lagrangianInv {E : Type*} [Zero E]
    {X ξMap : ℝ → ℝ} (hmono : StrictMono X) (hright : ∀ x, X (ξMap x) = x)
    {R : ℝ} {F : ℝ → E} (hzero : ∀ ξ, R ≤ |ξ| → F (X ξ) = 0) :
    HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (X (-R)) (X R)) isCompact_Icc ?_
  intro x hx
  by_contra hnot
  have hξ : R ≤ |ξMap x| := by
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    have h1 := hmono.monotone hlt.1.le
    have h2 := hmono.monotone hlt.2.le
    rw [hright x] at h1 h2
    exact hnot ⟨h1, h2⟩
  exact hx (by rw [← hright x]; exact hzero (ξMap x) hξ)

private lemma real_channel_pde {I : Set ℝ} (hI : IsOpen I) {a₀ : ℝ → ℝ}
    {a V X : ℝ → ℝ → ℝ} (hflow : IsCharacteristicFlow V I X)
    (ha_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry a) (I ×ˢ univ))
    (ha_lag : ∀ t ∈ I, ∀ ξ, a t (X t ξ) = a₀ ξ / (1 - t * a₀ ξ))
    (hden : ∀ t ∈ I, ∀ ξ, 1 - t * a₀ ξ ≠ 0)
    {t x ξ : ℝ} (ht : t ∈ I) (hXξ : X t ξ = x) :
    timeDeriv a t x + V t x * spaceDeriv a t x = a t x ^ 2 := by
  have ha_at : DifferentiableAt ℝ (Function.uncurry a) (t, x) :=
    (ha_smooth.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
      (by simp)
  have hch := hasDerivAt_along_characteristic (hXξ.symm ▸ ha_at) (hflow.1 t ht ξ)
  rw [hXξ, smul_eq_mul] at hch
  have hev : (fun s ↦ a s (X s ξ)) =ᶠ[𝓝 t] fun s ↦ a₀ ξ / (1 - s * a₀ ξ) := by
    filter_upwards [hI.mem_nhds ht] with s hs; exact ha_lag s hs ξ
  have hden_d : HasDerivAt (fun s : ℝ ↦ 1 - s * a₀ ξ) (-a₀ ξ) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const (a₀ ξ))
  have hrhs : HasDerivAt (fun s : ℝ ↦ a₀ ξ / (1 - s * a₀ ξ))
      ((a₀ ξ / (1 - t * a₀ ξ)) ^ 2) t := by
    convert (hasDerivAt_const t (a₀ ξ)).fun_div hden_d (hden t ht ξ) using 1
    field_simp [hden t ht ξ]; ring
  have heq := (hch.congr_of_eventuallyEq hev.symm).unique hrhs
  have htx : a t x = a₀ ξ / (1 - t * a₀ ξ) := by rw [← hXξ, ha_lag t ht ξ]
  rwa [← htx] at heq

/-- **Constructive Lagrangian synthesis for the inviscid complex Riccati model (`\sigma = c^2`)**:
Given smooth compactly supported `Z_0 : \mathbb{R} \to \mathbb{C}` on an open time interval `I`
containing `0` where `1 - t Z_0(\xi) \ne 0`, the Lagrangian diffeomorphism yields a `C^\infty`
solution `(Z, V)` of the inviscid complex Riccati model with characteristic flow `X`, compactly
supported `Z(t, \cdot)`, and bounded `V(t, \cdot)`. -/
theorem exists_inviscid_complexRiccati_of_lagrangian {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    {Z₀ : ℝ → ℂ} (hZ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) Z₀) (hZ₀_supp : HasCompactSupport Z₀)
    (hdenom : ∀ t ∈ I, ∀ ξ, 1 - (t : ℂ) * Z₀ ξ ≠ 0) :
    ∃ (Z : ℝ → ℝ → ℂ) (V X : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Z) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry X) (I ×ˢ univ) ∧
      IsComplexRiccatiModel 0 I Z V ∧
      IsCharacteristicFlow V I X ∧
      Z 0 = Z₀ ∧
      (∀ t ∈ I, ∀ ξ, Z t (X t ξ) = Z₀ ξ / (1 - (t : ℂ) * Z₀ ξ)) ∧
      (∀ t ∈ I, ∀ ξ, deriv (X t) ξ = (‖1 - (t : ℂ) * Z₀ ξ‖ ^ 2)⁻¹) ∧
      (∀ t ∈ I, StrictMono (X t) ∧ Function.Bijective (X t)) ∧
      (∀ t ∈ I, HasCompactSupport (Z t)) ∧
      (∀ t ∈ I, ∃ B, ∀ x, |V t x| ≤ B) := by
  let φ : ℝ → ℝ → ℝ := fun t ξ ↦ (1 - t * (Z₀ ξ).re) ^ 2 + (t * (Z₀ ξ).im) ^ 2
  let J : ℝ → ℝ → ℝ := fun t ξ ↦ (φ t ξ)⁻¹
  have hφ_eq : ∀ t ξ, φ t ξ = ‖(1 : ℂ) - (t : ℂ) * Z₀ ξ‖ ^ 2 := fun t ξ ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [φ, sq]
  have hφ_pos : ∀ t ∈ I, ∀ ξ, 0 < φ t ξ := fun t ht ξ ↦ by
    rw [hφ_eq t ξ]; exact sq_pos_of_pos (norm_pos_iff.mpr (hdenom t ht ξ))
  have hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry φ) (I ×ˢ univ) :=
    ((contDiffOn_const.sub (contDiffOn_fst.mul
      ((Complex.reCLM.contDiff.comp hZ₀_smooth).comp contDiff_snd).contDiffOn)).pow 2).add
      ((contDiffOn_fst.mul
        ((Complex.imCLM.contDiff.comp hZ₀_smooth).comp contDiff_snd).contDiffOn).pow 2)
  have hJ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry J) (I ×ˢ univ) :=
    hφ_smooth.inv fun p hp ↦ (hφ_pos p.1 hp.1 p.2).ne'
  obtain ⟨R, hR0, hR⟩ := exists_compactSupport_radius hZ₀_supp
  obtain ⟨hX_smooth, hξ_smooth, hV_smooth, hflow, hX_deriv, hX_mb, hInv, hV_props, hV_bdd⟩ :=
    lagrangianFlow_properties hI hJ_smooth (fun t ht ξ ↦ inv_pos.mpr (hφ_pos t ht ξ))
      (fun ξ ↦ by simp [J, φ]) ⟨R, hR0, fun t _ ξ hξ ↦ by simp [J, φ, hR ξ hξ]⟩
  let Z : ℝ → ℝ → ℂ := fun t x ↦
    Z₀ (lagrangianInv J t x) / (1 - (t : ℂ) * Z₀ (lagrangianInv J t x))
  have hZ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Z) (I ×ˢ univ) := by
    have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Z₀ (lagrangianInv J p.1 p.2))
        (I ×ˢ univ) := hZ₀_smooth.comp_contDiffOn hξ_smooth
    have hden : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ ↦ (1 : ℂ) - (p.1 : ℂ) * Z₀ (lagrangianInv J p.1 p.2)) (I ×ˢ univ) :=
      contDiffOn_const.sub ((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul hnum)
    exact (hnum.mul (hden.inv fun p hp ↦ hdenom p.1 hp.1 (lagrangianInv J p.1 p.2))).congr
      fun p _ ↦ (div_eq_mul_inv _ _).symm
  have hZ_lag : ∀ t ∈ I, ∀ ξ, Z t (lagrangianMap J t ξ) = Z₀ ξ / (1 - (t : ℂ) * Z₀ ξ) :=
    fun t ht ξ ↦ by dsimp only [Z]; rw [(hInv t ht).2 ξ]
  have hZ0_eq : Z 0 = Z₀ := funext fun x ↦ by
    have hξ0 : lagrangianInv J 0 x = x := by
      have hX0 : lagrangianMap J 0 x = x := hflow.2 x
      simpa [hX0] using (hInv 0 h0).2 x
    simp [Z, hξ0]
  have hmodel : IsComplexRiccatiModel 0 I Z (lagrangianVel J) := by
    rw [isComplexRiccatiModel_iff]
    refine ⟨fun t ht x ↦ ?_, fun t ht ↦ (hV_props t ht).1⟩
    set ξ : ℝ := lagrangianInv J t x
    have hXξ : lagrangianMap J t ξ = x := (hInv t ht).1 x
    refine ⟨?_, ?_⟩
    · have hZ_at : DifferentiableAt ℝ (Function.uncurry Z) (t, x) :=
        (hZ_smooth.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
          (by simp)
      have hch := hasDerivAt_along_characteristic (hXξ.symm ▸ hZ_at) (hflow.1 t ht ξ)
      rw [hXξ, Complex.real_smul] at hch
      have hev : (fun s ↦ Z s (lagrangianMap J s ξ)) =ᶠ[𝓝 t]
          fun s ↦ Z₀ ξ / (1 - (s : ℂ) * Z₀ ξ) := by
        filter_upwards [hI.mem_nhds ht] with s hs; exact hZ_lag s hs ξ
      have hden_d : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * Z₀ ξ) (-Z₀ ξ) t := by
        simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub
          (((hasDerivAt_id t).ofReal_comp).mul_const (Z₀ ξ))
      have hrhs : HasDerivAt (fun s : ℝ ↦ Z₀ ξ / (1 - (s : ℂ) * Z₀ ξ))
          ((Z₀ ξ / (1 - (t : ℂ) * Z₀ ξ)) ^ 2) t := by
        convert (hasDerivAt_const t (Z₀ ξ)).fun_div hden_d (hdenom t ht ξ) using 1
        field_simp [hdenom t ht ξ]; ring
      have hZtx : Z t x = Z₀ ξ / (1 - (t : ℂ) * Z₀ ξ) := by rw [← hXξ, hZ_lag t ht ξ]
      have heq := (hch.congr_of_eventuallyEq hev.symm).unique hrhs
      rw [← hZtx] at heq
      simpa using heq
    · rw [(hV_props t ht).2 x]
      let a : ℝ := (Z₀ ξ).re
      let b : ℝ := (Z₀ ξ).im
      have hφ_d : HasDerivAt (fun s ↦ φ s ξ) (-2 * (a * (1 - t * a) - t * b ^ 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s * a) ^ 2) (2 * (1 - t * a) * (-a)) t := by
          simpa [pow_one] using (((hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_id t).mul_const a)).fun_pow 2)
        have h2 : HasDerivAt (fun s : ℝ ↦ (s * b) ^ 2) (2 * (t * b) * b) t := by
          simpa [pow_one] using (((hasDerivAt_id t).mul_const b).fun_pow 2)
        convert h1.fun_add h2 using 1; ring
      have hJ_d : timeDeriv J t ξ =
          -(-2 * (a * (1 - t * a) - t * b ^ 2)) / (φ t ξ) ^ 2 := by
        rw [timeDeriv_def]; exact (hφ_d.fun_inv (hφ_pos t ht ξ).ne').deriv
      have hre : (Z t x).re = (a * (1 - t * a) - t * b ^ 2) / φ t ξ := by
        rw [show Z t x = Z₀ ξ / (1 - (t : ℂ) * Z₀ ξ) by rw [← hXξ, hZ_lag t ht ξ],
          Complex.div_re, Complex.normSq_apply]
        have hns : ((1 : ℂ) - (t : ℂ) * Z₀ ξ).re * ((1 : ℂ) - (t : ℂ) * Z₀ ξ).re +
            ((1 : ℂ) - (t : ℂ) * Z₀ ξ).im * ((1 : ℂ) - (t : ℂ) * Z₀ ξ).im = φ t ξ := by
          simp [φ, sq]
        rw [hns]; simp [a, b]; ring
      rw [show lagrangianInv J t x = ξ from rfl, hJ_d, hre, show J t ξ = (φ t ξ)⁻¹ from rfl]
      have hφne : φ t ξ ≠ 0 := (hφ_pos t ht ξ).ne'
      field_simp [hφne]
  refine ⟨Z, lagrangianVel J, lagrangianMap J, hZ_smooth, hV_smooth, hX_smooth, hmodel, hflow,
    hZ0_eq, hZ_lag, fun t ht ξ ↦ by rw [(hX_deriv t ht ξ).deriv]; simp [J, hφ_eq], hX_mb,
    fun t ht ↦ hasCompactSupport_of_lagrangianInv (hX_mb t ht).1 (hInv t ht).1
      (fun ξ hξ ↦ by rw [hZ_lag t ht ξ, hR ξ hξ, zero_div]), hV_bdd⟩

/-- **Recovered inviscid `(u, q, V)` and 1D Hou--Li solutions (`\sigma = c^2`)**:
Recovers smooth solutions `(u, q, V)` and `(u, \psi, \omega)` from the Lagrangian complex Riccati
construction whenever `c \ne 0`. -/
theorem exists_inviscid_pos_houLi_of_lagrangian {c : ℝ} (hc : c ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (h0 : (0 : ℝ) ∈ I) {Z₀ : ℝ → ℂ} (hZ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) Z₀)
    (hZ₀_supp : HasCompactSupport Z₀) (hdenom : ∀ t ∈ I, ∀ ξ, 1 - (t : ℂ) * Z₀ ξ ≠ 0) :
    ∃ (u q V ψ ω : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (I ×ˢ univ) ∧
      IsQVelocityModel (c ^ 2) 0 I u q V ∧
      IsHouLiModel (c ^ 2) 0 I u ψ ω ∧
      u 0 = (fun x ↦ (Z₀ x).im / c) ∧
      q 0 = (fun x ↦ (Z₀ x).re) ∧
      (∀ t ∈ I, HasCompactSupport (u t) ∧ HasCompactSupport (q t)) ∧
      (∀ t ∈ I, ∃ B, ∀ x, |V t x| ≤ B) := by
  obtain ⟨Z, V, -, hZ_s, hV_s, -, hmodel, -, hZ0, -, -, -, hZ_supp, hV_bdd⟩ :=
    exists_inviscid_complexRiccati_of_lagrangian hI h0 hZ₀_smooth hZ₀_supp hdenom
  have hZ_at : ∀ t ∈ I, ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Z) (t, x) := fun t ht x ↦
    hZ_s.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hqv := isQVelocityModel_of_isComplexRiccatiModel hc hmodel
    (fun t ht x ↦ by
      simpa [Function.comp_def] using ((hZ_at t ht x).differentiableAt (by simp)).comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt)
    (fun t ht x ↦ ((hZ_at t ht x).of_le (by simp)).comp x
      (contDiffAt_const.prodMk contDiffAt_id))
  have hhl := isHouLiModel_of_isComplexRiccatiModel hc hI (hZ_s.of_le (by simp))
    (hV_s.of_le (by simp)) hmodel
  have hu_s : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (uOfComplex c Z)) (I ×ˢ univ) :=
    ((Complex.imCLM.contDiff.comp_contDiffOn hZ_s).div_const c).congr fun ⟨t, x⟩ _ ↦
      uOfComplex_apply c Z t x
  have hq_s : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (qOfComplex Z)) (I ×ˢ univ) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hZ_s).congr fun ⟨t, x⟩ _ ↦ qOfComplex_apply Z t x
  refine ⟨uOfComplex c Z, qOfComplex Z, V, fun s y ↦ V s y / 2,
    fun s y ↦ -spaceDeriv (qOfComplex Z) s y, hu_s, hq_s, hV_s, hqv, hhl,
    funext fun x ↦ by simp [uOfComplex_apply, hZ0],
    funext fun x ↦ by simp [qOfComplex_apply, hZ0], fun t ht ↦ ?_, hV_bdd⟩
  refine ⟨?_, ?_⟩
  · have heq : uOfComplex c Z t = (fun z : ℂ ↦ z.im / c) ∘ Z t :=
      funext fun x ↦ uOfComplex_apply c Z t x
    rw [heq]; exact (hZ_supp t ht).comp_left (by simp)
  · have heq : qOfComplex Z t = Complex.re ∘ Z t := funext fun x ↦ qOfComplex_apply Z t x
    rw [heq]; exact (hZ_supp t ht).comp_left Complex.zero_re

/-- **Constructive Lagrangian synthesis for the inviscid two-channel model (`\sigma = -c^2`)**:
Given smooth compactly supported real channels `a_{+,0}, a_{-,0}` on an open time interval `I`
containing `0` where `1 - t a_{\pm,0}(\xi) > 0`, the Lagrangian diffeomorphism yields a `C^\infty`
solution `(a_+, a_-, V)` with characteristic flow `X`, compactly supported channels, and bounded
velocity `V(t, \cdot)`. -/
theorem exists_inviscid_twoChannel_of_lagrangian {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    {aPos₀ aNeg₀ : ℝ → ℝ}
    (hp₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aPos₀) (hn₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aNeg₀)
    (hp₀_supp : HasCompactSupport aPos₀) (hn₀_supp : HasCompactSupport aNeg₀)
    (hdenom : ∀ t ∈ I, ∀ ξ, 0 < 1 - t * aPos₀ ξ ∧ 0 < 1 - t * aNeg₀ ξ) :
    ∃ (aPos aNeg V X : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry X) (I ×ˢ univ) ∧
      IsTwoChannelModel 0 I aPos aNeg V ∧
      IsCharacteristicFlow V I X ∧
      (aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀) ∧
      (∀ t ∈ I, ∀ ξ, aPos t (X t ξ) = aPos₀ ξ / (1 - t * aPos₀ ξ)) ∧
      (∀ t ∈ I, ∀ ξ, aNeg t (X t ξ) = aNeg₀ ξ / (1 - t * aNeg₀ ξ)) ∧
      (∀ t ∈ I, ∀ ξ, deriv (X t) ξ = ((1 - t * aPos₀ ξ) * (1 - t * aNeg₀ ξ))⁻¹) ∧
      (∀ t ∈ I, StrictMono (X t) ∧ Function.Bijective (X t)) ∧
      (∀ t ∈ I, HasCompactSupport (aPos t) ∧ HasCompactSupport (aNeg t)) ∧
      (∀ t ∈ I, ∃ B, ∀ x, |V t x| ≤ B) ∧
      ((∀ x, aNeg₀ x = 0) → ∀ t x, aNeg t x = 0) := by
  let φ : ℝ → ℝ → ℝ := fun t ξ ↦ (1 - t * aPos₀ ξ) * (1 - t * aNeg₀ ξ)
  let J : ℝ → ℝ → ℝ := fun t ξ ↦ (φ t ξ)⁻¹
  have hφ_pos : ∀ t ∈ I, ∀ ξ, 0 < φ t ξ := fun t ht ξ ↦
    mul_pos (hdenom t ht ξ).1 (hdenom t ht ξ).2
  have hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry φ) (I ×ˢ univ) :=
    (contDiffOn_const.sub (contDiffOn_fst.mul (hp₀_smooth.comp contDiff_snd).contDiffOn)).mul
      (contDiffOn_const.sub (contDiffOn_fst.mul (hn₀_smooth.comp contDiff_snd).contDiffOn))
  have hJ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry J) (I ×ˢ univ) :=
    hφ_smooth.inv fun p hp ↦ (hφ_pos p.1 hp.1 p.2).ne'
  obtain ⟨Rp, hRp0, hRp⟩ := exists_compactSupport_radius hp₀_supp
  obtain ⟨Rn, hRn0, hRn⟩ := exists_compactSupport_radius hn₀_supp
  obtain ⟨hX_smooth, hξ_smooth, hV_smooth, hflow, hX_deriv, hX_mb, hInv, hV_props, hV_bdd⟩ :=
    lagrangianFlow_properties hI hJ_smooth (fun t ht ξ ↦ inv_pos.mpr (hφ_pos t ht ξ))
      (fun ξ ↦ by simp [J, φ])
      ⟨max Rp Rn, le_trans hRp0 (le_max_left _ _), fun t _ ξ hξ ↦ by
        simp [J, φ, hRp ξ ((le_max_left _ _).trans hξ), hRn ξ ((le_max_right _ _).trans hξ)]⟩
  let aPos : ℝ → ℝ → ℝ := fun t x ↦
    aPos₀ (lagrangianInv J t x) / (1 - t * aPos₀ (lagrangianInv J t x))
  let aNeg : ℝ → ℝ → ℝ := fun t x ↦
    aNeg₀ (lagrangianInv J t x) / (1 - t * aNeg₀ (lagrangianInv J t x))
  have hp_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (I ×ˢ univ) :=
    (hp₀_smooth.comp_contDiffOn hξ_smooth).div
      (contDiffOn_const.sub (contDiffOn_fst.mul (hp₀_smooth.comp_contDiffOn hξ_smooth)))
      fun p hp ↦ (hdenom p.1 hp.1 (lagrangianInv J p.1 p.2)).1.ne'
  have hn_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (I ×ˢ univ) :=
    (hn₀_smooth.comp_contDiffOn hξ_smooth).div
      (contDiffOn_const.sub (contDiffOn_fst.mul (hn₀_smooth.comp_contDiffOn hξ_smooth)))
      fun p hp ↦ (hdenom p.1 hp.1 (lagrangianInv J p.1 p.2)).2.ne'
  have hp_lag : ∀ t ∈ I, ∀ ξ, aPos t (lagrangianMap J t ξ) = aPos₀ ξ / (1 - t * aPos₀ ξ) :=
    fun t ht ξ ↦ by dsimp only [aPos]; rw [(hInv t ht).2 ξ]
  have hn_lag : ∀ t ∈ I, ∀ ξ, aNeg t (lagrangianMap J t ξ) = aNeg₀ ξ / (1 - t * aNeg₀ ξ) :=
    fun t ht ξ ↦ by dsimp only [aNeg]; rw [(hInv t ht).2 ξ]
  have hξ0 : ∀ x, lagrangianInv J 0 x = x := fun x ↦ by
    have hX0 : lagrangianMap J 0 x = x := hflow.2 x
    simpa [hX0] using (hInv 0 h0).2 x
  have hmodel : IsTwoChannelModel 0 I aPos aNeg (lagrangianVel J) := by
    rw [isTwoChannelModel_iff]
    refine ⟨fun t ht x ↦ ?_, fun t ht ↦ (hV_props t ht).1⟩
    set ξ : ℝ := lagrangianInv J t x
    have hXξ : lagrangianMap J t ξ = x := (hInv t ht).1 x
    have hdp := (hdenom t ht ξ).1.ne'
    have hdn := (hdenom t ht ξ).2.ne'
    refine ⟨?_, ?_, ?_⟩
    · simpa using real_channel_pde hI hflow hp_smooth hp_lag
        (fun s hs η ↦ (hdenom s hs η).1.ne') ht hXξ
    · simpa using real_channel_pde hI hflow hn_smooth hn_lag
        (fun s hs η ↦ (hdenom s hs η).2.ne') ht hXξ
    · rw [(hV_props t ht).2 x]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * aPos₀ ξ) (-aPos₀ ξ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const (aPos₀ ξ))
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s * aNeg₀ ξ) (-aNeg₀ ξ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const (aNeg₀ ξ))
      have hJ_d : timeDeriv J t ξ =
          -((-aPos₀ ξ) * (1 - t * aNeg₀ ξ) + (1 - t * aPos₀ ξ) * (-aNeg₀ ξ)) / (φ t ξ) ^ 2 := by
        rw [timeDeriv_def]; exact ((h1.fun_mul h2).fun_inv (hφ_pos t ht ξ).ne').deriv
      rw [show lagrangianInv J t x = ξ from rfl, hJ_d, show J t ξ = (φ t ξ)⁻¹ from rfl,
        show aPos t x = aPos₀ ξ / (1 - t * aPos₀ ξ) from (by rw [← hXξ, hp_lag t ht ξ]),
        show aNeg t x = aNeg₀ ξ / (1 - t * aNeg₀ ξ) from (by rw [← hXξ, hn_lag t ht ξ]),
        show φ t ξ = (1 - t * aPos₀ ξ) * (1 - t * aNeg₀ ξ) from rfl]
      generalize 1 - t * aPos₀ ξ = D1 at hdp ⊢
      generalize 1 - t * aNeg₀ ξ = D2 at hdn ⊢
      field_simp [hdp, hdn]
      ring
  exact ⟨aPos, aNeg, lagrangianVel J, lagrangianMap J, hp_smooth, hn_smooth, hV_smooth, hX_smooth,
    hmodel, hflow, ⟨funext fun x ↦ by simp [aPos, hξ0 x], funext fun x ↦ by simp [aNeg, hξ0 x]⟩,
    hp_lag, hn_lag, fun t ht ξ ↦ (hX_deriv t ht ξ).deriv, hX_mb,
    fun t ht ↦ ⟨hasCompactSupport_of_lagrangianInv (hX_mb t ht).1 (hInv t ht).1
        (fun ξ hξ ↦ by rw [hp_lag t ht ξ, hRp ξ hξ, zero_div]),
      hasCompactSupport_of_lagrangianInv (hX_mb t ht).1 (hInv t ht).1
        (fun ξ hξ ↦ by rw [hn_lag t ht ξ, hRn ξ hξ, zero_div])⟩,
    hV_bdd, fun hzero t x ↦ by simp [aNeg, hzero]⟩

/-- **Recovered inviscid `(u, q, V)` and 1D Hou--Li solutions (`\sigma = -c^2`)**:
Recovers smooth solutions `(u, q, V)` and `(u, \psi, \omega)` from the Lagrangian two-channel
construction whenever `c \ne 0`. -/
theorem exists_inviscid_neg_houLi_of_lagrangian {c : ℝ} (hc : c ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (h0 : (0 : ℝ) ∈ I) {aPos₀ aNeg₀ : ℝ → ℝ}
    (hp₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aPos₀) (hn₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aNeg₀)
    (hp₀_supp : HasCompactSupport aPos₀) (hn₀_supp : HasCompactSupport aNeg₀)
    (hdenom : ∀ t ∈ I, ∀ ξ, 0 < 1 - t * aPos₀ ξ ∧ 0 < 1 - t * aNeg₀ ξ) :
    ∃ (aPos aNeg V X : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (I ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (I ×ˢ univ) ∧
      IsTwoChannelModel 0 I aPos aNeg V ∧
      IsCharacteristicFlow V I X ∧
      IsQVelocityModel (-(c ^ 2)) 0 I (uOfChannels c aPos aNeg) (qOfChannels aPos aNeg) V ∧
      IsHouLiModel (-(c ^ 2)) 0 I (uOfChannels c aPos aNeg) (fun s y ↦ V s y / 2)
        (fun s y ↦ -spaceDeriv (qOfChannels aPos aNeg) s y) ∧
      (aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀) ∧
      (∀ t ∈ I, ∀ ξ, aPos t (X t ξ) = aPos₀ ξ / (1 - t * aPos₀ ξ)) ∧
      (∀ t ∈ I, ∀ ξ, aNeg t (X t ξ) = aNeg₀ ξ / (1 - t * aNeg₀ ξ)) ∧
      (∀ t ∈ I, StrictMono (X t) ∧ Function.Bijective (X t)) ∧
      ((∀ x, aNeg₀ x = 0) → ∀ t x, aNeg t x = 0) := by
  obtain ⟨aPos, aNeg, V, X, hp_s, hn_s, hV_s, -, hmodel, hflow, hinit, hp_lag, hn_lag, -,
    hX_mb, -, -, haNeg0⟩ :=
    exists_inviscid_twoChannel_of_lagrangian hI h0 hp₀_smooth hn₀_smooth hp₀_supp hn₀_supp hdenom
  have hopen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hp_at : ∀ t ∈ I, ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (t, x) := fun t ht x ↦
    hp_s.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hn_at : ∀ t ∈ I, ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (t, x) := fun t ht x ↦
    hn_s.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hqv := isQVelocityModel_of_isTwoChannelModel hc hmodel
    (fun t ht x ↦ by
      simpa [Function.comp_def] using ((hp_at t ht x).differentiableAt (by simp)).comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt)
    (fun t ht x ↦ by
      simpa [Function.comp_def] using ((hn_at t ht x).differentiableAt (by simp)).comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt)
    (fun t ht x ↦ ((hp_at t ht x).of_le (by simp)).comp x
      (contDiffAt_const.prodMk contDiffAt_id))
    (fun t ht x ↦ ((hn_at t ht x).of_le (by simp)).comp x
      (contDiffAt_const.prodMk contDiffAt_id))
  have hhl := isHouLiModel_of_isTwoChannelModel hc hI (hp_s.of_le (by simp))
    (hn_s.of_le (by simp)) (hV_s.of_le (by simp)) hmodel
  exact ⟨aPos, aNeg, V, X, hp_s, hn_s, hV_s, hmodel, hflow, hqv, hhl, hinit, hp_lag, hn_lag,
    hX_mb, haNeg0⟩

end LagrangianSynthesis

section SameDataComparison

private lemma exists_isGreatest_of_hasCompactSupport {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_nonneg : ∀ x, 0 ≤ g x) :
    ∃ ξ₀ : ℝ, IsGreatest (Set.range g) (g ξ₀) := by
  by_cases hne : ∃ x, g x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨ξ₀, -, hmax⟩ :=
      hg_supp.isCompact.exists_isMaxOn ⟨x₀, subset_tsupport g hx₀⟩ hg_cont.continuousOn
    refine ⟨ξ₀, ⟨ξ₀, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ tsupport g
    · exact hmax hx
    · rw [image_eq_zero_of_notMem_tsupport hx]; exact hg_nonneg ξ₀
  · push Not at hne
    refine ⟨0, ⟨0, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hne x, hne 0]

private lemma sSup_range_nonneg_le {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_nonneg : ∀ x, 0 ≤ g x) :
    0 ≤ sSup (Set.range g) ∧ (∀ x, g x ≤ sSup (Set.range g)) ∧
      ∃ ξ₀, g ξ₀ = sSup (Set.range g) := by
  obtain ⟨ξ₀, hgr⟩ := exists_isGreatest_of_hasCompactSupport hg_cont hg_supp hg_nonneg
  have hsup : sSup (Set.range g) = g ξ₀ := hgr.csSup_eq
  exact ⟨by rw [hsup]; exact hg_nonneg ξ₀, fun x ↦ by rw [hsup]; exact hgr.2 ⟨x, rfl⟩,
    ⟨ξ₀, hsup.symm⟩⟩

private lemma sSup_range_pos_of_ne_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_nz : ∃ x, g x ≠ 0) : 0 < sSup (Set.range g) := by
  obtain ⟨-, hle, -⟩ := sSup_range_nonneg_le hg_cont hg_supp hg_nonneg
  obtain ⟨x₀, hx₀⟩ := hg_nz
  exact lt_of_lt_of_le (lt_of_le_of_ne (hg_nonneg x₀) (Ne.symm hx₀)) (hle x₀)

private lemma sSup_range_abs_lagrangian_channel {g a X : ℝ → ℝ} {t : ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (ht0 : 0 ≤ t) (htM : t * sSup (Set.range g) < 1)
    (hsurj : Function.Surjective X) (hlag : ∀ ξ, a (X ξ) = g ξ / (1 - t * g ξ)) :
    sSup (Set.range (fun x ↦ |a x|)) = sSup (Set.range g) / (1 - t * sSup (Set.range g)) := by
  obtain ⟨hM0, hle, ⟨ξ₀, hξ₀⟩⟩ := sSup_range_nonneg_le hg_cont hg_supp hg_nonneg
  set M := sSup (Set.range g)
  have hdenM : 0 < 1 - t * M := sub_pos.mpr htM
  have hgr : IsGreatest (Set.range (fun x ↦ |a x|)) (M / (1 - t * M)) := by
    refine ⟨⟨X ξ₀, ?_⟩, ?_⟩
    · dsimp only; rw [hlag ξ₀, hξ₀, abs_of_nonneg (div_nonneg hM0 hdenM.le)]
    · rintro _ ⟨x, rfl⟩
      obtain ⟨ξ, rfl⟩ := hsurj x
      have hdenξ : 0 < 1 - t * g ξ := by nlinarith [hle ξ]
      dsimp only; rw [hlag ξ, abs_of_nonneg (div_nonneg (hg_nonneg ξ) hdenξ.le),
        div_le_div_iff₀ hdenξ hdenM]
      nlinarith [hle ξ]
  exact hgr.csSup_eq

private lemma tendsto_riccati_peak_atTop {M : ℝ} (hM : 0 < M) :
    Tendsto (fun t : ℝ ↦ M / (1 - t * M)) (𝓝[<] M⁻¹) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t * M) (𝓝[<] M⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦ 1 - t * M) := by fun_prop
      have hval : 1 - M⁻¹ * M = 0 := by field_simp [hM.ne']; ring
      simpa [hval] using (hcont.continuousAt (x := M⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < M⁻¹)
      have hlt : t * M < 1 := by
        calc t * M < M⁻¹ * M := mul_lt_mul_of_pos_right ht hM
          _ = 1 := inv_mul_cancel₀ hM.ne'
      exact sub_pos.mpr hlt
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hM

private lemma denom_pos_of_lt_inv {A₀ t y : ℝ} (hA : 0 < A₀) (ht : t < A₀⁻¹)
    (hy0 : 0 ≤ y) (hyA : y ≤ A₀) : 0 < 1 - t * y := by
  by_cases ht0 : t ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg ht0 hy0]
  · push Not at ht0
    have h1 : t * A₀ < 1 := by
      calc t * A₀ < A₀⁻¹ * A₀ := mul_lt_mul_of_pos_right ht hA
        _ = 1 := inv_mul_cancel₀ hA.ne'
    nlinarith

/-- Algebraic denominator identity for the same-data positive-sign problem:
`|1 - s (1 + i)|^2 = 2 (s - 1/2)^2 + 1/2 \ge 1/2` for all real `s`. -/
theorem sameData_pos_denom_norm_sq (s : ℝ) :
    ‖(1 : ℂ) - (s : ℂ) * (1 + Complex.I)‖ ^ 2 = 2 * (s - 1 / 2) ^ 2 + 1 / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- **Same-data global classical existence (`\sigma = c^2`, `\nu = 0`)**:
For smooth compactly supported `f` and `c > 0`, the swirling initial datum `q_0 = c f`, `u_0 = f`
yields a global `C^\infty` solution `(u, q, V)` (and recovered 1D Hou--Li solution
`(u, \psi, \omega)`) on all of `\mathbb{R}` (hence for every finite `t \ge 0`). -/
theorem sameData_pos_global {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    ∃ (u q V ψ ω : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (univ ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q) (univ ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (univ ×ˢ univ) ∧
      IsQVelocityModel (c ^ 2) 0 univ u q V ∧
      IsHouLiModel (c ^ 2) 0 univ u ψ ω ∧
      q 0 = (fun x ↦ c * f x) ∧
      u 0 = f ∧
      (∀ t, HasCompactSupport (u t) ∧ HasCompactSupport (q t)) ∧
      (∀ t, ∃ B, ∀ x, |V t x| ≤ B) := by
  let Z₀ : ℝ → ℂ := fun ξ ↦ ((c * f ξ : ℝ) : ℂ) * (1 + Complex.I)
  have hZ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) Z₀ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hf_smooth)).mul contDiff_const
  have hZ₀_supp : HasCompactSupport Z₀ :=
    hf_supp.comp_left (g := fun y : ℝ ↦ ((c * y : ℝ) : ℂ) * (1 + Complex.I)) (by simp)
  have hdenom : ∀ t ∈ (univ : Set ℝ), ∀ ξ, 1 - (t : ℂ) * Z₀ ξ ≠ 0 := fun t _ ξ h0 ↦ by
    have hsq : ‖(1 : ℂ) - (t : ℂ) * Z₀ ξ‖ ^ 2 = 2 * (t * c * f ξ - 1 / 2) ^ 2 + 1 / 2 := by
      have heq : (1 : ℂ) - (t : ℂ) * Z₀ ξ =
          (1 : ℂ) - ((t * c * f ξ : ℝ) : ℂ) * (1 + Complex.I) := by simp [Z₀, mul_assoc]
      rw [heq, sameData_pos_denom_norm_sq]
    have hpos : 0 < ‖(1 : ℂ) - (t : ℂ) * Z₀ ξ‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (t * c * f ξ - 1 / 2)]
    simp [h0] at hpos
  obtain ⟨u, q, V, ψ, ω, hu_s, hq_s, hV_s, hqv, hhl, hu0, hq0, hsupp, hbdd⟩ :=
    exists_inviscid_pos_houLi_of_lagrangian hc.ne' isOpen_univ (mem_univ 0)
      hZ₀_smooth hZ₀_supp hdenom
  exact ⟨u, q, V, ψ, ω, hu_s, hq_s, hV_s, hqv, hhl, funext fun x ↦ by simp [hq0, Z₀],
    funext fun x ↦ by simp [hu0, Z₀, hc.ne'],
    fun t ↦ hsupp t (mem_univ t), fun t ↦ hbdd t (mem_univ t)⟩

/-- **Same-data finite-time blowup for the reversed response sign (`\sigma = -c^2`, `\nu = 0`)**:
For smooth compactly supported nonnegative nonzero `f` and `c > 0`, with exact blowup time
`T_* = (2 c \|f\|_\infty)^{-1}`:
1. `T_* > 0`;
2. there exists a `C^\infty` solution `(u, q, V)` (and recovered 1D Hou--Li solution
   `(u, \psi, \omega)`) on `(-\infty, T_*)` (containing `[0, T_*)`) with `q(0) = c f`, `u(0) = f`,
   vanishing negative channel `a_- = q - c u = 0`, exact peak formula
   `\|a_+(t)\|_\infty = 2 c \|f\|_\infty / (1 - 2 c \|f\|_\infty t)` on `[0, T_*)`, and
   `\|a_+(t)\|_\infty \to \infty` as `t \uparrow T_*`;
3. no classical inviscid two-channel solution with a characteristic flow and initial data
   `(2 c f, 0)` can exist on any interval containing `[0, T_*]`. -/
theorem sameData_neg_blowup {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nz : ∃ x, f x ≠ 0) :
    let Tstar : ℝ := (2 * c * sSup (Set.range f))⁻¹
    0 < Tstar ∧
      (∃ (u q V ψ ω : ℝ → ℝ → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Iio Tstar ×ˢ univ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q) (Iio Tstar ×ˢ univ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (Iio Tstar ×ˢ univ) ∧
        IsQVelocityModel (-(c ^ 2)) 0 (Iio Tstar) u q V ∧
        IsHouLiModel (-(c ^ 2)) 0 (Iio Tstar) u ψ ω ∧
        q 0 = (fun x ↦ c * f x) ∧
        u 0 = f ∧
        (∀ t x, negChannelOfQU c q u t x = 0) ∧
        (∀ t ∈ Ico 0 Tstar,
          sSup (Set.range (fun x ↦ |posChannelOfQU c q u t x|)) =
            (2 * c * sSup (Set.range f)) / (1 - t * (2 * c * sSup (Set.range f)))) ∧
        Tendsto (fun t ↦ sSup (Set.range (fun x ↦ |posChannelOfQU c q u t x|)))
          (𝓝[<] Tstar) atTop) ∧
      (∀ T : Set ℝ, Icc 0 Tstar ⊆ T →
        ¬ ∃ (aPos aNeg V X : ℝ → ℝ → ℝ),
          IsTwoChannelModel 0 T aPos aNeg V ∧
          IsCharacteristicFlow V T X ∧
          aPos 0 = (fun x ↦ 2 * c * f x) ∧
          aNeg 0 = (fun _ ↦ 0) ∧
          (∀ ξ, ∀ s ∈ Icc 0 Tstar,
            DifferentiableAt ℝ (Function.uncurry aPos) (s, X s ξ) ∧
            DifferentiableAt ℝ (Function.uncurry aNeg) (s, X s ξ))) := by
  intro Tstar
  let aPos₀ : ℝ → ℝ := fun x ↦ 2 * c * f x
  obtain ⟨-, hfle, ⟨ξmax, hξmax⟩⟩ := sSup_range_nonneg_le hf_smooth.continuous hf_supp hf_nonneg
  have hM_pos : 0 < 2 * c * sSup (Set.range f) :=
    mul_pos (by positivity) (sSup_range_pos_of_ne_zero hf_smooth.continuous hf_supp hf_nonneg hf_nz)
  have hT_pos : 0 < Tstar := inv_pos.mpr hM_pos
  have haPos₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aPos₀ := contDiff_const.mul hf_smooth
  have haPos₀_supp : HasCompactSupport aPos₀ :=
    hf_supp.comp_left (g := fun y ↦ 2 * c * y) (mul_zero _)
  have haPos₀_nonneg : ∀ x, 0 ≤ aPos₀ x := fun x ↦ mul_nonneg (by positivity) (hf_nonneg x)
  have hsup_eq : sSup (Set.range aPos₀) = 2 * c * sSup (Set.range f) :=
    (IsGreatest.csSup_eq ⟨⟨ξmax, by simp [aPos₀, hξmax]⟩, by
      rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hfle x) (by positivity)⟩)
  let aNeg₀ : ℝ → ℝ := fun _ ↦ 0
  have hdenom : ∀ t ∈ Iio Tstar, ∀ ξ, 0 < 1 - t * aPos₀ ξ ∧ 0 < 1 - t * aNeg₀ ξ :=
    fun t ht ξ ↦ ⟨denom_pos_of_lt_inv hM_pos ht (haPos₀_nonneg ξ)
      (mul_le_mul_of_nonneg_left (hfle ξ) (by positivity)), by simp [aNeg₀]⟩
  obtain ⟨aPos, aNeg, V, X, hp_s, hn_s, hV_s, -, -, hqv, hhl, ⟨hp0, hn0⟩, hp_lag, -,
    hX_mb, haNeg_zero⟩ :=
    exists_inviscid_neg_houLi_of_lagrangian hc.ne' isOpen_Iio hT_pos haPos₀_smooth
      (contDiff_const (c := (0 : ℝ))) haPos₀_supp (HasCompactSupport.zero : HasCompactSupport aNeg₀)
      hdenom
  let u := uOfChannels c aPos aNeg
  let q := qOfChannels aPos aNeg
  have hpos_eq : ∀ t x, posChannelOfQU c q u t x = aPos t x := fun t x ↦ by
    simp only [posChannelOfQU_apply, q, u, qOfChannels_apply, uOfChannels_apply]
    field_simp [hc.ne']; ring
  have hneg_eq : ∀ t x, negChannelOfQU c q u t x = 0 := fun t x ↦ by
    simp only [negChannelOfQU_apply, q, u, qOfChannels_apply, uOfChannels_apply,
      haNeg_zero (fun _ ↦ rfl) t x]
    field_simp [hc.ne']; ring
  have hpeak : ∀ t ∈ Ico 0 Tstar,
      sSup (Set.range (fun x ↦ |posChannelOfQU c q u t x|)) =
        (2 * c * sSup (Set.range f)) / (1 - t * (2 * c * sSup (Set.range f))) := fun t ht ↦ by
    have hlt : t * sSup (Set.range aPos₀) < 1 := by
      rw [hsup_eq]
      calc t * (2 * c * sSup (Set.range f)) < Tstar * (2 * c * sSup (Set.range f)) :=
            mul_lt_mul_of_pos_right ht.2 hM_pos
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    have hch := sSup_range_abs_lagrangian_channel haPos₀_smooth.continuous
      haPos₀_supp haPos₀_nonneg ht.1 hlt (hX_mb t ht.2).2.2 (hp_lag t ht.2)
    rw [show (fun x ↦ |posChannelOfQU c q u t x|) = fun x ↦ |aPos t x| from
      funext fun x ↦ by rw [hpos_eq], hch, hsup_eq]
  have hblow : Tendsto (fun t ↦ sSup (Set.range (fun x ↦ |posChannelOfQU c q u t x|)))
      (𝓝[<] Tstar) atTop :=
    (tendsto_riccati_peak_atTop hM_pos).congr'
      (by filter_upwards [Ico_mem_nhdsLT hT_pos] with t ht; exact (hpeak t ht).symm)
  have hu_s : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Iio Tstar ×ˢ univ) :=
    ((hp_s.sub hn_s).div_const (2 * c)).congr fun ⟨t, x⟩ _ ↦ uOfChannels_apply c aPos aNeg t x
  have hq_s : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q) (Iio Tstar ×ˢ univ) :=
    ((hp_s.add hn_s).div_const 2).congr fun ⟨t, x⟩ _ ↦ qOfChannels_apply aPos aNeg t x
  refine ⟨hT_pos, ⟨u, q, V, fun s y ↦ V s y / 2, fun s y ↦ -spaceDeriv q s y,
    hu_s, hq_s, hV_s, hqv, hhl,
    (funext fun x ↦ by simp [q, qOfChannels_apply, hp0, hn0, aPos₀]; ring),
    (funext fun x ↦ by simp [u, uOfChannels_apply, hp0, hn0, aPos₀]; field_simp [hc.ne']),
    hneg_eq, hpeak, hblow⟩, ?_⟩
  intro T hsub ⟨aP, aN, Vel, Xf, hsol, hfl, hP0, _, hreg⟩
  obtain ⟨hnep, -, -, -⟩ := lagrangian_neg_channels_values hsol hfl hT_pos.le hsub ξmax
    (fun s hs ↦ (hreg ξmax s hs).1) (fun s hs ↦ (hreg ξmax s hs).2)
  apply hnep
  rw [hP0]; dsimp only [Tstar]; rw [hξmax]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ hM_pos.ne').symm

end SameDataComparison

section InviscidBlowup

/-- **Exact inviscid blowup time for nonnegative compactly supported two-channel data**:
Let `c > 0` and let `a_{+,0}, a_{-,0} \in C_c^\infty(\mathbb{R})` be nonnegative and not both
identically zero. Set `A_0 = \max\{\|a_{+,0}\|_\infty, \|a_{-,0}\|_\infty\}` and
`T_* = A_0^{-1}`. Then:
1. `A_0 > 0` and `T_* > 0`;
2. there exists a `C^\infty` inviscid two-channel solution `(a_+, a_-, V)` with characteristic flow
   `X` on `(-\infty, T_*)` (containing `[0, T_*)`), whose recovered `(u, \psi, \omega)` solves the
   1D Hou--Li model with `\sigma = -c^2`, `\nu = 0`, and whose combined `L^\infty` amplitude
   `\|a_+(t)\|_\infty + \|a_-(t)\|_\infty` diverges to `+\infty` as `t \uparrow T_*`;
3. no classical inviscid two-channel solution with a characteristic flow and initial data
   `(a_{+,0}, a_{-,0})` can exist on any time set containing `[0, T_*]`. -/
theorem inviscid_cone_blowup {c : ℝ} (hc : 0 < c) {aPos₀ aNeg₀ : ℝ → ℝ}
    (hp₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aPos₀) (hn₀_smooth : ContDiff ℝ (⊤ : ℕ∞) aNeg₀)
    (hp₀_supp : HasCompactSupport aPos₀) (hn₀_supp : HasCompactSupport aNeg₀)
    (hp₀_nonneg : ∀ x, 0 ≤ aPos₀ x) (hn₀_nonneg : ∀ x, 0 ≤ aNeg₀ x)
    (hnz : (∃ x, aPos₀ x ≠ 0) ∨ (∃ x, aNeg₀ x ≠ 0)) :
    let A₀ : ℝ := max (sSup (Set.range aPos₀)) (sSup (Set.range aNeg₀))
    let Tstar : ℝ := A₀⁻¹
    (0 < A₀ ∧ 0 < Tstar) ∧
      (∃ (aPos aNeg V X : ℝ → ℝ → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (Iio Tstar ×ˢ univ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (Iio Tstar ×ˢ univ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (Iio Tstar ×ˢ univ) ∧
        IsTwoChannelModel 0 (Iio Tstar) aPos aNeg V ∧
        IsCharacteristicFlow V (Iio Tstar) X ∧
        IsHouLiModel (-(c ^ 2)) 0 (Iio Tstar) (uOfChannels c aPos aNeg) (fun s y ↦ V s y / 2)
          (fun s y ↦ -spaceDeriv (qOfChannels aPos aNeg) s y) ∧
        (aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀) ∧
        Tendsto
          (fun t ↦ sSup (Set.range (fun x ↦ |aPos t x|)) + sSup (Set.range (fun x ↦ |aNeg t x|)))
          (𝓝[<] Tstar) atTop) ∧
      (∀ T : Set ℝ, Icc 0 Tstar ⊆ T →
        ¬ ∃ (aPos aNeg V X : ℝ → ℝ → ℝ),
          IsTwoChannelModel 0 T aPos aNeg V ∧
          IsCharacteristicFlow V T X ∧
          aPos 0 = aPos₀ ∧
          aNeg 0 = aNeg₀ ∧
          (∀ ξ, ∀ s ∈ Icc 0 Tstar,
            DifferentiableAt ℝ (Function.uncurry aPos) (s, X s ξ) ∧
            DifferentiableAt ℝ (Function.uncurry aNeg) (s, X s ξ))) := by
  intro A₀ Tstar
  set Mp : ℝ := sSup (Set.range aPos₀)
  set Mn : ℝ := sSup (Set.range aNeg₀)
  obtain ⟨hMp0, hple, ⟨ξp, hξp⟩⟩ := sSup_range_nonneg_le hp₀_smooth.continuous hp₀_supp hp₀_nonneg
  obtain ⟨hMn0, hnle, ⟨ξn, hξn⟩⟩ := sSup_range_nonneg_le hn₀_smooth.continuous hn₀_supp hn₀_nonneg
  have hA₀_pos : 0 < A₀ := by
    rcases hnz with hpnz | hnnz
    · exact lt_of_lt_of_le
        (sSup_range_pos_of_ne_zero hp₀_smooth.continuous hp₀_supp hp₀_nonneg hpnz)
        (le_max_left Mp Mn)
    · exact lt_of_lt_of_le
        (sSup_range_pos_of_ne_zero hn₀_smooth.continuous hn₀_supp hn₀_nonneg hnnz)
        (le_max_right Mp Mn)
  have hT_pos : 0 < Tstar := inv_pos.mpr hA₀_pos
  have hdenom : ∀ t ∈ Iio Tstar, ∀ ξ, 0 < 1 - t * aPos₀ ξ ∧ 0 < 1 - t * aNeg₀ ξ :=
    fun t ht ξ ↦ ⟨denom_pos_of_lt_inv hA₀_pos ht (hp₀_nonneg ξ) ((hple ξ).trans (le_max_left _ _)),
      denom_pos_of_lt_inv hA₀_pos ht (hn₀_nonneg ξ) ((hnle ξ).trans (le_max_right _ _))⟩
  obtain ⟨aPos, aNeg, V, X, hp_s, hn_s, hV_s, hmodel, hflow, -, hhl, hinit, hp_lag, hn_lag,
    hX_mb, -⟩ :=
    exists_inviscid_neg_houLi_of_lagrangian hc.ne' isOpen_Iio hT_pos hp₀_smooth hn₀_smooth
      hp₀_supp hn₀_supp hdenom
  have hblow : Tendsto
      (fun t ↦ sSup (Set.range (fun x ↦ |aPos t x|)) + sSup (Set.range (fun x ↦ |aNeg t x|)))
      (𝓝[<] Tstar) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] Tstar) ?_ (tendsto_riccati_peak_atTop hA₀_pos)
    filter_upwards [Ico_mem_nhdsLT hT_pos] with t ht
    have h1 : t * A₀ < 1 := by
      calc t * A₀ < Tstar * A₀ := mul_lt_mul_of_pos_right ht.2 hA₀_pos
        _ = 1 := inv_mul_cancel₀ hA₀_pos.ne'
    have hdp : 0 < 1 - t * Mp := by nlinarith [ht.1, le_max_left Mp Mn]
    have hdn : 0 < 1 - t * Mn := by nlinarith [ht.1, le_max_right Mp Mn]
    have hpp := sSup_range_abs_lagrangian_channel hp₀_smooth.continuous hp₀_supp hp₀_nonneg
      ht.1 (sub_pos.mp hdp) (hX_mb t ht.2).2.2 (hp_lag t ht.2)
    have hpn := sSup_range_abs_lagrangian_channel hn₀_smooth.continuous hn₀_supp hn₀_nonneg
      ht.1 (sub_pos.mp hdn) (hX_mb t ht.2).2.2 (hn_lag t ht.2)
    rw [hpp, hpn]
    rcases max_choice Mp Mn with hmax | hmax
    · have hA : A₀ = Mp := hmax
      rw [hA]; linarith [div_nonneg hMn0 hdn.le]
    · have hA : A₀ = Mn := hmax
      rw [hA]; linarith [div_nonneg hMp0 hdp.le]
  refine ⟨⟨hA₀_pos, hT_pos⟩, ⟨aPos, aNeg, V, X, hp_s, hn_s, hV_s, hmodel, hflow, hhl, hinit,
    hblow⟩, ?_⟩
  intro T hsub ⟨aP, aN, Vel, Xf, hsol, hfl, hP0, hN0, hreg⟩
  rcases max_choice Mp Mn with hmax | hmax
  · obtain ⟨hnep, -, -, -⟩ := lagrangian_neg_channels_values hsol hfl hT_pos.le hsub ξp
      (fun s hs ↦ (hreg ξp s hs).1) (fun s hs ↦ (hreg ξp s hs).2)
    have hA : A₀ = Mp := hmax
    apply hnep; rw [hP0, hξp]; dsimp only [Tstar]; rw [hA]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ (hA ▸ hA₀_pos).ne').symm
  · obtain ⟨-, hnen, -, -⟩ := lagrangian_neg_channels_values hsol hfl hT_pos.le hsub ξn
      (fun s hs ↦ (hreg ξn s hs).1) (fun s hs ↦ (hreg ξn s hs).2)
    have hA : A₀ = Mn := hmax
    apply hnen; rw [hN0, hξn]; dsimp only [Tstar]; rw [hA]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ (hA ▸ hA₀_pos).ne').symm

end InviscidBlowup

section Witnesses

/-- Intended-domain witness: a canonical `C_c^\infty(\mathbb{R})` bump function satisfies all
hypotheses of the same-data global existence and exact finite-time blowup theorems with
`\|f\|_\infty = 1`. -/
theorem sameData_bump_witness :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧
      (∃ x, f x ≠ 0) ∧
      sSup (Set.range f) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun _ ↦ b.nonneg,
    ⟨0, by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]⟩, ?_⟩
  exact IsGreatest.csSup_eq
    ⟨⟨0, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)⟩,
      by rintro _ ⟨x, rfl⟩; exact b.le_one⟩

end Witnesses

end Papers.arxiv_2604_09949

end

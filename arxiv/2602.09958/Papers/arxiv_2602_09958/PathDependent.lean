module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2602_09958.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2602_09958.TaylorFactorization

/-!
# Path-Dependent Complex l'Hôpital Rule and 1D Complex Quotients

This module formalizes Lemma 4 (`lem:ComplexQuotient1D`), Theorem 3 (`thm:PathDependentlHopital`,
`eq:PathDependentlHopital`), and Appendix D (`app:proof_PathDependentlHopital`) of Albert Chern
and Sadashige Ishida, *l'Hôpital rules for complex-valued functions in higher dimensions*
(`arXiv:2602.09958v1`), at full `C^k` (`k : ℕ∞`, `1 ≤ k`, including `k = ∞`) generality
(Section 5, `sec:Generalizations`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_09958.complex_quotient_oneD_contDiff`,
  `Papers.arxiv_2602_09958.complex_quotient_oneD_smooth`: 1D complex quotient theorem
  (`lem:ComplexQuotient1D`) at `C^k → C^{k - 1}` and `C^∞ → C^∞` regularity.
- `Papers.arxiv_2602_09958.tendsto_comp_div_id_eq_fderiv`,
  `Papers.arxiv_2602_09958.path_dependent_lhopital_limit`,
  `Papers.arxiv_2602_09958.path_dependent_lhopital_limit_matrix`: directional limit of `f / g`
  along a transversal path (`thm:PathDependentlHopital`, `eq:PathDependentlHopital`).
- `Papers.arxiv_2602_09958.path_dependent_lhopital_local_contDiff`,
  `Papers.arxiv_2602_09958.path_dependent_lhopital_local_smooth`,
  `Papers.arxiv_2602_09958.path_dependent_lhopital_global_contDiff`,
  `Papers.arxiv_2602_09958.path_dependent_lhopital_global_smooth`: sharp local and global
  regularity of `(f ∘ γ) / (g ∘ γ)` along transversal paths.
- `Papers.arxiv_2602_09958.counterF`, `Papers.arxiv_2602_09958.counterG`,
  `Papers.arxiv_2602_09958.counterPath`,
  `Papers.arxiv_2602_09958.path_dependent_lhopital_global_counterexample`: smooth counterexample
  showing that transversality at `t = 0` alone does not yield a continuous quotient on `(-ε, ε)`.

## Source correspondence

- Appendix D, Lemma 4 (`lem:ComplexQuotient1D`, lines 496–501):
  `complex_quotient_oneD_contDiff`, `complex_quotient_oneD_smooth`.
- Section 3, Theorem 3 (`thm:PathDependentlHopital`, `eq:PathDependentlHopital`, lines 242–250)
  and Appendix D (`app:proof_PathDependentlHopital`, lines 503–508):
  `tendsto_comp_div_id_eq_fderiv`, `path_dependent_lhopital_limit`,
  `path_dependent_lhopital_limit_matrix`, `path_dependent_lhopital_local_contDiff`,
  `path_dependent_lhopital_global_contDiff`, `path_dependent_lhopital_global_counterexample`.

## Formalization Notes

In `arXiv:2602.09958v1`, the "Moreover" clause of Theorem 3 (`thm:PathDependentlHopital`,
line 249) asserts a smooth nowhere-vanishing quotient `φ ∈ C^∞((-ε, ε); ℂ)` on the entire
interval `(-ε, ε)` assuming transversality of `γ` only at `t = 0`. If `γ` revisits the zero set
at another time `t₁ ∈ (-ε, ε)` non-transversally, `f ∘ γ` and `g ∘ γ` need not admit a continuous
quotient on `(-ε, ε)`. `path_dependent_lhopital_global_counterexample` constructs an explicit
smooth counterexample on `ℝ²` (`ε = 2`), while `path_dependent_lhopital_local_contDiff` and
`path_dependent_lhopital_global_contDiff` establish the sharp local and global statements.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace Papers.arxiv_2602_09958

private lemma enat_sub_one_le (k : ℕ∞) : ((k - 1 : ℕ∞) : ℕ∞ω) ≤ (k : ℕ∞ω) := by
  cases k with
  | top => simp
  | coe n => norm_cast; exact Nat.sub_le n 1

/-! ### 1D Complex Quotient Theorem -/

/-- **1D complex quotient theorem at `C^k` regularity**: if `f, g : ℝ → ℂ` are `C^k` (`1 ≤ k`) on
an open set `I ⊆ ℝ` with simple zeros and a common zero set, then there exists a nowhere-vanishing
`φ ∈ C^{k - 1}(I; ℂ)` such that `f t = g t * φ t` on `I` and `φ t = deriv f t / deriv g t` at every
common zero `t ∈ I`. -/
theorem complex_quotient_oneD_contDiff {I : Set ℝ} (hI : IsOpen I) {k : ℕ∞} (hk : 1 ≤ k)
    {f g : ℝ → ℂ} (hf : ContDiffOn ℝ k f I) (hg : ContDiffOn ℝ k g I)
    (hfs : HasComplexSimpleZeros1D f I) (hgs : HasComplexSimpleZeros1D g I)
    (hzero : zeroSet f I = zeroSet g I) :
    ∃ φ : ℝ → ℂ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ I ∧
        (∀ t ∈ I, φ t ≠ 0) ∧
        (∀ t ∈ I, f t = g t * φ t) ∧
        (∀ t ∈ I, f t = 0 → φ t = deriv f t / deriv g t) := by
  classical
  let φ : ℝ → ℂ := fun t ↦ if f t = 0 then deriv f t / deriv g t else f t / g t
  have hzero_iff := zeroSet_eq_iff.mp hzero
  have hfs' := hasComplexSimpleZeros1D_iff.mp hfs
  have hgs' := hasComplexSimpleZeros1D_iff.mp hgs
  refine ⟨φ, ?_, ?_, ?_, fun _ _ hft ↦ ite_eq_left_iff.mpr fun h ↦ absurd hft h⟩
  · intro a ha
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hfa : f a = 0
    · have hga : g a = 0 := (hzero_iff a ha).mp hfa
      have hdfa : deriv f a ≠ 0 := hfs' a ha hfa
      have hdga : deriv g a ≠ 0 := hgs' a ha hga
      obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.mp hI a ha
      have haB : a ∈ Metric.ball a r := Metric.mem_ball_self hr
      obtain ⟨F, hF_cd, hF_eq, hF_deriv⟩ := complex_whitney_oneD_factorization_at
        Metric.isOpen_ball (convex_ball a r) haB hk (hf.mono hrI)
      obtain ⟨G, hG_cd, hG_eq, hG_deriv⟩ := complex_whitney_oneD_factorization_at
        Metric.isOpen_ball (convex_ball a r) haB hk (hg.mono hrI)
      have hFa : F a = deriv f a := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hF_deriv 0 (by simpa using hk)
      have hGa : G a = deriv g a := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hG_deriv 0 (by simpa using hk)
      have hF_at := hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds haB)
      have hG_at := hG_cd.contDiffAt (Metric.isOpen_ball.mem_nhds haB)
      have hev : φ =ᶠ[𝓝 a] fun t ↦ F t * (G t)⁻¹ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds haB,
          hF_at.continuousAt.eventually_ne (hFa.symm ▸ hdfa)] with t htB hFt
        by_cases hta : t = a
        · subst hta; simp [φ, hfa, hFa, hGa, div_eq_mul_inv]
        · have hsub : (t - a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hta
          have hft_eq : f t = (t - a : ℂ) * F t := by simpa [hfa] using hF_eq t htB
          have hgt_eq : g t = (t - a : ℂ) * G t := by simpa [hga] using hG_eq t htB
          have hft_ne : f t ≠ 0 := hft_eq ▸ mul_ne_zero hsub hFt
          simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hft_ne, hft_eq, hgt_eq,
            ← div_eq_mul_inv]
          exact mul_div_mul_left (F t) (G t) hsub
      exact (hF_at.mul (hG_at.inv (hGa.symm ▸ hdga))).congr_of_eventuallyEq hev
    · have hga : g a ≠ 0 := mt (hzero_iff a ha).mpr hfa
      have hf_at := (hf.of_le (enat_sub_one_le k)).contDiffAt (hI.mem_nhds ha)
      have hg_at := (hg.of_le (enat_sub_one_le k)).contDiffAt (hI.mem_nhds ha)
      refine (hf_at.mul (hg_at.inv hga)).congr_of_eventuallyEq ?_
      filter_upwards [hf_at.continuousAt.eventually_ne hfa] with t hft
      simp [φ, hft, div_eq_mul_inv]
  · intro t ht
    by_cases hft : f t = 0
    · simp only [φ, ite_eq_left_iff.mpr fun h ↦ absurd hft h]
      exact div_ne_zero (hfs' t ht hft) (hgs' t ht ((hzero_iff t ht).mp hft))
    · simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hft]
      exact div_ne_zero hft (mt (hzero_iff t ht).mpr hft)
  · intro t ht
    by_cases hft : f t = 0
    · simp [hft, (hzero_iff t ht).mp hft]
    · simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hft]
      exact (mul_div_cancel₀ (f t) (mt (hzero_iff t ht).mpr hft)).symm

/-- **Smooth 1D complex quotient theorem**: `C^∞` specialization of
`complex_quotient_oneD_contDiff`. -/
theorem complex_quotient_oneD_smooth {I : Set ℝ} (hI : IsOpen I)
    {f g : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I)
    (hfs : HasComplexSimpleZeros1D f I) (hgs : HasComplexSimpleZeros1D g I)
    (hzero : zeroSet f I = zeroSet g I) :
    ∃ φ : ℝ → ℂ,
      ContDiffOn ℝ ∞ φ I ∧
        (∀ t ∈ I, φ t ≠ 0) ∧
        (∀ t ∈ I, f t = g t * φ t) ∧
        (∀ t ∈ I, f t = 0 → φ t = deriv f t / deriv g t) := by
  simpa using complex_quotient_oneD_contDiff hI (k := (⊤ : ℕ∞)) le_top hf hg hfs hgs hzero

/-! ### Path-Dependent Complex l'Hôpital Rule -/

/-- Directional difference-quotient limit along a differentiable path through a zero:
`lim_{t → 0} g (γ t) / t = fderiv ℝ g (γ 0) (deriv γ 0)`. -/
theorem tendsto_comp_div_id_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {γ : ℝ → E}
    (hg : DifferentiableAt ℝ g (γ 0)) (hγ : DifferentiableAt ℝ γ 0) (hg0 : g (γ 0) = 0) :
    Tendsto (fun t : ℝ ↦ g (γ t) / (t : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℝ g (γ 0) (deriv γ 0))) := by
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g (γ 0) (deriv γ 0)) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).congr fun t ↦ ?_
  simp [Function.comp_apply, hg0, Complex.real_smul, div_eq_inv_mul]

section PathDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Path-dependent complex l'Hôpital rule — directional limit**: for `C¹` functions `f, g : E → ℂ`
with simple zeros and a common zero set `Γ`, along any path `γ` differentiable at `0` with
`γ 0 ∈ Γ` and transversal velocity `g'γ = fderiv ℝ g (γ 0) (deriv γ 0) ≠ 0`, the ratio
`f (γ t) / g (γ t)` converges as `t → 0` to `g'γ⁻¹ * derivRatio f g (γ 0) g'γ`. -/
theorem path_dependent_lhopital_limit {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ_maps : Set.MapsTo γ (Set.Ioo (-ε) ε) Ω) (hγ_diff : DifferentiableAt ℝ γ 0)
    (hγ0 : f (γ 0) = 0) (htrans : fderiv ℝ g (γ 0) (deriv γ 0) ≠ 0) :
    Tendsto (fun t ↦ f (γ t) / g (γ t)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((fderiv ℝ g (γ 0) (deriv γ 0))⁻¹ *
        derivRatio f g (γ 0) (fderiv ℝ g (γ 0) (deriv γ 0)))) := by
  have hγ0_Ω : γ 0 ∈ Ω := hγ_maps ⟨neg_lt_zero.mpr hε, hε⟩
  have hg0 : g (γ 0) = 0 := ((zeroSet_eq_iff.mp hzero) (γ 0) hγ0_Ω).mp hγ0
  have hf_diff := (hf.contDiffAt (hΩ.mem_nhds hγ0_Ω)).differentiableAt one_ne_zero
  have hg_diff := (hg.contDiffAt (hΩ.mem_nhds hγ0_Ω)).differentiableAt one_ne_zero
  have hdiv := (tendsto_comp_div_id_eq_fderiv hf_diff hγ_diff hγ0).div
    (tendsto_comp_div_id_eq_fderiv hg_diff hγ_diff hg0) htrans
  have hval := DFunLike.congr_fun
    (fderiv_eq_derivRatio_comp hΩ hf hg hfs hgs hzero hγ0_Ω hγ0) (deriv γ 0)
  rw [ContinuousLinearMap.comp_apply] at hval
  rw [hval] at hdiv
  rw [← div_eq_inv_mul]
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (by exact_mod_cast ht : (t : ℂ) ≠ 0) (f (γ t)) (g (γ t))

/-- Matrix form of `path_dependent_lhopital_limit` expressed via
`ofComplexMatrix (derivRatioMatrix f g (γ 0))`. -/
theorem path_dependent_lhopital_limit_matrix {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ_maps : Set.MapsTo γ (Set.Ioo (-ε) ε) Ω) (hγ_diff : DifferentiableAt ℝ γ 0)
    (hγ0 : f (γ 0) = 0) (htrans : fderiv ℝ g (γ 0) (deriv γ 0) ≠ 0) :
    Tendsto (fun t ↦ f (γ t) / g (γ t)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((fderiv ℝ g (γ 0) (deriv γ 0))⁻¹ *
        ofComplexMatrix (derivRatioMatrix f g (γ 0)) (fderiv ℝ g (γ 0) (deriv γ 0)))) := by
  simpa [derivRatioMatrix_def, ofComplexMatrix_toComplexMatrix] using
    path_dependent_lhopital_limit hΩ hf hg hfs hgs hzero hε hγ_maps hγ_diff hγ0 htrans

private lemma deriv_comp_nonzero_and_ratio {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → E}
    (hγ_maps : Set.MapsTo γ I Ω) (hγ : ContDiffOn ℝ 1 γ I)
    {t : ℝ} (ht : t ∈ I) (hft : f (γ t) = 0)
    (htrans : fderiv ℝ g (γ t) (deriv γ t) ≠ 0) :
    deriv (f ∘ γ) t ≠ 0 ∧ deriv (g ∘ γ) t ≠ 0 ∧
      deriv (f ∘ γ) t / deriv (g ∘ γ) t =
        (fderiv ℝ g (γ t) (deriv γ t))⁻¹ *
          ofComplexMatrix (derivRatioMatrix f g (γ t)) (fderiv ℝ g (γ t) (deriv γ t)) := by
  have hγt_Ω : γ t ∈ Ω := hγ_maps ht
  have hf_diff := (hf.contDiffAt (hΩ.mem_nhds hγt_Ω)).differentiableAt one_ne_zero
  have hg_diff := (hg.contDiffAt (hΩ.mem_nhds hγt_Ω)).differentiableAt one_ne_zero
  have hγ_diff := (hγ.contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero
  have hdf := (hf_diff.hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt).deriv
  have hdg := (hg_diff.hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt).deriv
  have hval : deriv (f ∘ γ) t = derivRatio f g (γ t) (fderiv ℝ g (γ t) (deriv γ t)) := by
    rw [hdf]
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
      (fderiv_eq_derivRatio_comp hΩ hf hg hfs hgs hzero hγt_Ω hft) (deriv γ t)
  have hbij := derivRatio_bijective hΩ hf hg hfs hgs hzero hγt_Ω hft
  refine ⟨by rw [hval]; exact fun h0 ↦ htrans (hbij.1 (h0.trans (map_zero _).symm)),
    by rwa [hdg], ?_⟩
  rw [hval, hdg, div_eq_inv_mul, derivRatioMatrix_def, ofComplexMatrix_toComplexMatrix]

/-- **Path-dependent complex l'Hôpital rule — sharp local regularity**: under transversality at
`t = 0`, there exists `0 < δ ≤ ε` and a nowhere-vanishing `φ ∈ C^{k - 1}((-δ, δ); ℂ)` such that
`f (γ t) = g (γ t) * φ t` on `(-δ, δ)` and `φ 0` equals the path-dependent l'Hôpital limit. -/
theorem path_dependent_lhopital_local_contDiff {Ω : Set E} (hΩ : IsOpen Ω)
    {k : ℕ∞} (hk : 1 ≤ k) {f g : E → ℂ}
    (hf : ContDiffOn ℝ k f Ω) (hg : ContDiffOn ℝ k g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ_maps : Set.MapsTo γ (Set.Ioo (-ε) ε) Ω) (hγ_cd : ContDiffOn ℝ k γ (Set.Ioo (-ε) ε))
    (hγ0 : f (γ 0) = 0) (htrans : fderiv ℝ g (γ 0) (deriv γ 0) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∃ φ : ℝ → ℂ,
        ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ (Set.Ioo (-δ) δ) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, φ t ≠ 0) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, f (γ t) = g (γ t) * φ t) ∧
          φ 0 = (fderiv ℝ g (γ 0) (deriv γ 0))⁻¹ *
            ofComplexMatrix (derivRatioMatrix f g (γ 0)) (fderiv ℝ g (γ 0) (deriv γ 0)) := by
  have hk1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have hf1 := hf.of_le hk1
  have hg1 := hg.of_le hk1
  have hγ1 := hγ_cd.of_le hk1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hγ0_Ω : γ 0 ∈ Ω := hγ_maps h0_mem
  have hg0 : g (γ 0) = 0 := ((zeroSet_eq_iff.mp hzero) (γ 0) hγ0_Ω).mp hγ0
  have hne_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g (γ t) / (t : ℂ) ≠ 0 :=
    (tendsto_comp_div_id_eq_fderiv
      ((hg1.contDiffAt (hΩ.mem_nhds hγ0_Ω)).differentiableAt one_ne_zero)
      ((hγ1.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).differentiableAt one_ne_zero)
      hg0).eventually_ne htrans
  obtain ⟨r, hr, hr_ne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne_ev)
  let δ : ℝ := min ε r
  have hδ_pos : 0 < δ := lt_min hε hr
  have hδ_le : δ ≤ ε := min_le_left ε r
  have hδ_sub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := Set.Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  have h0_δ : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hmaps_δ : Set.MapsTo γ (Set.Ioo (-δ) δ) Ω := hγ_maps.mono_left hδ_sub
  have hg_only_zero : ∀ t ∈ Set.Ioo (-δ) δ, g (γ t) = 0 → t = 0 := by
    intro t ht hgt
    by_contra ht0
    have hdist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have hδr : δ ≤ r := min_le_right ε r
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [hgt] using hr_ne hdist ht0
  obtain ⟨hdf0, hdg0, hratio0⟩ := deriv_comp_nonzero_and_ratio hΩ hf1 hg1 hfs hgs hzero
    isOpen_Ioo hmaps_δ (hγ1.mono hδ_sub) h0_δ hγ0 htrans
  have hzero_γ : zeroSet (f ∘ γ) (Set.Ioo (-δ) δ) = zeroSet (g ∘ γ) (Set.Ioo (-δ) δ) :=
    zeroSet_eq_iff.mpr fun t ht ↦ (zeroSet_eq_iff.mp hzero) (γ t) (hmaps_δ ht)
  have hfγ_simple : HasComplexSimpleZeros1D (f ∘ γ) (Set.Ioo (-δ) δ) :=
    hasComplexSimpleZeros1D_iff.mpr fun t ht hft ↦ by
      simpa [hg_only_zero t ht (((zeroSet_eq_iff.mp hzero) (γ t) (hmaps_δ ht)).mp hft)] using hdf0
  have hgγ_simple : HasComplexSimpleZeros1D (g ∘ γ) (Set.Ioo (-δ) δ) :=
    hasComplexSimpleZeros1D_iff.mpr fun t ht hgt ↦ by simpa [hg_only_zero t ht hgt] using hdg0
  obtain ⟨φ, hφ_cd, hφ_ne, hφ_eq, hφ_zero⟩ := complex_quotient_oneD_contDiff isOpen_Ioo hk
    (hf.comp (hγ_cd.mono hδ_sub) hmaps_δ) (hg.comp (hγ_cd.mono hδ_sub) hmaps_δ)
    hfγ_simple hgγ_simple hzero_γ
  exact ⟨δ, hδ_pos, hδ_le, φ, hφ_cd, hφ_ne, hφ_eq, by rw [hφ_zero 0 h0_δ hγ0, hratio0]⟩

/-- Smooth (`k = ∞`) specialization of `path_dependent_lhopital_local_contDiff`. -/
theorem path_dependent_lhopital_local_smooth {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ_maps : Set.MapsTo γ (Set.Ioo (-ε) ε) Ω) (hγ_cd : ContDiffOn ℝ ∞ γ (Set.Ioo (-ε) ε))
    (hγ0 : f (γ 0) = 0) (htrans : fderiv ℝ g (γ 0) (deriv γ 0) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∃ φ : ℝ → ℂ,
        ContDiffOn ℝ ∞ φ (Set.Ioo (-δ) δ) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, φ t ≠ 0) ∧
          (∀ t ∈ Set.Ioo (-δ) δ, f (γ t) = g (γ t) * φ t) ∧
          φ 0 = (fderiv ℝ g (γ 0) (deriv γ 0))⁻¹ *
            ofComplexMatrix (derivRatioMatrix f g (γ 0)) (fderiv ℝ g (γ 0) (deriv γ 0)) := by
  simpa using path_dependent_lhopital_local_contDiff hΩ (k := (⊤ : ℕ∞)) le_top hf hg hfs hgs hzero
    hε hγ_maps hγ_cd hγ0 htrans

/-- **Path-dependent complex l'Hôpital rule — sharp global regularity**: if `γ` is transversal to
the common zero set at every time `t ∈ (-ε, ε)` with `f (γ t) = 0`, then there exists a
nowhere-vanishing `φ ∈ C^{k - 1}((-ε, ε); ℂ)` on the full interval `(-ε, ε)` satisfying
`f (γ t) = g (γ t) * φ t` and evaluating at `0` to the path-dependent l'Hôpital limit. -/
theorem path_dependent_lhopital_global_contDiff {Ω : Set E} (hΩ : IsOpen Ω)
    {k : ℕ∞} (hk : 1 ≤ k) {f g : E → ℂ}
    (hf : ContDiffOn ℝ k f Ω) (hg : ContDiffOn ℝ k g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ_maps : Set.MapsTo γ (Set.Ioo (-ε) ε) Ω) (hγ_cd : ContDiffOn ℝ k γ (Set.Ioo (-ε) ε))
    (hγ0 : f (γ 0) = 0)
    (htrans_all : ∀ t ∈ Set.Ioo (-ε) ε, f (γ t) = 0 → fderiv ℝ g (γ t) (deriv γ t) ≠ 0) :
    ∃ φ : ℝ → ℂ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, φ t ≠ 0) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, f (γ t) = g (γ t) * φ t) ∧
        φ 0 = (fderiv ℝ g (γ 0) (deriv γ 0))⁻¹ *
          ofComplexMatrix (derivRatioMatrix f g (γ 0)) (fderiv ℝ g (γ 0) (deriv γ 0)) := by
  have hk1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have hf1 := hf.of_le hk1
  have hg1 := hg.of_le hk1
  have hγ1 := hγ_cd.of_le hk1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hzero_γ : zeroSet (f ∘ γ) (Set.Ioo (-ε) ε) = zeroSet (g ∘ γ) (Set.Ioo (-ε) ε) :=
    zeroSet_eq_iff.mpr fun t ht ↦ (zeroSet_eq_iff.mp hzero) (γ t) (hγ_maps ht)
  have hfγ_simple : HasComplexSimpleZeros1D (f ∘ γ) (Set.Ioo (-ε) ε) :=
    hasComplexSimpleZeros1D_iff.mpr fun t ht hft ↦
      (deriv_comp_nonzero_and_ratio hΩ hf1 hg1 hfs hgs hzero isOpen_Ioo hγ_maps hγ1 ht hft
        (htrans_all t ht hft)).1
  have hgγ_simple : HasComplexSimpleZeros1D (g ∘ γ) (Set.Ioo (-ε) ε) :=
    hasComplexSimpleZeros1D_iff.mpr fun t ht hgt ↦
      have hft : f (γ t) = 0 := ((zeroSet_eq_iff.mp hzero) (γ t) (hγ_maps ht)).mpr hgt
      (deriv_comp_nonzero_and_ratio hΩ hf1 hg1 hfs hgs hzero isOpen_Ioo hγ_maps hγ1 ht hft
        (htrans_all t ht hft)).2.1
  obtain ⟨φ, hφ_cd, hφ_ne, hφ_eq, hφ_zero⟩ := complex_quotient_oneD_contDiff isOpen_Ioo hk
    (hf.comp hγ_cd hγ_maps) (hg.comp hγ_cd hγ_maps) hfγ_simple hgγ_simple hzero_γ
  refine ⟨φ, hφ_cd, hφ_ne, hφ_eq, ?_⟩
  rw [hφ_zero 0 h0_mem hγ0]
  exact (deriv_comp_nonzero_and_ratio hΩ hf1 hg1 hfs hgs hzero isOpen_Ioo hγ_maps hγ1 h0_mem hγ0
    (htrans_all 0 h0_mem hγ0)).2.2

/-- Smooth (`k = ∞`) specialization of `path_dependent_lhopital_global_contDiff`. -/
theorem path_dependent_lhopital_global_smooth {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ_maps : Set.MapsTo γ (Set.Ioo (-ε) ε) Ω) (hγ_cd : ContDiffOn ℝ ∞ γ (Set.Ioo (-ε) ε))
    (hγ0 : f (γ 0) = 0)
    (htrans_all : ∀ t ∈ Set.Ioo (-ε) ε, f (γ t) = 0 → fderiv ℝ g (γ t) (deriv γ t) ≠ 0) :
    ∃ φ : ℝ → ℂ,
      ContDiffOn ℝ ∞ φ (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, φ t ≠ 0) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, f (γ t) = g (γ t) * φ t) ∧
        φ 0 = (fderiv ℝ g (γ 0) (deriv γ 0))⁻¹ *
          ofComplexMatrix (derivRatioMatrix f g (γ 0)) (fderiv ℝ g (γ 0) (deriv γ 0)) := by
  simpa using path_dependent_lhopital_global_contDiff hΩ (k := (⊤ : ℕ∞)) le_top hf hg hfs hgs
    hzero hε hγ_maps hγ_cd hγ0 htrans_all

end PathDependent

/-! ### Counterexample to the Global Quotient Clause -/

/-- The anti-holomorphic test function `(x, y) ↦ x - i y` on `ℝ²`. -/
def counterF (p : EuclideanSpace ℝ (Fin 2)) : ℂ := (p 0 : ℂ) - (p 1 : ℂ) * Complex.I

/-- Definitional equation for `counterF`. -/
theorem counterF_def :
    counterF = fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 : ℂ) - (p 1 : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `counterF`. -/
@[simp]
theorem counterF_apply (p : EuclideanSpace ℝ (Fin 2)) :
    counterF p = (p 0 : ℂ) - (p 1 : ℂ) * Complex.I := by rfl

/-- The holomorphic test function `(x, y) ↦ x + i y` on `ℝ²`. -/
def counterG (p : EuclideanSpace ℝ (Fin 2)) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

/-- Definitional equation for `counterG`. -/
theorem counterG_def :
    counterG = fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `counterG`. -/
@[simp]
theorem counterG_apply (p : EuclideanSpace ℝ (Fin 2)) :
    counterG p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

/-- Smooth path in `ℝ²` crossing `(0, 0)` transversally at `t = 0` along the real axis and
returning non-transversally to `(0, 0)` at `t = 1` before exiting along the imaginary axis. -/
noncomputable def counterPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t * expNegInvGlue (1 - t), expNegInvGlue (t - 1)]

/-- Definitional equation for `counterPath`. -/
theorem counterPath_def :
    counterPath = fun t : ℝ ↦ !₂[t * expNegInvGlue (1 - t), expNegInvGlue (t - 1)] := by rfl

/-- Evaluation formula for `counterPath`. -/
@[simp]
theorem counterPath_apply (t : ℝ) :
    counterPath t = !₂[t * expNegInvGlue (1 - t), expNegInvGlue (t - 1)] := by rfl

private noncomputable def counterFCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := counterF
      map_add' := fun p q ↦ by
        simp only [counterF_apply, PiLp.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun c p ↦ by
        simp only [counterF_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          RingHom.id_apply, Complex.real_smul]; ring }

private noncomputable def counterGCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := counterG
      map_add' := fun p q ↦ by
        simp only [counterG_apply, PiLp.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun c p ↦ by
        simp only [counterG_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          RingHom.id_apply, Complex.real_smul]; ring }

private lemma counterPath_eq_smul_add :
    counterPath = fun t : ℝ ↦
      (t * expNegInvGlue (1 - t)) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        expNegInvGlue (t - 1) • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext t i; fin_cases i <;> simp [counterPath_apply]

private lemma hasDerivAt_counterPath_zero :
    HasDerivAt counterPath (!₂[Real.exp (-1), 0] : EuclideanSpace ℝ (Fin 2)) 0 := by
  rw [counterPath_eq_smul_add]
  have h1_diff : DifferentiableAt ℝ (fun t : ℝ ↦ expNegInvGlue (1 - t)) 0 :=
    ((expNegInvGlue.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id)).differentiable
      one_ne_zero 0
  have hx : HasDerivAt (fun t : ℝ ↦ t * expNegInvGlue (1 - t)) (Real.exp (-1)) 0 := by
    have hmul := (hasDerivAt_id' (0 : ℝ)).mul h1_diff.hasDerivAt
    have hval : (1 : ℝ) * expNegInvGlue (1 - 0) +
        0 * deriv (fun t : ℝ ↦ expNegInvGlue (1 - t)) 0 = Real.exp (-1) := by
      simp [expNegInvGlue]
    exact hval ▸ hmul
  have hy : HasDerivAt (fun t : ℝ ↦ expNegInvGlue (t - 1)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (zero_lt_one (α := ℝ))] with t ht
    exact expNegInvGlue.zero_of_nonpos (by linarith)
  have hsum := (hx.smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).add
    (hy.smul_const (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)))
  convert hsum using 1
  ext i; fin_cases i <;> simp

private lemma eq_zero_of_coords_zero {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 = 0) (h1 : p 1 = 0) : p = 0 := by
  ext i; fin_cases i <;> assumption

/-- **Counterexample to the global quotient clause**: the smooth pair
`counterF(x, y) = x - i y`, `counterG(x, y) = x + i y` on `ℝ²` and the smooth path `counterPath` on
`(-2, 2)` satisfy every hypothesis of the path-dependent l'Hôpital rule (`Ω = univ`, `ε = 2`,
common simple zero `{0}`, `counterPath 0 = 0`, and transversal velocity
`fderiv ℝ counterG (counterPath 0) (deriv counterPath 0) = exp (-1) ≠ 0`), yet there is no
continuous function `φ` on `(-2, 2)` satisfying
`counterF (counterPath t) = counterG (counterPath t) * φ t` on `(-2, 2)`. -/
theorem path_dependent_lhopital_global_counterexample :
    ContDiffOn ℝ ∞ counterF Set.univ ∧
    ContDiffOn ℝ ∞ counterG Set.univ ∧
    HasComplexSimpleZeros counterF Set.univ ∧
    HasComplexSimpleZeros counterG Set.univ ∧
    zeroSet counterF Set.univ = {0} ∧
    zeroSet counterG Set.univ = {0} ∧
    zeroSet counterF Set.univ = zeroSet counterG Set.univ ∧
    Set.MapsTo counterPath (Set.Ioo (-2) 2) Set.univ ∧
    ContDiffOn ℝ ∞ counterPath (Set.Ioo (-2) 2) ∧
    counterPath 0 = 0 ∧
    counterF (counterPath 0) = 0 ∧
    fderiv ℝ counterG (counterPath 0) (deriv counterPath 0) = (Real.exp (-1) : ℂ) ∧
    fderiv ℝ counterG (counterPath 0) (deriv counterPath 0) ≠ 0 ∧
    ¬ ∃ φ : ℝ → ℂ,
      ContinuousOn φ (Set.Ioo (-2) 2) ∧
        ∀ t ∈ Set.Ioo (-2) 2, counterF (counterPath t) = counterG (counterPath t) * φ t := by
  have hF_simple : HasComplexSimpleZeros counterF Set.univ := by
    rw [hasComplexSimpleZeros_iff]
    intro a _ _
    change Function.Surjective (fderiv ℝ counterFCLM a)
    rw [counterFCLM.fderiv]
    exact fun z ↦ ⟨!₂[z.re, -z.im], by apply Complex.ext <;> simp [counterFCLM]⟩
  have hG_simple : HasComplexSimpleZeros counterG Set.univ := by
    rw [hasComplexSimpleZeros_iff]
    intro a _ _
    change Function.Surjective (fderiv ℝ counterGCLM a)
    rw [counterGCLM.fderiv]
    exact fun z ↦ ⟨!₂[z.re, z.im], by apply Complex.ext <;> simp [counterGCLM]⟩
  have hF_zero : zeroSet counterF Set.univ = {0} := by
    ext p
    simp only [mem_zeroSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff, counterF_apply]
    exact ⟨fun hp ↦ eq_zero_of_coords_zero (by simpa using congrArg Complex.re hp)
      (by simpa using congrArg Complex.im hp), fun hp ↦ by simp [hp]⟩
  have hG_zero : zeroSet counterG Set.univ = {0} := by
    ext p
    simp only [mem_zeroSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff, counterG_apply]
    exact ⟨fun hp ↦ eq_zero_of_coords_zero (by simpa using congrArg Complex.re hp)
      (by simpa using congrArg Complex.im hp), fun hp ↦ by simp [hp]⟩
  have hpath_cd : ContDiffOn ℝ ∞ counterPath (Set.Ioo (-2) 2) := by
    rw [counterPath_eq_smul_add]
    have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ t * expNegInvGlue (1 - t)) :=
      contDiff_id.mul ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.sub contDiff_id))
    have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ expNegInvGlue (t - 1)) :=
      (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
    exact ((h1.smul contDiff_const).add (h2.smul contDiff_const)).contDiffOn
  have hpath0 : counterPath 0 = 0 := by
    ext i; fin_cases i
    · simp [counterPath_apply]
    · simp [counterPath_apply, expNegInvGlue.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  have hvel : fderiv ℝ counterG (counterPath 0) (deriv counterPath 0) = (Real.exp (-1) : ℂ) := by
    change fderiv ℝ counterGCLM (counterPath 0) (deriv counterPath 0) = _
    rw [counterGCLM.fderiv, hasDerivAt_counterPath_zero.deriv]
    simp [counterGCLM]
  refine ⟨counterFCLM.contDiff.contDiffOn, counterGCLM.contDiff.contDiffOn, hF_simple, hG_simple,
    hF_zero, hG_zero, hF_zero.trans hG_zero.symm, Set.mapsTo_univ _ _, hpath_cd, hpath0,
    by rw [hpath0]; simp, hvel,
    hvel.symm ▸ Complex.ofReal_ne_zero.mpr (Real.exp_pos (-1)).ne', ?_⟩
  rintro ⟨φ, hφ_cont, hφ_eq⟩
  have hφ_left : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t = 1 := by
    intro t ht
    have heq := hφ_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpos := mul_pos ht.1 (expNegInvGlue.pos_of_pos (by linarith [ht.2] : 0 < 1 - t))
    have hzero2 := expNegInvGlue.zero_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0)
    simp only [counterF_apply, counterG_apply, counterPath_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hzero2, Complex.ofReal_zero, zero_mul, sub_zero, add_zero] at heq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') (by simpa using heq.symm)
  have hφ_right : ∀ t ∈ Set.Ioo (1 : ℝ) 2, φ t = -1 := by
    intro t ht
    have heq := hφ_eq t ⟨by linarith [ht.1], ht.2⟩
    have hzero1 := expNegInvGlue.zero_of_nonpos (by linarith [ht.1] : 1 - t ≤ 0)
    have hpos := expNegInvGlue.pos_of_pos (by linarith [ht.1] : 0 < t - 1)
    have hne : ((expNegInvGlue (t - 1) : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') Complex.I_ne_zero
    simp only [counterF_apply, counterG_apply, counterPath_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hzero1, mul_zero, Complex.ofReal_zero, zero_sub, zero_add] at heq
    exact mul_left_cancel₀ hne (by simpa using heq.symm)
  have hcont1 : ContinuousAt φ 1 :=
    hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have hinv_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 2) ∧ (1 : ℝ) / ((n : ℝ) + 2) < 1 := fun n ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hφ1_one : φ 1 = 1 := by
    have hlim : Tendsto (fun n : ℕ ↦ φ (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (φ 1)) :=
      hcont1.tendsto.comp (by simpa using tendsto_const_nhds.sub hinv_zero)
    rw [show (fun n : ℕ ↦ φ (1 - 1 / ((n : ℝ) + 2))) = fun _ ↦ (1 : ℂ) from
      funext fun n ↦ hφ_left _ ⟨by linarith [(hδ n).2], by linarith [(hδ n).1]⟩] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hφ1_neg : φ 1 = -1 := by
    have hlim : Tendsto (fun n : ℕ ↦ φ (1 + 1 / ((n : ℝ) + 2))) atTop (𝓝 (φ 1)) :=
      hcont1.tendsto.comp (by simpa using tendsto_const_nhds.add hinv_zero)
    rw [show (fun n : ℕ ↦ φ (1 + 1 / ((n : ℝ) + 2))) = fun _ ↦ (-1 : ℂ) from
      funext fun n ↦ hφ_right _ ⟨by linarith [(hδ n).1], by linarith [(hδ n).2]⟩] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hcontra : (1 : ℂ) = -1 := hφ1_one.symm.trans hφ1_neg
  norm_num at hcontra

end Papers.arxiv_2602_09958

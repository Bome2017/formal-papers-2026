module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2610_15670.Defs
public import Papers.arxiv_2610_15670.UniformC1
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameter-integral asymptotics, nilpotent expansion, and log-norm estimates

Uniform parameter-integral estimates, the nilpotent polynomial norm expansion, exact log-norm
residual decompositions, spatial derivative bounds away from `y₀`, and fixed-`y` norm
asymptotics for slow-fast systems with a nilpotent fast linearization, formalized in Lean with
standard axioms.

All results are stated without assuming `y₀ < 0` or `sign (lam y 0) = sign y`, so they apply
uniformly to both single-branch entry-exit systems and each competing spectral block.

## Main declarations

* `exists_psiInt_eps_bounds`, `exists_phiInt_psiInt_eps_bounds`, `psiInt_bounds_on_Icc`:
  uniform `O(ε)` perturbation bounds on `phiInt` and `psiInt` and two-sided linear bounds on
  `psiInt` over `[y₀, Y]`.
* `phiEpsDerivZero`, `tendstoUniformlyOn_phiInt_sub_zero_div_eps`,
  `tendsto_phiInt_sub_zero_div_eps`:
  uniform and pointwise limits of `(Φ(y, ε; y₀) - Φ(y, 0; y₀)) / ε` as `ε → 0`.
* `exists_nilpotentExpAction_pow_eps_mul_sub_bound`, `exists_nilpotentExpAction_norm_sub_bound`,
  `exists_nilpotentExpAction_pow_eps_pos_bounds`:
  uniform polynomial expansion of `‖exp((Ψ(y, ε; y₀) / ε) • N) x₀‖` and uniform positive
  two-sided bounds on `ε^d ‖exp((Ψ(y, ε; y₀) / ε) • N) x₀‖` away from `y₀`.
* `logNormRatio`, `nilpotentLogTerm`, `logNormRatio_eq_add_nilpotentLogTerm`,
  `logNormRatio_eq_phiZero_add`, `exists_nilpotentLogTerm_bound_on_Icc`,
  `exists_logNormRatio_phiZero_remainder_bound_on_Icc`:
  exact log-norm residual decompositions and uniform `O(1)` bounds away from `y₀`.
* `nilpotentDerivRemainder`, `hasDerivWithinAt_norm_sq_nilpotentFastProfile`,
  `hasDerivWithinAt_logNormRatio`, `exists_nilpotentDerivRemainder_bound_on_Icc`,
  `exists_logNormRatio_deriv_bound_on_Icc`:
  `y`-differentiation of the squared norm and log-norm ratio, with uniform `O(1)` bounds on the
  nilpotent derivative remainder away from `y₀`.
* `asympNormCoeff`, `asympNormCoeff_pos`, `tendsto_norm_nilpotentFastProfile_div_asymp`:
  fixed-`y` leading asymptotic of `‖x(y)‖` as `ε → 0⁺`.

## Source correspondence

Corresponds to the asymptotic estimates shared by Sections 2 and 3 of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`:
* `exists_nilpotentExpAction_norm_sub_bound` models `\eqref{eq:expansion_O}`.
* `logNormRatio`, `logNormRatio_eq_zero_iff_norm_eq`, and `logNormRatio_eq_phiZero_add` model
  `\eqref{eq:equality}` and `\eqref{eq:F}`.
* `asympNormCoeff` and `tendsto_norm_nilpotentFastProfile_div_asymp` model `\eqref{eq:norm_as}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_15670

/-! ## Parameter-integral bounds and derivative limits on `[y₀, Y]` -/

section ParameterIntegrals

private theorem exists_pos_lower_upper_g_on_Icc_prod {g : ℝ → ℝ → ℝ} {y₀ Y : ℝ}
    {U : Set (ℝ × ℝ)} (hy₀Y : y₀ ≤ Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) :
    ∃ ε₀ > 0, ∃ m_g > 0, ∃ M_g > 0,
      Icc y₀ Y ×ˢ Icc (-ε₀) ε₀ ⊆ U ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀, m_g ≤ g y ε ∧ g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y)) := by
  obtain ⟨δ, _, ε₀, hε₀, m_g, hm_g, hrect_pad, hm_bound⟩ :=
    exists_pos_lower_bound_on_Icc_prod hy₀Y hU hsub hg.continuousOn hg_pos
  have hsub_y : Icc y₀ Y ⊆ Icc (y₀ - δ) (Y + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hrect : Icc y₀ Y ×ˢ Icc (-ε₀) ε₀ ⊆ U :=
    (prod_mono hsub_y Subset.rfl).trans hrect_pad
  obtain ⟨M_g, _, _, _, _, _, hM_bound, _, _⟩ :=
    exists_lipschitz_uncurry_on_Icc_prod hy₀Y hε₀ hrect hg
  have hm_sub : ∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀, m_g ≤ g y ε := fun y hy ε hε ↦
    hm_bound y (hsub_y hy) ε hε
  have hM_pos : 0 < M_g := by
    have h0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
    have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr hy₀Y
    have hle : g y₀ 0 ≤ M_g := (le_abs_self _).trans (hM_bound y₀ hy₀_mem 0 h0_mem)
    exact hm_g.trans_le ((hm_sub y₀ hy₀_mem 0 h0_mem).trans hle)
  refine ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_pos, hrect, ?_, ?_⟩
  · intro y hy ε hε
    exact ⟨hm_sub y hy ε hε, (le_abs_self _).trans (hM_bound y hy ε hε)⟩
  · intro ε hε
    exact (hg.continuousOn.mono hrect).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, hε⟩

/-- Uniform `O(ε)` perturbation and two-sided bounds for `g` and `psiInt` on `[y₀, Y]`. -/
theorem exists_psiInt_eps_bounds {g : ℝ → ℝ → ℝ} {y₀ Y : ℝ} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) :
    ∃ ε₀ > 0, ∃ m_g > 0, ∃ M_g > 0, ∃ C_Ψ ≥ 0,
      Icc y₀ Y ×ˢ Icc (-ε₀) ε₀ ⊆ U ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀, m_g ≤ g y ε ∧ g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y)) ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀,
        |psiInt g y₀ y ε - psiInt g y₀ y 0| ≤ C_Ψ * |ε|) := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, hrect, hg_bounds, hg_cont⟩ :=
    exists_pos_lower_upper_g_on_Icc_prod hy₀Y.le hU hsub hg hg_pos
  let K : Set (ℝ × ℝ) := Icc y₀ Y ×ˢ Icc (-ε₀) ε₀
  have hg_ne : ∀ p ∈ K, g p.1 p.2 ≠ 0 := fun p hp ↦
    (hm_g.trans_le (hg_bounds p.1 hp.1 p.2 hp.2).1).ne'
  have h1_c1 : ContDiffOn ℝ 1 (Function.uncurry fun _ _ : ℝ ↦ (1 : ℝ)) U :=
    contDiffOn_const
  have hinv_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s ε ↦ (g s ε)⁻¹) K := by
    have hdiv := contDiffOn_uncurry_div h1_c1 hg hrect hg_ne
    simpa only [Function.uncurry_def, one_div] using hdiv
  obtain ⟨_, _, _, _, L_ε, hL_ε, _, _, hlip_ε⟩ :=
    exists_lipschitz_uncurry_on_Icc_prod hy₀Y.le hε₀ Subset.rfl hinv_c1
  have hC_Ψ : 0 ≤ L_ε * (Y - y₀) := mul_nonneg hL_ε (sub_nonneg.mpr hy₀Y.le)
  refine ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, L_ε * (Y - y₀), hC_Ψ, hrect, hg_bounds, hg_cont, ?_⟩
  intro y hy ε hε
  simpa only [psiInt_def] using
    exists_integral_sub_zero_le_mul_eps hy₀Y.le hε₀.le hinv_c1.continuousOn hlip_ε hy hε

/-- Uniform `O(ε)` perturbation bounds for both `phiInt` and `psiInt`, together with two-sided
positivity bounds on `g` and slicewise continuity on `[y₀, Y] × [-ε₀, ε₀]`. -/
theorem exists_phiInt_psiInt_eps_bounds {lam g : ℝ → ℝ → ℝ} {y₀ Y : ℝ} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hlam : ContDiffOn ℝ 1 (Function.uncurry lam) U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) :
    ∃ ε₀ > 0, ∃ m_g > 0, ∃ M_g > 0, ∃ C_Φ ≥ 0, ∃ C_Ψ ≥ 0,
      Icc y₀ Y ×ˢ Icc (-ε₀) ε₀ ⊆ U ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀, m_g ≤ g y ε ∧ g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ lam s ε) (Icc y₀ Y)) ∧
      (∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y)) ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀,
        |phiInt lam g y₀ y ε - phiInt lam g y₀ y 0| ≤ C_Φ * |ε|) ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀,
        |psiInt g y₀ y ε - psiInt g y₀ y 0| ≤ C_Ψ * |ε|) := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, C_Ψ, hC_Ψ, hrect, hg_bounds, hg_cont, hpsi_bound⟩ :=
    exists_psiInt_eps_bounds hy₀Y hU hsub hg hg_pos
  let K : Set (ℝ × ℝ) := Icc y₀ Y ×ˢ Icc (-ε₀) ε₀
  have hg_ne : ∀ p ∈ K, g p.1 p.2 ≠ 0 := fun p hp ↦
    (hm_g.trans_le (hg_bounds p.1 hp.1 p.2 hp.2).1).ne'
  have hdiv_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s ε ↦ lam s ε / g s ε) K :=
    contDiffOn_uncurry_div hlam hg hrect hg_ne
  obtain ⟨_, _, _, _, L_ε, hL_ε, _, _, hlip_ε⟩ :=
    exists_lipschitz_uncurry_on_Icc_prod hy₀Y.le hε₀ Subset.rfl hdiv_c1
  have hC_Φ : 0 ≤ L_ε * (Y - y₀) := mul_nonneg hL_ε (sub_nonneg.mpr hy₀Y.le)
  have hlam_cont : ∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ lam s ε) (Icc y₀ Y) :=
    fun ε hε ↦ (hlam.continuousOn.mono hrect).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, hε⟩
  refine ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, L_ε * (Y - y₀), hC_Φ, C_Ψ, hC_Ψ,
    hrect, hg_bounds, hlam_cont, hg_cont, ?_, hpsi_bound⟩
  intro y hy ε hε
  simpa only [phiInt_def] using
    exists_integral_sub_zero_le_mul_eps hy₀Y.le hε₀.le hdiv_c1.continuousOn hlip_ε hy hε

/-- Two-sided linear bounds `(y - y₀) / M_g ≤ psiInt g y₀ y ε ≤ (y - y₀) / m_g` on `[y₀, Y]`. -/
theorem psiInt_bounds_on_Icc {g : ℝ → ℝ → ℝ} {y₀ Y ε m_g M_g : ℝ}
    (hm : 0 < m_g) (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hbounds : ∀ s ∈ Icc y₀ Y, m_g ≤ g s ε ∧ g s ε ≤ M_g)
    {y : ℝ} (hy : y ∈ Icc y₀ Y) :
    (y - y₀) / M_g ≤ psiInt g y₀ y ε ∧ psiInt g y₀ y ε ≤ (y - y₀) / m_g := by
  have hy₀Y : y₀ ≤ Y := hy.1.trans hy.2
  have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr hy₀Y
  have hM : 0 < M_g :=
    hm.trans_le ((hbounds y₀ hy₀_mem).1.trans (hbounds y₀ hy₀_mem).2)
  have hg₀ : ∀ s ∈ Icc y₀ Y, g s ε ≠ 0 := fun s hs ↦ (hm.trans_le (hbounds s hs).1).ne'
  have hsub : Icc y₀ y ⊆ Icc y₀ Y := Icc_subset_Icc_right hy.2
  have hi : IntervalIntegrable (fun s ↦ (g s ε)⁻¹) volume y₀ y :=
    ((hg.inv₀ hg₀).mono hsub).intervalIntegrable_of_Icc hy.1
  rw [psiInt_def]
  constructor
  · have hmono := intervalIntegral.integral_mono_on hy.1
      (intervalIntegrable_const (c := M_g⁻¹)) hi fun s hs ↦ ?_
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hmono
    · have hgs_pos : 0 < g s ε := hm.trans_le (hbounds s (hsub hs)).1
      exact inv_anti₀ hgs_pos (hbounds s (hsub hs)).2
  · have hmono := intervalIntegral.integral_mono_on hy.1 hi
      (intervalIntegrable_const (c := m_g⁻¹)) fun s hs ↦ ?_
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hmono
    · exact inv_anti₀ hm (hbounds s (hsub hs)).1

/-- The `ε`-derivative at `ε = 0` of the spectral balance integral `phiInt`. -/
noncomputable def phiEpsDerivZero (lam g : ℝ → ℝ → ℝ) (y₀ y : ℝ) : ℝ :=
  ∫ s in y₀..y, deriv (fun ε ↦ lam s ε / g s ε) 0

/-- Definitional unfolding of `phiEpsDerivZero`. -/
theorem phiEpsDerivZero_def (lam g : ℝ → ℝ → ℝ) (y₀ y : ℝ) :
    phiEpsDerivZero lam g y₀ y = ∫ s in y₀..y, deriv (fun ε ↦ lam s ε / g s ε) 0 := by
  rfl

/-- Uniform convergence on `[y₀, Y]` of `(phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε` to
`phiEpsDerivZero lam g y₀ y` as `ε → 0` (`ε ≠ 0`). -/
theorem tendstoUniformlyOn_phiInt_sub_zero_div_eps {lam g : ℝ → ℝ → ℝ} {y₀ Y : ℝ}
    {U : Set (ℝ × ℝ)} (hy₀Y : y₀ < Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hlam : ContDiffOn ℝ 1 (Function.uncurry lam) U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) :
    TendstoUniformlyOn (fun ε y ↦ (phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε)
      (phiEpsDerivZero lam g y₀) (𝓝[≠] 0) (Icc y₀ Y) := by
  let V : Set (ℝ × ℝ) := U ∩ Function.uncurry g ⁻¹' Ioi 0
  have hV_open : IsOpen V := hg.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hV_sub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ V := by
    intro p hp
    refine ⟨hsub hp, ?_⟩
    rcases hp with ⟨hy, hε⟩
    rw [mem_preimage, mem_Ioi, Function.uncurry_apply_pair, mem_singleton_iff.mp hε]
    exact hg_pos p.1 hy
  have hg_ne : ∀ p ∈ V, g p.1 p.2 ≠ 0 := fun p hp ↦ (mem_Ioi.mp hp.2).ne'
  have hdiv_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s ε ↦ lam s ε / g s ε) V :=
    contDiffOn_uncurry_div hlam hg inter_subset_left hg_ne
  obtain ⟨_, hderiv_tend⟩ :=
    exists_deriv_eps_tendsto_uniform_on_Icc hy₀Y.le hV_open hV_sub hdiv_c1
  obtain ⟨ε₀, hε₀, hrect⟩ := exists_pos_Icc_prod_zero_subset_open hy₀Y.le hV_open hV_sub
  have hc : ContinuousOn (Function.uncurry fun s ε ↦ lam s ε / g s ε) (Icc y₀ Y ×ˢ Icc (-ε₀) ε₀) :=
    hdiv_c1.continuousOn.mono hrect
  have heq : phiEpsDerivZero lam g y₀ = fun y ↦ ∫ s in y₀..y, deriv (fun ε ↦ lam s ε / g s ε) 0 :=
    funext fun y ↦ phiEpsDerivZero_def lam g y₀ y
  rw [heq]
  simpa only [phiInt_def] using
    tendstoUniformlyOn_integral_sub_zero_div_eps hy₀Y.le hε₀ hc hderiv_tend

/-- Pointwise convergence of `(phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε` to
`phiEpsDerivZero lam g y₀ y` for any `y ∈ [y₀, Y]` as `ε → 0` (`ε ≠ 0`). -/
theorem tendsto_phiInt_sub_zero_div_eps {lam g : ℝ → ℝ → ℝ} {y₀ Y : ℝ} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hlam : ContDiffOn ℝ 1 (Function.uncurry lam) U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) {y : ℝ} (hy : y ∈ Icc y₀ Y) :
    Tendsto (fun ε ↦ (phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε)
      (𝓝[≠] 0) (𝓝 (phiEpsDerivZero lam g y₀ y)) :=
  (tendstoUniformlyOn_phiInt_sub_zero_div_eps hy₀Y hU hsub hlam hg hg_pos).tendsto_at hy

end ParameterIntegrals

/-! ## Uniform polynomial expansion and positivity away from `y₀` -/

section NilpotentExpansion

private theorem abs_pow_sub_pow_le {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) (d : ℕ) :
    |a ^ d - b ^ d| ≤ (d : ℝ) * M ^ (d - 1) * |a - b| := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hM0 : 0 ≤ M := ha0.trans haM
    have halg : a ^ (d + 1) - b ^ (d + 1) = (a - b) * a ^ d + b * (a ^ d - b ^ d) := by ring
    have had : |a ^ d| ≤ M ^ d := by
      rw [abs_of_nonneg (pow_nonneg ha0 d)]
      exact pow_le_pow_left₀ ha0 haM d
    have hb_abs : |b| ≤ M := by rwa [abs_of_nonneg hb0]
    have hstep : |a ^ (d + 1) - b ^ (d + 1)| ≤
        |a - b| * M ^ d + M * ((d : ℝ) * M ^ (d - 1) * |a - b|) := by
      calc
        |a ^ (d + 1) - b ^ (d + 1)|
            = |(a - b) * a ^ d + b * (a ^ d - b ^ d)| := by rw [halg]
        _ ≤ |(a - b) * a ^ d| + |b * (a ^ d - b ^ d)| := abs_add_le _ _
        _ = |a - b| * |a ^ d| + |b| * |a ^ d - b ^ d| := by rw [abs_mul, abs_mul]
        _ ≤ |a - b| * M ^ d + M * ((d : ℝ) * M ^ (d - 1) * |a - b|) := by
            refine add_le_add (mul_le_mul_of_nonneg_left had (abs_nonneg _)) ?_
            exact mul_le_mul hb_abs ih (abs_nonneg _) hM0
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hpow : M * M ^ (d - 1) = M ^ d := by
        conv_rhs => rw [← Nat.sub_add_cancel hd]
        rw [pow_succ']
      calc
        |a ^ (d + 1) - b ^ (d + 1)|
            ≤ |a - b| * M ^ d + M * ((d : ℝ) * M ^ (d - 1) * |a - b|) := hstep
        _ = |a - b| * M ^ d + (d : ℝ) * (M * M ^ (d - 1)) * |a - b| := by ring
        _ = ((d + 1 : ℕ) : ℝ) * M ^ ((d + 1) - 1) * |a - b| := by
            rw [hpow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring

private theorem norm_pow_eps_mul_nilpotentExpAction_sub_le {n : ℕ}
    {g : ℝ → ℝ → ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {y₀ Y ε₀ m_g M_g : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hN : IsNilpotent N) (hm_g : 0 < m_g)
    (hε₀ : 0 < ε₀) (hg_cont : ∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_bounds : ∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀, m_g ≤ g y ε ∧ g y ε ≤ M_g)
    {y ε : ℝ} (hy : y ∈ Icc y₀ Y) (hε : ε ∈ Ioc 0 ε₀) :
    let d := nilpotentOrder N x₀
    let M_Ψ := (Y - y₀) / m_g
    let K_tail := ∑ k ∈ Finset.range d,
      (ε₀ ^ (d - k - 1) * M_Ψ ^ k / (k.factorial : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀‖
    |ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
      ((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖| ≤ K_tail * ε := by
  intro d M_Ψ K_tail
  have hε_mem : ε ∈ Icc (-ε₀) ε₀ := ⟨by linarith [hε.1, hε₀], hε.2⟩
  have hpsi_nonneg : 0 ≤ psiInt g y₀ y ε :=
    psiInt_nonneg (hg_cont ε hε_mem) (fun s hs ↦ hm_g.trans_le (hg_bounds s hs ε hε_mem).1) hy
  have hpsi_le : psiInt g y₀ y ε ≤ M_Ψ := by
    have hb := (psiInt_bounds_on_Icc hm_g (hg_cont ε hε_mem)
      (fun s hs ↦ hg_bounds s hs ε hε_mem) hy).2
    exact hb.trans (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 y₀) hm_g.le)
  let tail : EuclideanSpace ℝ (Fin n) := ∑ k ∈ Finset.range d,
    (ε ^ (d - k) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ)) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀
  let lead : EuclideanSpace ℝ (Fin n) :=
    ((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀
  have hexp_split :
      (ε ^ d) • nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀ = tail + lead := by
    rw [nilpotentExpAction_eq_sum_nilpotentOrder hN (psiInt g y₀ y ε / ε) x₀,
      Finset.smul_sum]
    change ∑ k ∈ Finset.range (d + 1),
        (ε ^ d) • (((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀) = tail + lead
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < d := Finset.mem_range.mp hk
      rw [smul_smul]
      congr 1
      have hpow_sub : ε ^ d = ε ^ (d - k) * ε ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
      rw [div_pow, hpow_sub]
      field_simp [hε.1.ne']
    · rw [smul_smul]
      congr 1
      rw [div_pow]
      field_simp [hε.1.ne']
  have hnorm_lhs : ‖(ε ^ d) • nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ =
      ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε.1.le d)]
  have hnorm_lead : ‖lead‖ =
      ((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg hpsi_nonneg d) (Nat.cast_nonneg _))]
  have hrev : |ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
      ((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖| ≤ ‖tail‖ := by
    rw [← hnorm_lhs, ← hnorm_lead, hexp_split]
    exact abs_norm_sub_norm_le (tail + lead) lead |>.trans_eq (by simp)
  have htail_bound : ‖tail‖ ≤ K_tail * ε := by
    calc
      ‖tail‖ ≤ ∑ k ∈ Finset.range d,
          ‖(ε ^ (d - k) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ)) •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d,
          (ε₀ ^ (d - k - 1) * M_Ψ ^ k / (k.factorial : ℝ)) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀‖ * ε := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < d := Finset.mem_range.mp hk
          have hcoeff_nn : 0 ≤ ε ^ (d - k) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ) :=
            div_nonneg (mul_nonneg (pow_nonneg hε.1.le _) (pow_nonneg hpsi_nonneg _))
              (Nat.cast_nonneg _)
          rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
          have hε_pow : ε ^ (d - k) = ε ^ (d - k - 1) * ε := by
            conv_lhs => rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt hk_lt)]
            rw [pow_succ]
          have hε_le : ε ^ (d - k - 1) ≤ ε₀ ^ (d - k - 1) :=
            pow_le_pow_left₀ hε.1.le hε.2 _
          have hpsi_pow : (psiInt g y₀ y ε) ^ k ≤ M_Ψ ^ k :=
            pow_le_pow_left₀ hpsi_nonneg hpsi_le k
          have hdiv_le : ε ^ (d - k - 1) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ) ≤
              ε₀ ^ (d - k - 1) * M_Ψ ^ k / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hε_le hpsi_pow (pow_nonneg hpsi_nonneg _) (pow_nonneg hε₀.le _))
              (Nat.cast_nonneg _)
          calc
            ε ^ (d - k) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ) *
                ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀‖
                = (ε ^ (d - k - 1) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ)) *
                    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀‖ * ε := by
                  rw [hε_pow]; ring
            _ ≤ (ε₀ ^ (d - k - 1) * M_Ψ ^ k / (k.factorial : ℝ)) *
                  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀‖ * ε := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)) hε.1.le
      _ = K_tail * ε := by rw [← Finset.sum_mul]
  exact hrev.trans htail_bound

/-- Uniform `O(ε)` polynomial approximation of
`ε^d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖` on `[y₀, Y] × (0, ε₀]`, where
`d = nilpotentOrder N x₀`. -/
theorem exists_nilpotentExpAction_pow_eps_mul_sub_bound {n : ℕ} {g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) (hN : IsNilpotent N) :
    ∃ ε₀ > 0, ∃ m_g > 0, ∃ M_g > 0, ∃ K ≥ 0,
      Icc y₀ Y ×ˢ Icc (-ε₀) ε₀ ⊆ U ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀, m_g ≤ g y ε ∧ g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y)) ∧
      ∀ y ∈ Icc y₀ Y, ∀ ε ∈ Ioc 0 ε₀,
        |ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
          ((psiInt g y₀ y 0) ^ nilpotentOrder N x₀ / ((nilpotentOrder N x₀).factorial : ℝ)) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ nilpotentOrder N x₀) x₀‖| ≤ K * ε := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, C_Ψ, hC_Ψ, hrect, hg_bounds, hg_cont, hpsi_bound⟩ :=
    exists_psiInt_eps_bounds hy₀Y hU hsub hg hg_pos
  let d : ℕ := nilpotentOrder N x₀
  let M_Ψ : ℝ := (Y - y₀) / m_g
  let K_tail : ℝ := ∑ k ∈ Finset.range d,
    (ε₀ ^ (d - k - 1) * M_Ψ ^ k / (k.factorial : ℝ)) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀‖
  let K_diff : ℝ :=
    ((d : ℝ) * M_Ψ ^ (d - 1) / (d.factorial : ℝ)) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ * C_Ψ
  have hM_Ψ : 0 ≤ M_Ψ := div_nonneg (sub_nonneg.mpr hy₀Y.le) hm_g.le
  have hK_tail : 0 ≤ K_tail := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hε₀.le _) (pow_nonneg hM_Ψ _))
      (Nat.cast_nonneg _)) (norm_nonneg _)
  have hK_diff : 0 ≤ K_diff :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_Ψ _))
      (Nat.cast_nonneg _)) (norm_nonneg _)) hC_Ψ
  refine ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, K_tail + K_diff, add_nonneg hK_tail hK_diff,
    hrect, hg_bounds, hg_cont, fun y hy ε hε ↦ ?_⟩
  have htail := norm_pow_eps_mul_nilpotentExpAction_sub_le x₀ hN hm_g hε₀ hg_cont hg_bounds hy hε
  have h0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
  have hε_mem : ε ∈ Icc (-ε₀) ε₀ := ⟨by linarith [hε.1, hε₀], hε.2⟩
  have hpsi_eps_nn : 0 ≤ psiInt g y₀ y ε :=
    psiInt_nonneg (hg_cont ε hε_mem) (fun s hs ↦ hm_g.trans_le (hg_bounds s hs ε hε_mem).1) hy
  have hpsi_0_nn : 0 ≤ psiInt g y₀ y 0 :=
    psiInt_nonneg (hg_cont 0 h0_mem) (fun s hs ↦ hm_g.trans_le (hg_bounds s hs 0 h0_mem).1) hy
  have hpsi_eps_le : psiInt g y₀ y ε ≤ M_Ψ :=
    (psiInt_bounds_on_Icc hm_g (hg_cont ε hε_mem)
      (fun s hs ↦ hg_bounds s hs ε hε_mem) hy).2.trans
      (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 y₀) hm_g.le)
  have hpsi_0_le : psiInt g y₀ y 0 ≤ M_Ψ :=
    (psiInt_bounds_on_Icc hm_g (hg_cont 0 h0_mem)
      (fun s hs ↦ hg_bounds s hs 0 h0_mem) hy).2.trans
      (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 y₀) hm_g.le)
  have hdiff_pow :
      |(psiInt g y₀ y ε) ^ d - (psiInt g y₀ y 0) ^ d| ≤ (d : ℝ) * M_Ψ ^ (d - 1) * (C_Ψ * ε) := by
    have hpow := abs_pow_sub_pow_le hpsi_eps_nn hpsi_eps_le hpsi_0_nn hpsi_0_le d
    have hpsi_eps_diff : |psiInt g y₀ y ε - psiInt g y₀ y 0| ≤ C_Ψ * ε := by
      simpa only [abs_of_pos hε.1] using hpsi_bound y hy ε hε_mem
    exact hpow.trans (mul_le_mul_of_nonneg_left hpsi_eps_diff
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_Ψ _)))
  have hdiff :
      |((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ -
        ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖| ≤ K_diff * ε := by
    have halg :
        ((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ -
          ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ =
          ((psiInt g y₀ y ε) ^ d - (psiInt g y₀ y 0) ^ d) *
            (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ / (d.factorial : ℝ)) := by ring
    rw [halg, abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))]
    calc
      |(psiInt g y₀ y ε) ^ d - (psiInt g y₀ y 0) ^ d| *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ / (d.factorial : ℝ))
          ≤ ((d : ℝ) * M_Ψ ^ (d - 1) * (C_Ψ * ε)) *
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ / (d.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiff_pow (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      _ = K_diff * ε := by dsimp only [K_diff]; ring
  calc
    |ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
        ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖|
        ≤ |ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
            ((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖| +
          |((psiInt g y₀ y ε) ^ d / (d.factorial : ℝ)) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ -
            ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖| := abs_sub_le _ _ _
    _ ≤ K_tail * ε + K_diff * ε := add_le_add htail hdiff
    _ = (K_tail + K_diff) * ε := by ring

/-- Uniform polynomial expansion of `‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖` on
`[y₀, Y] × (0, ε₀]`. -/
theorem exists_nilpotentExpAction_norm_sub_bound {n : ℕ} {g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) (hN : IsNilpotent N) :
    ∃ ε₀ > 0, ∃ m_g > 0, ∃ M_g > 0, ∃ K ≥ 0,
      Icc y₀ Y ×ˢ Icc (-ε₀) ε₀ ⊆ U ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₀) ε₀, m_g ≤ g y ε ∧ g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₀) ε₀, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y)) ∧
      ∀ y ∈ Icc y₀ Y, ∀ ε ∈ Ioc 0 ε₀,
        |‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
          ((psiInt g y₀ y 0) ^ nilpotentOrder N x₀ /
            (ε ^ nilpotentOrder N x₀ * ((nilpotentOrder N x₀).factorial : ℝ))) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ nilpotentOrder N x₀) x₀‖| ≤
          K * ε ^ (1 - (nilpotentOrder N x₀ : ℤ)) := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, K, hK, hrect, hg_bounds, hg_cont, hbound⟩ :=
    exists_nilpotentExpAction_pow_eps_mul_sub_bound hy₀Y hU hsub hg hg_pos hN
  refine ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, K, hK, hrect, hg_bounds, hg_cont, fun y hy ε hε ↦ ?_⟩
  let d : ℕ := nilpotentOrder N x₀
  have hε_pow_pos : 0 < ε ^ d := pow_pos hε.1 d
  have halg :
      ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
        ((psiInt g y₀ y 0) ^ d / (ε ^ d * (d.factorial : ℝ))) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ =
        (ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
          ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖) / ε ^ d := by
    field_simp [hε_pow_pos.ne']
  have hzpow : ε / ε ^ d = ε ^ (1 - (d : ℤ)) := by
    rw [zpow_sub₀ hε.1.ne', zpow_one, zpow_natCast]
  calc
    |‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
        ((psiInt g y₀ y 0) ^ d / (ε ^ d * (d.factorial : ℝ))) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖|
        = |ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ -
            ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖| / ε ^ d := by
          rw [halg, abs_div, abs_of_pos hε_pow_pos]
    _ ≤ (K * ε) / ε ^ d := div_le_div_of_nonneg_right (hbound y hy ε hε) hε_pow_pos.le
    _ = K * ε ^ (1 - (d : ℤ)) := by rw [mul_div_assoc, hzpow]

/-- Uniform positive two-sided bounds on
`ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖` on `[y₁, Y] × (0, ε₁]`
for any `y₁ ∈ (y₀, Y]`. -/
theorem exists_nilpotentExpAction_pow_eps_pos_bounds {n : ℕ} {g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y₁ Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hy₁ : y₁ ∈ Ioc y₀ Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) (hN : IsNilpotent N) (hx₀ : x₀ ≠ 0) :
    ∃ ε₁ > 0, ∃ c_low > 0, ∃ c_high > 0,
      ∀ y ∈ Icc y₁ Y, ∀ ε ∈ Ioc 0 ε₁,
        c_low ≤ ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ ∧
        ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ ≤ c_high := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, K, hK, _, hg_bounds, hg_cont, hbound⟩ :=
    exists_nilpotentExpAction_pow_eps_mul_sub_bound hy₀Y hU hsub hg hg_pos hN
  let d : ℕ := nilpotentOrder N x₀
  have hNd_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ :=
    norm_pos_iff.mpr (pow_toEuclideanCLM_nilpotentOrder_ne_zero hx₀)
  let a_low : ℝ :=
    (((y₁ - y₀) / M_g) ^ d / (d.factorial : ℝ)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖
  let a_high : ℝ :=
    (((Y - y₀) / m_g) ^ d / (d.factorial : ℝ)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖
  have ha_low : 0 < a_low := by
    refine mul_pos (div_pos (pow_pos (div_pos (sub_pos.mpr hy₁.1) hM_g) d) ?_) hNd_pos
    exact Nat.cast_pos.mpr (Nat.factorial_pos d)
  let ε₁ : ℝ := min ε₀ (a_low / (2 * (K + 1)))
  have hε₁_pos : 0 < ε₁ :=
    lt_min hε₀ (div_pos ha_low (mul_pos zero_lt_two (by linarith)))
  refine ⟨ε₁, hε₁_pos, a_low / 2, half_pos ha_low, a_high + a_low / 2, by
    have ha_high : 0 ≤ a_high :=
      mul_nonneg (div_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr hy₀Y.le) hm_g.le) d)
        (Nat.cast_nonneg _)) hNd_pos.le
    linarith, ?_⟩
  intro y hy ε hε
  have hy_big : y ∈ Icc y₀ Y := ⟨hy₁.1.le.trans hy.1, hy.2⟩
  have hε_big : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
  have hpsi_bounds := psiInt_bounds_on_Icc hm_g (hg_cont 0 h0_mem)
    (fun s hs ↦ hg_bounds s hs 0 h0_mem) hy_big
  have hpsi_low : (y₁ - y₀) / M_g ≤ psiInt g y₀ y 0 :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hy.1 y₀) hM_g.le).trans hpsi_bounds.1
  have hpsi_high : psiInt g y₀ y 0 ≤ (Y - y₀) / m_g :=
    hpsi_bounds.2.trans (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 y₀) hm_g.le)
  have hpsi_nn : 0 ≤ (y₁ - y₀) / M_g := div_nonneg (sub_nonneg.mpr hy₁.1.le) hM_g.le
  have hpsi0_nn : 0 ≤ psiInt g y₀ y 0 := hpsi_nn.trans hpsi_low
  let L : ℝ :=
    ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖
  have hL_low : a_low ≤ L := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hNd_pos.le
    exact pow_le_pow_left₀ hpsi_nn hpsi_low d
  have hL_high : L ≤ a_high := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hNd_pos.le
    exact pow_le_pow_left₀ hpsi0_nn hpsi_high d
  have hK_eps : K * ε ≤ a_low / 2 := by
    have hε_le : ε ≤ a_low / (2 * (K + 1)) := hε.2.trans (min_le_right _ _)
    have h1 : K * ε ≤ K * (a_low / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hε_le hK
    have h2 : K * (a_low / (2 * (K + 1))) ≤ a_low / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos zero_lt_two (by linarith)) zero_lt_two]
      nlinarith [ha_low, hK]
    exact h1.trans h2
  have hdiff := abs_le.mp (hbound y hy_big ε hε_big)
  constructor
  · linarith [hdiff.1, hL_low, hK_eps]
  · linarith [hdiff.2, hL_high, hK_eps]

end NilpotentExpansion

/-! ## Log-norm residual, derivative bounds, and fixed-`y` norm asymptotic -/

section LogNormAsymptotics

/-- The log-norm ratio `log (‖nilpotentFastProfile lam g N y₀ y ε x₀‖ / ‖x₀‖)`. -/
noncomputable def logNormRatio {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (‖nilpotentFastProfile lam g N y₀ y ε x₀‖ / ‖x₀‖)

/-- Definitional unfolding of `logNormRatio`. -/
theorem logNormRatio_def {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    logNormRatio lam g N y₀ y ε x₀ =
      Real.log (‖nilpotentFastProfile lam g N y₀ y ε x₀‖ / ‖x₀‖) := by
  rfl

/-- At `y = y₀`, the log-norm ratio vanishes. -/
@[simp, grind =]
theorem logNormRatio_self {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (y₀ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    logNormRatio lam g N y₀ y₀ ε x₀ = 0 := by
  by_cases hx₀ : x₀ = 0
  · simp [logNormRatio_def, hx₀]
  · simp [logNormRatio_def, norm_pos_iff.mpr hx₀ |>.ne']

/-- For `x₀ ≠ 0`, `logNormRatio lam g N y₀ y ε x₀ = 0` iff
`‖nilpotentFastProfile lam g N y₀ y ε x₀‖ = ‖x₀‖`. -/
theorem logNormRatio_eq_zero_iff_norm_eq {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ y ε : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ≠ 0) :
    logNormRatio lam g N y₀ y ε x₀ = 0 ↔
      ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ = ‖x₀‖ := by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hprof_pos : 0 < ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ :=
    norm_pos_iff.mpr (nilpotentFastProfile_ne_zero lam g N y₀ y ε hx₀)
  have hdiv_pos : 0 < ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ / ‖x₀‖ :=
    div_pos hprof_pos hx₀_pos
  rw [logNormRatio_def, Real.log_eq_zero]
  constructor
  · rintro (h | h | h)
    · exact absurd h hdiv_pos.ne'
    · exact (div_eq_one_iff_eq hx₀_pos.ne').mp h
    · linarith
  · intro h
    right
    left
    exact (div_eq_one_iff_eq hx₀_pos.ne').mpr h

/-- The rescaled nilpotent logarithmic remainder
`log (ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖)`. -/
noncomputable def nilpotentLogTerm {n : ℕ} (g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖)

/-- Definitional unfolding of `nilpotentLogTerm`. -/
theorem nilpotentLogTerm_def {n : ℕ} (g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentLogTerm g N y₀ y ε x₀ =
      Real.log (ε ^ nilpotentOrder N x₀ *
        ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖) := by
  rfl

/-- Exact algebraic decomposition of `logNormRatio` into `phiInt lam g y₀ y ε / ε`,
`d * log (1 / ε)`, and `nilpotentLogTerm`. -/
theorem logNormRatio_eq_add_nilpotentLogTerm {n : ℕ} {lam g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hε : 0 < ε) (hx₀ : x₀ ≠ 0) :
    logNormRatio lam g N y₀ y ε x₀ =
      phiInt lam g y₀ y ε / ε + (nilpotentOrder N x₀ : ℝ) * Real.log (1 / ε) +
        nilpotentLogTerm g N y₀ y ε x₀ := by
  let d : ℕ := nilpotentOrder N x₀
  have hE_pos : 0 < Real.exp (phiInt lam g y₀ y ε / ε) := Real.exp_pos _
  have hA_pos : 0 < ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ :=
    norm_pos_iff.mpr (nilpotentExpAction_ne_zero N _ hx₀)
  have hX_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hpow_pos : 0 < (1 / ε) ^ d := pow_pos (one_div_pos.mpr hε) d
  have hterm_pos :
      0 < ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖ :=
    div_pos (mul_pos (pow_pos hε d) hA_pos) hX_pos
  have hnorm_prof :
      ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ =
        Real.exp (phiInt lam g y₀ y ε / ε) * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ := by
    rw [nilpotentFastProfile_def, norm_smul, Real.norm_of_nonneg hE_pos.le]
  have hpow_cancel : (1 / ε) ^ d * ε ^ d = 1 := by
    rw [← mul_pow, one_div_mul_cancel hε.ne', one_pow]
  have halg :
      ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ / ‖x₀‖ =
        Real.exp (phiInt lam g y₀ y ε / ε) * (1 / ε) ^ d *
          (ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖) := by
    rw [hnorm_prof]
    calc
      Real.exp (phiInt lam g y₀ y ε / ε) * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖
          = Real.exp (phiInt lam g y₀ y ε / ε) * ((1 / ε) ^ d * ε ^ d) *
              ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖ := by
            rw [hpow_cancel, mul_one]
      _ = Real.exp (phiInt lam g y₀ y ε / ε) * (1 / ε) ^ d *
            (ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖) := by ring
  rw [logNormRatio_def, halg, Real.log_mul (mul_pos hE_pos hpow_pos).ne' hterm_pos.ne',
    Real.log_mul hE_pos.ne' hpow_pos.ne', Real.log_exp, Real.log_pow, nilpotentLogTerm_def]

/-- Exact asymptotic decomposition of `logNormRatio` around `phiInt lam g y₀ y 0 / ε + d * log(1/ε)`
for `0 < ε` and `x₀ ≠ 0`. -/
theorem logNormRatio_eq_phiZero_add {n : ℕ} {lam g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hε : 0 < ε) (hx₀ : x₀ ≠ 0) :
    logNormRatio lam g N y₀ y ε x₀ =
      phiInt lam g y₀ y 0 / ε + (nilpotentOrder N x₀ : ℝ) * Real.log (1 / ε) +
        ((phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε + nilpotentLogTerm g N y₀ y ε x₀) := by
  rw [logNormRatio_eq_add_nilpotentLogTerm hε hx₀]
  ring

/-- Uniform `O(1)` bound on `nilpotentLogTerm` over `[y₁, Y] × (0, ε₁]` for `y₁ ∈ (y₀, Y]`. -/
theorem exists_nilpotentLogTerm_bound_on_Icc {n : ℕ} {g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y₁ Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hy₁ : y₁ ∈ Ioc y₀ Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) (hN : IsNilpotent N) (hx₀ : x₀ ≠ 0) :
    ∃ ε₁ > 0, ∃ C ≥ 0, ∀ y ∈ Icc y₁ Y, ∀ ε ∈ Ioc 0 ε₁,
      |nilpotentLogTerm g N y₀ y ε x₀| ≤ C := by
  obtain ⟨ε₁, hε₁, c_low, hc_low, c_high, hc_high, hbounds⟩ :=
    exists_nilpotentExpAction_pow_eps_pos_bounds hy₀Y hy₁ hU hsub hg hg_pos hN hx₀
  have hX_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let C : ℝ := max |Real.log (c_low / ‖x₀‖)| |Real.log (c_high / ‖x₀‖)|
  refine ⟨ε₁, hε₁, C, le_trans (abs_nonneg _) (le_max_left _ _), fun y hy ε hε ↦ ?_⟩
  have hb := hbounds y hy ε hε
  have hlow : c_low / ‖x₀‖ ≤
      ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖ :=
    div_le_div_of_nonneg_right hb.1 hX_pos.le
  have hhigh :
      ε ^ nilpotentOrder N x₀ * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ / ‖x₀‖ ≤
        c_high / ‖x₀‖ :=
    div_le_div_of_nonneg_right hb.2 hX_pos.le
  have hlog_low : Real.log (c_low / ‖x₀‖) ≤ nilpotentLogTerm g N y₀ y ε x₀ := by
    rw [nilpotentLogTerm_def]
    exact Real.log_le_log (div_pos hc_low hX_pos) hlow
  have hlog_high : nilpotentLogTerm g N y₀ y ε x₀ ≤ Real.log (c_high / ‖x₀‖) := by
    rw [nilpotentLogTerm_def]
    exact Real.log_le_log (div_pos (hc_low.trans_le hb.1) hX_pos) hhigh
  rw [abs_le]
  constructor
  · have h1 : -C ≤ -|Real.log (c_low / ‖x₀‖)| := neg_le_neg (le_max_left _ _)
    exact h1.trans ((neg_abs_le _).trans hlog_low)
  · exact hlog_high.trans ((le_abs_self _).trans (le_max_right _ _))

/-- Uniform `O(1)` bound on the remainder
`logNormRatio lam g N y₀ y ε x₀ - (phiInt lam g y₀ y 0 / ε + d * log (1 / ε))`
over `[y₁, Y] × (0, ε₁]` for `y₁ ∈ (y₀, Y]`. -/
theorem exists_logNormRatio_phiZero_remainder_bound_on_Icc {n : ℕ} {lam g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y₁ Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hy₁ : y₁ ∈ Ioc y₀ Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hlam : ContDiffOn ℝ 1 (Function.uncurry lam) U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) (hN : IsNilpotent N) (hx₀ : x₀ ≠ 0) :
    ∃ ε₁ > 0, ∃ C ≥ 0, ∀ y ∈ Icc y₁ Y, ∀ ε ∈ Ioc 0 ε₁,
      |logNormRatio lam g N y₀ y ε x₀ -
        (phiInt lam g y₀ y 0 / ε + (nilpotentOrder N x₀ : ℝ) * Real.log (1 / ε))| ≤ C := by
  obtain ⟨ε₀, hε₀, _, _, _, _, C_Φ, hC_Φ, _, _, _, _, _, _, hphi_bound, _⟩ :=
    exists_phiInt_psiInt_eps_bounds hy₀Y hU hsub hlam hg hg_pos
  obtain ⟨ε₂, hε₂, C_log, hC_log, hlog_bound⟩ :=
    exists_nilpotentLogTerm_bound_on_Icc hy₀Y hy₁ hU hsub hg hg_pos hN hx₀
  refine ⟨min ε₀ ε₂, lt_min hε₀ hε₂, C_Φ + C_log, add_nonneg hC_Φ hC_log,
    fun y hy ε hε ↦ ?_⟩
  have hy_big : y ∈ Icc y₀ Y := ⟨hy₁.1.le.trans hy.1, hy.2⟩
  have hε_mem : ε ∈ Icc (-ε₀) ε₀ :=
    ⟨by linarith [hε.1, hε₀], hε.2.trans (min_le_left _ _)⟩
  have hε_log : ε ∈ Ioc 0 ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hphi_div : |(phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε| ≤ C_Φ := by
    rw [abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
    simpa only [abs_of_pos hε.1] using hphi_bound y hy_big ε hε_mem
  have hrem_eq :
      logNormRatio lam g N y₀ y ε x₀ -
        (phiInt lam g y₀ y 0 / ε + (nilpotentOrder N x₀ : ℝ) * Real.log (1 / ε)) =
        (phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε + nilpotentLogTerm g N y₀ y ε x₀ := by
    rw [logNormRatio_eq_phiZero_add hε.1 hx₀]
    ring
  rw [hrem_eq]
  exact (abs_add_le _ _).trans (add_le_add hphi_div (hlog_bound y hy ε hε_log))

/-- The nilpotent remainder in the `y`-derivative of `logNormRatio`. -/
noncomputable def nilpotentDerivRemainder {n : ℕ} (g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let x_u := nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀
  ⟪x_u, Matrix.toEuclideanCLM (𝕜 := ℝ) N x_u⟫_ℝ / (ε * g y ε * ‖x_u‖ ^ 2)

/-- Definitional unfolding of `nilpotentDerivRemainder`. -/
theorem nilpotentDerivRemainder_def {n : ℕ} (g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentDerivRemainder g N y₀ y ε x₀ =
      let x_u := nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀
      ⟪x_u, Matrix.toEuclideanCLM (𝕜 := ℝ) N x_u⟫_ℝ / (ε * g y ε * ‖x_u‖ ^ 2) := by
  rfl

/-- Derivative within `[a, b]` of `u ↦ ‖nilpotentFastProfile lam g N y₀ u ε x₀‖ ^ 2`. -/
theorem hasDerivWithinAt_norm_sq_nilpotentFastProfile {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) {a b y₀ y ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (hy₀ : y₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivWithinAt (fun u ↦ ‖nilpotentFastProfile lam g N y₀ u ε x₀‖ ^ 2)
      ((2 / (ε * g y ε)) *
        (lam y ε * ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ ^ 2 +
          ⟪nilpotentFastProfile lam g N y₀ y ε x₀,
            Matrix.toEuclideanCLM (𝕜 := ℝ) N (nilpotentFastProfile lam g N y₀ y ε x₀)⟫_ℝ))
      (Icc a b) y := by
  have hprof := hasDerivWithinAt_nilpotentFastProfile lam g N x₀ hy₀ hy hlam hg hg₀
  refine hprof.norm_sq.congr_deriv ?_
  set f := nilpotentFastProfile lam g N y₀ y ε x₀
  set Nf := Matrix.toEuclideanCLM (𝕜 := ℝ) N f
  rw [inner_smul_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Derivative within `[a, b]` of `u ↦ logNormRatio lam g N y₀ u ε x₀` when `x₀ ≠ 0`. -/
theorem hasDerivWithinAt_logNormRatio {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) {a b y₀ y ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivWithinAt (fun u ↦ logNormRatio lam g N y₀ u ε x₀)
      (lam y ε / (ε * g y ε) +
        let x_u := nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀
        ⟪x_u, Matrix.toEuclideanCLM (𝕜 := ℝ) N x_u⟫_ℝ / (ε * g y ε * ‖x_u‖ ^ 2))
      (Icc a b) y := by
  have hsq := hasDerivWithinAt_norm_sq_nilpotentFastProfile lam g N x₀ hy₀ hy hlam hg hg₀
  have hf_ne : nilpotentFastProfile lam g N y₀ y ε x₀ ≠ 0 :=
    nilpotentFastProfile_ne_zero lam g N y₀ y ε hx₀
  have hsq_ne : ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hf_ne)
  have hlog_sq :=
    (((Real.hasDerivAt_log hsq_ne).comp_hasDerivWithinAt y hsq).const_mul (1 / 2 : ℝ)).sub_const
      (Real.log ‖x₀‖)
  change HasDerivWithinAt
    (fun u ↦ (1 / 2 : ℝ) * Real.log (‖nilpotentFastProfile lam g N y₀ u ε x₀‖ ^ 2) -
      Real.log ‖x₀‖) _ (Icc a b) y at hlog_sq
  have hfn_eq : (fun u ↦ (1 / 2 : ℝ) * Real.log (‖nilpotentFastProfile lam g N y₀ u ε x₀‖ ^ 2) -
      Real.log ‖x₀‖) = fun u ↦ logNormRatio lam g N y₀ u ε x₀ := by
    ext u
    have hu_pos : 0 < ‖nilpotentFastProfile lam g N y₀ u ε x₀‖ :=
      norm_pos_iff.mpr (nilpotentFastProfile_ne_zero lam g N y₀ u ε hx₀)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    rw [logNormRatio_def, Real.log_pow, Nat.cast_ofNat, Real.log_div hu_pos.ne' hx₀_pos.ne']
    ring
  rw [hfn_eq] at hlog_sq
  refine hlog_sq.congr_deriv ?_
  by_cases hε : ε = 0
  · simp [hε]
  · have hg_ne : g y ε ≠ 0 := hg₀ y hy
    have hE_ne : Real.exp (phiInt lam g y₀ y ε / ε) ≠ 0 := Real.exp_ne_zero _
    set x_u := nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀
    have hxu_ne : ‖x_u‖ ≠ 0 := norm_ne_zero_iff.mpr (nilpotentExpAction_ne_zero N _ hx₀)
    have hf_eq : nilpotentFastProfile lam g N y₀ y ε x₀ =
        Real.exp (phiInt lam g y₀ y ε / ε) • x_u :=
      nilpotentFastProfile_def lam g N y₀ y ε x₀
    have hnorm_sq_eq : ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ ^ 2 =
        Real.exp (phiInt lam g y₀ y ε / ε) ^ 2 * ‖x_u‖ ^ 2 := by
      rw [hf_eq, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hinner_eq :
        ⟪nilpotentFastProfile lam g N y₀ y ε x₀,
          Matrix.toEuclideanCLM (𝕜 := ℝ) N (nilpotentFastProfile lam g N y₀ y ε x₀)⟫_ℝ =
          Real.exp (phiInt lam g y₀ y ε / ε) ^ 2 *
            ⟪x_u, Matrix.toEuclideanCLM (𝕜 := ℝ) N x_u⟫_ℝ := by
      rw [hf_eq, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hnorm_sq_eq, hinner_eq]
    field_simp [hε, hg_ne, hE_ne, hxu_ne]

/-- Derivative within `[a, b]` of `u ↦ logNormRatio lam g N y₀ u ε x₀` in terms of
`nilpotentDerivRemainder`. -/
theorem hasDerivWithinAt_logNormRatio_remainder {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) {a b y₀ y ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivWithinAt (fun u ↦ logNormRatio lam g N y₀ u ε x₀)
      (lam y ε / (ε * g y ε) + nilpotentDerivRemainder g N y₀ y ε x₀)
      (Icc a b) y :=
  hasDerivWithinAt_logNormRatio lam g N hx₀ hy₀ hy hlam hg hg₀

/-- Uniform `O(1)` bound on `nilpotentDerivRemainder` over `[y₁, Y] × (0, ε₁]` for
`y₁ ∈ (y₀, Y]`. -/
theorem exists_nilpotentDerivRemainder_bound_on_Icc {n : ℕ} {g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y₁ Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hy₁ : y₁ ∈ Ioc y₀ Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) (hN : IsNilpotent N) (hx₀ : x₀ ≠ 0) :
    ∃ ε₁ > 0, ∃ m_g > 0, ∃ M_g > 0, ∃ C_d ≥ 0,
      Icc y₀ Y ×ˢ Icc (-ε₁) ε₁ ⊆ U ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₁) ε₁, m_g ≤ g y ε ∧ g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₁) ε₁, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y)) ∧
      ∀ y ∈ Icc y₁ Y, ∀ ε ∈ Ioc 0 ε₁,
        |nilpotentDerivRemainder g N y₀ y ε x₀| ≤ C_d := by
  obtain ⟨ε₀, hε₀, m_g, hm_g, M_g, hM_g, hrect0, hg_bounds0, hg_cont0⟩ :=
    exists_pos_lower_upper_g_on_Icc_prod hy₀Y.le hU hsub hg hg_pos
  obtain ⟨ε_pos, hε_pos, c_low, hc_low, _, _, hlow_bound⟩ :=
    exists_nilpotentExpAction_pow_eps_pos_bounds hy₀Y hy₁ hU hsub hg hg_pos hN hx₀
  let ε₁ : ℝ := min ε₀ ε_pos
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ hε_pos
  let d : ℕ := nilpotentOrder N x₀
  let M_Ψ : ℝ := (Y - y₀) / m_g
  let C_N : ℝ := ∑ k ∈ Finset.range d,
    (ε₀ ^ (d - k - 1) * M_Ψ ^ k / (k.factorial : ℝ)) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (k + 1)) x₀‖
  have hM_Ψ : 0 ≤ M_Ψ := div_nonneg (sub_nonneg.mpr hy₀Y.le) hm_g.le
  have hC_N : 0 ≤ C_N := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hε₀.le _) (pow_nonneg hM_Ψ _))
      (Nat.cast_nonneg _)) (norm_nonneg _)
  let C_d : ℝ := C_N / (m_g * c_low)
  have hC_d : 0 ≤ C_d := div_nonneg hC_N (mul_pos hm_g hc_low).le
  have hIcc_sub : Icc (-ε₁) ε₁ ⊆ Icc (-ε₀) ε₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨ε₁, hε₁_pos, m_g, hm_g, M_g, hM_g, C_d, hC_d,
    (prod_mono Subset.rfl hIcc_sub).trans hrect0,
    fun y hy ε hε ↦ hg_bounds0 y hy ε (hIcc_sub hε),
    fun ε hε ↦ hg_cont0 ε (hIcc_sub hε), ?_⟩
  intro y hy ε hε
  have hy_big : y ∈ Icc y₀ Y := ⟨hy₁.1.le.trans hy.1, hy.2⟩
  have hε_eps0 : ε ≤ ε₀ := hε.2.trans (min_le_left _ _)
  have hε_mem0 : ε ∈ Icc (-ε₀) ε₀ := ⟨by linarith [hε.1, hε₀], hε_eps0⟩
  have hε_pos_mem : ε ∈ Ioc 0 ε_pos := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hg_y_low : m_g ≤ g y ε := (hg_bounds0 y hy_big ε hε_mem0).1
  have hpsi_nn : 0 ≤ psiInt g y₀ y ε :=
    psiInt_nonneg (hg_cont0 ε hε_mem0)
      (fun s hs ↦ hm_g.trans_le (hg_bounds0 s hs ε hε_mem0).1) hy_big
  have hpsi_le : psiInt g y₀ y ε ≤ M_Ψ :=
    (psiInt_bounds_on_Icc hm_g (hg_cont0 ε hε_mem0)
      (fun s hs ↦ hg_bounds0 s hs ε hε_mem0) hy_big).2.trans
      (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 y₀) hm_g.le)
  let x_u := nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀
  let N_op := Matrix.toEuclideanCLM (𝕜 := ℝ) N
  have hx_u_pos : 0 < ‖x_u‖ := norm_pos_iff.mpr (nilpotentExpAction_ne_zero N _ hx₀)
  have hlow_xu : c_low ≤ ε ^ d * ‖x_u‖ := (hlow_bound y hy ε hε_pos_mem).1
  have hNx_expand : N_op x_u = ∑ k ∈ Finset.range d,
      ((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (k + 1)) x₀ := by
    dsimp only [x_u]
    rw [nilpotentExpAction_eq_sum_nilpotentOrder hN (psiInt g y₀ y ε / ε) x₀, map_sum]
    change ∑ k ∈ Finset.range (d + 1), N_op (((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀) = _
    rw [Finset.sum_range_succ]
    have hcomp : ∀ k : ℕ,
        N_op (((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀) =
          ((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (k + 1)) x₀ := by
      intro k
      rw [map_smul]
      congr 1
      change Matrix.toEuclideanCLM (𝕜 := ℝ) N (Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀) = _
      rw [← mul_apply_eq_comp, ← map_mul, ← pow_succ']
    have htop : Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (d + 1)) x₀ = 0 :=
      pow_toEuclideanCLM_eq_zero_of_lt hN (Nat.lt_succ_self d)
    simp_rw [hcomp]
    rw [htop, smul_zero, add_zero]
  have hNx_bound : ε ^ d * ‖N_op x_u‖ ≤ ε * C_N := by
    have hsmul : ε ^ d * ‖N_op x_u‖ = ‖ε ^ d • N_op x_u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε.1.le d)]
    rw [hsmul, hNx_expand, Finset.smul_sum]
    calc
      ‖∑ k ∈ Finset.range d, ε ^ d • (((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (k + 1)) x₀)‖
          ≤ ∑ k ∈ Finset.range d, ‖ε ^ d • (((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) •
              Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (k + 1)) x₀)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d,
            ε * ((ε₀ ^ (d - k - 1) * M_Ψ ^ k / (k.factorial : ℝ)) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (k + 1)) x₀‖) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < d := Finset.mem_range.mp hk
          rw [smul_smul]
          have hpow_sub : ε ^ d = ε * (ε ^ (d - k - 1) * ε ^ k) := by
            have h2 : 1 + (d - k - 1) + k = d := by omega
            calc
              ε ^ d = ε ^ (1 + (d - k - 1) + k) := by rw [h2]
              _ = ε * (ε ^ (d - k - 1) * ε ^ k) := by rw [pow_add, pow_add, pow_one, mul_assoc]
          have hcoeff : ε ^ d * ((psiInt g y₀ y ε / ε) ^ k / (k.factorial : ℝ)) =
              ε * (ε ^ (d - k - 1) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ)) := by
            rw [hpow_sub, div_pow]
            field_simp [hε.1.ne']
          have hcoeff_nn : 0 ≤ ε * (ε ^ (d - k - 1) * (psiInt g y₀ y ε) ^ k / (k.factorial : ℝ)) :=
            mul_nonneg hε.1.le (div_nonneg (mul_nonneg (pow_nonneg hε.1.le _)
              (pow_nonneg hpsi_nn _)) (Nat.cast_nonneg _))
          rw [hcoeff, norm_smul, Real.norm_of_nonneg hcoeff_nn, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hε.1.le
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact div_le_div_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ hε.1.le hε_eps0 _)
              (pow_le_pow_left₀ hpsi_nn hpsi_le k) (pow_nonneg hpsi_nn _) (pow_nonneg hε₀.le _))
            (Nat.cast_nonneg _)
      _ = ε * C_N := by rw [← Finset.mul_sum]
  have hden_pos : 0 < ε * g y ε * ‖x_u‖ ^ 2 :=
    mul_pos (mul_pos hε.1 (hm_g.trans_le hg_y_low)) (sq_pos_of_pos hx_u_pos)
  have hcs : |⟪x_u, N_op x_u⟫_ℝ| ≤ ‖x_u‖ * ‖N_op x_u‖ := abs_real_inner_le_norm x_u (N_op x_u)
  have halg : ‖N_op x_u‖ / (ε * g y ε * ‖x_u‖) =
      (ε ^ d * ‖N_op x_u‖) / (ε * g y ε * (ε ^ d * ‖x_u‖)) := by
    field_simp [(pow_pos hε.1 d).ne']
  calc
    |nilpotentDerivRemainder g N y₀ y ε x₀|
        = |⟪x_u, N_op x_u⟫_ℝ| / (ε * g y ε * ‖x_u‖ ^ 2) := by
          rw [nilpotentDerivRemainder_def, abs_div, abs_of_pos hden_pos]
    _ ≤ (‖x_u‖ * ‖N_op x_u‖) / (ε * g y ε * ‖x_u‖ ^ 2) :=
          div_le_div_of_nonneg_right hcs hden_pos.le
    _ = ‖N_op x_u‖ / (ε * g y ε * ‖x_u‖) := by field_simp [hx_u_pos.ne']
    _ = (ε ^ d * ‖N_op x_u‖) / (ε * g y ε * (ε ^ d * ‖x_u‖)) := halg
    _ ≤ (ε * C_N) / (ε * m_g * c_low) := by
          refine div_le_div₀ (mul_nonneg hε.1.le hC_N) hNx_bound
            (mul_pos (mul_pos hε.1 hm_g) hc_low) ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hg_y_low hlow_xu hc_low.le (hm_g.trans_le hg_y_low).le) hε.1.le
    _ = C_d := by
          dsimp only [C_d]
          field_simp [hε.1.ne']

/-- Uniform `O(1)` derivative bound for `u ↦ logNormRatio lam g N y₀ u ε x₀` on `[y₁, Y] × (0, ε₁]`
for `y₁ ∈ (y₀, Y]`, returning the `ε`-uniform `g` bounds and slicewise continuity of `lam, g` on
`[y₀, Y]`. -/
theorem exists_logNormRatio_deriv_bound_on_Icc {n : ℕ} {lam g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y₁ Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hy₁ : y₁ ∈ Ioc y₀ Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hlam : ContDiffOn ℝ 1 (Function.uncurry lam) U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0) (hN : IsNilpotent N) (hx₀ : x₀ ≠ 0) :
    ∃ ε₁ > 0, ∃ m_g > 0, ∃ M_g > 0, ∃ C_d ≥ 0,
      Icc y₀ Y ×ˢ Icc (-ε₁) ε₁ ⊆ U ∧
      (∀ y ∈ Icc y₀ Y, ∀ ε ∈ Icc (-ε₁) ε₁, m_g ≤ g y ε ∧ g y ε ≤ M_g) ∧
      (∀ ε ∈ Icc (-ε₁) ε₁, ContinuousOn (fun s ↦ lam s ε) (Icc y₀ Y)) ∧
      (∀ ε ∈ Icc (-ε₁) ε₁, ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y)) ∧
      ∀ y ∈ Icc y₁ Y, ∀ ε ∈ Ioc 0 ε₁,
        |nilpotentDerivRemainder g N y₀ y ε x₀| ≤ C_d ∧
        HasDerivWithinAt (fun u ↦ logNormRatio lam g N y₀ u ε x₀)
          (lam y ε / (ε * g y ε) + nilpotentDerivRemainder g N y₀ y ε x₀) (Icc y₀ Y) y := by
  obtain ⟨ε₁, hε₁, m_g, hm_g, M_g, hM_g, C_d, hC_d, hrect, hg_bounds, hg_cont, hrem_bound⟩ :=
    exists_nilpotentDerivRemainder_bound_on_Icc hy₀Y hy₁ hU hsub hg hg_pos hN hx₀
  have hlam_cont : ∀ ε ∈ Icc (-ε₁) ε₁, ContinuousOn (fun s ↦ lam s ε) (Icc y₀ Y) :=
    fun ε hε ↦ (hlam.continuousOn.mono hrect).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, hε⟩
  refine ⟨ε₁, hε₁, m_g, hm_g, M_g, hM_g, C_d, hC_d, hrect, hg_bounds, hlam_cont, hg_cont, ?_⟩
  intro y hy ε hε
  have hε_mem : ε ∈ Icc (-ε₁) ε₁ := ⟨by linarith [hε.1, hε₁], hε.2⟩
  have hy_big : y ∈ Icc y₀ Y := ⟨hy₁.1.le.trans hy.1, hy.2⟩
  have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr hy₀Y.le
  have hg₀ : ∀ s ∈ Icc y₀ Y, g s ε ≠ 0 :=
    fun s hs ↦ (hm_g.trans_le (hg_bounds s hs ε hε_mem).1).ne'
  exact ⟨hrem_bound y hy ε hε, hasDerivWithinAt_logNormRatio_remainder lam g N hx₀ hy₀_mem hy_big
    (hlam_cont ε hε_mem) (hg_cont ε hε_mem) hg₀⟩

/-- Leading coefficient `C(y)` in the fixed-`y` asymptotic expansion of
`‖nilpotentFastProfile lam g N y₀ y ε x₀‖`. -/
noncomputable def asympNormCoeff {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (y₀ y : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (phiEpsDerivZero lam g y₀ y) *
    ((psiInt g y₀ y 0) ^ nilpotentOrder N x₀ / ((nilpotentOrder N x₀).factorial : ℝ)) *
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ nilpotentOrder N x₀) x₀‖

/-- Definitional unfolding of `asympNormCoeff`. -/
theorem asympNormCoeff_def {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (y₀ y : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    asympNormCoeff lam g N y₀ y x₀ =
      Real.exp (phiEpsDerivZero lam g y₀ y) *
        ((psiInt g y₀ y 0) ^ nilpotentOrder N x₀ / ((nilpotentOrder N x₀).factorial : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ nilpotentOrder N x₀) x₀‖ := by
  rfl

/-- Positivity of `asympNormCoeff` for `y ∈ (y₀, Y]` and `x₀ ≠ 0`. -/
theorem asympNormCoeff_pos {n : ℕ} (lam : ℝ → ℝ → ℝ) {g : ℝ → ℝ → ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) {y₀ y Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ContinuousOn (fun s ↦ g s 0) (Icc y₀ Y)) (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s 0)
    (hy : y ∈ Ioc y₀ Y) (hx₀ : x₀ ≠ 0) :
    0 < asympNormCoeff lam g N y₀ y x₀ := by
  have hpsi_pos : 0 < psiInt g y₀ y 0 := psiInt_pos hg hg_pos hy
  have hNd_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ nilpotentOrder N x₀) x₀‖ :=
    norm_pos_iff.mpr (pow_toEuclideanCLM_nilpotentOrder_ne_zero hx₀)
  refine mul_pos (mul_pos (Real.exp_pos _) (div_pos (pow_pos hpsi_pos _) ?_)) hNd_pos
  exact Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- Fixed-`y` leading asymptotic for `‖nilpotentFastProfile lam g N y₀ y ε x₀‖` as `ε → 0⁺`
for any `y ∈ (y₀, Y]` and `x₀ ≠ 0`. -/
theorem tendsto_norm_nilpotentFastProfile_div_asymp {n : ℕ} {lam g : ℝ → ℝ → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {y₀ y Y : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hy₀Y : y₀ < Y) (hU : IsOpen U) (hsub : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U)
    (hlam : ContDiffOn ℝ 1 (Function.uncurry lam) U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s 0) (hN : IsNilpotent N) (hx₀ : x₀ ≠ 0)
    (hy : y ∈ Ioc y₀ Y) :
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ /
        (asympNormCoeff lam g N y₀ y x₀ * Real.exp (phiInt lam g y₀ y 0 / ε) *
          ε ^ (-(nilpotentOrder N x₀ : ℤ))))
      (𝓝[>] 0) (𝓝 1) := by
  let d : ℕ := nilpotentOrder N x₀
  obtain ⟨ε₀, hε₀, _, _, _, _, K, _, hrect, _, hg_cont, hbound⟩ :=
    exists_nilpotentExpAction_pow_eps_mul_sub_bound hy₀Y hU hsub hg hg_pos hN
  have h0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
  have hL_pos :
      0 < ((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ := by
    have hpsi_pos : 0 < psiInt g y₀ y 0 := psiInt_pos (hg_cont 0 h0_mem) hg_pos hy
    have hNd_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖ :=
      norm_pos_iff.mpr (pow_toEuclideanCLM_nilpotentOrder_ne_zero hx₀)
    exact mul_pos (div_pos (pow_pos hpsi_pos d) (Nat.cast_pos.mpr (Nat.factorial_pos d))) hNd_pos
  have hphi_tend :
      Tendsto (fun ε ↦ (phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε)
        (𝓝[>] 0) (𝓝 (phiEpsDerivZero lam g y₀ y)) :=
    (tendsto_phiInt_sub_zero_div_eps hy₀Y hU hsub hlam hg hg_pos (Ioc_subset_Icc_self hy)).mono_left
      (nhdsWithin_mono 0 (fun _ h ↦ ne_of_gt h))
  have hexp_tend :
      Tendsto (fun ε ↦ Real.exp ((phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε -
        phiEpsDerivZero lam g y₀ y)) (𝓝[>] 0) (𝓝 1) := by
    have hsub_tend := hphi_tend.sub_const (phiEpsDerivZero lam g y₀ y)
    rw [sub_self] at hsub_tend
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hsub_tend
  have hpoly_tend :
      Tendsto (fun ε ↦ ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖)
        (𝓝[>] 0)
        (𝓝 (((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hK_tend : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝 0) (𝓝 (K * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at hmul
      exact hmul.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hK_tend
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · have hIoc : Ioc 0 ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hε₀
      refine mem_of_superset hIoc fun ε hε ↦ ?_
      dsimp only [d]
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs]
      exact hbound y (Ioc_subset_Icc_self hy) ε hε
  have hratio_tend :
      Tendsto (fun ε ↦ (ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖) /
        (((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖))
        (𝓝[>] 0) (𝓝 1) := by
    simpa only [div_self hL_pos.ne'] using
      hpoly_tend.div_const (((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖)
  have hprod_tend :
      Tendsto (fun ε ↦
        Real.exp ((phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε - phiEpsDerivZero lam g y₀ y) *
          ((ε ^ d * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖) /
            (((psiInt g y₀ y 0) ^ d / (d.factorial : ℝ)) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ d) x₀‖)))
        (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_one] using hexp_tend.mul hratio_tend
  refine hprod_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hE_pos : 0 < Real.exp (phiInt lam g y₀ y ε / ε) := Real.exp_pos _
  have hnorm_prof :
      ‖nilpotentFastProfile lam g N y₀ y ε x₀‖ =
        Real.exp (phiInt lam g y₀ y ε / ε) * ‖nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀‖ := by
    rw [nilpotentFastProfile_def, norm_smul, Real.norm_of_nonneg hE_pos.le]
  have hzpow : ε ^ (-(d : ℤ)) = (ε ^ d)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hexp_alg :
      Real.exp ((phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε - phiEpsDerivZero lam g y₀ y) =
        Real.exp (phiInt lam g y₀ y ε / ε) /
          (Real.exp (phiEpsDerivZero lam g y₀ y) * Real.exp (phiInt lam g y₀ y 0 / ε)) := by
    have heq : (phiInt lam g y₀ y ε - phiInt lam g y₀ y 0) / ε - phiEpsDerivZero lam g y₀ y =
        phiInt lam g y₀ y ε / ε - (phiEpsDerivZero lam g y₀ y + phiInt lam g y₀ y 0 / ε) := by
      ring
    rw [heq, Real.exp_sub, Real.exp_add]
  rw [hnorm_prof, asympNormCoeff_def, hexp_alg, hzpow]
  dsimp only [d]
  field_simp [hε.ne', hL_pos.ne', (Real.exp_pos (phiEpsDerivZero lam g y₀ y)).ne',
    (Real.exp_pos (phiInt lam g y₀ y 0 / ε)).ne']

end LogNormAsymptotics

end Papers.arxiv_2610_15670

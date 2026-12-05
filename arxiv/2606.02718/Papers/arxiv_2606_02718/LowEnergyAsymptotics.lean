module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul C. W. Davies, Damien A. Easson,
   "Resonant delay in a stationary quantum clock: Lifting the threshold mask", arXiv:2606.02718
   (v1), https://arxiv.org/abs/2606.02718v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02718.TransferMatrix

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Low-Energy Transfer-Matrix Expansions, Zero-Energy Boundedness, and Phase Branches

Analytic and low-energy asymptotics for compactly supported one-dimensional Schrödinger potentials
on `[0, L]` (`Section \ref{sec:general-threshold}` and `Appendix \ref{app:low-energy}` of
`arXiv:2606.02718v1`):

1. Entire analyticity of `A_ℂ, B_ℂ, C_ℂ, D_ℂ` in `λ = k²`, realness of coefficients, and even
   `O(k⁶)` Taylor expansions `eq:abcd-even`.
2. Zero-energy boundedness characterization `C₀ = 0 ↔ ∃ bounded nontrivial zero-energy solution`
   (`eq:C0-criterion`).
3. Branch-independent phase-derivative identity `HasDerivAt δ (phaseDeriv w E) E`, phase-branch
   existence on open convex intervals, and `transFactor` differentiation.
4. Uniqueness of left-incidence scattering amplitudes `r(k)` and `t(k)` (`eq:t-transfer`).

## Main declarations

* `Papers.arxiv_2606_02718.transferEntryAC_taylor_remainder`,
  `Papers.arxiv_2606_02718.transferEntryBC_taylor_remainder`,
  `Papers.arxiv_2606_02718.transferEntryCC_taylor_remainder`,
  `Papers.arxiv_2606_02718.transferEntryDC_taylor_remainder`,
  `Papers.arxiv_2606_02718.transferA_even_expansion`,
  `Papers.arxiv_2606_02718.transferB_even_expansion`,
  `Papers.arxiv_2606_02718.transferC_even_expansion`,
  `Papers.arxiv_2606_02718.transferD_even_expansion`: even `O(k⁶)` low-energy expansions
  (`eq:abcd-even`).
* `Papers.arxiv_2606_02718.transferC_zero_eq_zero_iff_exists_bounded_nontrivial_sol`:
  zero-energy boundedness characterization (`eq:C0-criterion`).
* `Papers.arxiv_2606_02718.IsPhaseBranch.hasDerivAt`,
  `Papers.arxiv_2606_02718.IsPhaseBranch.hasDerivAt_phaseDeriv`,
  `Papers.arxiv_2606_02718.exists_isPhaseBranch_on_open_convex`,
  `Papers.arxiv_2606_02718.exists_isPhaseBranch_transFactor`: phase-branch derivative and
  existence theorems (`eq:Peres-def`, `eq:deltaP-body`).
* `Papers.arxiv_2606_02718.leftIncidenceScattSol_amps_eq`: uniqueness of scattering amplitudes.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Section `\ref{sec:general-threshold}` and Appendix `\ref{app:low-energy}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_02718

open Asymptotics Complex Filter MeasureTheory Set Topology

public section

/-! ### 1. Entire Analyticity and Even `O(k⁶)` Expansions (`eq:abcd-even`) -/

private lemma differentiable_transferEntryCC {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    Differentiable ℂ (transferEntryCC L V) := by
  simpa only [transferEntryCC_def] using
    TitchmarshWeyl.differentiable_thetaDeriv hV.locallyIntegrable 0 L

private lemma differentiable_transferEntryDC {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    Differentiable ℂ (transferEntryDC L V) := by
  simpa only [transferEntryDC_def] using
    TitchmarshWeyl.differentiable_phiDeriv hV.locallyIntegrable 0 L

private lemma entire_taylor_cubic_decomp (F : ℂ → ℂ) (z : ℂ) :
    let g1 := dslope F 0
    let g2 := dslope g1 0
    let g3 := dslope g2 0
    F z - (F 0 + g1 0 * z + g2 0 * z ^ 2) = z ^ 3 * g3 z := by
  intro g1 g2 g3
  have h1 : z * g1 z = F z - F 0 := by simpa [g1] using sub_smul_dslope F 0 z
  have h2 : z * g2 z = g1 z - g1 0 := by simpa [g2] using sub_smul_dslope g1 0 z
  have h3 : z * g3 z = g2 z - g2 0 := by simpa [g3] using sub_smul_dslope g2 0 z
  calc F z - (F 0 + g1 0 * z + g2 0 * z ^ 2)
      = (F z - F 0) - g1 0 * z - g2 0 * z ^ 2 := by ring
    _ = z * g1 z - g1 0 * z - g2 0 * z ^ 2 := by rw [h1]
    _ = z * (g1 z - g1 0) - g2 0 * z ^ 2 := by ring
    _ = z * (z * g2 z) - g2 0 * z ^ 2 := by rw [h2]
    _ = z ^ 2 * (g2 z - g2 0) := by ring
    _ = z ^ 2 * (z * g3 z) := by rw [h3]
    _ = z ^ 3 * g3 z := by ring

private lemma entire_taylor_cubic_remainder {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ a₀ a₁ a₂ : ℂ,
      (fun z : ℂ ↦ F z - (a₀ + a₁ * z + a₂ * z ^ 2)) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 3) := by
  have hA0 : AnalyticAt ℂ F 0 := hF.analyticAt 0
  let g1 := dslope F 0
  have hA1 : AnalyticAt ℂ g1 0 := hA0.dslope 0
  let g2 := dslope g1 0
  have hA2 : AnalyticAt ℂ g2 0 := hA1.dslope 0
  let g3 := dslope g2 0
  have hA3 : AnalyticAt ℂ g3 0 := hA2.dslope 0
  refine ⟨F 0, g1 0, g2 0, ?_⟩
  rw [funext (entire_taylor_cubic_decomp F)]
  have hbound : (fun z : ℂ ↦ z ^ 3 * g3 z) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 3 * (1 : ℂ)) :=
    (isBigO_refl (fun z : ℂ ↦ z ^ 3) (𝓝 0)).mul (hA3.continuousAt.isBigO_one (F := ℂ))
  simpa using hbound

/-- Complex Taylor remainder `A_ℂ(λ) - (a₀ + a₁ λ + a₂ λ²) = O(λ³)` as `λ → 0`. -/
theorem transferEntryAC_taylor_remainder {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ a₀ a₁ a₂ : ℂ,
      (fun lam : ℂ ↦ transferEntryAC L V lam - (a₀ + a₁ * lam + a₂ * lam ^ 2))
        =O[𝓝 (0 : ℂ)] (fun lam : ℂ ↦ lam ^ 3) := by
  have hd : Differentiable ℂ (transferEntryAC L V) := by
    simpa only [transferEntryAC_def] using
      TitchmarshWeyl.differentiable_thetaSol hV.locallyIntegrable 0 L
  exact entire_taylor_cubic_remainder hd

/-- Complex Taylor remainder `B_ℂ(λ) - (b₀ + b₁ λ + b₂ λ²) = O(λ³)` as `λ → 0`. -/
theorem transferEntryBC_taylor_remainder {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ b₀ b₁ b₂ : ℂ,
      (fun lam : ℂ ↦ transferEntryBC L V lam - (b₀ + b₁ * lam + b₂ * lam ^ 2))
        =O[𝓝 (0 : ℂ)] (fun lam : ℂ ↦ lam ^ 3) := by
  have hd : Differentiable ℂ (transferEntryBC L V) := by
    simpa only [transferEntryBC_def] using
      TitchmarshWeyl.differentiable_phiSol hV.locallyIntegrable 0 L
  exact entire_taylor_cubic_remainder hd

/-- Complex Taylor remainder `C_ℂ(λ) - (c₀ + c₁ λ + c₂ λ²) = O(λ³)` as `λ → 0`. -/
theorem transferEntryCC_taylor_remainder {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ c₀ c₁ c₂ : ℂ,
      (fun lam : ℂ ↦ transferEntryCC L V lam - (c₀ + c₁ * lam + c₂ * lam ^ 2))
        =O[𝓝 (0 : ℂ)] (fun lam : ℂ ↦ lam ^ 3) :=
  entire_taylor_cubic_remainder (differentiable_transferEntryCC hV)

/-- Complex Taylor remainder `D_ℂ(λ) - (d₀ + d₁ λ + d₂ λ²) = O(λ³)` as `λ → 0`. -/
theorem transferEntryDC_taylor_remainder {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ d₀ d₁ d₂ : ℂ,
      (fun lam : ℂ ↦ transferEntryDC L V lam - (d₀ + d₁ * lam + d₂ * lam ^ 2))
        =O[𝓝 (0 : ℂ)] (fun lam : ℂ ↦ lam ^ 3) :=
  entire_taylor_cubic_remainder (differentiable_transferEntryDC hV)

private lemma real_even_expansion_of_complex_cubic_explicit {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ k : ℝ, f k = (F ((k : ℂ) ^ 2)).re) {a₀ a₁ a₂ : ℂ}
    (hO : (fun lam : ℂ ↦ F lam - (a₀ + a₁ * lam + a₂ * lam ^ 2))
      =O[𝓝 (0 : ℂ)] (fun lam : ℂ ↦ lam ^ 3)) :
    (fun k : ℝ ↦ f k - (f 0 + a₁.re * k ^ 2 + a₂.re * k ^ 4))
      =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 6) := by
  have hcont_sq : Tendsto (fun k : ℝ ↦ (k : ℂ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.pow 2).tendsto' 0 0 (by simp)
  have hO_k : (fun k : ℝ ↦ F ((k : ℂ) ^ 2) -
      (a₀ + a₁ * (k : ℂ) ^ 2 + a₂ * ((k : ℂ) ^ 2) ^ 2)) =O[𝓝 (0 : ℝ)]
      (fun k : ℝ ↦ ((k : ℂ) ^ 2) ^ 3) :=
    hO.comp_tendsto hcont_sq
  have hO_re : (fun k : ℝ ↦ (F ((k : ℂ) ^ 2) -
      (a₀ + a₁ * (k : ℂ) ^ 2 + a₂ * ((k : ℂ) ^ 2) ^ 2)).re) =O[𝓝 (0 : ℝ)]
      (fun k : ℝ ↦ k ^ 6) := by
    rw [isBigO_iff] at hO_k ⊢
    obtain ⟨c, hc⟩ := hO_k
    refine ⟨c, ?_⟩
    filter_upwards [hc] with k hk
    have hre_le : ‖(F ((k : ℂ) ^ 2) - (a₀ + a₁ * (k : ℂ) ^ 2 + a₂ * ((k : ℂ) ^ 2) ^ 2)).re‖ ≤
        ‖F ((k : ℂ) ^ 2) - (a₀ + a₁ * (k : ℂ) ^ 2 + a₂ * ((k : ℂ) ^ 2) ^ 2)‖ :=
      Complex.abs_re_le_norm _
    have hnorm6 : ‖((k : ℂ) ^ 2) ^ 3‖ = ‖k ^ 6‖ := by
      rw [← pow_mul, ← Complex.ofReal_pow, Complex.norm_real]
    exact hre_le.trans (hk.trans_eq (by rw [hnorm6]))
  have ha₀ : f 0 = a₀.re := by
    obtain ⟨c, hc⟩ := isBigO_iff.mp hO
    have h0' := hc.self_of_nhds
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, norm_zero, norm_le_zero_iff] at h0'
    rw [hf 0, ofReal_zero, zero_pow two_ne_zero, sub_eq_zero.mp h0']
  refine hO_re.congr' ?_ EventuallyEq.rfl
  filter_upwards with k
  rw [hf k, ha₀]
  have hpow2 : ((k : ℂ) ^ 2).re = k ^ 2 ∧ ((k : ℂ) ^ 2).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨rfl, rfl⟩
  have hpow4 : (((k : ℂ) ^ 2) ^ 2).re = k ^ 4 ∧ (((k : ℂ) ^ 2) ^ 2).im = 0 := by
    rw [← pow_mul, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨rfl, rfl⟩
  simp only [sub_re, add_re, mul_re, hpow2.1, hpow2.2, hpow4.1, hpow4.2, mul_zero, sub_zero]

private lemma real_even_expansion_of_complex_cubic {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ k : ℝ, f k = (F ((k : ℂ) ^ 2)).re)
    (hrem : ∃ a₀ a₁ a₂ : ℂ,
      (fun lam : ℂ ↦ F lam - (a₀ + a₁ * lam + a₂ * lam ^ 2))
        =O[𝓝 (0 : ℂ)] (fun lam : ℂ ↦ lam ^ 3)) :
    ∃ A₂ A₄ : ℝ,
      (fun k : ℝ ↦ f k - (f 0 + A₂ * k ^ 2 + A₄ * k ^ 4))
        =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 6) := by
  obtain ⟨a₀, a₁, a₂, hO⟩ := hrem
  exact ⟨a₁.re, a₂.re, real_even_expansion_of_complex_cubic_explicit hf hO⟩

/-- Even `O(k⁶)` expansion `A(k) = A₀ + A₂ k² + A₄ k⁴ + O(k⁶)` (`eq:abcd-even`). -/
theorem transferA_even_expansion {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ A₂ A₄ : ℝ,
      (fun k : ℝ ↦ transferA L V k - (transferA L V 0 + A₂ * k ^ 2 + A₄ * k ^ 4))
        =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 6) :=
  real_even_expansion_of_complex_cubic (transferA_apply L V) (transferEntryAC_taylor_remainder hV)

/-- Even `O(k⁶)` expansion `B(k) = B₀ + B₂ k² + B₄ k⁴ + O(k⁶)` (`eq:abcd-even`). -/
theorem transferB_even_expansion {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ B₂ B₄ : ℝ,
      (fun k : ℝ ↦ transferB L V k - (transferB L V 0 + B₂ * k ^ 2 + B₄ * k ^ 4))
        =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 6) :=
  real_even_expansion_of_complex_cubic (transferB_apply L V) (transferEntryBC_taylor_remainder hV)

/-- Even `O(k⁶)` expansion `C(k) = C₀ + C₂ k² + C₄ k⁴ + O(k⁶)` (`eq:abcd-even`) with
`C₂ = transferC2`. -/
theorem transferC_even_expansion {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ C₄ : ℝ,
      (fun k : ℝ ↦ transferC L V k -
        (transferC L V 0 + transferC2 L V * k ^ 2 + C₄ * k ^ 4))
        =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 6) := by
  have hd : Differentiable ℂ (transferEntryCC L V) := differentiable_transferEntryCC hV
  have hA0 : AnalyticAt ℂ (transferEntryCC L V) 0 := hd.analyticAt 0
  let g1 := dslope (transferEntryCC L V) 0
  have hA1 : AnalyticAt ℂ g1 0 := hA0.dslope 0
  let g2 := dslope g1 0
  have hA2 : AnalyticAt ℂ g2 0 := hA1.dslope 0
  let g3 := dslope g2 0
  have hA3 : AnalyticAt ℂ g3 0 := hA2.dslope 0
  have hO_c : (fun z : ℂ ↦ transferEntryCC L V z -
      (transferEntryCC L V 0 + g1 0 * z + g2 0 * z ^ 2)) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 3) := by
    rw [funext (entire_taylor_cubic_decomp (transferEntryCC L V))]
    have hbound : (fun z : ℂ ↦ z ^ 3 * g3 z) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 3 * (1 : ℂ)) :=
      (isBigO_refl (fun z : ℂ ↦ z ^ 3) (𝓝 0)).mul (hA3.continuousAt.isBigO_one (F := ℂ))
    simpa using hbound
  have hO := real_even_expansion_of_complex_cubic_explicit (transferC_apply L V) hO_c
  have hg10 : (g1 0).re = transferC2 L V := by
    dsimp only [g1]
    rw [transferC2_def, dslope_same]
  rw [hg10] at hO
  exact ⟨(g2 0).re, hO⟩

/-- Even `O(k⁶)` expansion `D(k) = D₀ + D₂ k² + D₄ k⁴ + O(k⁶)` (`eq:abcd-even`). -/
theorem transferD_even_expansion {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ D₂ D₄ : ℝ,
      (fun k : ℝ ↦ transferD L V k - (transferD L V 0 + D₂ * k ^ 2 + D₄ * k ^ 4))
        =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 6) :=
  real_even_expansion_of_complex_cubic (transferD_apply L V) (transferEntryDC_taylor_remainder hV)

/-! ### 2. Zero-Energy Boundedness Criterion (`eq:C0-criterion`) -/

/-- Zero-energy boundedness characterization (`eq:C0-criterion`): `C₀ = 0` iff there exists
a globally bounded nontrivial zero-energy Carathéodory Schrödinger solution (`ψ(x) = u(x)`). -/
theorem transferC_zero_eq_zero_iff_exists_bounded_nontrivial_sol {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) :
    transferC L V 0 = 0 ↔
      ∃ u u' : ℝ → ℂ, TitchmarshWeyl.IsSchrodingerSolOn V 0 u u' Set.univ ∧
        (∃ x₀ : ℝ, u x₀ ≠ 0) ∧ ∃ M : ℝ, ∀ x : ℝ, ‖u x‖ ≤ M := by
  constructor
  · intro hC0
    obtain ⟨u, u', hsol, hu0, hu'0, _⟩ := existsUnique_isSchrodingerSol hV 0 1 0
    rw [zero_pow two_ne_zero] at hsol
    have hu'_cont : Continuous u' := hsol.continuous_deriv
    have hEnd := transferMatrix_endpoint_eq (k := 0) hV (by simpa using hsol.mono (subset_univ _))
    simp only [ofReal_zero, hu0, hu'0, hC0, mul_one, mul_zero, add_zero] at hEnd
    have hleft : ∀ x ≤ 0, u x = 1 := by
      intro x hx
      have hfree : ∀ t ∈ Icc x 0, u' t = 0 := by
        intro t ht
        have hsub := hsol.deriv_sub_eq_integral (Set.mem_univ t) (Set.mem_univ 0)
        have hcongr : ∫ r in t..0, ((V r : ℂ) - 0) * u r = 0 := by
          refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
          have hae0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp)
          filter_upwards [hae0] with r hr0 hr
          rw [uIoc_of_le ht.2] at hr
          have hVr : V r = 0 :=
            hV.eq_zero_of_notMem fun hmem ↦ by linarith [hmem.1, lt_of_le_of_ne hr.2 hr0]
          simp [hVr]
        rw [hcongr, hu'0] at hsub
        linear_combination -hsub
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsol.hasDerivAt t)
        (hu'_cont.intervalIntegrable x 0)
      have h0int : ∫ t in x..0, u' t = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦
          hfree t (uIcc_of_le hx ▸ ht)).trans intervalIntegral.integral_zero
      rw [h0int, hu0] at hsub
      linear_combination hsub
    have hright : ∀ x ≥ L, u x = (transferA L V 0 : ℂ) := by
      intro x hx
      have hfree : ∀ t ∈ Icc L x, u' t = 0 := by
        intro t ht
        have hsub := hsol.deriv_sub_eq_integral (Set.mem_univ L) (Set.mem_univ t)
        have hcongr : ∫ r in L..t, ((V r : ℂ) - 0) * u r = 0 := by
          refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
          filter_upwards with r hr
          rw [uIoc_of_le ht.1] at hr
          have hVr : V r = 0 := hV.eq_zero_of_notMem fun hmem ↦ by linarith [hmem.2, hr.1]
          simp [hVr]
        rw [hcongr, hEnd.2] at hsub
        linear_combination hsub
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsol.hasDerivAt t)
        (hu'_cont.intervalIntegrable L x)
      have h0int : ∫ t in L..x, u' t = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦
          hfree t (uIcc_of_le hx ▸ ht)).trans intervalIntegral.integral_zero
      rw [h0int, hEnd.1] at hsub
      linear_combination -hsub
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 L) hsol.continuous.continuousOn
    refine ⟨u, u', hsol, ⟨0, by simp [hu0]⟩, max (max 1 |transferA L V 0|) M₀, fun x ↦ ?_⟩
    by_cases hx0 : x ≤ 0
    · rw [hleft x hx0, norm_one]
      exact (le_max_left 1 _).trans (le_max_left _ _)
    · by_cases hxL : x ≤ L
      · exact (hM₀ x ⟨le_of_not_ge hx0, hxL⟩).trans (le_max_right _ _)
      · rw [hright x (le_of_not_ge hxL), Complex.norm_real, Real.norm_eq_abs]
        exact (le_max_right 1 _).trans (le_max_left _ _)
  · rintro ⟨u, u', hsol, ⟨x₀, hx₀⟩, M, hM⟩
    by_contra hC0
    have hu'_cont : Continuous u' := hsol.continuous_deriv
    have hEnd := transferMatrix_endpoint_eq (k := 0) hV (by simpa using hsol.mono (subset_univ _))
    have hleft_affine : ∀ x ≤ 0, u x = u 0 + u' 0 * (x : ℂ) := by
      intro x hx
      have hderiv : ∀ t ∈ Icc x 0, u' t = u' 0 := by
        intro t ht
        have hsub := hsol.deriv_sub_eq_integral (Set.mem_univ t) (Set.mem_univ 0)
        have hcongr : ∫ r in t..0, ((V r : ℂ) - 0) * u r = 0 := by
          refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
          have hae0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp)
          filter_upwards [hae0] with r hr0 hr
          rw [uIoc_of_le ht.2] at hr
          have hVr : V r = 0 :=
            hV.eq_zero_of_notMem fun hmem ↦ by linarith [hmem.1, lt_of_le_of_ne hr.2 hr0]
          simp [hVr]
        rw [hcongr] at hsub
        linear_combination -hsub
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsol.hasDerivAt t)
        (hu'_cont.intervalIntegrable x 0)
      have hint : ∫ t in x..0, u' t = u' 0 * (-(x : ℂ)) := by
        have hcongr : ∫ t in x..0, u' t = ∫ _t in x..0, u' 0 :=
          intervalIntegral.integral_congr fun t ht ↦ hderiv t (uIcc_of_le hx ▸ ht)
        rw [hcongr, intervalIntegral.integral_const, Complex.real_smul]
        push_cast; ring
      rw [hint] at hsub
      linear_combination hsub
    have hu'0 : u' 0 = 0 := by
      by_contra hne
      have hpos : 0 < ‖u' 0‖ := norm_pos_iff.mpr hne
      let R : ℝ := (max M 0 + ‖u 0‖ + 1) / ‖u' 0‖ + 1
      have hR : 0 < R := by positivity
      have hbound := hM (-R)
      rw [hleft_affine (-R) (by linarith)] at hbound
      have htri : ‖u' 0 * ((-R : ℝ) : ℂ)‖ ≤ ‖u 0 + u' 0 * ((-R : ℝ) : ℂ)‖ + ‖u 0‖ := by
        simpa using norm_sub_le (u 0 + u' 0 * ((-R : ℝ) : ℂ)) (u 0)
      have hnormR : ‖u' 0 * ((-R : ℝ) : ℂ)‖ = ‖u' 0‖ * R := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_neg]
      have hbig : max M 0 + ‖u 0‖ + 1 ≤ ‖u' 0‖ * R := by
        dsimp only [R]
        rw [mul_add, mul_div_cancel₀ _ hpos.ne']
        linarith
      linarith [le_max_left M 0]
    have hu0_ne : u 0 ≠ 0 := by
      intro hu0
      have huniq := TitchmarshWeyl.eqOn_of_isSchrodingerSolOn hV.locallyIntegrable
        Set.ordConnected_univ hsol (TitchmarshWeyl.IsSchrodingerSolOn.zero V 0 Set.univ)
        (Set.mem_univ 0) hu0 hu'0
      exact hx₀ (huniq.1 (Set.mem_univ x₀))
    simp only [hu'0, mul_zero, add_zero] at hEnd
    have hright_affine : ∀ x ≥ L, u x = u L + u' L * ((x - L : ℝ) : ℂ) := by
      intro x hx
      have hderiv : ∀ t ∈ Icc L x, u' t = u' L := by
        intro t ht
        have hsub := hsol.deriv_sub_eq_integral (Set.mem_univ L) (Set.mem_univ t)
        have hcongr : ∫ r in L..t, ((V r : ℂ) - 0) * u r = 0 := by
          refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
          filter_upwards with r hr
          rw [uIoc_of_le ht.1] at hr
          have hVr : V r = 0 := hV.eq_zero_of_notMem fun hmem ↦ by linarith [hmem.2, hr.1]
          simp [hVr]
        rw [hcongr] at hsub
        linear_combination hsub
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsol.hasDerivAt t)
        (hu'_cont.intervalIntegrable L x)
      have hint : ∫ t in L..x, u' t = u' L * ((x - L : ℝ) : ℂ) := by
        have hcongr : ∫ t in L..x, u' t = ∫ _t in L..x, u' L :=
          intervalIntegral.integral_congr fun t ht ↦ hderiv t (uIcc_of_le hx ▸ ht)
        rw [hcongr, intervalIntegral.integral_const, Complex.real_smul]
        ring
      rw [hint] at hsub
      linear_combination -hsub
    have hu'L_ne : u' L ≠ 0 := by
      rw [hEnd.2]
      exact mul_ne_zero (ofReal_ne_zero.mpr hC0) hu0_ne
    have hpos : 0 < ‖u' L‖ := norm_pos_iff.mpr hu'L_ne
    let R : ℝ := (max M 0 + ‖u L‖ + 1) / ‖u' L‖ + 1
    have hR : 0 < R := by positivity
    have hbound := hM (L + R)
    rw [hright_affine (L + R) (by linarith)] at hbound
    have hsubL : L + R - L = R := by ring
    rw [hsubL] at hbound
    have htri : ‖u' L * (R : ℂ)‖ ≤ ‖u L + u' L * (R : ℂ)‖ + ‖u L‖ := by
      simpa using norm_sub_le (u L + u' L * (R : ℂ)) (u L)
    have hnormR : ‖u' L * (R : ℂ)‖ = ‖u' L‖ * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hbig : max M 0 + ‖u L‖ + 1 ≤ ‖u' L‖ * R := by
      dsimp only [R]
      rw [mul_add, mul_div_cancel₀ _ hpos.ne']
      linarith
    linarith [le_max_left M 0]

/-! ### 3. Phase-Branch Derivative Identity -/

/-- Along any continuous phase branch `δ` of a differentiable nonvanishing complex amplitude `w`,
`δ` is differentiable at `E` with derivative `Im(w'(E) / w(E))` (`phaseDeriv w E`). -/
theorem IsPhaseBranch.hasDerivAt {w : ℝ → ℂ} {δ : ℝ → ℝ} {s : Set ℝ} {E : ℝ}
    (hbr : IsPhaseBranch w δ s) (hs : s ∈ 𝓝 E) {w' : ℂ} (hw : HasDerivAt w w' E)
    (hw0 : w E ≠ 0) : HasDerivAt δ ((w' / w E).im) E := by
  obtain ⟨hδ_cont, hδ_exp⟩ := isPhaseBranch_iff.mp hbr
  let u : ℝ → ℂ := fun t ↦ (w E)⁻¹ * w t
  have huE : u E = 1 := inv_mul_cancel₀ hw0
  have huE_slit : u E ∈ Complex.slitPlane := by
    rw [huE]
    exact Complex.one_mem_slitPlane
  have hu : HasDerivAt u ((w E)⁻¹ * w') E := hw.const_mul (w E)⁻¹
  have harg_deriv : HasDerivAt (fun t : ℝ ↦ Complex.arg (u t) + δ E) ((w' / w E).im) E := by
    have hlog := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt E
      ((Complex.hasDerivAt_log huE_slit).scomp E hu)).add_const (δ E)
    dsimp only [Function.comp_def] at hlog
    have hcongr : (fun t : ℝ ↦ Complex.imCLM (Complex.log (u t)) + δ E) =
        fun t : ℝ ↦ Complex.arg (u t) + δ E := by
      ext t
      simp [Complex.log_im]
    rw [hcongr] at hlog
    convert hlog using 1
    simp [huE, div_eq_mul_inv, mul_comm]
  have hcont_diff : ContinuousAt (fun t : ℝ ↦ δ t - (Complex.arg (u t) + δ E)) E :=
    (hδ_cont.continuousAt hs).sub harg_deriv.continuousAt
  have hdiffE : δ E - (Complex.arg (u E) + δ E) = 0 := by simp [huE]
  have hev_lt : ∀ᶠ t in 𝓝 E, |δ t - (Complex.arg (u t) + δ E)| < Real.pi := by
    have htend : Tendsto (fun t : ℝ ↦ δ t - (Complex.arg (u t) + δ E)) (𝓝 E) (𝓝 0) := by
      rw [← hdiffE]
      exact hcont_diff
    filter_upwards [htend (Metric.ball_mem_nhds 0 Real.pi_pos)] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hev_w0 : ∀ᶠ t in 𝓝 E, w t ≠ 0 := hw.continuousAt.eventually_ne hw0
  have hev_eq : ∀ᶠ t in 𝓝 E, δ t = Complex.arg (u t) + δ E := by
    filter_upwards [hs, hev_w0, hev_lt] with t hts hwt hlt
    have hut : u t ≠ 0 := mul_ne_zero (inv_ne_zero hw0) hwt
    have hexp_u : exp (Complex.arg (u t) * I) = u t / (‖u t‖ : ℂ) := Complex.exp_arg_mul_I hut
    have hexp_E : exp (I * (δ E : ℂ)) = w E / (‖w E‖ : ℂ) :=
      hδ_exp E (mem_of_mem_nhds hs)
    have hexp_t : exp (I * (δ t : ℂ)) = w t / (‖w t‖ : ℂ) := hδ_exp t hts
    have hexp_prod : exp (I * ((Complex.arg (u t) + δ E : ℝ) : ℂ)) = w t / (‖w t‖ : ℂ) := by
      have harg : I * ((Complex.arg (u t) + δ E : ℝ) : ℂ) =
          Complex.arg (u t) * I + I * (δ E : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, hexp_u, hexp_E]
      dsimp only [u]
      rw [norm_mul, norm_inv]
      have hwE_norm : (‖w E‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
      have hwt_norm : (‖w t‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwt)
      push_cast
      field_simp [hw0, hwE_norm, hwt_norm]
    have hexp_one : exp (I * ((δ t - (Complex.arg (u t) + δ E) : ℝ) : ℂ)) = 1 := by
      have hsub : I * ((δ t - (Complex.arg (u t) + δ E) : ℝ) : ℂ) =
          I * (δ t : ℂ) - I * ((Complex.arg (u t) + δ E : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, Complex.exp_sub, hexp_t, hexp_prod, div_self]
      exact div_ne_zero hwt (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwt))
    rw [mul_comm I, Complex.exp_eq_one_iff] at hexp_one
    obtain ⟨n, hn⟩ := hexp_one
    have him : δ t - (Complex.arg (u t) + δ E) = (n : ℝ) * (2 * Real.pi) := by
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [h2pi] at hn
      have him0 := congrArg Complex.im hn
      simpa only [mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, I_re, I_im,
        zero_mul, mul_zero, mul_one, add_zero] using him0
    have hn0 : n = 0 := by
      by_contra hnne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnne
      have habs : |δ t - (Complex.arg (u t) + δ E)| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [him, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) * Real.pi)]
      nlinarith [Real.pi_pos]
    subst hn0
    simp only [Int.cast_zero, zero_mul] at him
    exact sub_eq_zero.mp him
  exact harg_deriv.congr_of_eventuallyEq hev_eq

/-- Along any continuous phase branch `δ` of a differentiable nonvanishing complex amplitude `w`,
the derivative of `δ` equals `phaseDeriv w E` (`eq:Peres-def`, `eq:deltaP-body`). -/
theorem IsPhaseBranch.hasDerivAt_phaseDeriv {w : ℝ → ℂ} {δ : ℝ → ℝ} {s : Set ℝ} {E : ℝ}
    (hbr : IsPhaseBranch w δ s) (hs : s ∈ 𝓝 E) {w' : ℂ} (hw : HasDerivAt w w' E)
    (hw0 : w E ≠ 0) : HasDerivAt δ (phaseDeriv w E) E := by
  have h := hbr.hasDerivAt hs hw hw0
  rwa [← hw.deriv, ← phaseDeriv_apply] at h

/-! ### 4. Real Taylor Coefficients and Analytic Transfer-Matrix Derivatives -/

private lemma differentiable_dslope_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (dslope F 0) := by
  intro z
  by_cases hz : z = 0
  · subst hz
    exact ((hF.analyticAt 0).dslope 0).differentiableAt
  · have hcongr : dslope F 0 =ᶠ[𝓝 z] fun w ↦ w⁻¹ * (F w - F 0) := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      rw [dslope_of_ne _ hw, slope_def_module, sub_zero, smul_eq_mul]
    have hd : DifferentiableAt ℂ (fun w ↦ w⁻¹ * (F w - F 0)) z :=
      (differentiableAt_inv hz).mul ((hF z).sub (differentiableAt_const _))
    exact hd.congr_of_eventuallyEq hcongr

private lemma dslope_im_eq_zero_of_im_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ r : ℝ, (F (r : ℂ)).im = 0) (r : ℝ) :
    (dslope F 0 (r : ℂ)).im = 0 := by
  by_cases hr : r = 0
  · subst hr
    rw [ofReal_zero, dslope_same]
    have hdiff : HasDerivAt (fun t : ℝ ↦ F (t : ℂ)) (deriv F 0) 0 := by
      simpa using (hF 0).hasDerivAt.comp_ofReal
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (F (t : ℂ) - F 0))
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv F 0)) := by
      have hs := hdiff.tendsto_slope_zero
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
      simp [Complex.real_smul]
    have him : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ * (F (t : ℂ) - F 0)).im)
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv F 0).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp htend
    have hzero : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ((t : ℂ)⁻¹ * (F (t : ℂ) - F 0)).im = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
      have h1 : (F (t : ℂ)).im = 0 := hreal t
      have h0 : (F 0).im = 0 := by simpa using hreal 0
      rw [← Complex.ofReal_inv]
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, sub_im, h1, h0, sub_zero, mul_zero,
        add_zero]
    exact tendsto_nhds_unique him (tendsto_const_nhds.congr' (EventuallyEq.symm hzero))
  · rw [dslope_of_ne _ (ofReal_ne_zero.mpr hr), slope_def_module, sub_zero, smul_eq_mul,
      ← Complex.ofReal_inv]
    have h1 : (F (r : ℂ)).im = 0 := hreal r
    have h0 : (F 0).im = 0 := by simpa using hreal 0
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, sub_im, h1, h0, sub_zero, mul_zero,
      add_zero]

/-- Any entire function `F : ℂ → ℂ` taking real values on `ℝ` has real Taylor coefficients at
`0` up to quadratic order with `O(λ³)` remainder. -/
theorem entire_real_taylor_cubic {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ r : ℝ, (F (r : ℂ)).im = 0) :
    (F 0).im = 0 ∧ (deriv F 0).im = 0 ∧ ∃ a₂ : ℝ,
      (fun lam : ℂ ↦ F lam - (((F 0).re : ℂ) + ((deriv F 0).re : ℂ) * lam +
        (a₂ : ℂ) * lam ^ 2)) =O[𝓝 (0 : ℂ)] (fun lam : ℂ ↦ lam ^ 3) := by
  have hF0 : (F 0).im = 0 := by simpa using hreal 0
  let g1 := dslope F 0
  have hg1_diff : Differentiable ℂ g1 := differentiable_dslope_of_differentiable hF
  have hg1_real : ∀ r : ℝ, (g1 (r : ℂ)).im = 0 := dslope_im_eq_zero_of_im_eq_zero hF hreal
  have hg1_0 : (g1 0).im = 0 := by simpa using hg1_real 0
  have hd0 : (deriv F 0).im = 0 := by rwa [← dslope_same F 0]
  let g2 := dslope g1 0
  have hg2_real : ∀ r : ℝ, (g2 (r : ℂ)).im = 0 := dslope_im_eq_zero_of_im_eq_zero hg1_diff hg1_real
  have hg2_0 : (g2 0).im = 0 := by simpa using hg2_real 0
  let g3 := dslope g2 0
  have hA3 : AnalyticAt ℂ g3 0 := (((hF.analyticAt 0).dslope 0).dslope 0).dslope 0
  refine ⟨hF0, hd0, (g2 0).re, ?_⟩
  have hF0_eq : ((F 0).re : ℂ) = F 0 := Complex.ext rfl hF0.symm
  have hd0_eq : ((deriv F 0).re : ℂ) = g1 0 := by
    dsimp only [g1]
    rw [dslope_same]
    exact Complex.ext rfl hd0.symm
  have hg2_eq : ((g2 0).re : ℂ) = g2 0 := Complex.ext rfl hg2_0.symm
  have hdecomp : ∀ z : ℂ,
      F z - (((F 0).re : ℂ) + ((deriv F 0).re : ℂ) * z + ((g2 0).re : ℂ) * z ^ 2) =
        z ^ 3 * g3 z := fun z ↦ by
    rw [hF0_eq, hd0_eq, hg2_eq]
    exact entire_taylor_cubic_decomp F z
  rw [funext hdecomp]
  have hbound : (fun z : ℂ ↦ z ^ 3 * g3 z) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 3 * (1 : ℂ)) :=
    (isBigO_refl (fun z : ℂ ↦ z ^ 3) (𝓝 0)).mul (hA3.continuousAt.isBigO_one (F := ℂ))
  simpa using hbound

/-- Entire differentiability of `transferEntryAC L V`. -/
theorem differentiable_transferEntryAC {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    Differentiable ℂ (transferEntryAC L V) := by
  simpa only [transferEntryAC_def] using
    TitchmarshWeyl.differentiable_thetaSol hV.locallyIntegrable 0 L

/-- Entire differentiability of `transferEntryBC L V`. -/
theorem differentiable_transferEntryBC {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    Differentiable ℂ (transferEntryBC L V) := by
  simpa only [transferEntryBC_def] using
    TitchmarshWeyl.differentiable_phiSol hV.locallyIntegrable 0 L

/-- Entire differentiability of `transferEntryCC L V`. -/
theorem differentiable_transferEntryCC_pub {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    Differentiable ℂ (transferEntryCC L V) :=
  differentiable_transferEntryCC hV

/-- Entire differentiability of `transferEntryDC L V`. -/
theorem differentiable_transferEntryDC_pub {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    Differentiable ℂ (transferEntryDC L V) :=
  differentiable_transferEntryDC hV

/-- Real-valuedness of `transferEntryAC..DC` on real spectral parameter `r : ℝ`. -/
theorem transferEntry_im_eq_zero {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) (r : ℝ) :
    (transferEntryAC L V (r : ℂ)).im = 0 ∧ (transferEntryBC L V (r : ℂ)).im = 0 ∧
      (transferEntryCC L V (r : ℂ)).im = 0 ∧ (transferEntryDC L V (r : ℂ)).im = 0 := by
  simp only [transferEntryAC_apply, transferEntryBC_apply, transferEntryCC_apply,
    transferEntryDC_apply]
  exact ⟨TitchmarshWeyl.im_thetaSol_ofReal hV.locallyIntegrable 0 r L,
    TitchmarshWeyl.im_phiSol_ofReal hV.locallyIntegrable 0 r L,
    TitchmarshWeyl.im_thetaDeriv_ofReal hV.locallyIntegrable 0 r L,
    TitchmarshWeyl.im_phiDeriv_ofReal hV.locallyIntegrable 0 r L⟩

/-- At `E ≥ 0`, `(transferA L V (√E) : ℂ) = transferEntryAC L V E`, and similarly for `B, C, D`. -/
theorem transfer_sqrt_coe_eq {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) {E : ℝ}
    (hE : 0 ≤ E) :
    (transferA L V (Real.sqrt E) : ℂ) = transferEntryAC L V (E : ℂ) ∧
      (transferB L V (Real.sqrt E) : ℂ) = transferEntryBC L V (E : ℂ) ∧
      (transferC L V (Real.sqrt E) : ℂ) = transferEntryCC L V (E : ℂ) ∧
      (transferD L V (Real.sqrt E) : ℂ) = transferEntryDC L V (E : ℂ) := by
  obtain ⟨hA, hB, hC, hD⟩ := transferEntry_im_eq_zero hV E
  have hsq : ((Real.sqrt E : ℝ) : ℂ) ^ 2 = (E : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transferA_apply, hsq]; exact Complex.ext rfl hA.symm
  · rw [transferB_apply, hsq]; exact Complex.ext rfl hB.symm
  · rw [transferC_apply, hsq]; exact Complex.ext rfl hC.symm
  · rw [transferD_apply, hsq]; exact Complex.ext rfl hD.symm

/-- Realness of `deriv (transferEntryCC L V) 0`, so `deriv (transferEntryCC L V) 0 = transferC2`. -/
theorem deriv_transferEntryCC_zero_eq {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    deriv (transferEntryCC L V) 0 = (transferC2 L V : ℂ) := by
  have h := (entire_real_taylor_cubic (differentiable_transferEntryCC hV)
    (fun r ↦ (transferEntry_im_eq_zero hV r).2.2.1)).2.1
  rw [transferC2_def]
  exact Complex.ext rfl h

/-- Complex derivative of `E ↦ transFactor L V (Real.sqrt E)` for `E > 0`. -/
theorem hasDerivAt_transFactor_sqrt {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {E : ℝ} (hE : 0 < E) :
    ∃ w' : ℂ, HasDerivAt (fun e : ℝ ↦ transFactor L V (Real.sqrt e)) w' E ∧
      ContinuousOn (fun e : ℝ ↦ deriv (fun t : ℝ ↦ transFactor L V (Real.sqrt t)) e)
        (Ioi 0) := by
  have hAC := differentiable_transferEntryAC hV
  have hBC := differentiable_transferEntryBC hV
  have hCC := differentiable_transferEntryCC hV
  have hDC := differentiable_transferEntryDC hV
  let den (e : ℝ) : ℂ :=
    I * (Real.sqrt e : ℂ) * (transferEntryAC L V (e : ℂ) + transferEntryDC L V (e : ℂ)) +
      (e : ℂ) * transferEntryBC L V (e : ℂ) - transferEntryCC L V (e : ℂ)
  have hden_eq : ∀ e ∈ Ioi (0 : ℝ),
      transFactor L V (Real.sqrt e) = (2 * I * (Real.sqrt e : ℂ)) / den e := by
    intro e he
    obtain ⟨hA, hB, hC, hD⟩ := transfer_sqrt_coe_eq hV (le_of_lt he)
    rw [transFactor_apply, scattDenom_apply, hA, hB, hC, hD]
    have hsq : ((Real.sqrt e : ℝ) : ℂ) ^ 2 = (e : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt he)]
    rw [hsq]
  have hcont_deriv (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
      Continuous (fun e : ℝ ↦ deriv F (e : ℂ)) :=
    ((hF.contDiff (n := 2)).continuous_deriv (by simp)).comp Complex.continuous_ofReal
  have hden_deriv : ∀ e ∈ Ioi (0 : ℝ), ∃ d' : ℂ, HasDerivAt den d' e := by
    intro e (he : 0 < e)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t : ℂ))
        (((1 / (2 * Real.sqrt e) : ℝ) : ℂ)) e :=
      (Real.hasDerivAt_sqrt he.ne').ofReal_comp
    have hA_d : HasDerivAt (fun t : ℝ ↦ transferEntryAC L V (t : ℂ))
        (deriv (transferEntryAC L V) (e : ℂ)) e := by
      simpa using (hAC (e : ℂ)).hasDerivAt.comp_ofReal
    have hB_d : HasDerivAt (fun t : ℝ ↦ transferEntryBC L V (t : ℂ))
        (deriv (transferEntryBC L V) (e : ℂ)) e := by
      simpa using (hBC (e : ℂ)).hasDerivAt.comp_ofReal
    have hC_d : HasDerivAt (fun t : ℝ ↦ transferEntryCC L V (t : ℂ))
        (deriv (transferEntryCC L V) (e : ℂ)) e := by
      simpa using (hCC (e : ℂ)).hasDerivAt.comp_ofReal
    have hD_d : HasDerivAt (fun t : ℝ ↦ transferEntryDC L V (t : ℂ))
        (deriv (transferEntryDC L V) (e : ℂ)) e := by
      simpa using (hDC (e : ℂ)).hasDerivAt.comp_ofReal
    have h1 := ((hsqrt.const_mul I).mul (hA_d.add hD_d)).add
      ((hasDerivAt_id e).ofReal_comp.mul hB_d)
    exact ⟨_, h1.sub hC_d⟩
  let den' (e : ℝ) : ℂ :=
    (I * (((1 / (2 * Real.sqrt e) : ℝ) : ℂ)) *
        (transferEntryAC L V (e : ℂ) + transferEntryDC L V (e : ℂ)) +
      I * (Real.sqrt e : ℂ) *
        (deriv (transferEntryAC L V) (e : ℂ) + deriv (transferEntryDC L V) (e : ℂ))) +
      (transferEntryBC L V (e : ℂ) + (e : ℂ) * deriv (transferEntryBC L V) (e : ℂ)) -
      deriv (transferEntryCC L V) (e : ℂ)
  have hden_hasDeriv : ∀ e ∈ Ioi (0 : ℝ), HasDerivAt den (den' e) e := by
    intro e (he : 0 < e)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t : ℂ))
        (((1 / (2 * Real.sqrt e) : ℝ) : ℂ)) e :=
      (Real.hasDerivAt_sqrt he.ne').ofReal_comp
    have hA_d : HasDerivAt (fun t : ℝ ↦ transferEntryAC L V (t : ℂ))
        (deriv (transferEntryAC L V) (e : ℂ)) e := by
      simpa using (hAC (e : ℂ)).hasDerivAt.comp_ofReal
    have hB_d : HasDerivAt (fun t : ℝ ↦ transferEntryBC L V (t : ℂ))
        (deriv (transferEntryBC L V) (e : ℂ)) e := by
      simpa using (hBC (e : ℂ)).hasDerivAt.comp_ofReal
    have hC_d : HasDerivAt (fun t : ℝ ↦ transferEntryCC L V (t : ℂ))
        (deriv (transferEntryCC L V) (e : ℂ)) e := by
      simpa using (hCC (e : ℂ)).hasDerivAt.comp_ofReal
    have hD_d : HasDerivAt (fun t : ℝ ↦ transferEntryDC L V (t : ℂ))
        (deriv (transferEntryDC L V) (e : ℂ)) e := by
      simpa using (hDC (e : ℂ)).hasDerivAt.comp_ofReal
    have h1 := ((hsqrt.const_mul I).mul (hA_d.add hD_d)).add
      ((hasDerivAt_id e).ofReal_comp.mul hB_d)
    have h2 := h1.sub hC_d
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [den])).congr_deriv ?_
    simp [den', id_eq]
  have hden_ne : ∀ e ∈ Ioi (0 : ℝ), den e ≠ 0 := by
    intro e (he : 0 < e)
    obtain ⟨hA, hB, hC, hD⟩ := transfer_sqrt_coe_eq hV (le_of_lt he)
    have hΔ := scattDenom_ne_zero hV (k := Real.sqrt e) (Real.sqrt_ne_zero'.mpr he)
    have hsq : ((Real.sqrt e : ℝ) : ℂ) ^ 2 = (e : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt he)]
    rwa [scattDenom_apply, hA, hB, hC, hD, hsq] at hΔ
  have hq : ∀ e ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (2 * I * (Real.sqrt t : ℂ)) / den t)
        (((2 * I * (((1 / (2 * Real.sqrt e) : ℝ) : ℂ))) * den e -
          (2 * I * (Real.sqrt e : ℂ)) * den' e) / den e ^ 2) e := by
    intro e (he : 0 < e)
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * I * (Real.sqrt t : ℂ))
        (2 * I * (((1 / (2 * Real.sqrt e) : ℝ) : ℂ))) e :=
      ((Real.hasDerivAt_sqrt he.ne').ofReal_comp).const_mul (2 * I)
    exact hnum.div (hden_hasDeriv e he) (hden_ne e he)
  have htf : ∀ e ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ transFactor L V (Real.sqrt t))
        (((2 * I * (((1 / (2 * Real.sqrt e) : ℝ) : ℂ))) * den e -
          (2 * I * (Real.sqrt e : ℂ)) * den' e) / den e ^ 2) e := by
    intro e (he : 0 < e)
    have hev : (fun t : ℝ ↦ transFactor L V (Real.sqrt t)) =ᶠ[𝓝 e]
        (fun t : ℝ ↦ (2 * I * (Real.sqrt t : ℂ)) / den t) := by
      filter_upwards [isOpen_Ioi.mem_nhds he] with t ht
      exact hden_eq t ht
    exact (hq e he).congr_of_eventuallyEq hev
  refine ⟨_, htf E hE, ?_⟩
  have hcont_den : Continuous den := by
    have hsqrt_c : Continuous (fun t : ℝ ↦ (Real.sqrt t : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sqrt
    exact (((continuous_const.mul hsqrt_c).mul
      ((hAC.continuous.comp Complex.continuous_ofReal).add
        (hDC.continuous.comp Complex.continuous_ofReal))).add
      (Complex.continuous_ofReal.mul (hBC.continuous.comp Complex.continuous_ofReal))).sub
      (hCC.continuous.comp Complex.continuous_ofReal)
  have hinv_c : ContinuousOn (fun t : ℝ ↦ (((1 / (2 * Real.sqrt t) : ℝ) : ℂ))) (Ioi 0) := by
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
    intro t (ht : 0 < t)
    have hne : 2 * Real.sqrt t ≠ 0 := by positivity
    exact (continuousAt_const.div (continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt)) hne).continuousWithinAt
  have hsqrt_c : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
  have hcont_den' : ContinuousOn den' (Ioi 0) := by
    refine ((((continuousOn_const.mul hinv_c).mul
      (((hAC.continuous.comp Complex.continuous_ofReal).add
        (hDC.continuous.comp Complex.continuous_ofReal)).continuousOn)).add
      ((continuousOn_const.mul hsqrt_c).mul
        ((hcont_deriv _ hAC).add (hcont_deriv _ hDC)).continuousOn)).add
      ((hBC.continuous.comp Complex.continuous_ofReal).continuousOn.add
        (Complex.continuous_ofReal.continuousOn.mul
          (hcont_deriv _ hBC).continuousOn))).sub
      (hcont_deriv _ hCC).continuousOn
  have hcont_rhs : ContinuousOn
      (fun e : ℝ ↦ (((2 * I * (((1 / (2 * Real.sqrt e) : ℝ) : ℂ))) * den e -
        (2 * I * (Real.sqrt e : ℂ)) * den' e) / den e ^ 2)) (Ioi 0) := by
    refine ContinuousOn.div ?_ (hcont_den.continuousOn.pow 2)
      fun e he ↦ pow_ne_zero 2 (hden_ne e he)
    exact ((continuousOn_const.mul hinv_c).mul hcont_den.continuousOn).sub
      ((continuousOn_const.mul hsqrt_c).mul hcont_den')
  refine hcont_rhs.congr fun e he ↦ ?_
  exact (htf e he).deriv

/-! ### 5. Phase-Branch Uniqueness and Existence -/

/-- Any two continuous phase branches of a nonvanishing amplitude `w` on a preconnected set `s`
differ by a constant integer multiple of `2π`. -/
theorem IsPhaseBranch.sub_eq_const_of_isPreconnected {w : ℝ → ℂ} {δ₁ δ₂ : ℝ → ℝ} {s : Set ℝ}
    (h1 : IsPhaseBranch w δ₁ s) (h2 : IsPhaseBranch w δ₂ s) (hs : IsPreconnected s)
    (hw0 : ∀ E ∈ s, w E ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    δ₁ y - δ₂ y = δ₁ x - δ₂ x := by
  obtain ⟨h1_cont, h1_exp⟩ := isPhaseBranch_iff.mp h1
  obtain ⟨h2_cont, h2_exp⟩ := isPhaseBranch_iff.mp h2
  let f : ℝ → ℝ := fun t ↦ δ₁ t - δ₂ t
  let c : ℝ := f x
  have hf_cont : ContinuousOn f s := h1_cont.sub h2_cont
  have hpi : ∀ t ∈ s, ∃ n : ℤ, f t - c = (n : ℝ) * (2 * Real.pi) := by
    intro t ht
    have hexp_1 : ∀ u ∈ s, exp (I * ((f u : ℝ) : ℂ)) = 1 := by
      intro u hu
      have harg : I * ((f u : ℝ) : ℂ) = I * (δ₁ u : ℂ) - I * (δ₂ u : ℂ) := by
        dsimp only [f]; push_cast; ring
      rw [harg, Complex.exp_sub, h1_exp u hu, h2_exp u hu, div_self]
      exact div_ne_zero (hw0 u hu) (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw0 u hu)))
    have hsub1 : exp (((f t - c : ℝ) : ℂ) * I) = 1 := by
      have harg : ((f t - c : ℝ) : ℂ) * I = I * ((f t : ℝ) : ℂ) - I * ((f x : ℝ) : ℂ) := by
        dsimp only [c]; push_cast; ring
      rw [harg, Complex.exp_sub, hexp_1 t ht, hexp_1 x hx, div_one]
    rw [Complex.exp_eq_one_iff] at hsub1
    obtain ⟨n, hn⟩ := hsub1
    refine ⟨n, ?_⟩
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h2pi] at hn
    have him0 := congrArg Complex.im hn
    simpa only [mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, I_re, I_im,
      zero_mul, mul_zero, mul_one, add_zero] using him0
  have hps : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  let g : s → ℝ := fun t ↦ f t - c
  have hg_cont : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf_cont).sub continuous_const
  let U : Set s := {t : s | |g t| < Real.pi}
  let V : Set s := {t : s | Real.pi < |g t|}
  have hU_open : IsOpen U := isOpen_lt hg_cont.abs continuous_const
  have hV_open : IsOpen V := isOpen_lt continuous_const hg_cont.abs
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun t htU htV ↦ by
    change |g t| < Real.pi at htU
    change Real.pi < |g t| at htV
    linarith
  have hUV_cov : (univ : Set s) ⊆ U ∪ V := by
    intro t _
    obtain ⟨n, hn⟩ := hpi t.1 t.2
    by_cases hn0 : n = 0
    · left; change |g t| < Real.pi; simp only [g, hn, hn0, Int.cast_zero, zero_mul, abs_zero]
      exact Real.pi_pos
    · right; change Real.pi < |g t|
      have h1_le : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have habs : |g t| = |(n : ℝ)| * (2 * Real.pi) := by
        change |f t - c| = _
        rw [hn, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) * Real.pi)]
      nlinarith [Real.pi_pos]
  have hUx : (univ ∩ U).Nonempty := ⟨⟨x, hx⟩, trivial, by simp [U, g, c, Real.pi_pos]⟩
  have hsubU := isPreconnected_univ.subset_left_of_subset_union hU_open hV_open hUV_disj hUV_cov hUx
  have hyU : (⟨y, hy⟩ : s) ∈ U := hsubU trivial
  obtain ⟨n, hn⟩ := hpi y hy
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Int.cast_zero, zero_mul] at hn
    exact sub_eq_zero.mp hn
  · have h1_le : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have habs : |g ⟨y, hy⟩| = |(n : ℝ)| * (2 * Real.pi) := by
      change |f y - c| = _
      rw [hn, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) * Real.pi)]
    change |g ⟨y, hy⟩| < Real.pi at hyU
    nlinarith [Real.pi_pos]

/-- Existence of a `C¹` phase branch on any nonempty open convex interval `U ⊆ ℝ` where `w` is
`C¹` and nonvanishing. -/
theorem exists_isPhaseBranch_on_open_convex {U : Set ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUne : U.Nonempty) {w w' : ℝ → ℂ} (hw : ∀ E ∈ U, HasDerivAt w (w' E) E)
    (hw' : ContinuousOn w' U) (hw0 : ∀ E ∈ U, w E ≠ 0) :
    ∃ δ : ℝ → ℝ, IsPhaseBranch w δ U ∧ ∀ E ∈ U, HasDerivAt δ ((w' E / w E).im) E := by
  obtain ⟨E₀, hE₀⟩ := hUne
  have hw_cont : ContinuousOn w U := fun E hE ↦ (hw E hE).continuousAt.continuousWithinAt
  have hint_cont : ContinuousOn (fun t : ℝ ↦ (w' t / w t).im) U :=
    Complex.continuous_im.continuousOn.comp (hw'.div hw_cont hw0) (mapsTo_univ _ _)
  let δ : ℝ → ℝ := fun E ↦ Complex.arg (w E₀) + ∫ t in E₀..E, (w' t / w t).im
  have hδ_deriv : ∀ E ∈ U, HasDerivAt δ ((w' E / w E).im) E := by
    intro E hE
    have hIcc : uIcc E₀ E ⊆ U := hUc.ordConnected.uIcc_subset hE₀ hE
    have hint_int : IntervalIntegrable (fun t : ℝ ↦ (w' t / w t).im) volume E₀ E :=
      (hint_cont.mono hIcc).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ ↦ (w' t / w t).im) (𝓝 E) volume :=
      ContinuousOn.stronglyMeasurableAtFilter hUo hint_cont E hE
    exact (intervalIntegral.integral_hasDerivAt_right hint_int hsm
      (hint_cont.continuousAt (hUo.mem_nhds hE))).const_add (Complex.arg (w E₀))
  have hδ_cont : ContinuousOn δ U :=
    fun E hE ↦ (hδ_deriv E hE).continuousAt.continuousWithinAt
  let F : ℝ → ℂ := fun E ↦ exp (I * (δ E : ℂ)) * (‖w E‖ : ℂ) * (w E)⁻¹
  have hF_deriv : ∀ E ∈ U, HasDerivAt F 0 E := by
    intro E hE
    have hwE := hw E hE
    have hwE0 := hw0 E hE
    have hδE := hδ_deriv E hE
    have hexp : HasDerivAt (fun t : ℝ ↦ exp (I * (δ t : ℂ)))
        (exp (I * (δ E : ℂ)) * (I * (((w' E / w E).im : ℝ) : ℂ))) E :=
      (hδE.ofReal_comp.const_mul I).cexp
    have hnsq_pos : 0 < (w E).re ^ 2 + (w E).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hwE0
    have hre_d : HasDerivAt (fun t : ℝ ↦ (w t).re) (w' E).re E :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt E hwE
    have him_d : HasDerivAt (fun t : ℝ ↦ (w t).im) (w' E).im E :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt E hwE
    have hnsq_d : HasDerivAt (fun t : ℝ ↦ (w t).re ^ 2 + (w t).im ^ 2)
        (2 * ((w E).re * (w' E).re + (w E).im * (w' E).im)) E := by
      convert (hre_d.pow 2).add (him_d.pow 2) using 1
      ring
    have hnorm_d_r : HasDerivAt (fun t : ℝ ↦ ‖w t‖)
        ((2 * ((w E).re * (w' E).re + (w E).im * (w' E).im)) /
          (2 * Real.sqrt ((w E).re ^ 2 + (w E).im ^ 2))) E := by
      have hs : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((w t).re ^ 2 + (w t).im ^ 2))
          ((1 / (2 * Real.sqrt ((w E).re ^ 2 + (w E).im ^ 2))) *
            (2 * ((w E).re * (w' E).re + (w E).im * (w' E).im))) E :=
        (Real.hasDerivAt_sqrt hnsq_pos.ne').comp E hnsq_d
      refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        Complex.norm_eq_sqrt_sq_add_sq (w t))).congr_deriv ?_
      ring
    have hnorm_re : ((2 * ((w E).re * (w' E).re + (w E).im * (w' E).im)) /
        (2 * Real.sqrt ((w E).re ^ 2 + (w E).im ^ 2))) =
        (w' E / w E).re * ‖w E‖ := by
      have hnorm_pos : 0 < ‖w E‖ := norm_pos_iff.mpr hwE0
      have hsq_norm : Real.sqrt ((w E).re ^ 2 + (w E).im ^ 2) = ‖w E‖ :=
        (Complex.norm_eq_sqrt_sq_add_sq (w E)).symm
      rw [hsq_norm, Complex.div_re, Complex.normSq_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    rw [hnorm_re] at hnorm_d_r
    have hnorm_d : HasDerivAt (fun t : ℝ ↦ (‖w t‖ : ℂ))
        ((((w' E / w E).re : ℝ) : ℂ) * (‖w E‖ : ℂ)) E := by
      simpa using hnorm_d_r.ofReal_comp
    have hinv_d : HasDerivAt (fun t : ℝ ↦ (w t)⁻¹) (-(w' E / w E) * (w E)⁻¹) E := by
      convert hwE.inv hwE0 using 1
      field_simp [hwE0]
    have hprod := (hexp.mul hnorm_d).mul hinv_d
    refine hprod.congr_deriv ?_
    have hre_im : (((w' E / w E).re : ℝ) : ℂ) + (((w' E / w E).im : ℝ) : ℂ) * I = w' E / w E :=
      Complex.re_add_im (w' E / w E)
    calc (exp (I * (δ E : ℂ)) * (I * (((w' E / w E).im : ℝ) : ℂ)) * (‖w E‖ : ℂ) +
            exp (I * (δ E : ℂ)) * ((((w' E / w E).re : ℝ) : ℂ) * (‖w E‖ : ℂ))) * (w E)⁻¹ +
          exp (I * (δ E : ℂ)) * (‖w E‖ : ℂ) * (-(w' E / w E) * (w E)⁻¹)
        = exp (I * (δ E : ℂ)) * (‖w E‖ : ℂ) * (w E)⁻¹ *
            (((((w' E / w E).re : ℝ) : ℂ) + (((w' E / w E).im : ℝ) : ℂ) * I) - w' E / w E) := by
          ring
      _ = 0 := by rw [hre_im, sub_self, mul_zero]
  have hF_const : ∀ E ∈ U, F E = F E₀ := fun E hE ↦
    hUc.is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hF_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUo.uniqueDiffOn t ht)]
        simp) hE hE₀
  have hFE₀ : F E₀ = 1 := by
    have hδ0 : δ E₀ = Complex.arg (w E₀) := by simp [δ]
    dsimp only [F]
    rw [hδ0, mul_comm I, Complex.exp_arg_mul_I (hw0 E₀ hE₀)]
    have hw_ne : w E₀ ≠ 0 := hw0 E₀ hE₀
    have hn_ne : (‖w E₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
    field_simp [hw_ne, hn_ne]
  refine ⟨δ, isPhaseBranch_iff.mpr ⟨hδ_cont, fun E hE ↦ ?_⟩, hδ_deriv⟩
  have hFE : F E = 1 := (hF_const E hE).trans hFE₀
  have hw_ne : w E ≠ 0 := hw0 E hE
  have hn_ne : (‖w E‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
  calc exp (I * (δ E : ℂ)) = (exp (I * (δ E : ℂ)) * (‖w E‖ : ℂ) * (w E)⁻¹) *
          ((w E) / (‖w E‖ : ℂ)) := by field_simp [hw_ne, hn_ne]
    _ = F E * ((w E) / (‖w E‖ : ℂ)) := rfl
    _ = w E / (‖w E‖ : ℂ) := by rw [hFE, one_mul]

/-- Existence of a global `C¹` phase branch of `E ↦ transFactor L V (Real.sqrt E)` on `(0, ∞)`
with derivative `peresClock L V E`. -/
theorem exists_isPhaseBranch_transFactor {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ δ : ℝ → ℝ, IsPhaseBranch (fun e : ℝ ↦ transFactor L V (Real.sqrt e)) δ (Ioi 0) ∧
      ∀ E > 0, HasDerivAt δ (peresClock L V E) E := by
  let w : ℝ → ℂ := fun e ↦ transFactor L V (Real.sqrt e)
  let w' : ℝ → ℂ := fun e ↦ deriv w e
  have hw : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt w (w' E) E := by
    intro E (hE : 0 < E)
    obtain ⟨d, hd, _⟩ := hasDerivAt_transFactor_sqrt hV hE
    exact hd.congr_deriv hd.deriv.symm
  have hw' : ContinuousOn w' (Ioi 0) :=
    (hasDerivAt_transFactor_sqrt hV one_pos).choose_spec.2
  have hw0 : ∀ E ∈ Ioi (0 : ℝ), w E ≠ 0 := by
    intro E (hE : 0 < E)
    have hΔ := scattDenom_ne_zero hV (k := Real.sqrt E) (Real.sqrt_ne_zero'.mpr hE)
    change transFactor L V (Real.sqrt E) ≠ 0
    rw [transFactor_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hE))) hΔ
  obtain ⟨δ, hbr, hderiv⟩ :=
    exists_isPhaseBranch_on_open_convex isOpen_Ioi (convex_Ioi 0) ⟨1, one_pos⟩ hw hw' hw0
  refine ⟨δ, hbr, fun E hE ↦ ?_⟩
  simpa only [peresClock_apply, phaseDeriv_apply, w, w'] using hderiv E hE

/-- `Real.arctan (Im u / Re u)` is a continuous phase branch on any set where `u` is continuous
and `Re u > 0`. -/
theorem isPhaseBranch_arctan_of_re_pos {u : ℝ → ℂ} {s : Set ℝ} (hu : ContinuousOn u s)
    (hre : ∀ E ∈ s, 0 < (u E).re) :
    IsPhaseBranch u (fun E ↦ Real.arctan ((u E).im / (u E).re)) s := by
  refine isPhaseBranch_iff.mpr ⟨?_, fun E hE ↦ ?_⟩
  · have hre_c : ContinuousOn (fun E ↦ (u E).re) s := Complex.continuous_re.continuousOn.comp hu
      (mapsTo_univ _ _)
    have him_c : ContinuousOn (fun E ↦ (u E).im) s := Complex.continuous_im.continuousOn.comp hu
      (mapsTo_univ _ _)
    exact Real.continuous_arctan.continuousOn.comp
      (him_c.div hre_c fun E hE ↦ (hre E hE).ne') (mapsTo_univ _ _)
  · have hxpos : 0 < (u E).re := hre E hE
    have hnorm : ‖u E‖ = (u E).re * Real.sqrt (1 + ((u E).im / (u E).re) ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      calc Real.sqrt ((u E).re ^ 2 + (u E).im ^ 2)
          = Real.sqrt ((u E).re ^ 2 * (1 + ((u E).im / (u E).re) ^ 2)) := by
            congr 1; field_simp [hxpos.ne']
        _ = (u E).re * Real.sqrt (1 + ((u E).im / (u E).re) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hxpos.le]
    have hexp_eq : exp (I * (Real.arctan ((u E).im / (u E).re) : ℂ)) =
        (Real.cos (Real.arctan ((u E).im / (u E).re)) : ℂ) +
          (Real.sin (Real.arctan ((u E).im / (u E).re)) : ℂ) * I := by
      rw [mul_comm I]
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.exp_mul_I ((Real.arctan ((u E).im / (u E).re) : ℝ) : ℂ)
    rw [hexp_eq, Real.cos_arctan, Real.sin_arctan, hnorm]
    have hsq_pos : 0 < Real.sqrt (1 + ((u E).im / (u E).re) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    apply Complex.ext
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, Complex.div_ofReal_re]
      field_simp [hxpos.ne', hsq_pos.ne']
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, Complex.div_ofReal_im]
      field_simp [hxpos.ne', hsq_pos.ne']

/-- Shifting a phase branch of `u` by `c` yields a phase branch of `z₀ * u` when
`exp (I * c) = z₀ / ‖z₀‖`. -/
theorem isPhaseBranch_const_mul {u : ℝ → ℂ} {δ : ℝ → ℝ} {s : Set ℝ} {z₀ : ℂ} {c : ℝ}
    (hbr : IsPhaseBranch u δ s) (hc : exp (I * (c : ℂ)) = z₀ / (‖z₀‖ : ℂ)) :
    IsPhaseBranch (fun E ↦ z₀ * u E) (fun E ↦ c + δ E) s := by
  obtain ⟨hδ_c, hδ_e⟩ := isPhaseBranch_iff.mp hbr
  refine isPhaseBranch_iff.mpr ⟨continuousOn_const.add hδ_c, fun E hE ↦ ?_⟩
  have harg : I * ((c + δ E : ℝ) : ℂ) = I * (c : ℂ) + I * (δ E : ℂ) := by push_cast; ring
  rw [harg, Complex.exp_add, hc, hδ_e E hE, norm_mul]
  push_cast
  ring

/-! ### 6. Uniqueness of Left-Incidence Scattering Amplitudes (`eq:t-transfer`) -/

/-- Uniqueness of the left-incidence reflection and transmission amplitudes `r(k)` and `t(k)` for
any global Carathéodory solution satisfying the asymptotic ansatz `eq:scatt-ansatz-app`. -/
theorem leftIncidenceScattSol_amps_eq {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {k : ℝ} (hk : k ≠ 0) {ψ ψ' : ℝ → ℂ}
    (hsol : TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) ψ ψ' Set.univ)
    {r t : ℂ}
    (hL_neg : ∀ x < 0, ψ x = exp (I * (k : ℂ) * (x : ℂ)) + r * exp (-I * (k : ℂ) * (x : ℂ)))
    (hR_pos : ∀ x > L, ψ x = t * exp (I * (k : ℂ) * (x : ℂ))) :
    r = reflAmp L V k ∧ t = transAmp L V k := by
  have hcont_ψ : Continuous ψ := hsol.continuous
  have hcont_ψ' : Continuous ψ' := hsol.continuous_deriv
  let φL (x : ℝ) : ℂ := exp (I * (k : ℂ) * (x : ℂ)) + r * exp (-I * (k : ℂ) * (x : ℂ))
  let φL' (x : ℝ) : ℂ :=
    I * (k : ℂ) * exp (I * (k : ℂ) * (x : ℂ)) - r * I * (k : ℂ) * exp (-I * (k : ℂ) * (x : ℂ))
  have hφL_cont : Continuous φL := by
    refine ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).add
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))))
  have hφL_d : ∀ x : ℝ, HasDerivAt φL (φL' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ exp (I * (k : ℂ) * (u : ℂ)))
        (exp (I * (k : ℂ) * (x : ℂ)) * (I * (k : ℂ))) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (I * (k : ℂ))).cexp
    have h2 : HasDerivAt (fun u : ℝ ↦ exp (-I * (k : ℂ) * (u : ℂ)))
        (exp (-I * (k : ℂ) * (x : ℂ)) * (-I * (k : ℂ))) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (-I * (k : ℂ))).cexp
    convert h1.add (h2.const_mul r) using 1
    ring
  have hψ0 : ψ 0 = 1 + r := by
    have h1 : Tendsto ψ (𝓝[<] 0) (𝓝 (ψ 0)) :=
      hcont_ψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto ψ (𝓝[<] 0) (𝓝 (φL 0)) :=
      (hφL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hL_neg x hx).symm)
    simpa [φL] using tendsto_nhds_unique h1 h2
  have hψ'0 : ψ' 0 = I * (k : ℂ) * (1 - r) := by
    have hder_eq : ∀ x ∈ Iio (0 : ℝ), ψ' x = φL' x := by
      intro x hx
      have hev : ψ =ᶠ[𝓝 x] φL := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with u hu
        exact hL_neg u hu
      exact ((hφL_d x).congr_of_eventuallyEq hev).unique (hsol.hasDerivAt x) |>.symm
    have hφL'_cont : Continuous φL' :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).sub
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))
    have h1 : Tendsto ψ' (𝓝[<] 0) (𝓝 (ψ' 0)) :=
      hcont_ψ'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto ψ' (𝓝[<] 0) (𝓝 (φL' 0)) :=
      (hφL'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hder_eq x hx).symm)
    have hres := tendsto_nhds_unique h1 h2
    simp only [φL', ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hres
    linear_combination hres
  let φR (x : ℝ) : ℂ := t * exp (I * (k : ℂ) * (x : ℂ))
  let φR' (x : ℝ) : ℂ := I * (k : ℂ) * t * exp (I * (k : ℂ) * (x : ℂ))
  have hφR_cont : Continuous φR :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hφR_d : ∀ x : ℝ, HasDerivAt φR (φR' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ exp (I * (k : ℂ) * (u : ℂ)))
        (exp (I * (k : ℂ) * (x : ℂ)) * (I * (k : ℂ))) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (I * (k : ℂ))).cexp
    convert h1.const_mul t using 1; ring
  have hψL : ψ L = t * exp (I * (k : ℂ) * (L : ℂ)) := by
    have h1 : Tendsto ψ (𝓝[>] L) (𝓝 (ψ L)) :=
      hcont_ψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto ψ (𝓝[>] L) (𝓝 (φR L)) :=
      (hφR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hR_pos x hx).symm)
    simpa [φR] using tendsto_nhds_unique h1 h2
  have hψ'L : ψ' L = I * (k : ℂ) * t * exp (I * (k : ℂ) * (L : ℂ)) := by
    have hder_eq : ∀ x ∈ Ioi L, ψ' x = φR' x := by
      intro x hx
      have hev : ψ =ᶠ[𝓝 x] φR := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
        exact hR_pos u hu
      exact ((hφR_d x).congr_of_eventuallyEq hev).unique (hsol.hasDerivAt x) |>.symm
    have hφR'_cont : Continuous φR' :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have h1 : Tendsto ψ' (𝓝[>] L) (𝓝 (ψ' L)) :=
      hcont_ψ'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto ψ' (𝓝[>] L) (𝓝 (φR' L)) :=
      (hφR'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hder_eq x hx).symm)
    simpa [φR'] using tendsto_nhds_unique h1 h2
  have hEnd := transferMatrix_endpoint_eq hV (hsol.mono (subset_univ _))
  rw [hψ0, hψ'0, hψL, hψ'L] at hEnd
  set A : ℂ := (transferA L V k : ℂ)
  set B : ℂ := (transferB L V k : ℂ)
  set C : ℂ := (transferC L V k : ℂ)
  set D : ℂ := (transferD L V k : ℂ)
  have hdet : A * D - B * C = 1 := by
    have hd : ((transferA L V k * transferD L V k - transferB L V k * transferC L V k : ℝ) : ℂ) =
        1 := by
      rw [transfer_det_eq_one hV k, ofReal_one]
    simpa [A, B, C, D] using hd
  have hΔ : scattDenom L V k ≠ 0 := scattDenom_ne_zero hV hk
  have h1 := hEnd.1
  have h2 := hEnd.2
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hr_eq : r = reflAmp L V k := by
    apply mul_right_cancel₀ hΔ
    rw [reflAmp_apply, div_mul_cancel₀ _ hΔ, scattDenom_apply]
    change r * (I * (k : ℂ) * (A + D) + (k : ℂ) ^ 2 * B - C) =
      (k : ℂ) ^ 2 * B + C - I * (k : ℂ) * (A - D)
    have h_elim : I * (k : ℂ) * (A * (1 + r) + B * (I * (k : ℂ) * (1 - r))) -
        (C * (1 + r) + D * (I * (k : ℂ) * (1 - r))) = 0 := by
      calc I * (k : ℂ) * (A * (1 + r) + B * (I * (k : ℂ) * (1 - r))) -
              (C * (1 + r) + D * (I * (k : ℂ) * (1 - r)))
          = I * (k : ℂ) * (t * exp (I * (k : ℂ) * (L : ℂ))) -
              I * (k : ℂ) * t * exp (I * (k : ℂ) * (L : ℂ)) := by rw [← h1, ← h2]
        _ = 0 := by ring
    have hI_sq1 : I ^ 2 + 1 = 0 := by rw [hI2]; norm_num
    linear_combination h_elim - (B * (k : ℂ) ^ 2 * (1 - r)) * hI_sq1
  have ht_eq : t = transAmp L V k := by
    have htf : t * exp (I * (k : ℂ) * (L : ℂ)) = transFactor L V k := by
      apply mul_right_cancel₀ hΔ
      rw [transFactor_apply, div_mul_cancel₀ _ hΔ, scattDenom_apply]
      change t * exp (I * (k : ℂ) * (L : ℂ)) * (I * (k : ℂ) * (A + D) + (k : ℂ) ^ 2 * B - C) =
        2 * I * (k : ℂ)
      have h_t1 : D * (t * exp (I * (k : ℂ) * (L : ℂ))) -
          B * (I * (k : ℂ) * t * exp (I * (k : ℂ) * (L : ℂ))) =
          (A * D - B * C) * (1 + r) := by
        rw [h1, h2]; ring
      have h_t2 : -C * (t * exp (I * (k : ℂ) * (L : ℂ))) +
          A * (I * (k : ℂ) * t * exp (I * (k : ℂ) * (L : ℂ))) =
          (A * D - B * C) * (I * (k : ℂ) * (1 - r)) := by
        rw [h1, h2]; ring
      rw [hdet, one_mul] at h_t1 h_t2
      calc t * exp (I * (k : ℂ) * (L : ℂ)) * (I * (k : ℂ) * (A + D) + (k : ℂ) ^ 2 * B - C)
          = I * (k : ℂ) * (D * (t * exp (I * (k : ℂ) * (L : ℂ))) -
              B * (I * (k : ℂ) * t * exp (I * (k : ℂ) * (L : ℂ)))) +
            (-C * (t * exp (I * (k : ℂ) * (L : ℂ))) +
              A * (I * (k : ℂ) * t * exp (I * (k : ℂ) * (L : ℂ)))) +
            (B * (k : ℂ) ^ 2 * (t * exp (I * (k : ℂ) * (L : ℂ)))) * (I ^ 2 + 1) := by ring
        _ = I * (k : ℂ) * (1 + r) + I * (k : ℂ) * (1 - r) +
            (B * (k : ℂ) ^ 2 * (t * exp (I * (k : ℂ) * (L : ℂ)))) * ((-1 : ℂ) + 1) := by
            rw [h_t1, h_t2, hI2]
        _ = 2 * I * (k : ℂ) := by ring
    calc t = t * exp (I * (k : ℂ) * (L : ℂ)) * exp (-I * (k : ℂ) * (L : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add]
          simp
      _ = transFactor L V k * exp (-I * (k : ℂ) * (L : ℂ)) := by rw [htf]
      _ = transAmp L V k := (transAmp_apply L V k).symm
  exact ⟨hr_eq, ht_eq⟩

end

end Papers.arxiv_2606_02718

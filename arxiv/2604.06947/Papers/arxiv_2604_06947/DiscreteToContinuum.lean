module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Continuum dynamics from quantised interaction rules", arXiv:2604.06947,
   https://arxiv.org/abs/2604.06947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import Papers.arxiv_2604_06947.KruzkovEntropy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discrete-to-Continuum Kružkov Entropy Inequality Passage

Implements the discrete-to-continuum Kružkov entropy inequality passage for Theorem 2.7 of Park,
Ha, and Kang (`arXiv:2604.06947`), showing that any
almost-everywhere limit of the piecewise-constant FQNM space-time reconstructions
`fqnmSpaceTimeField` satisfies the continuum one-dimensional distributional Kružkov entropy
inequality `TauCeti.PDE.SatisfiesKruzkovEntropy1DOn` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_06947.classicalKruzkovFlux_self_eq_kruzkovFlux`: diagonal consistency of
  `classicalKruzkovFlux` with `TauCeti.PDE.kruzkovFlux`.
- `Papers.arxiv_2604_06947.satisfiesKruzkovEntropy1DOn_of_fqnm_ae_limit`: passage from the
  cellwise quantised Kružkov inequality (`reconstructed_kruzkov_entropy_ineq`) to the continuum
  distributional inequality `TauCeti.PDE.SatisfiesKruzkovEntropy1DOn`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2.2):
  - `\label{thm:convergence}`: discrete-to-continuum Kružkov entropy inequality passage via
    summation by parts, TVD off-diagonal flux control, cell-integral comparison, and dominated
    convergence.

## Formalization Notes

None in this module (builds on the repaired CFL stability condition `HasDiscreteCFLSlope` in
`Papers/arxiv_2604_06947/StabilityAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators ContDiff ENNReal NNReal
open MeasureTheory Set Filter Topology

/-! ### 1. Flux Consistency and Lipschitz Regularity -/

section FluxConsistency

/-- Diagonal consistency of `classicalKruzkovFlux` with the continuum Kružkov entropy flux
`TauCeti.PDE.kruzkovFlux`. -/
theorem classicalKruzkovFlux_self_eq_kruzkovFlux {f fPos fNeg : ℝ → ℝ}
    (hsplit : ∀ u : ℝ, fPos u + fNeg u = f u) (k u : ℝ) :
    classicalKruzkovFlux fPos fNeg k u u = TauCeti.PDE.kruzkovFlux f k u := by
  rw [classicalKruzkovFlux_self hsplit k u, TauCeti.PDE.kruzkovFlux_apply]
  split_ifs <;> ring

private lemma abs_flux_sub_le {f fPos fNeg : ℝ → ℝ} {α : ℝ}
    (hsplit : ∀ u : ℝ, fPos u + fNeg u = f u)
    (hlipPos : ∀ x y : ℝ, |fPos y - fPos x| ≤ α * |y - x|)
    (hlipNeg : ∀ x y : ℝ, |fNeg y - fNeg x| ≤ α * |y - x|) (x y : ℝ) :
    |f y - f x| ≤ 2 * α * |y - x| := by
  have hrew : f y - f x = (fPos y - fPos x) + (fNeg y - fNeg x) := by
    linear_combination -(hsplit y) + hsplit x
  rw [hrew]
  calc
    |(fPos y - fPos x) + (fNeg y - fNeg x)|
      ≤ |fPos y - fPos x| + |fNeg y - fNeg x| := abs_add_le _ _
    _ ≤ α * |y - x| + α * |y - x| := add_le_add (hlipPos x y) (hlipNeg x y)
    _ = 2 * α * |y - x| := by ring

private lemma continuous_of_abs_sub_le {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, |g y - g x| ≤ L * |y - x|) : Continuous g := by
  have hlipW : LipschitzWith (⟨L, hL⟩ : NNReal) g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact hlip y x
  exact hlipW.continuous

private lemma locallyIntegrableOn_of_measurable_bounded {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ p : ℝ × ℝ, |g p| ≤ B) :
    LocallyIntegrableOn g D volume := by
  refine (locallyIntegrable_iff.mpr fun K hK ↦ ?_).locallyIntegrableOn D
  refine IntegrableOn.of_bound hK.measure_lt_top hg.aestronglyMeasurable B ?_
  exact Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hB p

end FluxConsistency

/-! ### 2. Test-Function Support Box, Derivative Bounds, and MVT Estimates -/

section TestFunctionBounds

private lemma deriv_snd_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun w : ℝ ↦ φ (p.1, w)) p.2 = fderiv ℝ φ p (0, 1) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ p) p :=
    (hφ.differentiable one_ne_zero p).hasFDerivAt
  have h2 : HasDerivAt (fun w : ℝ ↦ (p.1, w)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (h1.comp_hasDerivAt p.2 h2).deriv

private lemma test_support_and_bounds {φ : ℝ × ℝ → ℝ}
    (hφ : MeasureTheory.IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    ∃ tMin T R C0 C1 L2 : ℝ,
      0 < tMin ∧ tMin < T ∧ 0 < R ∧ 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ L2 ∧
      tsupport φ ⊆ Set.Icc tMin T ×ˢ Set.Icc (-R) R ∧
      (∀ p : ℝ × ℝ, |φ p| ≤ C0) ∧
      (∀ p : ℝ × ℝ,
        |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ C1 ∧ |deriv (fun w ↦ φ (p.1, w)) p.2| ≤ C1) ∧
      (∀ p q : ℝ × ℝ,
        |deriv (fun s ↦ φ (s, p.2)) p.1 - deriv (fun s ↦ φ (s, q.2)) q.1| ≤ L2 * ‖p - q‖) ∧
      (∀ p q : ℝ × ℝ,
        |deriv (fun w ↦ φ (p.1, w)) p.2 - deriv (fun w ↦ φ (q.1, w)) q.2| ≤ L2 * ‖p - q‖) := by
  have hsm := hφ.isSmoothCompactTestOn
  have hcd : ContDiff ℝ ∞ φ := hsm.contDiff
  have hcs : HasCompactSupport φ := hsm.hasCompactSupport
  have hts : tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := hsm.tsupport_subset
  have hcd1 : ContDiff ℝ 1 φ := hcd.of_le (by simp)
  -- Support box `Icc tMin T ×ˢ Icc (-R) R`
  obtain ⟨tMin, T, R, htMin, hT, hR, hbox⟩ :
      ∃ tMin T R : ℝ, 0 < tMin ∧ tMin < T ∧ 0 < R ∧
        tsupport φ ⊆ Set.Icc tMin T ×ˢ Set.Icc (-R) R := by
    by_cases hne : (tsupport φ).Nonempty
    · have hK : IsCompact (tsupport φ) := hcs
      have hK1 : IsCompact (Prod.fst '' tsupport φ) := hK.image continuous_fst
      have hK2 : IsCompact (Prod.snd '' tsupport φ) := hK.image continuous_snd
      obtain ⟨t0, ht0_mem, ht0_min⟩ := hK1.exists_isMinOn (hne.image Prod.fst) continuousOn_id
      obtain ⟨t1, ht1_mem, ht1_max⟩ := hK1.exists_isMaxOn (hne.image Prod.fst) continuousOn_id
      obtain ⟨x0, _, hx0_min⟩ := hK2.exists_isMinOn (hne.image Prod.snd) continuousOn_id
      obtain ⟨x1, _, hx1_max⟩ := hK2.exists_isMaxOn (hne.image Prod.snd) continuousOn_id
      rcases ht0_mem with ⟨p0, hp0, rfl⟩
      have hp0_pos : 0 < p0.1 := (hts hp0).1
      refine ⟨p0.1 / 2, max t1 p0.1 + 1, max (max |x0| |x1|) 1,
        by linarith, by linarith [le_max_right t1 p0.1],
        by positivity, ?_⟩
      intro p hp
      have h1 : p0.1 ≤ p.1 := ht0_min ⟨p, hp, rfl⟩
      have h2 : p.1 ≤ t1 := ht1_max ⟨p, hp, rfl⟩
      have h3 : x0 ≤ p.2 := hx0_min ⟨p, hp, rfl⟩
      have h4 : p.2 ≤ x1 := hx1_max ⟨p, hp, rfl⟩
      refine ⟨⟨by linarith, by linarith [le_max_left t1 p0.1]⟩, ?_, ?_⟩
      · have hle : |x0| ≤ max (max |x0| |x1|) 1 := (le_max_left _ _).trans (le_max_left _ _)
        linarith [neg_abs_le x0]
      · have hle : |x1| ≤ max (max |x0| |x1|) 1 := (le_max_right _ _).trans (le_max_left _ _)
        linarith [le_abs_self x1]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hne]; exact Set.empty_subset _
  -- Global bound `C0` on `φ`
  obtain ⟨C0', hC0'⟩ := hcs.exists_bound_of_continuous hcd.continuous
  let C0 : ℝ := max C0' 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hφ_bd : ∀ p : ℝ × ℝ, |φ p| ≤ C0 := fun p ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC0' p) (le_max_left _ _)
  -- Smoothness and compact support of `∂_t φ` and `∂_x φ`
  let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun w ↦ φ (p.1, w)) p.2
  have hdt_eq : dtφ = fun p ↦ ContinuousLinearMap.apply ℝ ℝ (1, 0) (fderiv ℝ φ p) := by
    ext p; exact MeasureTheory.deriv_fst_eq_fderiv hcd1 p
  have hdx_eq : dxφ = fun p ↦ ContinuousLinearMap.apply ℝ ℝ (0, 1) (fderiv ℝ φ p) := by
    ext p; exact deriv_snd_eq_fderiv hcd1 p
  have hfderiv_cd1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (hcd.fderiv_right (m := (1 : ℕ)) (by simp))
  have hdt_cd1 : ContDiff ℝ 1 dtφ := by
    rw [hdt_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp hfderiv_cd1
  have hdx_cd1 : ContDiff ℝ 1 dxφ := by
    rw [hdx_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp hfderiv_cd1
  have hdt_ts : tsupport dtφ ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro p hp
    by_contra hnot
    have h0 : fderiv ℝ φ p = 0 := MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hnot
    have : dtφ p = 0 := by rw [hdt_eq]; simp [h0]
    exact hp this
  have hdx_ts : tsupport dxφ ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro p hp
    by_contra hnot
    have h0 : fderiv ℝ φ p = 0 := MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hnot
    have : dxφ p = 0 := by rw [hdx_eq]; simp [h0]
    exact hp this
  have hdt_cs : HasCompactSupport dtφ := hcs.of_isClosed_subset (isClosed_tsupport dtφ) hdt_ts
  have hdx_cs : HasCompactSupport dxφ := hcs.of_isClosed_subset (isClosed_tsupport dxφ) hdx_ts
  obtain ⟨C1t, hC1t⟩ := hdt_cs.exists_bound_of_continuous hdt_cd1.continuous
  obtain ⟨C1x, hC1x⟩ := hdx_cs.exists_bound_of_continuous hdx_cd1.continuous
  let C1 : ℝ := max (max C1t C1x) 0
  have hC1 : 0 ≤ C1 := le_max_right _ _
  -- Global bound `L2` on `fderiv ℝ dtφ` and `fderiv ℝ dxφ`
  have hfdt_cs : HasCompactSupport (fderiv ℝ dtφ) := by
    refine hdt_cs.of_isClosed_subset (isClosed_tsupport (fderiv ℝ dtφ)) ?_
    refine closure_minimal ?_ (isClosed_tsupport dtφ)
    intro p hp
    by_contra hnot
    exact hp (MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hnot)
  have hfdx_cs : HasCompactSupport (fderiv ℝ dxφ) := by
    refine hdx_cs.of_isClosed_subset (isClosed_tsupport (fderiv ℝ dxφ)) ?_
    refine closure_minimal ?_ (isClosed_tsupport dxφ)
    intro p hp
    by_contra hnot
    exact hp (MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hnot)
  obtain ⟨L2t, hL2t⟩ := hfdt_cs.exists_bound_of_continuous (hdt_cd1.continuous_fderiv one_ne_zero)
  obtain ⟨L2x, hL2x⟩ := hfdx_cs.exists_bound_of_continuous (hdx_cd1.continuous_fderiv one_ne_zero)
  let L2 : ℝ := max (max L2t L2x) 0
  have hL2 : 0 ≤ L2 := le_max_right _ _
  have hfdt_bd : ∀ p : ℝ × ℝ, ‖fderiv ℝ dtφ p‖ ≤ L2 := fun p ↦
    (hL2t p).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hfdx_bd : ∀ p : ℝ × ℝ, ‖fderiv ℝ dxφ p‖ ≤ L2 := fun p ↦
    (hL2x p).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨tMin, T, R, C0, C1, L2, htMin, hT, hR, hC0, hC1, hL2, hbox, hφ_bd, ?_, ?_, ?_⟩
  · intro p
    exact ⟨le_trans (by simpa [Real.norm_eq_abs] using hC1t p)
        ((le_max_left _ _).trans (le_max_left _ _)),
      le_trans (by simpa [Real.norm_eq_abs] using hC1x p)
        ((le_max_right _ _).trans (le_max_left _ _))⟩
  · intro p q
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hdt_cd1.differentiable one_ne_zero x) (fun x _ ↦ hfdt_bd x)
      (Set.mem_univ q) (Set.mem_univ p)
    simpa only [Real.norm_eq_abs] using h
  · intro p q
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hdx_cd1.differentiable one_ne_zero x) (fun x _ ↦ hfdx_bd x)
      (Set.mem_univ q) (Set.mem_univ p)
    simpa only [Real.norm_eq_abs] using h

private lemma finite_diff_t_approx {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {L2 : ℝ} (hL2 : 0 ≤ L2)
    (hlip : ∀ p q : ℝ × ℝ,
      |deriv (fun s ↦ φ (s, p.2)) p.1 - deriv (fun s ↦ φ (s, q.2)) q.1| ≤ L2 * ‖p - q‖)
    {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (n : ℕ) (j : ℤ)
    {p : ℝ × ℝ} (hp1 : (n : ℝ) * dt ≤ p.1 ∧ p.1 < ((n + 1 : ℕ) : ℝ) * dt)
    (hp2 : (j : ℝ) * dx ≤ p.2 ∧ p.2 < ((j + 1 : ℤ) : ℝ) * dx) :
    |(φ ((n : ℝ) * dt, (j : ℝ) * dx) - φ ((((n : ℤ) - 1 : ℤ) : ℝ) * dt, (j : ℝ) * dx)) / dt -
      deriv (fun s ↦ φ (s, p.2)) p.1| ≤ 2 * L2 * (dt + dx) := by
  let g : ℝ → ℝ := fun s ↦ φ (s, (j : ℝ) * dx)
  have hg_diff : ∀ s : ℝ, HasDerivAt g (deriv (fun s' ↦ φ (s', (j : ℝ) * dx)) s) s := by
    intro s
    have h1 : HasFDerivAt φ (fderiv ℝ φ (s, (j : ℝ) * dx)) (s, (j : ℝ) * dx) :=
      (hφ.differentiable one_ne_zero (s, (j : ℝ) * dx)).hasFDerivAt
    have h2 : HasDerivAt (fun s' : ℝ ↦ (s', (j : ℝ) * dx)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s ((j : ℝ) * dx))
    have hd : HasDerivAt g ((fderiv ℝ φ (s, (j : ℝ) * dx)) (1, 0)) s :=
      h1.comp_hasDerivAt s h2
    rwa [hd.deriv]
  let a : ℝ := (((n : ℤ) - 1 : ℤ) : ℝ) * dt
  let b : ℝ := (n : ℝ) * dt
  have hab : a < b := by
    simp only [a, b]; push_cast; linarith
  have hsub : b - a = dt := by
    simp only [a, b]; push_cast; ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ deriv (fun s' ↦ φ (s', (j : ℝ) * dx)) s) hab
    (fun s _ ↦ (hg_diff s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hg_diff s)
  rw [hsub] at hslope
  have heq :
      (φ ((n : ℝ) * dt, (j : ℝ) * dx) - φ ((((n : ℤ) - 1 : ℤ) : ℝ) * dt, (j : ℝ) * dx)) / dt =
        deriv (fun s ↦ φ (s, (j : ℝ) * dx)) ξ := hslope.symm
  rw [heq]
  have h1 : |ξ - p.1| ≤ 2 * (dt + dx) := by
    have hξ1 : a < ξ := hξ.1
    have hξ2 : ξ < b := hξ.2
    simp only [a, b] at hξ1 hξ2
    push_cast at hξ1 hξ2 hp1
    rw [abs_le]; constructor <;> linarith
  have h2 : |(j : ℝ) * dx - p.2| ≤ 2 * (dt + dx) := by
    push_cast at hp2
    rw [abs_le]; constructor <;> linarith
  have hnorm : ‖(ξ, (j : ℝ) * dx) - p‖ ≤ 2 * (dt + dx) := by
    rw [Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using h1) (by simpa [Real.norm_eq_abs] using h2)
  calc
    |deriv (fun s ↦ φ (s, (j : ℝ) * dx)) ξ - deriv (fun s ↦ φ (s, p.2)) p.1|
      ≤ L2 * ‖(ξ, (j : ℝ) * dx) - p‖ := hlip (ξ, (j : ℝ) * dx) p
    _ ≤ L2 * (2 * (dt + dx)) := mul_le_mul_of_nonneg_left hnorm hL2
    _ = 2 * L2 * (dt + dx) := by ring

private lemma finite_diff_x_approx {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {L2 : ℝ} (hL2 : 0 ≤ L2)
    (hlip : ∀ p q : ℝ × ℝ,
      |deriv (fun w ↦ φ (p.1, w)) p.2 - deriv (fun w ↦ φ (q.1, w)) q.2| ≤ L2 * ‖p - q‖)
    {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (n : ℕ) (j : ℤ)
    {p : ℝ × ℝ} (hp1 : (n : ℝ) * dt ≤ p.1 ∧ p.1 < ((n + 1 : ℕ) : ℝ) * dt)
    (hp2 : (j : ℝ) * dx ≤ p.2 ∧ p.2 < ((j + 1 : ℤ) : ℝ) * dx) :
    |(φ ((n : ℝ) * dt, ((j + 1 : ℤ) : ℝ) * dx) - φ ((n : ℝ) * dt, (j : ℝ) * dx)) / dx -
      deriv (fun w ↦ φ (p.1, w)) p.2| ≤ 2 * L2 * (dt + dx) := by
  let g : ℝ → ℝ := fun w ↦ φ ((n : ℝ) * dt, w)
  have hg_diff : ∀ w : ℝ, HasDerivAt g (deriv (fun w' ↦ φ ((n : ℝ) * dt, w')) w) w := by
    intro w
    have h1 : HasFDerivAt φ (fderiv ℝ φ ((n : ℝ) * dt, w)) ((n : ℝ) * dt, w) :=
      (hφ.differentiable one_ne_zero ((n : ℝ) * dt, w)).hasFDerivAt
    have h2 : HasDerivAt (fun w' : ℝ ↦ ((n : ℝ) * dt, w')) (0, 1) w :=
      (hasDerivAt_const w ((n : ℝ) * dt)).prodMk (hasDerivAt_id w)
    have hd : HasDerivAt g ((fderiv ℝ φ ((n : ℝ) * dt, w)) (0, 1)) w :=
      h1.comp_hasDerivAt w h2
    rwa [hd.deriv]
  let a : ℝ := (j : ℝ) * dx
  let b : ℝ := ((j + 1 : ℤ) : ℝ) * dx
  have hab : a < b := by
    simp only [a, b]; push_cast; linarith
  have hsub : b - a = dx := by
    simp only [a, b]; push_cast; ring
  obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun w ↦ deriv (fun w' ↦ φ ((n : ℝ) * dt, w')) w) hab
    (fun w _ ↦ (hg_diff w).continuousAt.continuousWithinAt)
    (fun w _ ↦ hg_diff w)
  rw [hsub] at hslope
  have heq :
      (φ ((n : ℝ) * dt, ((j + 1 : ℤ) : ℝ) * dx) - φ ((n : ℝ) * dt, (j : ℝ) * dx)) / dx =
        deriv (fun w ↦ φ ((n : ℝ) * dt, w)) η := hslope.symm
  rw [heq]
  have h1 : |(n : ℝ) * dt - p.1| ≤ 2 * (dt + dx) := by
    push_cast at hp1
    rw [abs_le]; constructor <;> linarith
  have h2 : |η - p.2| ≤ 2 * (dt + dx) := by
    have hη1 : a < η := hη.1
    have hη2 : η < b := hη.2
    simp only [a, b] at hη1 hη2
    push_cast at hη1 hη2 hp2
    rw [abs_le]; constructor <;> linarith
  have hnorm : ‖((n : ℝ) * dt, η) - p‖ ≤ 2 * (dt + dx) := by
    rw [Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using h1) (by simpa [Real.norm_eq_abs] using h2)
  calc
    |deriv (fun w ↦ φ ((n : ℝ) * dt, w)) η - deriv (fun w ↦ φ (p.1, w)) p.2|
      ≤ L2 * ‖((n : ℝ) * dt, η) - p‖ := hlip ((n : ℝ) * dt, η) p
    _ ≤ L2 * (2 * (dt + dx)) := mul_le_mul_of_nonneg_left hnorm hL2
    _ = 2 * L2 * (dt + dx) := by ring

private lemma finite_diff_x_bound {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {C1 : ℝ} (hC1 : ∀ p : ℝ × ℝ, |deriv (fun w ↦ φ (p.1, w)) p.2| ≤ C1)
    {dt dx : ℝ} (hdx : 0 < dx) (n : ℕ) (j : ℤ) :
    |(φ ((n : ℝ) * dt, ((j + 1 : ℤ) : ℝ) * dx) - φ ((n : ℝ) * dt, (j : ℝ) * dx)) / dx| ≤ C1 := by
  let g : ℝ → ℝ := fun w ↦ φ ((n : ℝ) * dt, w)
  have hg_diff : ∀ w : ℝ, HasDerivAt g (deriv (fun w' ↦ φ ((n : ℝ) * dt, w')) w) w := by
    intro w
    have h1 : HasFDerivAt φ (fderiv ℝ φ ((n : ℝ) * dt, w)) ((n : ℝ) * dt, w) :=
      (hφ.differentiable one_ne_zero ((n : ℝ) * dt, w)).hasFDerivAt
    have h2 : HasDerivAt (fun w' : ℝ ↦ ((n : ℝ) * dt, w')) (0, 1) w :=
      (hasDerivAt_const w ((n : ℝ) * dt)).prodMk (hasDerivAt_id w)
    have hd : HasDerivAt g ((fderiv ℝ φ ((n : ℝ) * dt, w)) (0, 1)) w :=
      h1.comp_hasDerivAt w h2
    rwa [hd.deriv]
  let a : ℝ := (j : ℝ) * dx
  let b : ℝ := ((j + 1 : ℤ) : ℝ) * dx
  have hab : a < b := by simp only [a, b]; push_cast; linarith
  have hsub : b - a = dx := by simp only [a, b]; push_cast; ring
  obtain ⟨η, _, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun w ↦ deriv (fun w' ↦ φ ((n : ℝ) * dt, w')) w) hab
    (fun w _ ↦ (hg_diff w).continuousAt.continuousWithinAt)
    (fun w _ ↦ hg_diff w)
  rw [hsub] at hslope
  rw [← hslope]
  exact hC1 ((n : ℝ) * dt, η)

end TestFunctionBounds

/-! ### 3. Summation by Parts and Discrete-to-Integral Comparison -/

section SummationByParts

private lemma sum_by_parts_nat (a : ℕ → ℝ) (b : ℤ → ℝ) (nMax : ℕ)
    (hb_neg : b (-1) = 0) (hb_top : b (nMax : ℤ) = 0) :
    ∑ n ∈ Finset.range (nMax + 1), b (n : ℤ) * (a (n + 1) - a n) =
      -∑ n ∈ Finset.range (nMax + 1), a n * (b (n : ℤ) - b ((n : ℤ) - 1)) := by
  have haux : ∀ m : ℕ,
      ∑ n ∈ Finset.range (m + 1),
        (b (n : ℤ) * (a (n + 1) - a n) + a n * (b (n : ℤ) - b ((n : ℤ) - 1))) =
      b (m : ℤ) * a (m + 1) - b (-1) * a 0 := by
    intro m
    induction m with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      rw [hcast]
      ring
  have h0 := haux nMax
  rw [Finset.sum_add_distrib, hb_neg, hb_top] at h0
  linarith

private lemma sum_by_parts_int (F c : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (hca : c a = 0) (hcb : c b = 0) :
    ∑ j ∈ Finset.Ico a b, c j * (F j - F (j - 1)) =
      -∑ j ∈ Finset.Ico a b, F j * (c (j + 1) - c j) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + (d : ℤ) := ⟨(b - a).toNat, by omega⟩
  have haux : ∀ k : ℕ,
      ∑ j ∈ Finset.Ico a (a + (k : ℤ)),
        (c j * (F j - F (j - 1)) + F j * (c (j + 1) - c j)) =
      c (a + (k : ℤ)) * F (a + (k : ℤ) - 1) - c a * F (a - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIco : Finset.Ico a (a + ((k + 1 : ℕ) : ℤ)) =
          insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      have h1 : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by omega
      have h2 : a + ((k + 1 : ℕ) : ℤ) - 1 = a + (k : ℤ) := by omega
      rw [h2, h1]
      ring
  have h0 := haux d
  rw [Finset.sum_add_distrib, hca, hcb] at h0
  linarith

private lemma intCast_zmod_inj_of_Ico {N : ℕ} {J : ℕ} (hJN : 2 * J ≤ N)
    {a b : ℤ} (ha : a ∈ Finset.Ico (-(J : ℤ)) (J : ℤ))
    (hb : b ∈ Finset.Ico (-(J : ℤ)) (J : ℤ))
    (hab : (a : ZMod N) = (b : ZMod N)) : a = b := by
  simp only [Finset.mem_Ico] at ha hb
  have hdvd : (N : ℤ) ∣ (a - b) := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp hab.symm
  obtain ⟨k, hk⟩ := hdvd
  have hbound : |a - b| < (N : ℤ) := by rw [abs_lt]; omega
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : 1 ≤ |k| := Int.one_le_abs hkne
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    have hlt := abs_lt.mp hbound
    rcases le_abs.mp h1 with hk1 | hk1 <;> nlinarith
  subst hk0
  simp only [mul_zero] at hk
  omega

private lemma abs_reconstruct_fqnmTraj1D_le {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) {δ M : ℝ} (hδ : 0 < δ)
    (q₀ : ZMod N → ℤ) (hM : ∀ i : ZMod N, δ * |(q₀ i : ℝ)| ≤ M) (n : ℕ) (i : ZMod N) :
    |reconstruct δ (fqnmTraj1D Φ q₀ n) i| ≤ M := by
  rw [reconstruct_def, abs_le]
  have hhi := fqnmTraj1D_le_sup' hmono q₀ n i
  have hlo := inf'_le_fqnmTraj1D hmono q₀ n i
  have hhi_r : δ * (fqnmTraj1D Φ q₀ n i : ℝ) ≤
      δ * ((Finset.sup' Finset.univ Finset.univ_nonempty q₀ : ℤ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr hhi) hδ.le
  have hlo_r : δ * ((Finset.inf' Finset.univ Finset.univ_nonempty q₀ : ℤ) : ℝ) ≤
      δ * (fqnmTraj1D Φ q₀ n i : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr hlo) hδ.le
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q₀
  obtain ⟨jMin, _, hjMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q₀
  have h1 : δ * (q₀ jMax : ℝ) ≤ M := by
    have := hM jMax
    have hle : (q₀ jMax : ℝ) ≤ |(q₀ jMax : ℝ)| := le_abs_self _
    nlinarith
  have h2 : -M ≤ δ * (q₀ jMin : ℝ) := by
    have := hM jMin
    have hle : -|(q₀ jMin : ℝ)| ≤ (q₀ jMin : ℝ) := neg_abs_le _
    nlinarith
  rw [← hjMax] at h1
  rw [← hjMin] at h2
  exact ⟨h2.trans hlo_r, hhi_r.trans h1⟩

private lemma fqnmSpaceTimeField_eq_on_cell {N : ℕ} {dt dx δ : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (Φ : ℤ → ℤ → ℤ) (q₀ : ZMod N → ℤ) (n : ℕ) (j : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
        Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx)) :
    fqnmSpaceTimeField dt dx δ Φ q₀ p.1 p.2 =
      reconstruct δ (fqnmTraj1D Φ q₀ n) (j : ZMod N) := by
  rw [fqnmSpaceTimeField_def]
  have hp1_nonneg : 0 ≤ p.1 := le_trans (mul_nonneg (Nat.cast_nonneg n) hdt.le) hp.1.1
  have hn : ⌊max p.1 0 / dt⌋₊ = n := by
    rw [max_eq_left hp1_nonneg, Nat.floor_eq_iff (div_nonneg hp1_nonneg hdt.le)]
    rw [le_div_iff₀ hdt, div_lt_iff₀ hdt]
    exact ⟨hp.1.1, by simpa [Nat.cast_add, Nat.cast_one] using hp.1.2⟩
  have hj : ⌊p.2 / dx⌋ = j := by
    rw [Int.floor_eq_iff, le_div_iff₀ hdx, div_lt_iff₀ hdx]
    exact ⟨hp.2.1, by simpa [Int.cast_add, Int.cast_one] using hp.2.2⟩
  rw [hn, hj]

private lemma setIntegral_cell_decomposition {G : ℝ × ℝ → ℝ}
    {tMin T R dt dx : ℝ} (htMin : 0 < tMin) (hdt : 0 < dt) (hdx : 0 < dx)
    (nMax J : ℕ) (hnMax : T < ((nMax + 1 : ℕ) : ℝ) * dt) (hJ : R < (J : ℝ) * dx)
    (hvanish : ∀ p : ℝ × ℝ, p ∉ Set.Icc tMin T ×ˢ Set.Icc (-R) R → G p = 0)
    (hG_int : IntegrableOn G
      (Set.Ico 0 (((nMax + 1 : ℕ) : ℝ) * dt) ×ˢ Set.Ico (-(J : ℝ) * dx) ((J : ℝ) * dx))
      volume) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, G p =
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        ∫ p in Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
          Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx), G p := by
  let Rect : Set (ℝ × ℝ) :=
    Set.Ico 0 (((nMax + 1 : ℕ) : ℝ) * dt) ×ˢ Set.Ico (-(J : ℝ) * dx) ((J : ℝ) * dx)
  have hIoi : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, G p = ∫ p, G p := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ hvanish p ?_
    intro hmem
    exact hp ⟨lt_of_lt_of_le htMin hmem.1.1, Set.mem_univ _⟩
  have hRect : ∫ p in Rect, G p = ∫ p, G p := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ hvanish p ?_
    intro hmem
    exact hp ⟨⟨le_trans htMin.le hmem.1.1, lt_of_le_of_lt hmem.1.2 hnMax⟩,
      ⟨by linarith [hmem.2.1], lt_of_le_of_lt hmem.2.2 hJ⟩⟩
  rw [hIoi, ← hRect]
  let idx : Finset (ℕ × ℤ) := Finset.range (nMax + 1) ×ˢ Finset.Ico (-(J : ℤ)) (J : ℤ)
  let cell : ℕ × ℤ → Set (ℝ × ℝ) := fun q ↦
    Set.Ico ((q.1 : ℝ) * dt) (((q.1 + 1 : ℕ) : ℝ) * dt) ×ˢ
      Set.Ico ((q.2 : ℝ) * dx) (((q.2 + 1 : ℤ) : ℝ) * dx)
  have hRect_eq : Rect = ⋃ q ∈ (idx : Set (ℕ × ℤ)), cell q := by
    ext ⟨t, x⟩
    simp only [Rect, idx, cell, Set.mem_prod, Set.mem_Ico, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, ⟨hx0, hx1⟩⟩
      let n : ℕ := ⌊t / dt⌋₊
      let j : ℤ := ⌊x / dx⌋
      refine ⟨(n, j), ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have hlt : t / dt < ((nMax + 1 : ℕ) : ℝ) := (div_lt_iff₀ hdt).mpr ht1
        exact (Nat.floor_lt (div_nonneg ht0 hdt.le)).mpr hlt
      · rw [Int.le_floor, le_div_iff₀ hdx]; push_cast; linarith
      · rw [Int.floor_lt, div_lt_iff₀ hdx]; exact hx1
      · exact (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht0 hdt.le))
      · simpa [Nat.cast_add, Nat.cast_one] using
          (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt))
      · exact (le_div_iff₀ hdx).mp (Int.floor_le (x / dx))
      · simpa [Int.cast_add, Int.cast_one] using
          (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / dx))
    · rintro ⟨⟨n, j⟩, ⟨hn, hj0, hj1⟩, ⟨ht0, ht1⟩, ⟨hx0, hx1⟩⟩
      refine ⟨⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hdt.le) ht0, ?_⟩, ⟨?_, ?_⟩⟩
      · have hle : ((n + 1 : ℕ) : ℝ) ≤ ((nMax + 1 : ℕ) : ℝ) := by exact_mod_cast hn
        exact lt_of_lt_of_le ht1 (mul_le_mul_of_nonneg_right hle hdt.le)
      · have hle : (-(J : ℝ)) ≤ (j : ℝ) := by exact_mod_cast hj0
        exact le_trans (mul_le_mul_of_nonneg_right hle hdx.le) hx0
      · have hle : ((j + 1 : ℤ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj1
        exact lt_of_lt_of_le hx1 (mul_le_mul_of_nonneg_right hle hdx.le)
  have hdisj : Set.PairwiseDisjoint (idx : Set (ℕ × ℤ)) cell := by
    intro q1 _ q2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨t, x⟩ h1 h2
    simp only [cell, Set.mem_prod, Set.mem_Ico] at h1 h2
    by_cases h1eq : q1.1 = q2.1
    · have h2ne : q1.2 ≠ q2.2 := fun h ↦ hne (Prod.ext h1eq h)
      rcases lt_or_gt_of_ne h2ne with hlt | hgt
      · have hle : ((q1.2 + 1 : ℤ) : ℝ) ≤ (q2.2 : ℝ) := by exact_mod_cast hlt
        have : ((q1.2 + 1 : ℤ) : ℝ) * dx ≤ (q2.2 : ℝ) * dx :=
          mul_le_mul_of_nonneg_right hle hdx.le
        linarith [h1.2.2, h2.2.1]
      · have hle : ((q2.2 + 1 : ℤ) : ℝ) ≤ (q1.2 : ℝ) := by exact_mod_cast hgt
        have : ((q2.2 + 1 : ℤ) : ℝ) * dx ≤ (q1.2 : ℝ) * dx :=
          mul_le_mul_of_nonneg_right hle hdx.le
        linarith [h2.2.2, h1.2.1]
    · rcases lt_or_gt_of_ne h1eq with hlt | hgt
      · have hle : ((q1.1 + 1 : ℕ) : ℝ) ≤ (q2.1 : ℝ) := by exact_mod_cast hlt
        have : ((q1.1 + 1 : ℕ) : ℝ) * dt ≤ (q2.1 : ℝ) * dt :=
          mul_le_mul_of_nonneg_right hle hdt.le
        linarith [h1.1.2, h2.1.1]
      · have hle : ((q2.1 + 1 : ℕ) : ℝ) ≤ (q1.1 : ℝ) := by exact_mod_cast hgt
        have : ((q2.1 + 1 : ℕ) : ℝ) * dt ≤ (q1.1 : ℝ) * dt :=
          mul_le_mul_of_nonneg_right hle hdt.le
        linarith [h2.1.2, h1.1.1]
  have hmeas : ∀ q ∈ idx, MeasurableSet (cell q) := fun _ _ ↦
    measurableSet_Ico.prod measurableSet_Ico
  have hint_cell : ∀ q ∈ idx, IntegrableOn G (cell q) volume := fun q hq ↦ by
    refine hG_int.mono_set ?_
    change cell q ⊆ Rect
    rw [hRect_eq]
    exact Set.subset_biUnion_of_mem (Finset.mem_coe.mpr hq)
  have hbi := integral_biUnion_finset idx (fun q hq ↦ hmeas q hq) hdisj hint_cell
  rw [hRect_eq]
  simpa only [idx, cell, Finset.mem_coe, Finset.sum_product] using hbi

private lemma volume_real_cell {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (n : ℕ) (j : ℤ) :
    volume.real (Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
      Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx)) = dt * dx := by
  have h1 : (n : ℝ) * dt ≤ ((n + 1 : ℕ) : ℝ) * dt := by push_cast; linarith
  have h2 : (j : ℝ) * dx ≤ ((j + 1 : ℤ) : ℝ) * dx := by push_cast; linarith
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, Real.volume_real_Ico_of_le h1, Real.volume_real_Ico_of_le h2]
  have d1 : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by push_cast; ring
  have d2 : ((j + 1 : ℤ) : ℝ) * dx - (j : ℝ) * dx = dx := by push_cast; ring
  rw [d1, d2]

private lemma discrete_entropy_integral_lower_bound
    {f fPos fNeg : ℝ → ℝ} (hsplit : IsMonotoneFluxSplitting f fPos fNeg)
    {α : ℝ} (hα : 0 ≤ α)
    (hlipPos : ∀ x y : ℝ, |fPos y - fPos x| ≤ α * |y - x|)
    (hlipNeg : ∀ x y : ℝ, |fNeg y - fNeg x| ≤ α * |y - x|)
    {N : ℕ} [NeZero N] {dt dx δ lam : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hδ : 0 < δ) (hlam : 0 < lam)
    (hdt_eq : dt = lam * dx) (hdx_le : dx ≤ 1) (hdt_le : dt ≤ 1)
    (hcfl : HasDiscreteCFLSlope (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ))
    (q₀ : ZMod N → ℤ) {M V : ℝ} (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hM_init : ∀ i : ZMod N, δ * |(q₀ i : ℝ)| ≤ M)
    (hV_init : δ * (tvInt q₀ : ℝ) ≤ V)
    (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : MeasureTheory.IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {tMin T R C0 C1 L2 : ℝ} (htMin : 0 < tMin) (hT : tMin < T) (hR : 0 < R)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hL2 : 0 ≤ L2)
    (hbox : tsupport φ ⊆ Set.Icc tMin T ×ˢ Set.Icc (-R) R)
    (hφ_bd : ∀ p : ℝ × ℝ, |φ p| ≤ C0)
    (hφ_d1 : ∀ p : ℝ × ℝ,
      |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ C1 ∧ |deriv (fun w ↦ φ (p.1, w)) p.2| ≤ C1)
    (hφ_lip_t : ∀ p q : ℝ × ℝ,
      |deriv (fun s ↦ φ (s, p.2)) p.1 - deriv (fun s ↦ φ (s, q.2)) q.1| ≤ L2 * ‖p - q‖)
    (hφ_lip_x : ∀ p q : ℝ × ℝ,
      |deriv (fun w ↦ φ (p.1, w)) p.2 - deriv (fun w ↦ φ (q.1, w)) q.2| ≤ L2 * ‖p - q‖)
    (hper : 2 * (R + 1) + 2 * dx ≤ (N : ℝ) * dx) :
    let Φ := countFlux (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ)
    let uΔ := fqnmSpaceTimeField dt dx δ Φ q₀
    (-(((5 + 4 * (α * lam)) * C0 * (T + 3) * (2 * R + 4) / lam) * (δ / dx) +
      (2 * α * V * C1 * (T + 3)) * dx +
      ((T + 3) * (2 * R + 4) * ((M + |k|) * (1 + 2 * α)) * (2 * L2)) * (dt + dx))) ≤
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (|uΔ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux f k (uΔ p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) := by
  dsimp only
  set Φ := countFlux (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ)
  set uΔ := fqnmSpaceTimeField dt dx δ Φ q₀
  have hcfl_ratio : dt / dx = lam := by rw [hdt_eq, mul_div_cancel_right₀ _ hdx.ne']
  have hmono : Monotone (fqnmStep1D (N := N) Φ) :=
    monotone_fqnmStep1D
      (monotone_transferPos hsplit.2.1 (div_nonneg hdt.le hdx.le) hδ)
      (antitone_transferNeg hsplit.2.2 (div_nonneg hdt.le hdx.le) hδ) hcfl
  have hcd1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  -- Grid cutoffs `nMax` and `J`
  let nMax : ℕ := ⌈(T + 1) / dt⌉₊
  let J : ℕ := ⌈(R + 1) / dx⌉₊
  have hnMax_ge : T + 1 ≤ (nMax : ℝ) * dt := (div_le_iff₀ hdt).mp (Nat.le_ceil _)
  have hnMax_lt : (nMax : ℝ) * dt < T + 1 + dt := by
    have h1 : (nMax : ℝ) < (T + 1) / dt + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hdt.le)
    have h2 := (mul_lt_mul_iff_left₀ hdt).mpr h1
    rw [add_mul, div_mul_cancel₀ _ hdt.ne', one_mul] at h2
    exact h2
  have hnMax_area : ((nMax + 1 : ℕ) : ℝ) * dt ≤ T + 3 := by
    push_cast; linarith
  have hJ_ge : R + 1 ≤ (J : ℝ) * dx := (div_le_iff₀ hdx).mp (Nat.le_ceil _)
  have hJ_lt : (J : ℝ) * dx < R + 1 + dx := by
    have h1 : (J : ℝ) < (R + 1) / dx + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hdx.le)
    have h2 := (mul_lt_mul_iff_left₀ hdx).mpr h1
    rw [add_mul, div_mul_cancel₀ _ hdx.ne', one_mul] at h2
    exact h2
  have hJ_area : ((2 * J : ℕ) : ℝ) * dx ≤ 2 * R + 4 := by
    push_cast; linarith
  have hJN : 2 * J ≤ N := by
    have hreal : ((2 * J : ℕ) : ℝ) * dx ≤ (N : ℝ) * dx := by push_cast; linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hreal hdx)
  -- Abbreviations for grid values
  let U : ℕ → ℤ → ℝ := fun n j ↦ reconstruct δ (fqnmTraj1D Φ q₀ n) (j : ZMod N)
  let ψ : ℤ → ℤ → ℝ := fun n j ↦ φ ((n : ℝ) * dt, (j : ℝ) * dx)
  let Q : ℕ → ℤ → ℝ := fun n j ↦
    classicalKruzkovFlux fPos fNeg k (U n j) (U n (j + 1))
  let Qdiag : ℕ → ℤ → ℝ := fun n j ↦ TauCeti.PDE.kruzkovFlux f k (U n j)
  -- Boundary vanishing of `ψ`
  have hψ_neg : ∀ j : ℤ, ψ (-1) j = 0 := fun j ↦ by
    dsimp only [ψ]
    refine MeasureTheory.eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h := (hbox hmem).1.1
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
    linarith
  have hψ_top : ∀ j : ℤ, ψ (nMax : ℤ) j = 0 := fun j ↦ by
    dsimp only [ψ]
    refine MeasureTheory.eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h := (hbox hmem).1.2
    simp only [Int.cast_natCast] at h
    linarith
  have hψ_left : ∀ n : ℕ, ψ (n : ℤ) (-(J : ℤ)) = 0 := fun n ↦ by
    dsimp only [ψ]
    refine MeasureTheory.eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h := (hbox hmem).2.1
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul] at h
    linarith
  have hψ_right : ∀ n : ℕ, ψ (n : ℤ) (J : ℤ) = 0 := fun n ↦ by
    dsimp only [ψ]
    refine MeasureTheory.eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h := (hbox hmem).2.2
    simp only [Int.cast_natCast] at h
    linarith
  -- Step 1: Sum the cellwise reconstructed Kružkov entropy inequality against `dx * ψ n j ≥ 0`
  have hcell_sum :
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        (dx * ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k|) +
          dt * ψ (n : ℤ) j * (Q n j - Q n (j - 1))) ≤
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        ((5 + 4 * (α * lam)) * δ * dx * ψ (n : ℤ) j) := by
    refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hcell := reconstructed_kruzkov_entropy_ineq hδ hdx hdt.le hlipPos hlipNeg hmono
      (fqnmTraj1D Φ q₀ n) k (j : ZMod N)
    dsimp only at hcell
    rw [hcfl_ratio] at hcell
    have hsucc : reconstruct δ (fqnmStep1D Φ (fqnmTraj1D Φ q₀ n)) (j : ZMod N) = U (n + 1) j := by
      simp only [U, fqnmTraj1D_succ]
    have hQ1 : classicalKruzkovFlux fPos fNeg k
        (reconstruct δ (fqnmTraj1D Φ q₀ n) (j : ZMod N))
        (reconstruct δ (fqnmTraj1D Φ q₀ n) ((j : ZMod N) + 1)) = Q n j := by
      simp only [Q, U, Int.cast_add, Int.cast_one]
    have hQ0 : classicalKruzkovFlux fPos fNeg k
        (reconstruct δ (fqnmTraj1D Φ q₀ n) ((j : ZMod N) - 1))
        (reconstruct δ (fqnmTraj1D Φ q₀ n) (j : ZMod N)) = Q n (j - 1) := by
      simp only [Q, U, sub_add_cancel, Int.cast_sub, Int.cast_one]
    rw [hsucc, hQ1, hQ0] at hcell
    have hmul := mul_le_mul_of_nonneg_left hcell
      (mul_nonneg hdx.le (hφ.nonneg (((n : ℤ) : ℝ) * dt, (j : ℝ) * dx)))
    have hdt_dx : dx * lam = dt := by rw [hdt_eq]; ring
    have hLHS :
        dx * ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k| + lam * (Q n j - Q n (j - 1))) =
        dx * ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k|) +
          dt * ψ (n : ℤ) j * (Q n j - Q n (j - 1)) := by
      rw [mul_add]; congr 1; calc
        dx * ψ (n : ℤ) j * (lam * (Q n j - Q n (j - 1)))
          = (dx * lam) * ψ (n : ℤ) j * (Q n j - Q n (j - 1)) := by ring
        _ = dt * ψ (n : ℤ) j * (Q n j - Q n (j - 1)) := by rw [hdt_dx]
    have hRHS :
        dx * ψ (n : ℤ) j * ((5 + 4 * (α * lam)) * δ) =
        (5 + 4 * (α * lam)) * δ * dx * ψ (n : ℤ) j := by ring
    linarith
  -- Step 2: Summation by parts in time and space
  have hsbp_t :
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        dx * ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k|) =
      -∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        (dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) := by
    rw [Finset.sum_comm]
    conv_rhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 :
        ∑ n ∈ Finset.range (nMax + 1), dx * ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k|) =
        dx * ∑ n ∈ Finset.range (nMax + 1), ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k|) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1, sum_by_parts_nat (fun n ↦ |U n j - k|) (fun n ↦ ψ n j) nMax (hψ_neg j) (hψ_top j)]
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    field_simp [hdt.ne']
  have hsbp_x :
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        dt * ψ (n : ℤ) j * (Q n j - Q n (j - 1)) =
      -∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        (dt * dx) * Q n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 :
        ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), dt * ψ (n : ℤ) j * (Q n j - Q n (j - 1)) =
        dt * ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ), ψ (n : ℤ) j * (Q n j - Q n (j - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, sum_by_parts_int (Q n) (fun j ↦ ψ (n : ℤ) j) (-(J : ℤ)) (J : ℤ) (by omega)
      (hψ_left n) (hψ_right n)]
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hdx.ne']
  -- Step 3: Quantisation error bound
  have hquant_bd :
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        ((5 + 4 * (α * lam)) * δ * dx * ψ (n : ℤ) j) ≤
      ((5 + 4 * (α * lam)) * C0 * (T + 3) * (2 * R + 4) / lam) * (δ / dx) := by
    have hterm : ∀ n j,
        (5 + 4 * (α * lam)) * δ * dx * ψ (n : ℤ) j ≤
        (5 + 4 * (α * lam)) * δ * dx * C0 := fun n j ↦ by
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hφ_bd _)) ?_
      positivity
    calc
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          ((5 + 4 * (α * lam)) * δ * dx * ψ (n : ℤ) j)
        ≤ ∑ _n ∈ Finset.range (nMax + 1), ∑ _j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
            ((5 + 4 * (α * lam)) * δ * dx * C0) :=
          Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦ hterm n j
      _ = ((nMax + 1 : ℕ) : ℝ) * (((2 * J : ℕ) : ℝ) * ((5 + 4 * (α * lam)) * δ * dx * C0)) := by
          simp only [Finset.sum_const, Finset.card_range, Int.card_Ico, nsmul_eq_mul]
          have hcard : (((J : ℤ) - -(J : ℤ)).toNat : ℝ) = ((2 * J : ℕ) : ℝ) := by
            have : ((J : ℤ) - -(J : ℤ)).toNat = 2 * J := by omega
            rw [this]
          rw [hcard]
      _ = (5 + 4 * (α * lam)) * C0 * (((nMax + 1 : ℕ) : ℝ) * dt) *
            (((2 * J : ℕ) : ℝ) * dx) / lam * (δ / dx) := by
          rw [hdt_eq]; field_simp [hdx.ne', hlam.ne']
      _ ≤ (5 + 4 * (α * lam)) * C0 * (T + 3) * (2 * R + 4) / lam * (δ / dx) := by
          have hmul_area :
              (((nMax + 1 : ℕ) : ℝ) * dt) * (((2 * J : ℕ) : ℝ) * dx) ≤
              (T + 3) * (2 * R + 4) :=
            mul_le_mul hnMax_area hJ_area (by positivity) (by linarith)
          have hfac : 0 ≤ (5 + 4 * (α * lam)) * C0 / lam * (δ / dx) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hmul_area hfac
          have hrewL :
              (5 + 4 * (α * lam)) * C0 * (((nMax + 1 : ℕ) : ℝ) * dt) *
                (((2 * J : ℕ) : ℝ) * dx) / lam * (δ / dx) =
              (5 + 4 * (α * lam)) * C0 / lam * (δ / dx) *
                ((((nMax + 1 : ℕ) : ℝ) * dt) * (((2 * J : ℕ) : ℝ) * dx)) := by ring
          have hrewR :
              (5 + 4 * (α * lam)) * C0 * (T + 3) * (2 * R + 4) / lam * (δ / dx) =
              (5 + 4 * (α * lam)) * C0 / lam * (δ / dx) * ((T + 3) * (2 * R + 4)) := by ring
          linarith
  -- Combine Steps 1-3: lower bound on discrete sum
  have hdisc_lb :
      -(((5 + 4 * (α * lam)) * C0 * (T + 3) * (2 * R + 4) / lam) * (δ / dx)) ≤
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        ((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
          (dt * dx) * Q n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)) := by
    have hsplit_sum :
        ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          (dx * ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k|) +
            dt * ψ (n : ℤ) j * (Q n j - Q n (j - 1))) =
        (∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          dx * ψ (n : ℤ) j * (|U (n + 1) j - k| - |U n j - k|)) +
        (∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          dt * ψ (n : ℤ) j * (Q n j - Q n (j - 1))) := by
      simp only [Finset.sum_add_distrib]
    have hsplit_rhs :
        ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          ((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
            (dt * dx) * Q n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)) =
        (∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          (dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt)) +
        (∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          (dt * dx) * Q n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit_sum, hsbp_t, hsbp_x] at hcell_sum
    rw [hsplit_rhs]
    linarith
  -- Step 4: Off-diagonal flux error bound
  have hoff_bd :
      |∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        (dt * dx) * (Q n j - Qdiag n j) * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)| ≤
      (2 * α * V * C1 * (T + 3)) * dx := by
    let S : Finset ℤ := Finset.Ico (-(J : ℤ)) (J : ℤ)
    have hinj : Set.InjOn (fun j : ℤ ↦ (j : ZMod N)) (S : Set ℤ) := fun a ha b hb hab ↦
      intCast_zmod_inj_of_Ico hJN (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) hab
    have hrow : ∀ n : ℕ,
        |∑ j ∈ S, (dt * dx) * (Q n j - Qdiag n j) * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)| ≤
        dt * dx * (2 * α * V * C1) := by
      intro n
      have htv_row : ∑ j ∈ S, |U n (j + 1) - U n j| ≤ V := by
        have hrew : ∑ j ∈ S, |U n (j + 1) - U n j| =
            δ * ((∑ j ∈ S, |fqnmTraj1D Φ q₀ n ((j : ZMod N) + 1) -
              fqnmTraj1D Φ q₀ n (j : ZMod N)| : ℤ) : ℝ) := by
          rw [Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [U, reconstruct_def, Int.cast_add, Int.cast_one, Int.cast_abs, Int.cast_sub]
          rw [← mul_sub, abs_mul, abs_of_pos hδ]
        rw [hrew]
        have hsub :
            ∑ j ∈ S, |fqnmTraj1D Φ q₀ n ((j : ZMod N) + 1) - fqnmTraj1D Φ q₀ n (j : ZMod N)| ≤
            tvInt (fqnmTraj1D Φ q₀ n) := by
          rw [← Finset.sum_image hinj (f := fun i : ZMod N ↦
            |fqnmTraj1D Φ q₀ n (i + 1) - fqnmTraj1D Φ q₀ n i|), tvInt_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ abs_nonneg _
        have htvd := tvInt_fqnmTraj1D_le hmono q₀ n
        exact (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hsub.trans htvd)) hδ.le).trans hV_init
      calc
        |∑ j ∈ S, (dt * dx) * (Q n j - Qdiag n j) * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)|
          ≤ ∑ j ∈ S, |(dt * dx) * (Q n j - Qdiag n j) *
              ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ S, (dt * dx) * (2 * α * |U n (j + 1) - U n j|) * C1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos (mul_pos hdt hdx)]
            have hq : |Q n j - Qdiag n j| ≤ 2 * α * |U n (j + 1) - U n j| := by
              have hdiag : Qdiag n j = classicalKruzkovFlux fPos fNeg k (U n j) (U n j) :=
                (classicalKruzkovFlux_self_eq_kruzkovFlux hsplit.1 k (U n j)).symm
              rw [hdiag]
              exact abs_classicalKruzkovFlux_sub_self_le hα hlipNeg k (U n j) (U n (j + 1))
            have hdx_bd : |(ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx| ≤ C1 :=
              finite_diff_x_bound hcd1 (fun p ↦ (hφ_d1 p).2) hdx n j
            exact mul_le_mul (mul_le_mul_of_nonneg_left hq (mul_nonneg hdt.le hdx.le))
              hdx_bd (abs_nonneg _) (by positivity)
        _ = dt * dx * (2 * α * C1) * (∑ j ∈ S, |U n (j + 1) - U n j|) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ dt * dx * (2 * α * C1) * V :=
            mul_le_mul_of_nonneg_left htv_row (by positivity)
        _ = dt * dx * (2 * α * V * C1) := by ring
    calc
      |∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ S,
          (dt * dx) * (Q n j - Qdiag n j) * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)|
        ≤ ∑ n ∈ Finset.range (nMax + 1),
            |∑ j ∈ S, (dt * dx) * (Q n j - Qdiag n j) *
              ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range (nMax + 1), (dt * dx * (2 * α * V * C1)) :=
          Finset.sum_le_sum fun n _ ↦ hrow n
      _ = (((nMax + 1 : ℕ) : ℝ) * dt) * (2 * α * V * C1 * dx) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (T + 3) * (2 * α * V * C1 * dx) :=
          mul_le_mul_of_nonneg_right hnMax_area (by positivity)
      _ = (2 * α * V * C1 * (T + 3)) * dx := by ring
  -- Step 5: Cell-integral comparison
  let G : ℝ × ℝ → ℝ := fun p ↦
    |uΔ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      TauCeti.PDE.kruzkovFlux f k (uΔ p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2
  have hf_lip : ∀ x y : ℝ, |f y - f x| ≤ 2 * α * |y - x| :=
    abs_flux_sub_le hsplit.1 hlipPos hlipNeg
  have hf_cont : Continuous f := continuous_of_abs_sub_le (by positivity) hf_lip
  have hG_vanish : ∀ p : ℝ × ℝ, p ∉ Set.Icc tMin T ×ˢ Set.Icc (-R) R → G p = 0 := by
    intro p hp
    have hnot : p ∉ tsupport φ := fun h ↦ hp (hbox h)
    have hf0 : fderiv ℝ φ p = 0 := MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hnot
    have hdt0 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
      rw [MeasureTheory.deriv_fst_eq_fderiv hcd1 p, hf0]; simp
    have hdx0 : deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
      rw [deriv_snd_eq_fderiv hcd1 p, hf0]; simp
    simp [G, hdt0, hdx0]
  have huΔ_bd : ∀ p : ℝ × ℝ, |uΔ p.1 p.2| ≤ M := fun p ↦ by
    dsimp only [uΔ]
    rw [fqnmSpaceTimeField_def]
    exact abs_reconstruct_fqnmTraj1D_le hmono hδ q₀ hM_init _ _
  have hKbd_u : ∀ s : ℝ, |s| ≤ M →
      |s - k| ≤ M + |k| ∧ |TauCeti.PDE.kruzkovFlux f k s| ≤ 2 * α * (M + |k|) := by
    intro s hs
    have h1 : |s - k| ≤ M + |k| := (abs_sub s k).trans (add_le_add hs le_rfl)
    refine ⟨h1, ?_⟩
    have h2 := TauCeti.PDE.abs_kruzkovFlux_sub_le (L := 2 * α) (fun a b ↦ hf_lip b a) k s k
    rw [TauCeti.PDE.kruzkovFlux_self, sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hG_meas : Measurable G := by
    have hu_m : Measurable (Function.uncurry uΔ) := fqnmSpaceTimeField_measurable dt dx δ Φ q₀
    have hdt_m : Measurable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
      have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
        have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
            fun p ↦ ContinuousLinearMap.apply ℝ ℝ (1, 0) (fderiv ℝ φ p) := by
          ext p; exact MeasureTheory.deriv_fst_eq_fderiv hcd1 p
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
          (hcd1.continuous_fderiv one_ne_zero)
      exact hdt_c.measurable
    have hdx_m : Measurable (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
      have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) =
            fun p ↦ ContinuousLinearMap.apply ℝ ℝ (0, 1) (fderiv ℝ φ p) := by
          ext p; exact deriv_snd_eq_fderiv hcd1 p
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
          (hcd1.continuous_fderiv one_ne_zero)
      exact hdx_c.measurable
    have hkf_c : Continuous (TauCeti.PDE.kruzkovFlux f k) := by
      refine continuous_of_abs_sub_le (L := 2 * α) (by positivity) fun x y ↦ ?_
      exact TauCeti.PDE.abs_kruzkovFlux_sub_le (fun a b ↦ hf_lip b a) k y x
    exact ((continuous_abs.measurable.comp (hu_m.sub measurable_const)).mul hdt_m).add
      ((hkf_c.measurable.comp hu_m).mul hdx_m)
  have hG_bd : ∀ p : ℝ × ℝ, |G p| ≤ (M + |k|) * (1 + 2 * α) * C1 := fun p ↦ by
    have hku := hKbd_u (uΔ p.1 p.2) (huΔ_bd p)
    calc
      |G p| ≤ |(|uΔ p.1 p.2 - k|) * deriv (fun s ↦ φ (s, p.2)) p.1| +
          |TauCeti.PDE.kruzkovFlux f k (uΔ p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2| :=
        abs_add_le _ _
      _ = |uΔ p.1 p.2 - k| * |deriv (fun s ↦ φ (s, p.2)) p.1| +
          |TauCeti.PDE.kruzkovFlux f k (uΔ p.1 p.2)| * |deriv (fun w ↦ φ (p.1, w)) p.2| := by
        rw [abs_mul, abs_abs, abs_mul]
      _ ≤ (M + |k|) * C1 + (2 * α * (M + |k|)) * C1 :=
        add_le_add (mul_le_mul hku.1 (hφ_d1 p).1 (abs_nonneg _) (by positivity))
          (mul_le_mul hku.2 (hφ_d1 p).2 (abs_nonneg _) (by positivity))
      _ = (M + |k|) * (1 + 2 * α) * C1 := by ring
  let Rect : Set (ℝ × ℝ) :=
    Set.Ico 0 (((nMax + 1 : ℕ) : ℝ) * dt) ×ˢ Set.Ico (-(J : ℝ) * dx) ((J : ℝ) * dx)
  have hRect_meas_lt : volume Rect < ⊤ := by
    have hsub : Rect ⊆ Set.Icc 0 (((nMax + 1 : ℕ) : ℝ) * dt) ×ˢ
        Set.Icc (-(J : ℝ) * dx) ((J : ℝ) * dx) :=
      Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
    exact lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hG_int_rect : IntegrableOn G Rect volume :=
    IntegrableOn.of_bound hRect_meas_lt hG_meas.aestronglyMeasurable
      ((M + |k|) * (1 + 2 * α) * C1)
      (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hG_bd p)
  have hdecomp := setIntegral_cell_decomposition htMin hdt hdx nMax J
    (by push_cast; linarith) (by linarith) hG_vanish hG_int_rect
  have hcell_cmp :
      |∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          ((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
            (dt * dx) * Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)) -
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, G p| ≤
      ((T + 3) * (2 * R + 4) * ((M + |k|) * (1 + 2 * α)) * (2 * L2)) * (dt + dx) := by
    rw [hdecomp, ← Finset.sum_sub_distrib]
    have hper_cell : ∀ n ∈ Finset.range (nMax + 1), ∀ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        |((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
          (dt * dx) * Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)) -
          ∫ p in Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
            Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx), G p| ≤
        (dt * dx) * (((M + |k|) * (1 + 2 * α)) * (2 * L2 * (dt + dx))) := by
      intro n _ j _
      let C := Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
        Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx)
      have hvol : volume.real C = dt * dx := volume_real_cell hdt hdx n j
      let cval : ℝ :=
        |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
          Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)
      have hconst :
          (dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
            (dt * dx) * Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx) =
          ∫ _p in C, cval := by
        rw [setIntegral_const, hvol, smul_eq_mul]; simp only [cval]; ring
      have hC_meas_lt : volume C < ⊤ := by
        have hsub : C ⊆ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
            Set.Icc ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx) :=
          Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
        exact lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      have hG_int_C : IntegrableOn G C volume :=
        IntegrableOn.of_bound hC_meas_lt hG_meas.aestronglyMeasurable
          ((M + |k|) * (1 + 2 * α) * C1)
          (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hG_bd p)
      rw [hconst, ← integral_sub (integrableOn_const hC_meas_lt.ne) hG_int_C]
      have hpt : ∀ p ∈ C,
          ‖cval - G p‖ ≤ ((M + |k|) * (1 + 2 * α)) * (2 * L2 * (dt + dx)) := by
        intro p hp
        have hu_eq : uΔ p.1 p.2 = U n j := fqnmSpaceTimeField_eq_on_cell hdt hdx Φ q₀ n j hp
        have hU_bd : |U n j| ≤ M := abs_reconstruct_fqnmTraj1D_le hmono hδ q₀ hM_init n (j : ZMod N)
        have hku := hKbd_u (U n j) hU_bd
        have ht_err :
            |(ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt - deriv (fun s ↦ φ (s, p.2)) p.1| ≤
            2 * L2 * (dt + dx) :=
          finite_diff_t_approx hcd1 hL2 hφ_lip_t hdt hdx n j hp.1 hp.2
        have hx_err :
            |(ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx - deriv (fun w ↦ φ (p.1, w)) p.2| ≤
            2 * L2 * (dt + dx) :=
          finite_diff_x_approx hcd1 hL2 hφ_lip_x hdt hdx n j hp.1 hp.2
        have hdiff :
            cval - G p =
              |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt -
                deriv (fun s ↦ φ (s, p.2)) p.1) +
              Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx -
                deriv (fun w ↦ φ (p.1, w)) p.2) := by
          simp only [cval, G, Qdiag, hu_eq]; ring
        rw [Real.norm_eq_abs, hdiff]
        calc
          |(|U n j - k|) * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt -
                deriv (fun s ↦ φ (s, p.2)) p.1) +
              Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx -
                deriv (fun w ↦ φ (p.1, w)) p.2)|
            ≤ |(|U n j - k|) * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt -
                  deriv (fun s ↦ φ (s, p.2)) p.1)| +
              |Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx -
                  deriv (fun w ↦ φ (p.1, w)) p.2)| := abs_add_le _ _
          _ = |U n j - k| * |(ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt -
                  deriv (fun s ↦ φ (s, p.2)) p.1| +
              |Qdiag n j| * |(ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx -
                  deriv (fun w ↦ φ (p.1, w)) p.2| := by
              rw [abs_mul, abs_abs, abs_mul]
          _ ≤ (M + |k|) * (2 * L2 * (dt + dx)) + (2 * α * (M + |k|)) * (2 * L2 * (dt + dx)) :=
              add_le_add (mul_le_mul hku.1 ht_err (abs_nonneg _) (by positivity))
                (mul_le_mul hku.2 hx_err (abs_nonneg _) (by positivity))
          _ = ((M + |k|) * (1 + 2 * α)) * (2 * L2 * (dt + dx)) := by ring
      have hint_le := norm_setIntegral_le_of_norm_le_const hC_meas_lt hpt
      rw [Real.norm_eq_abs, hvol, mul_comm] at hint_le
      exact hint_le
    calc
      |∑ n ∈ Finset.range (nMax + 1),
          ((∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
              ((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
                (dt * dx) * Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx))) -
            ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
              ∫ p in Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
                Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx), G p)|
        ≤ ∑ n ∈ Finset.range (nMax + 1),
            |∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
              (((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
                (dt * dx) * Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx)) -
                ∫ p in Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) ×ˢ
                  Set.Ico ((j : ℝ) * dx) (((j + 1 : ℤ) : ℝ) * dx), G p)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
            (dt * dx) * (((M + |k|) * (1 + 2 * α)) * (2 * L2 * (dt + dx))) := by
          refine Finset.sum_le_sum fun n hn ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun j hj ↦ hper_cell n hn j hj
      _ = (((nMax + 1 : ℕ) : ℝ) * dt) * (((2 * J : ℕ) : ℝ) * dx) *
            (((M + |k|) * (1 + 2 * α)) * (2 * L2) * (dt + dx)) := by
          simp only [Finset.sum_const, Finset.card_range, Int.card_Ico, nsmul_eq_mul]
          have hcard : (((J : ℤ) - -(J : ℤ)).toNat : ℝ) = ((2 * J : ℕ) : ℝ) := by
            have : ((J : ℤ) - -(J : ℤ)).toNat = 2 * J := by omega
            rw [this]
          rw [hcard]; ring
      _ ≤ (T + 3) * (2 * R + 4) * (((M + |k|) * (1 + 2 * α)) * (2 * L2) * (dt + dx)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hnMax_area hJ_area (by positivity) (by linarith)) (by positivity)
      _ = ((T + 3) * (2 * R + 4) * ((M + |k|) * (1 + 2 * α)) * (2 * L2)) * (dt + dx) := by ring
  -- Step 6: Combine `hdisc_lb`, `hoff_bd`, and `hcell_cmp`
  have hQ_split :
      (∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          ((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
            (dt * dx) * Q n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx))) -
      (∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
          ((dt * dx) * |U n j - k| * ((ψ (n : ℤ) j - ψ ((n : ℤ) - 1) j) / dt) +
            (dt * dx) * Qdiag n j * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx))) =
      ∑ n ∈ Finset.range (nMax + 1), ∑ j ∈ Finset.Ico (-(J : ℤ)) (J : ℤ),
        (dt * dx) * (Q n j - Qdiag n j) * ((ψ (n : ℤ) (j + 1) - ψ (n : ℤ) j) / dx) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff_le := (abs_le.mp hoff_bd).2
  have hcell_le := (abs_le.mp hcell_cmp).2
  linarith

end SummationByParts

/-! ### 4. Main Theorem: Continuum Kružkov Entropy Inequality in the Limit -/

section MainTheorem

/-- **Discrete-to-continuum Kružkov entropy inequality passage (Theorem 2.7)**:
Let $f = f^+ + f^-$ be a monotone flux splitting with $\alpha$-Lipschitz parts, and consider a
sequence of monotone FQNM space-time reconstructions `fqnmSpaceTimeField` with
$\Delta t_m = \lambda \Delta x_m \to 0$, $\delta_m / \Delta x_m \to 0$, periodic domain length
$N_m \Delta x_m \to \infty$, uniform initial $L^\infty$ bound $M$, and uniform initial total
variation bound $V$. If the reconstructed fields converge almost everywhere on
$(0, \infty) \times \mathbb{R}$ to a measurable bounded limit $u$, then $u$ satisfies the
continuum one-dimensional Kružkov entropy inequalities
`TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi 0 ×ˢ Set.univ) f (Function.uncurry u)`. -/
theorem satisfiesKruzkovEntropy1DOn_of_fqnm_ae_limit
    {f fPos fNeg : ℝ → ℝ} (hsplit : IsMonotoneFluxSplitting f fPos fNeg)
    {α : ℝ} (hα : 0 ≤ α)
    (hlipPos : ∀ x y : ℝ, |fPos y - fPos x| ≤ α * |y - x|)
    (hlipNeg : ∀ x y : ℝ, |fNeg y - fNeg x| ≤ α * |y - x|)
    {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    {dx dt δ : ℕ → ℝ} (hdx : ∀ m, 0 < dx m) (hdt : ∀ m, 0 < dt m) (hδ : ∀ m, 0 < δ m)
    {lam : ℝ} (hlam : 0 < lam) (hdt_eq : ∀ m, dt m = lam * dx m)
    (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hδ_dx_lim : Tendsto (fun m ↦ δ m / dx m) atTop (𝓝 0))
    (hper_lim : Tendsto (fun m ↦ (N m : ℝ) * dx m) atTop atTop)
    (hcfl : ∀ m, HasDiscreteCFLSlope (transferPos fPos (dt m) (dx m) (δ m))
      (transferNeg fNeg (dt m) (dx m) (δ m)))
    (q₀ : ∀ m, ZMod (N m) → ℤ)
    {M V : ℝ} (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hM_init : ∀ m (i : ZMod (N m)), δ m * |(q₀ m i : ℝ)| ≤ M)
    (hV_init : ∀ m, δ m * (tvInt (q₀ m) : ℝ) ≤ V)
    {u : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bd : ∀ t x : ℝ, |u t x| ≤ M)
    (hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)),
      Tendsto (fun m ↦
        fqnmSpaceTimeField (dt m) (dx m) (δ m)
          (countFlux (transferPos fPos (dt m) (dx m) (δ m))
            (transferNeg fNeg (dt m) (dx m) (δ m))) (q₀ m) p.1 p.2)
        atTop (𝓝 (u p.1 p.2))) :
    TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
      (Function.uncurry u) := by
  have hf_lip : ∀ x y : ℝ, |f y - f x| ≤ 2 * α * |y - x| :=
    abs_flux_sub_le hsplit.1 hlipPos hlipNeg
  have hf_cont : Continuous f := continuous_of_abs_sub_le (by positivity) hf_lip
  rw [TauCeti.PDE.satisfiesKruzkovEntropy1DOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact locallyIntegrableOn_of_measurable_bounded hu_meas fun p ↦ hu_bd p.1 p.2
  · refine locallyIntegrableOn_of_measurable_bounded (hf_cont.measurable.comp hu_meas)
      (B := |f 0| + 2 * α * M) fun p ↦ ?_
    have h1 := hf_lip 0 (u p.1 p.2)
    rw [sub_zero] at h1
    have h2 : |f (u p.1 p.2)| ≤ |f 0| + |f (u p.1 p.2) - f 0| := by
      have htri := abs_sub_le (f (u p.1 p.2)) (f 0) 0
      rw [sub_zero, sub_zero] at htri
      linarith
    have h3 : 2 * α * |u p.1 p.2| ≤ 2 * α * M :=
      mul_le_mul_of_nonneg_left (hu_bd p.1 p.2) (by positivity)
    dsimp only [Function.comp_apply, Function.uncurry]
    linarith
  · intro k φ hφ
    obtain ⟨tMin, T, R, C0, C1, L2, htMin, hT, hR, hC0, hC1, hL2,
      hbox, hφ_bd, hφ_d1, hφ_lip_t, hφ_lip_x⟩ := test_support_and_bounds hφ
    let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
    let μ : Measure (ℝ × ℝ) := volume.restrict D
    let uSeq : ℕ → ℝ → ℝ → ℝ := fun m ↦
      fqnmSpaceTimeField (dt m) (dx m) (δ m)
        (countFlux (transferPos fPos (dt m) (dx m) (δ m))
          (transferNeg fNeg (dt m) (dx m) (δ m))) (q₀ m)
    let GSeq : ℕ → ℝ × ℝ → ℝ := fun m p ↦
      |uSeq m p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux f k (uSeq m p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2
    let G : ℝ × ℝ → ℝ := fun p ↦
      |u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux f k (u p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2
    have hkf_cont : Continuous (TauCeti.PDE.kruzkovFlux f k) :=
      continuous_of_abs_sub_le (L := 2 * α) (by positivity) fun x y ↦
        TauCeti.PDE.abs_kruzkovFlux_sub_le (fun a b ↦ hf_lip b a) k y x
    have hcd1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
    have hdt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
          fun p ↦ ContinuousLinearMap.apply ℝ ℝ (1, 0) (fderiv ℝ φ p) := by
        ext p; exact MeasureTheory.deriv_fst_eq_fderiv hcd1 p
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        (hcd1.continuous_fderiv one_ne_zero)
    have hdx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) =
          fun p ↦ ContinuousLinearMap.apply ℝ ℝ (0, 1) (fderiv ℝ φ p) := by
        ext p; exact deriv_snd_eq_fderiv hcd1 p
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
        (hcd1.continuous_fderiv one_ne_zero)
    -- Dominated convergence for `∫ p in D, GSeq m p → ∫ p in D, G p`
    let bound : ℝ × ℝ → ℝ := fun p ↦
      (M + |k|) * |deriv (fun s ↦ φ (s, p.2)) p.1| +
        (2 * α * (M + |k|)) * |deriv (fun w ↦ φ (p.1, w)) p.2|
    have hbound_int : Integrable bound μ := by
      have ht_int : Integrable (fun p : ℝ × ℝ ↦ |deriv (fun s ↦ φ (s, p.2)) p.1|) volume :=
        (MeasureTheory.integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn).abs
      have hx_int : Integrable (fun p : ℝ × ℝ ↦ |deriv (fun w ↦ φ (p.1, w)) p.2|) volume :=
        (MeasureTheory.integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn).abs
      exact ((ht_int.const_mul (M + |k|)).add (hx_int.const_mul (2 * α * (M + |k|)))).integrableOn
    have hGSeq_meas : ∀ m, AEStronglyMeasurable (GSeq m) μ := fun m ↦ by
      have hu_m : Measurable (Function.uncurry (uSeq m)) :=
        fqnmSpaceTimeField_measurable (dt m) (dx m) (δ m) _ (q₀ m)
      exact (((continuous_abs.measurable.comp (hu_m.sub measurable_const)).mul
          hdt_cont.measurable).add
        ((hkf_cont.measurable.comp hu_m).mul hdx_cont.measurable)).aestronglyMeasurable
    have hGSeq_bound : ∀ m, ∀ᵐ p ∂μ, ‖GSeq m p‖ ≤ bound p := fun m ↦ by
      have hmono_m : Monotone (fqnmStep1D (N := N m)
          (countFlux (transferPos fPos (dt m) (dx m) (δ m))
            (transferNeg fNeg (dt m) (dx m) (δ m)))) :=
        monotone_fqnmStep1D
          (monotone_transferPos hsplit.2.1 (div_nonneg (hdt m).le (hdx m).le) (hδ m))
          (antitone_transferNeg hsplit.2.2 (div_nonneg (hdt m).le (hdx m).le) (hδ m))
          (hcfl m)
      refine Filter.Eventually.of_forall fun p ↦ ?_
      have hu_m_bd : |uSeq m p.1 p.2| ≤ M := by
        dsimp only [uSeq]
        rw [fqnmSpaceTimeField_def]
        exact abs_reconstruct_fqnmTraj1D_le hmono_m (hδ m) (q₀ m) (hM_init m) _ _
      have h1 : |uSeq m p.1 p.2 - k| ≤ M + |k| :=
        (abs_sub _ _).trans (add_le_add hu_m_bd le_rfl)
      have h2 : |TauCeti.PDE.kruzkovFlux f k (uSeq m p.1 p.2)| ≤ 2 * α * (M + |k|) := by
        have hlip_k := TauCeti.PDE.abs_kruzkovFlux_sub_le (L := 2 * α) (fun a b ↦ hf_lip b a)
          k (uSeq m p.1 p.2) k
        rw [TauCeti.PDE.kruzkovFlux_self, sub_zero] at hlip_k
        exact hlip_k.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      rw [Real.norm_eq_abs]
      calc
        |GSeq m p|
          ≤ |(|uSeq m p.1 p.2 - k|) * deriv (fun s ↦ φ (s, p.2)) p.1| +
              |TauCeti.PDE.kruzkovFlux f k (uSeq m p.1 p.2) *
                deriv (fun w ↦ φ (p.1, w)) p.2| := abs_add_le _ _
        _ = |uSeq m p.1 p.2 - k| * |deriv (fun s ↦ φ (s, p.2)) p.1| +
              |TauCeti.PDE.kruzkovFlux f k (uSeq m p.1 p.2)| *
                |deriv (fun w ↦ φ (p.1, w)) p.2| := by rw [abs_mul, abs_abs, abs_mul]
        _ ≤ bound p := add_le_add
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    have hGSeq_lim : ∀ᵐ p ∂μ, Tendsto (fun m ↦ GSeq m p) atTop (𝓝 (G p)) := by
      filter_upwards [hae] with p hp
      have h1 : Tendsto (fun m ↦ |uSeq m p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1)
          atTop (𝓝 (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1)) :=
        ((continuous_abs.tendsto _).comp (hp.sub tendsto_const_nhds)).mul tendsto_const_nhds
      have h2 : Tendsto
          (fun m ↦ TauCeti.PDE.kruzkovFlux f k (uSeq m p.1 p.2) *
            deriv (fun w ↦ φ (p.1, w)) p.2)
          atTop
          (𝓝 (TauCeti.PDE.kruzkovFlux f k (u p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2)) :=
        ((hkf_cont.tendsto _).comp hp).mul tendsto_const_nhds
      exact h1.add h2
    have hint_lim : Tendsto (fun m ↦ ∫ p in D, GSeq m p) atTop (𝓝 (∫ p in D, G p)) :=
      tendsto_integral_of_dominated_convergence bound hGSeq_meas hbound_int hGSeq_bound hGSeq_lim
    -- Error sequence `E m → 0`
    let E : ℕ → ℝ := fun m ↦
      ((5 + 4 * (α * lam)) * C0 * (T + 3) * (2 * R + 4) / lam) * (δ m / dx m) +
      (2 * α * V * C1 * (T + 3)) * dx m +
      ((T + 3) * (2 * R + 4) * ((M + |k|) * (1 + 2 * α)) * (2 * L2)) * (dt m + dx m)
    have hdt_lim : Tendsto dt atTop (𝓝 0) := by
      have h := hdx_lim.const_mul lam
      simp only [mul_zero] at h
      exact h.congr fun m ↦ (hdt_eq m).symm
    have hE_lim : Tendsto (fun m ↦ -E m) atTop (𝓝 0) := by
      have h1 : Tendsto E atTop (𝓝 0) := by
        have ht1 := hδ_dx_lim.const_mul
          ((5 + 4 * (α * lam)) * C0 * (T + 3) * (2 * R + 4) / lam)
        have ht2 := hdx_lim.const_mul (2 * α * V * C1 * (T + 3))
        have ht3 := (hdt_lim.add hdx_lim).const_mul
          ((T + 3) * (2 * R + 4) * ((M + |k|) * (1 + 2 * α)) * (2 * L2))
        simpa only [mul_zero, add_zero] using (ht1.add ht2).add ht3
      simpa only [neg_zero] using h1.neg
    -- Eventually `dx m ≤ 1`, `dt m ≤ 1`, and `2 * (R + 1) + 2 * dx m ≤ N m * dx m`
    have hev_dx : ∀ᶠ m in atTop, dx m ≤ 1 :=
      (tendsto_order.mp hdx_lim).2 1 (by norm_num) |>.mono fun _ h ↦ h.le
    have hev_dt : ∀ᶠ m in atTop, dt m ≤ 1 :=
      (tendsto_order.mp hdt_lim).2 1 (by norm_num) |>.mono fun _ h ↦ h.le
    have hev_per : ∀ᶠ m in atTop, 2 * (R + 1) + 2 ≤ (N m : ℝ) * dx m :=
      (tendsto_atTop.mp hper_lim) (2 * (R + 1) + 2)
    have hev_lb : ∀ᶠ m in atTop, -E m ≤ ∫ p in D, GSeq m p := by
      filter_upwards [hev_dx, hev_dt, hev_per] with m hdx1 hdt1 hper1
      exact discrete_entropy_integral_lower_bound hsplit hα hlipPos hlipNeg
        (hdx m) (hdt m) (hδ m) hlam (hdt_eq m) hdx1 hdt1 (hcfl m) (q₀ m)
        hM0 hV0 (hM_init m) (hV_init m) k hφ htMin hT hR hC0 hC1 hL2
        hbox hφ_bd hφ_d1 hφ_lip_t hφ_lip_x (by linarith)
    have hsum_lim : Tendsto (fun m ↦ (∫ p in D, GSeq m p) + E m) atTop (𝓝 (∫ p in D, G p)) := by
      have h := hint_lim.sub hE_lim
      simp only [sub_zero] at h
      exact h.congr fun m ↦ sub_neg_eq_add _ _
    exact ge_of_tendsto hsum_lim (hev_lb.mono fun m hm ↦ by linarith)

end MainTheorem

end Papers.arxiv_2604_06947

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_09958.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Continuous Quotient of Complex Multivariable Functions

This module formalizes Section 4 (Theorem 4 and Corollary 1) and Appendix E (Claim 1, the 2D
path-independence remark, and the arbitrary-dimension proof of Theorem 4) of Albert Chern and
Sadashige Ishida, *l'Hôpital rules for complex-valued functions in higher dimensions*
(`arXiv:2602.09958v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_09958.claim_factor_clm`, `Papers.arxiv_2602_09958.claim_P_and_Q_matrix`:
  Hadamard-type integral factorization in operator and `2 × 2` matrix form.
- `Papers.arxiv_2602_09958.hasFDerivAt_mul_of_continuousAt_of_eq_zero`,
  `Papers.arxiv_2602_09958.complex_quotient_nD_fderiv_eq`,
  `Papers.arxiv_2602_09958.complex_quotient_nD_unique`: product rule at a zero with a merely
  continuous factor and uniqueness of the continuous quotient.
- `Papers.arxiv_2602_09958.complex_quotient_nD_iff`,
  `Papers.arxiv_2602_09958.complex_quotient_nD_euclidean_iff`: continuous non-vanishing
  quotient characterization of complex linearly related `C¹` functions with common simple zeros.
- `Papers.arxiv_2602_09958.inv_mul_ofComplexMatrix_derivRatioMatrix_eq`,
  `Papers.arxiv_2602_09958.derivRatio_path_independent_of_complexLinearlyRelated`,
  `Papers.arxiv_2602_09958.tendsto_div_comp_of_complexLinearlyRelated`: direction-independence
  of the scaled-rotation derivative ratio and curve limits.
- `Papers.arxiv_2602_09958.complexLinearlyRelated_equivalence_c1`,
  `Papers.arxiv_2602_09958.complexLinearlyRelated_equivalence_smooth`: complex linearity is an
  equivalence relation on functions sharing common simple zeros.

## Source correspondence

- Appendix E, Claim 1 (lines 691–699, 741–750, `cl:P and Q`, `eq:P and Q`):
  `claim_factor_clm`, `claim_P_and_Q_matrix`.
- Appendix E, 2D path-independence remark (lines 598–610):
  `inv_mul_ofComplexMatrix_derivRatioMatrix_eq`,
  `derivRatio_path_independent_of_complexLinearlyRelated`,
  `tendsto_div_comp_of_complexLinearlyRelated`.
- Section 4, Theorem 4 (lines 289–296, `thm:ComplexQuotientnD`) and Appendix E (lines 650–770):
  `hasFDerivAt_mul_of_continuousAt_of_eq_zero`, `complex_quotient_nD_fderiv_eq`,
  `complex_quotient_nD_iff`, `complex_quotient_nD_euclidean_iff`.
- Section 4, Corollary 1 (lines 299–301, `cor:ComplexLinearEquivalenceRelation`):
  `complexLinearlyRelated_equivalence_c1`, `complexLinearlyRelated_equivalence_smooth`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2602_09958

/-! ### Hadamard-type factorization in local coordinates -/

/-- Hadamard-type integral factorization in operator form: a `C¹` function `h : ℂ × G → ℂ` on an
open set `U` star-shaped in the first coordinate that vanishes on `{p ∈ U | p.1 = 0}` factors as
`h p = P p p.1` for a continuous operator-valued map `P : ℂ × G → (ℂ →L[ℝ] ℂ)` agreeing on
`{p.1 = 0}` with the first-coordinate partial derivative of `h`. -/
theorem claim_factor_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set (ℂ × G)} (hU : IsOpen U)
    (hstar : ∀ p ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t • p.1, p.2) ∈ U)
    {h : ℂ × G → ℂ} (hh : ContDiffOn ℝ 1 h U)
    (hh0 : ∀ p ∈ U, p.1 = 0 → h p = 0) :
    ∃ P : ℂ × G → (ℂ →L[ℝ] ℂ),
      ContinuousOn P U ∧
      (∀ p ∈ U, h p = P p p.1) ∧
      (∀ p ∈ U, p.1 = 0 → P p = (fderiv ℝ h p).comp (ContinuousLinearMap.inl ℝ ℂ G)) := by
  let inl : ℂ →L[ℝ] ℂ × G := ContinuousLinearMap.inl ℝ ℂ G
  let F : (ℂ × G) → ℝ → (ℂ →L[ℝ] ℂ) := fun p t ↦ (fderiv ℝ h (t • p.1, p.2)).comp inl
  let P : ℂ × G → (ℂ →L[ℝ] ℂ) := fun p ↦ ∫ t in (0 : ℝ)..1, F p t
  have hF_cont : ContinuousOn F.uncurry (U ×ˢ [[(0 : ℝ), 1]]) := by
    have hcomp_cont : Continuous fun L : ℂ × G →L[ℝ] ℂ ↦ L.comp inl :=
      ((ContinuousLinearMap.compL ℝ ℂ (ℂ × G) ℂ).flip inl).continuous
    have hmap_cont : Continuous (fun q : (ℂ × G) × ℝ ↦ (q.2 • q.1.1, q.1.2)) :=
      (continuous_snd.smul (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)
    have hmaps : MapsTo (fun q : (ℂ × G) × ℝ ↦ (q.2 • q.1.1, q.1.2)) (U ×ˢ [[(0 : ℝ), 1]]) U := by
      rintro ⟨p, t⟩ ⟨hp, ht⟩
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hstar p hp t ht
    exact hcomp_cont.comp_continuousOn
      ((hh.continuousOn_fderiv_of_isOpen hU le_rfl).comp hmap_cont.continuousOn hmaps)
  refine ⟨P, contDiffOn_zero.mp ((contDiffOn_zero.mpr hF_cont).parametric_intervalIntegral hU),
    ?_, ?_⟩
  · intro p hp
    have hF_p_cont : ContinuousOn (F p) [[(0 : ℝ), 1]] :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hp, ht⟩
    have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun s : ℝ ↦ h (s • p.1, p.2)) (F p t p.1) t := by
      intro t ht
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have hh_diff : HasFDerivAt h (fderiv ℝ h (t • p.1, p.2)) (t • p.1, p.2) :=
        ((hh.contDiffAt (hU.mem_nhds (hstar p hp t ht))).differentiableAt one_ne_zero).hasFDerivAt
      have hγ : HasDerivAt (fun s : ℝ ↦ (s • p.1, p.2)) (inl p.1) t :=
        (by simpa using (hasDerivAt_id t).smul_const p.1 : HasDerivAt _ p.1 t).prodMk
          (hasDerivAt_const t p.2)
      exact hh_diff.comp_hasDerivAt t hγ
    have hFy_cont : ContinuousOn (fun t ↦ F p t p.1) [[(0 : ℝ), 1]] :=
      (ContinuousLinearMap.apply ℝ ℂ p.1).continuous.comp_continuousOn hF_p_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hFy_cont.intervalIntegrable
    have hzero0 : h ((0 : ℝ) • p.1, p.2) = 0 :=
      hh0 _ (hstar p hp 0 ⟨le_rfl, zero_le_one⟩) (by simp)
    change h p = (∫ t in (0 : ℝ)..1, F p t) p.1
    rw [ContinuousLinearMap.intervalIntegral_apply hF_p_cont.intervalIntegrable p.1, hftc,
      one_smul, hzero0, sub_zero]
  · intro p _ hp0
    have hconst : ∀ t : ℝ, F p t = (fderiv ℝ h p).comp inl := fun t ↦ by
      have hpt : (t • p.1, p.2) = p := by ext <;> simp [hp0]
      change (fderiv ℝ h (t • p.1, p.2)).comp inl = (fderiv ℝ h p).comp inl
      rw [hpt]
    simp only [P, hconst, intervalIntegral.integral_const, sub_zero, one_smul, inl]

/-- If a `C¹` function `h : ℂ × G → ℂ` on an open set `U` vanishes on `{p ∈ U | p.1 = 0}` and has
complex simple zeros on `U`, then at every `p ∈ U` with `p.1 = 0`, its partial derivative in the
first coordinate is a bijective real-linear endomorphism of `ℂ`. -/
theorem bijective_fderiv_comp_inl_of_vanish_fst {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set (ℂ × G)} (hU : IsOpen U) {h : ℂ × G → ℂ}
    (hh : ContDiffOn ℝ 1 h U) (hh0 : ∀ q ∈ U, q.1 = 0 → h q = 0)
    (hhs : HasComplexSimpleZeros h U) {p : ℂ × G} (hp : p ∈ U) (hp0 : p.1 = 0) :
    Function.Bijective ((fderiv ℝ h p).comp (ContinuousLinearMap.inl ℝ ℂ G)) := by
  have hp_eq : ContinuousLinearMap.inr ℝ ℂ G p.2 = p := by ext <;> simp [hp0]
  have hinr_zero : (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℂ G) = 0 := by
    let ψ : G →L[ℝ] ℂ × G := ContinuousLinearMap.inr ℝ ℂ G
    have hψ_mem : ∀ᶠ z in 𝓝 p.2, ψ z ∈ U :=
      ψ.continuous.continuousAt.preimage_mem_nhds
        (by rw [show ψ p.2 = p from hp_eq]; exact hU.mem_nhds hp)
    have hψ_ev : (h ∘ ψ) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hψ_mem] with z hz using hh0 (ψ z) hz rfl
    have hh_deriv : HasFDerivAt h (fderiv ℝ h p) (ψ p.2) := by
      rw [show ψ p.2 = p from hp_eq]
      exact ((hh.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hh_deriv.comp p.2 ψ.hasFDerivAt).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) p.2).congr_of_eventuallyEq hψ_ev)
  have hsurj : Function.Surjective ((fderiv ℝ h p).comp (ContinuousLinearMap.inl ℝ ℂ G)) := by
    intro w
    obtain ⟨⟨y, z⟩, hyz⟩ := hasComplexSimpleZeros_iff.mp hhs p hp (hh0 p hp hp0) w
    refine ⟨y, ?_⟩
    have hsplit : (y, z) = ContinuousLinearMap.inl ℝ ℂ G y + ContinuousLinearMap.inr ℝ ℂ G z := by
      ext <;> simp
    have hrz : fderiv ℝ h p (ContinuousLinearMap.inr ℝ ℂ G z) = 0 := by
      simpa using DFunLike.congr_fun hinr_zero z
    rw [hsplit, map_add, hrz, add_zero] at hyz
    exact hyz
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Matrix form of the Hadamard-type factorization: for `C¹` functions `f, g : ℂ × G → ℂ` on an
open set `U` star-shaped in the first coordinate that have complex simple zeros and vanish on
`{p ∈ U | p.1 = 0}`, there exist continuous `2 × 2` real-matrix-valued maps `P, Q` on `U`
factoring `f p = ofComplexMatrix (P p) p.1` and `g p = ofComplexMatrix (Q p) p.1` whose values on
`{p.1 = 0}` are the invertible first-coordinate Jacobian matrices of `f` and `g`. -/
theorem claim_P_and_Q_matrix {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set (ℂ × G)} (hU : IsOpen U)
    (hstar : ∀ p ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t • p.1, p.2) ∈ U)
    {f g : ℂ × G → ℂ} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    (hf0 : ∀ p ∈ U, p.1 = 0 → f p = 0) (hg0 : ∀ p ∈ U, p.1 = 0 → g p = 0)
    (hfs : HasComplexSimpleZeros f U) (hgs : HasComplexSimpleZeros g U) :
    ∃ P Q : ℂ × G → Matrix (Fin 2) (Fin 2) ℝ,
      ContinuousOn P U ∧
      ContinuousOn Q U ∧
      (∀ p ∈ U, f p = ofComplexMatrix (P p) p.1) ∧
      (∀ p ∈ U, g p = ofComplexMatrix (Q p) p.1) ∧
      (∀ p ∈ U, p.1 = 0 →
        P p = toComplexMatrix ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ ℂ G)) ∧
          IsUnit (P p)) ∧
      (∀ p ∈ U, p.1 = 0 →
        Q p = toComplexMatrix ((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ ℂ G)) ∧
          IsUnit (Q p)) := by
  have hsingle : ∀ {h : ℂ × G → ℂ}, ContDiffOn ℝ 1 h U → (∀ p ∈ U, p.1 = 0 → h p = 0) →
      HasComplexSimpleZeros h U →
      ∃ M : ℂ × G → Matrix (Fin 2) (Fin 2) ℝ, ContinuousOn M U ∧
        (∀ p ∈ U, h p = ofComplexMatrix (M p) p.1) ∧
        (∀ p ∈ U, p.1 = 0 →
          M p = toComplexMatrix ((fderiv ℝ h p).comp (ContinuousLinearMap.inl ℝ ℂ G)) ∧
            IsUnit (M p)) := by
    intro h hh hh0 hhs
    obtain ⟨M₀, hM₀_cont, hM₀_fac, hM₀_zero⟩ := claim_factor_clm hU hstar hh hh0
    refine ⟨fun p ↦ toComplexMatrix (M₀ p), continuous_toComplexMatrix.comp_continuousOn hM₀_cont,
      fun p hp ↦ by rw [ofComplexMatrix_toComplexMatrix]; exact hM₀_fac p hp, fun p hp hp0 ↦ ?_⟩
    have hMe : toComplexMatrix (M₀ p) =
        toComplexMatrix ((fderiv ℝ h p).comp (ContinuousLinearMap.inl ℝ ℂ G)) := by
      rw [hM₀_zero p hp hp0]
    refine ⟨hMe, ?_⟩
    dsimp only
    rw [hMe, isUnit_toComplexMatrix_iff_bijective]
    exact bijective_fderiv_comp_inl_of_vanish_fst hU hh hh0 hhs hp hp0
  obtain ⟨P, hP_cont, hP_fac, hP_zero⟩ := hsingle hf hf0 hfs
  obtain ⟨Q, hQ_cont, hQ_fac, hQ_zero⟩ := hsingle hg hg0 hgs
  exact ⟨P, Q, hP_cont, hQ_cont, hP_fac, hQ_fac, hP_zero, hQ_zero⟩

/-! ### Product rule at a zero with a continuous factor -/

/-- Product rule at a zero with a merely continuous factor: if `g` is differentiable at `a` with
`g a = 0` and `φ` is continuous at `a`, then `x ↦ g x * φ x` is differentiable at `a` with
derivative `φ a • g'`. -/
theorem hasFDerivAt_mul_of_continuousAt_of_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g φ : E → ℂ} {g' : E →L[ℝ] ℂ} {a : E}
    (hg : HasFDerivAt g g' a) (hga : g a = 0) (hφ : ContinuousAt φ a) :
    HasFDerivAt (fun x ↦ g x * φ x) (φ a • g') a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hadd : Tendsto (fun h : E ↦ a + h) (𝓝 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (tendsto_id (x := 𝓝 (0 : E)))
  have h1 : (fun h : E ↦ φ (a + h) - φ a) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using (hφ.tendsto.comp hadd).sub_const (φ a)
  have h2 : (fun h : E ↦ g (a + h)) =O[𝓝 0] (fun h : E ↦ ‖h‖) := by
    have hcomp := hg.isBigO_sub.comp_tendsto hadd
    simp only [Function.comp_def, hga, sub_zero, add_sub_cancel_left] at hcomp
    exact hcomp.norm_right
  have hterm1 : (fun h : E ↦ (φ (a + h) - φ a) * g (a + h)) =o[𝓝 0] (fun h : E ↦ h) := by
    have hmul := h1.mul_isBigO h2
    simp only [one_mul] at hmul
    exact hmul.of_norm_right
  have hterm2 : (fun h : E ↦ φ a * (g (a + h) - g a - g' h)) =o[𝓝 0] (fun h : E ↦ h) :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).const_mul_left (φ a)
  refine (hterm1.add hterm2).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  simp only [hga, zero_mul, sub_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- If `f = g * φ` on an open set `Ω` with `g ∈ C¹(Ω; ℂ)` and `φ` continuous on `Ω`, then at every
zero `a ∈ Ω` of `g`, `fderiv ℝ f a = φ a • fderiv ℝ g a`. -/
theorem complex_quotient_nD_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f g φ : E → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hφ : ContinuousOn φ Ω)
    (hfg : ∀ x ∈ Ω, f x = g x * φ x) {a : E} (ha : a ∈ Ω) (hga : g a = 0) :
    fderiv ℝ f a = φ a • fderiv ℝ g a := by
  have hg_diff : HasFDerivAt g (fderiv ℝ g a) a :=
    ((hg.contDiffAt (hΩ.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
  have hmul : HasFDerivAt (fun x ↦ g x * φ x) (φ a • fderiv ℝ g a) a :=
    hasFDerivAt_mul_of_continuousAt_of_eq_zero hg_diff hga (hφ.continuousAt (hΩ.mem_nhds ha))
  have heq : f =ᶠ[𝓝 a] fun x ↦ g x * φ x := by
    filter_upwards [hΩ.mem_nhds ha] with x hx using hfg x hx
  exact (hmul.congr_of_eventuallyEq heq).fderiv

/-- Uniqueness of the continuous quotient: on an open set `Ω`, if `g ∈ C¹(Ω; ℂ)` has complex
simple zeros and `f = g * φ₁ = g * φ₂` for continuous `φ₁, φ₂`, then `φ₁ = φ₂` on `Ω`. -/
theorem complex_quotient_nD_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f g φ₁ φ₂ : E → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hφ₁ : ContinuousOn φ₁ Ω) (hφ₂ : ContinuousOn φ₂ Ω)
    (hfg₁ : ∀ x ∈ Ω, f x = g x * φ₁ x) (hfg₂ : ∀ x ∈ Ω, f x = g x * φ₂ x)
    {a : E} (ha : a ∈ Ω) :
    φ₁ a = φ₂ a := by
  by_cases hga : g a = 0
  · have h1 := complex_quotient_nD_fderiv_eq hΩ hg hφ₁ hfg₁ ha hga
    have h2 := complex_quotient_nD_fderiv_eq hΩ hg hφ₂ hfg₂ ha hga
    obtain ⟨v, hv⟩ := hasComplexSimpleZeros_iff.mp hgs a ha hga (1 : ℂ)
    simpa [hv] using DFunLike.congr_fun (h1.symm.trans h2) v
  · exact mul_left_cancel₀ hga ((hfg₁ a ha).symm.trans (hfg₂ a ha))

/-! ### Continuous quotient characterization -/

/-- Core continuity step: given continuous operator-valued maps `P, Q : ℂ × G → (ℂ →L[ℝ] ℂ)` near
`0` with `Q 0` bijective, a function `ψ : ℂ × G → ℂ` equal to `P p p.1 / Q p p.1` away from
`{p.1 = 0}` and satisfying `P p = ψ p • Q p` on `{p.1 = 0}` is continuous at `0`. -/
private theorem continuousAt_quotient_of_factor_clm {G : Type*} [NormedAddCommGroup G]
    {U : Set (ℂ × G)} (hU : IsOpen U) (h0U : (0 : ℂ × G) ∈ U)
    {P Q : ℂ × G → (ℂ →L[ℝ] ℂ)}
    (hP : ContinuousAt P 0) (hQ : ContinuousAt Q 0) (hQ0 : Function.Bijective (Q 0))
    {ψ : ℂ × G → ℂ}
    (hψ_off : ∀ p ∈ U, p.1 ≠ 0 → Q p p.1 ≠ 0 → ψ p = P p p.1 / Q p p.1)
    (hψ_on : ∀ p ∈ U, p.1 = 0 → P p = ψ p • Q p) :
    ContinuousAt ψ 0 := by
  let eQ : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (Q 0).toLinearMap hQ0).toContinuousLinearEquiv
  let v₀ : ℂ := eQ.symm 1
  have hQ0_v₀ : Q 0 v₀ = 1 := eQ.apply_symm_apply 1
  let M : ℝ := ‖eQ.symm.toContinuousLinearMap‖ + 1
  have hM_pos : 0 < M := by positivity
  let c : ℝ := 1 / (2 * M)
  have hc_pos : 0 < c := by positivity
  have hQ0_lower : ∀ y : ℂ, 2 * c * ‖y‖ ≤ ‖Q 0 y‖ := by
    intro y
    have hy1 : ‖y‖ ≤ ‖eQ.symm.toContinuousLinearMap‖ * ‖Q 0 y‖ := by
      have hle := eQ.symm.toContinuousLinearMap.le_opNorm (Q 0 y)
      rwa [show eQ.symm.toContinuousLinearMap (Q 0 y) = y from eQ.symm_apply_apply y] at hle
    have hy2 : ‖y‖ ≤ M * ‖Q 0 y‖ :=
      hy1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h2c : 2 * c * M = 1 := by simp only [c]; field_simp
    calc 2 * c * ‖y‖ ≤ 2 * c * (M * ‖Q 0 y‖) := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = (2 * c * M) * ‖Q 0 y‖ := by ring
      _ = ‖Q 0 y‖ := by rw [h2c, one_mul]
  have hQ_near : ∀ᶠ p in 𝓝 (0 : ℂ × G), ‖Q p - Q 0‖ ≤ c := by
    filter_upwards [hQ.tendsto.eventually (Metric.ball_mem_nhds (Q 0) hc_pos)] with p hp
    rw [dist_eq_norm] at hp
    exact hp.le
  let D : ℂ × G → (ℂ →L[ℝ] ℂ) := fun p ↦ P p - ψ 0 • Q p
  have hD0 : D 0 = 0 := by simp only [D, hψ_on 0 h0U rfl, sub_self]
  let q : ℂ × G → ℂ := fun p ↦ P p v₀ / Q p v₀
  have hQv₀_cont : ContinuousAt (fun p ↦ Q p v₀) 0 :=
    (ContinuousLinearMap.apply ℝ ℂ v₀).continuous.continuousAt.comp hQ
  have hq_cont : ContinuousAt q 0 :=
    ((ContinuousLinearMap.apply ℝ ℂ v₀).continuous.continuousAt.comp hP).div
      hQv₀_cont (by simp [hQ0_v₀])
  have hq0 : q 0 = ψ 0 := by simp [q, hψ_on 0 h0U rfl, hQ0_v₀]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hD_small : ∀ᶠ p in 𝓝 (0 : ℂ × G), ‖D p‖ < c * ε := by
    filter_upwards [(hP.sub (hQ.const_smul (ψ 0))).tendsto.eventually
      (Metric.ball_mem_nhds (D 0) (mul_pos hc_pos hε))] with p hp
    simpa [D, hD0, dist_eq_norm] using hp
  have hq_small : ∀ᶠ p in 𝓝 (0 : ℂ × G), dist (q p) (ψ 0) < ε := by
    filter_upwards [hq_cont.tendsto.eventually (Metric.ball_mem_nhds (q 0) hε)] with p hp
    simpa [hq0] using hp
  filter_upwards [hU.mem_nhds h0U, hQ_near, hD_small,
    hQv₀_cont.eventually_ne (show Q 0 v₀ ≠ 0 by simp [hQ0_v₀]), hq_small]
    with p hpU hpQ hpD hpQv₀ hpq
  by_cases hp1 : p.1 = 0
  · have hPv : P p v₀ = ψ p * Q p v₀ := by
      simpa using DFunLike.congr_fun (hψ_on p hpU hp1) v₀
    have hψq : ψ p = q p := by simp only [q, hPv, mul_div_cancel_right₀ _ hpQv₀]
    rwa [hψq]
  · have hy_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
    have hQ_lower : c * ‖p.1‖ ≤ ‖Q p p.1‖ := by
      have htri : ‖Q 0 p.1‖ ≤ ‖Q p p.1‖ + ‖(Q p - Q 0) p.1‖ := by
        rw [show Q 0 p.1 = Q p p.1 - (Q p - Q 0) p.1 by simp]
        exact norm_sub_le _ _
      have hdiff : ‖(Q p - Q 0) p.1‖ ≤ c * ‖p.1‖ :=
        ((Q p - Q 0).le_opNorm p.1).trans (mul_le_mul_of_nonneg_right hpQ (norm_nonneg _))
      linarith [hQ0_lower p.1]
    have hQne : Q p p.1 ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hQ_lower
      linarith [mul_pos hc_pos hy_pos]
    have hsub_eq : ψ p - ψ 0 = D p p.1 / Q p p.1 := by
      rw [hψ_off p hpU hp1 hQne]
      field_simp [hQne]
      simp only [D, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hsub_eq, norm_div]
    calc ‖D p p.1‖ / ‖Q p p.1‖
        ≤ (‖D p‖ * ‖p.1‖) / (c * ‖p.1‖) :=
          div_le_div₀ (by positivity) ((D p).le_opNorm p.1) (mul_pos hc_pos hy_pos) hQ_lower
      _ = ‖D p‖ / c := mul_div_mul_right (‖D p‖) c hy_pos.ne'
      _ < (c * ε) / c := div_lt_div_of_pos_right hpD hc_pos
      _ = ε := mul_div_cancel_left₀ ε hc_pos.ne'

/-- Continuous quotient of complex functions in arbitrary dimension: for `f, g ∈ C¹(Ω; ℂ)` with
complex simple zeros and a common zero set on an open subset `Ω` of a real Banach space `E`, there
exists a continuous non-vanishing function `φ : E → ℂ` on `Ω` with `f = g * φ` on `Ω` if and only
if `f` and `g` are complex linearly related on `Ω`. -/
theorem complex_quotient_nD_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) :
    (∃ φ : E → ℂ, ContinuousOn φ Ω ∧ (∀ x ∈ Ω, φ x ≠ 0) ∧ ∀ x ∈ Ω, f x = g x * φ x) ↔
      ComplexLinearlyRelated Ω f g := by
  constructor
  · rintro ⟨φ, hφ_cont, -, hfg⟩
    rw [complexLinearlyRelated_iff_exists_mul hΩ hf hg hfs hgs hzero]
    exact fun a ha hfa ↦ ⟨φ a, complex_quotient_nD_fderiv_eq hΩ hg hφ_cont hfg ha
      (((zeroSet_eq_iff.mp hzero) a ha).mp hfa)⟩
  · intro hclr
    classical
    have hmul := (complexLinearlyRelated_iff_exists_mul hΩ hf hg hfs hgs hzero).mp hclr
    let lam : E → ℂ := fun x ↦
      if h : ∃ c : ℂ, fderiv ℝ f x = c • fderiv ℝ g x then h.choose else 0
    have hlam_eq : ∀ a ∈ Ω, g a = 0 → fderiv ℝ f a = lam a • fderiv ℝ g a := by
      intro a ha hga
      have hex : ∃ c : ℂ, fderiv ℝ f a = c • fderiv ℝ g a :=
        hmul a ha (((zeroSet_eq_iff.mp hzero) a ha).mpr hga)
      change fderiv ℝ f a =
        (if h : ∃ c : ℂ, fderiv ℝ f a = c • fderiv ℝ g a then h.choose else 0) • fderiv ℝ g a
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec
    let φ : E → ℂ := fun x ↦ if g x = 0 then lam x else f x / g x
    have hφ_ne : ∀ x ∈ Ω, φ x ≠ 0 := by
      intro x hx
      by_cases hgx : g x = 0
      · simp only [φ, ite_eq_left_iff.mpr fun h ↦ absurd hgx h]
        exact complex_multiplier_ne_zero hfs hx (((zeroSet_eq_iff.mp hzero) x hx).mpr hgx)
          (hlam_eq x hx hgx)
      · have hfx : f x ≠ 0 := fun h0 ↦ hgx (((zeroSet_eq_iff.mp hzero) x hx).mp h0)
        simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hgx]
        exact div_ne_zero hfx hgx
    have hφ_fac : ∀ x ∈ Ω, f x = g x * φ x := by
      intro x hx
      by_cases hgx : g x = 0
      · simp [((zeroSet_eq_iff.mp hzero) x hx).mpr hgx, hgx]
      · simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hgx]
        exact (mul_div_cancel₀ (f x) hgx).symm
    have hφ_cont : ContinuousOn φ Ω := by
      intro a ha
      apply ContinuousAt.continuousWithinAt
      by_cases hga : g a = 0
      · have hgs_strict : HasStrictFDerivAt g (fderiv ℝ g a) a :=
          (hg.contDiffAt (hΩ.mem_nhds ha)).hasStrictFDerivAt_fderiv one_ne_zero
        have hrange : (fderiv ℝ g a).range = ⊤ := hgs.range_fderiv_eq_top ha hga
        have hker : (fderiv ℝ g a).ker.ClosedComplemented :=
          closedComplemented_ker_of_surjective_finDim (hasComplexSimpleZeros_iff.mp hgs a ha hga)
        let Φ := hgs_strict.implicitToOpenPartialHomeomorphOfComplemented g (fderiv ℝ g a)
          hrange hker
        have hΦa : Φ a = (0 : ℂ × (fderiv ℝ g a).ker) := by
          rw [← Prod.mk_zero_zero, ← hga]
          exact hgs_strict.implicitToOpenPartialHomeomorphOfComplemented_self hrange hker
        have hΦsymm0 : Φ.symm 0 = a := by
          rw [← Prod.mk_zero_zero, ← hga]
          exact hgs_strict.implicitToOpenPartialHomeomorphOfComplemented_symm_self hrange hker
        have h0_target : (0 : ℂ × (fderiv ℝ g a).ker) ∈ Φ.target := by
          rw [← Prod.mk_zero_zero, ← hga]
          exact hgs_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_target hrange hker
        have ha_source : a ∈ Φ.source :=
          hgs_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker
        have hV_open : IsOpen
            (Φ.target ∩ Φ.symm ⁻¹' (Ω ∩ hgs_strict.implicitCoordSource hrange hker)) :=
          Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target
            (hΩ.inter (hgs_strict.isOpen_implicitCoordSource hrange hker))
        have h0_mem_V : (0 : ℂ × (fderiv ℝ g a).ker) ∈
            Φ.target ∩ Φ.symm ⁻¹' (Ω ∩ hgs_strict.implicitCoordSource hrange hker) := by
          refine ⟨h0_target, ?_⟩
          rw [Set.mem_preimage, hΦsymm0]
          exact ⟨ha, hgs_strict.mem_implicitCoordSource hrange hker⟩
        obtain ⟨r, hr, hB_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0_mem_V
        let B : Set (ℂ × (fderiv ℝ g a).ker) := Metric.ball 0 r
        have hB_open : IsOpen B := Metric.isOpen_ball
        have h0B : (0 : ℂ × (fderiv ℝ g a).ker) ∈ B := Metric.mem_ball_self hr
        have hB_star : ∀ p ∈ B, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t • p.1, p.2) ∈ B := by
          intro p hp t ht
          rw [Metric.mem_ball, dist_zero_right] at hp ⊢
          have ht1 : ‖t • p.1‖ ≤ ‖p.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          calc ‖(t • p.1, p.2)‖ = max ‖t • p.1‖ ‖p.2‖ := Prod.norm_def _
            _ ≤ max ‖p.1‖ ‖p.2‖ := max_le_max_right _ ht1
            _ = ‖p‖ := (Prod.norm_def p).symm
            _ < r := hp
        have hΦsymm_C1 : ContDiffOn ℝ 1 Φ.symm B := fun p hp ↦
          let ⟨hp_t, hp_Ω, hp_coord⟩ := hB_sub hp
          (hgs_strict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem
            hrange hker hp_t hp_coord (hg.contDiffAt (hΩ.mem_nhds hp_Ω))).contDiffWithinAt
        let ft : ℂ × (fderiv ℝ g a).ker → ℂ := f ∘ Φ.symm
        let gt : ℂ × (fderiv ℝ g a).ker → ℂ := g ∘ Φ.symm
        have hgt_eq : ∀ p ∈ B, gt p = p.1 := fun p hp ↦ by
          change g (Φ.symm p) = p.1
          rw [← hgs_strict.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker
            (Φ.symm p), Φ.right_inv (hB_sub hp).1]
        have hgt0 : ∀ p ∈ B, p.1 = 0 → gt p = 0 := fun p hp hp1 ↦ (hgt_eq p hp).trans hp1
        have hft0 : ∀ p ∈ B, p.1 = 0 → ft p = 0 := fun p hp hp1 ↦
          ((zeroSet_eq_iff.mp hzero) (Φ.symm p) (hB_sub hp).2.1).mpr (hgt0 p hp hp1)
        obtain ⟨P, hP_cont, hP_fac, hP_zero⟩ :=
          claim_factor_clm hB_open hB_star (hf.comp hΦsymm_C1 fun p hp ↦ (hB_sub hp).2.1) hft0
        obtain ⟨Q, hQ_cont, hQ_fac, hQ_zero⟩ :=
          claim_factor_clm hB_open hB_star (hg.comp hΦsymm_C1 fun p hp ↦ (hB_sub hp).2.1) hgt0
        have hQ0_bij : Function.Bijective (Q 0) := by
          have hgt_ev : gt =ᶠ[𝓝 (0 : ℂ × (fderiv ℝ g a).ker)] Prod.fst := by
            filter_upwards [hB_open.mem_nhds h0B] with p hp using hgt_eq p hp
          have hQ0_id : Q 0 = ContinuousLinearMap.id ℝ ℂ := by
            rw [hQ_zero 0 h0B rfl,
              ((ContinuousLinearMap.fst ℝ ℂ (fderiv ℝ g a).ker).hasFDerivAt.congr_of_eventuallyEq
                hgt_ev).fderiv]
            ext z; rfl
          rw [hQ0_id]
          exact Function.bijective_id
        have hψ_cont : ContinuousAt (φ ∘ Φ.symm) 0 := by
          refine continuousAt_quotient_of_factor_clm hB_open h0B
            (hP_cont.continuousAt (hB_open.mem_nhds h0B))
            (hQ_cont.continuousAt (hB_open.mem_nhds h0B)) hQ0_bij ?_ ?_
          · intro p hp _ hQne
            have hgp : g (Φ.symm p) ≠ 0 := by rwa [← hQ_fac p hp] at hQne
            change φ (Φ.symm p) = P p p.1 / Q p p.1
            simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hgp]
            rw [← hP_fac p hp, ← hQ_fac p hp]
            rfl
          · intro p hp hp1
            have hgp : g (Φ.symm p) = 0 := hgt0 p hp hp1
            have hp_Ω : Φ.symm p ∈ Ω := (hB_sub hp).2.1
            have hφp : (φ ∘ Φ.symm) p = lam (Φ.symm p) := by
              change φ (Φ.symm p) = lam (Φ.symm p)
              simp only [φ, ite_eq_left_iff.mpr fun h ↦ absurd hgp h]
            rw [hφp, hP_zero p hp hp1, hQ_zero p hp hp1]
            have hΦs_diff : DifferentiableAt ℝ Φ.symm p :=
              (hΦsymm_C1.contDiffAt (hB_open.mem_nhds hp)).differentiableAt one_ne_zero
            rw [fderiv_comp p ((hf.contDiffAt (hΩ.mem_nhds hp_Ω)).differentiableAt one_ne_zero)
                hΦs_diff,
              fderiv_comp p ((hg.contDiffAt (hΩ.mem_nhds hp_Ω)).differentiableAt one_ne_zero)
                hΦs_diff,
              hlam_eq (Φ.symm p) hp_Ω hgp]
            ext z; simp
        have hφ_ev : φ =ᶠ[𝓝 a] (φ ∘ Φ.symm) ∘ Φ := by
          filter_upwards [Φ.open_source.mem_nhds ha_source] with x hx
          simp only [Function.comp_apply, Φ.left_inv hx]
        exact ((hΦa.symm ▸ hψ_cont).comp (Φ.continuousAt ha_source)).congr hφ_ev.symm
      · have hg_cont : ContinuousAt g a := (hg.contDiffAt (hΩ.mem_nhds ha)).continuousAt
        have hφ_ev : φ =ᶠ[𝓝 a] fun x ↦ f x / g x := by
          filter_upwards [hg_cont.eventually_ne hga] with x hgx
          simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hgx]
        exact (((hf.contDiffAt (hΩ.mem_nhds ha)).continuousAt).div hg_cont hga).congr hφ_ev.symm
    exact ⟨φ, hφ_cont, hφ_ne, hφ_fac⟩

/-- Euclidean specialization of the continuous quotient characterization on
`EuclideanSpace ℝ (Fin n)`. -/
theorem complex_quotient_nD_euclidean_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) :
    (∃ φ : EuclideanSpace ℝ (Fin n) → ℂ,
      ContinuousOn φ Ω ∧ (∀ x ∈ Ω, φ x ≠ 0) ∧ ∀ x ∈ Ω, f x = g x * φ x) ↔
      ComplexLinearlyRelated Ω f g :=
  complex_quotient_nD_iff hΩ hf hg hfs hgs hzero

/-! ### Path-independence of the derivative ratio -/

/-- Explicit direction-independence formula: when `fderiv ℝ f a = c • fderiv ℝ g a` at a simple
zero `a` of `g`, applying `derivRatioMatrix f g a` to any nonzero vector `v : ℂ` and dividing by
`v` yields the constant `c`. -/
theorem inv_mul_ofComplexMatrix_derivRatioMatrix_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f g : E → ℂ} (hgs : HasComplexSimpleZeros g Ω)
    {a : E} (ha : a ∈ Ω) (hga : g a = 0) {c : ℂ}
    (hc : fderiv ℝ f a = c • fderiv ℝ g a) {v : ℂ} (hv : v ≠ 0) :
    v⁻¹ * ofComplexMatrix (derivRatioMatrix f g a) v = c := by
  have hcomp : fderiv ℝ f a = (c • ContinuousLinearMap.id ℝ ℂ).comp (fderiv ℝ g a) := by
    ext x; simpa using DFunLike.congr_fun hc x
  have hratio : derivRatio f g a = c • ContinuousLinearMap.id ℝ ℂ :=
    derivRatio_eq_of_comp (hasComplexSimpleZeros_iff.mp hgs a ha hga) hcomp
  rw [derivRatioMatrix_def, hratio, ofComplexMatrix_toComplexMatrix]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [mul_comm c v, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]

/-- Direction-independence of the derivative ratio for complex linearly related functions: at
every common simple zero `a ∈ Ω`, there is a nonzero complex number `c` with
`fderiv ℝ f a = c • fderiv ℝ g a` such that `v⁻¹ * ofComplexMatrix (derivRatioMatrix f g a) v = c`
for every nonzero `v : ℂ`. -/
theorem derivRatio_path_independent_of_complexLinearlyRelated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfs : HasComplexSimpleZeros f Ω) (hgs : HasComplexSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) (hclr : ComplexLinearlyRelated Ω f g)
    {a : E} (ha : a ∈ Ω) (hfa : f a = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ fderiv ℝ f a = c • fderiv ℝ g a ∧
      ∀ v : ℂ, v ≠ 0 → v⁻¹ * ofComplexMatrix (derivRatioMatrix f g a) v = c := by
  have hga : g a = 0 := ((zeroSet_eq_iff.mp hzero) a ha).mp hfa
  obtain ⟨c, hc⟩ :=
    ((complexLinearlyRelated_iff_exists_mul hΩ hf hg hfs hgs hzero).mp hclr) a ha hfa
  exact ⟨c, complex_multiplier_ne_zero hfs ha hfa hc, hc, fun v hv ↦
    inv_mul_ofComplexMatrix_derivRatioMatrix_eq hgs ha hga hc hv⟩

/-- Curve-limit consequence: at a common zero `a ∈ Ω` where `fderiv ℝ f a = c • fderiv ℝ g a`,
along any differentiable curve `γ : ℝ → E` through `a` transverse to `g` (`fderiv ℝ g a v ≠ 0`),
the quotient `f (γ t) / g (γ t)` converges to `c` independently of the tangent direction `v`. -/
theorem tendsto_div_comp_of_complexLinearlyRelated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    {a : E} (ha : a ∈ Ω) (hfa : f a = 0) (hga : g a = 0)
    {c : ℂ} (hc : fderiv ℝ f a = c • fderiv ℝ g a)
    {γ : ℝ → E} {v : E} (hγ0 : γ 0 = a) (hγ : HasDerivAt γ v 0)
    (hvg : fderiv ℝ g a v ≠ 0) :
    Tendsto (fun t : ℝ ↦ f (γ t) / g (γ t)) (𝓝[≠] 0) (𝓝 c) := by
  have hf_diff : HasFDerivAt f (fderiv ℝ f a) (γ 0) :=
    hγ0.symm ▸ ((hf.contDiffAt (hΩ.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
  have hg_diff : HasFDerivAt g (fderiv ℝ g a) (γ 0) :=
    hγ0.symm ▸ ((hg.contDiffAt (hΩ.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
  have hfg_f : HasDerivAt (f ∘ γ) (c * fderiv ℝ g a v) 0 := by
    simpa [hc] using hf_diff.comp_hasDerivAt 0 hγ
  have hslope_f : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹) * f (γ t)) (𝓝[≠] 0)
      (𝓝 (c * fderiv ℝ g a v)) := by
    simpa [Function.comp_apply, hγ0, hfa, Complex.real_smul] using hfg_f.tendsto_slope_zero
  have hslope_g : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹) * g (γ t)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ g a v)) := by
    simpa [Function.comp_apply, hγ0, hga, Complex.real_smul] using
      (hg_diff.comp_hasDerivAt 0 hγ).tendsto_slope_zero
  have hdiv := hslope_f.div hslope_g hvg
  rw [mul_div_cancel_right₀ c hvg] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_div_mul_left (f (γ t)) (g (γ t)) (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht))

/-! ### Complex linearity as an equivalence relation -/

/-- Complex linearity is an equivalence relation on `C¹(Ω; ℂ)` functions sharing a common simple
zero set `Γ`. -/
theorem complexLinearlyRelated_equivalence_c1 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) (Γ : Set E) :
    Equivalence (fun f g : {f : E → ℂ //
      ContDiffOn ℝ 1 f Ω ∧ HasComplexSimpleZeros f Ω ∧ zeroSet f Ω = Γ} ↦
      ComplexLinearlyRelated Ω f.1 g.1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    rw [← complex_quotient_nD_iff hΩ f.2.1 f.2.1 f.2.2.1 f.2.2.1 rfl]
    exact ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ one_ne_zero, fun _ _ ↦ (mul_one _).symm⟩
  · intro f g hfg
    have hzero : zeroSet f.1 Ω = zeroSet g.1 Ω := f.2.2.2.trans g.2.2.2.symm
    obtain ⟨φ, hφ_cont, hφ_ne, hfac⟩ :=
      (complex_quotient_nD_iff hΩ f.2.1 g.2.1 f.2.2.1 g.2.2.1 hzero).mpr hfg
    rw [← complex_quotient_nD_iff hΩ g.2.1 f.2.1 g.2.2.1 f.2.2.1 hzero.symm]
    exact ⟨fun x ↦ (φ x)⁻¹, hφ_cont.inv₀ hφ_ne, fun x hx ↦ inv_ne_zero (hφ_ne x hx),
      fun x hx ↦ by rw [hfac x hx, mul_assoc, mul_inv_cancel₀ (hφ_ne x hx), mul_one]⟩
  · intro f g h hfg hgh
    have hzero_fg : zeroSet f.1 Ω = zeroSet g.1 Ω := f.2.2.2.trans g.2.2.2.symm
    have hzero_gh : zeroSet g.1 Ω = zeroSet h.1 Ω := g.2.2.2.trans h.2.2.2.symm
    obtain ⟨φ₁, hφ₁_cont, hφ₁_ne, hfac₁⟩ :=
      (complex_quotient_nD_iff hΩ f.2.1 g.2.1 f.2.2.1 g.2.2.1 hzero_fg).mpr hfg
    obtain ⟨φ₂, hφ₂_cont, hφ₂_ne, hfac₂⟩ :=
      (complex_quotient_nD_iff hΩ g.2.1 h.2.1 g.2.2.1 h.2.2.1 hzero_gh).mpr hgh
    rw [← complex_quotient_nD_iff hΩ f.2.1 h.2.1 f.2.2.1 h.2.2.1 (hzero_fg.trans hzero_gh)]
    exact ⟨fun x ↦ φ₂ x * φ₁ x, hφ₂_cont.mul hφ₁_cont,
      fun x hx ↦ mul_ne_zero (hφ₂_ne x hx) (hφ₁_ne x hx),
      fun x hx ↦ by rw [hfac₁ x hx, hfac₂ x hx, mul_assoc]⟩

/-- Complex linearity is an equivalence relation on smooth (`C^∞`) functions sharing a common
simple zero set `Γ`. -/
theorem complexLinearlyRelated_equivalence_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) (Γ : Set E) :
    Equivalence (fun f g : {f : E → ℂ //
      ContDiffOn ℝ ∞ f Ω ∧ HasComplexSimpleZeros f Ω ∧ zeroSet f Ω = Γ} ↦
      ComplexLinearlyRelated Ω f.1 g.1) := by
  let toC1 : {f : E → ℂ // ContDiffOn ℝ ∞ f Ω ∧ HasComplexSimpleZeros f Ω ∧ zeroSet f Ω = Γ} →
      {f : E → ℂ // ContDiffOn ℝ 1 f Ω ∧ HasComplexSimpleZeros f Ω ∧ zeroSet f Ω = Γ} :=
    fun f ↦ ⟨f.1, f.2.1.of_le (by simp), f.2.2.1, f.2.2.2⟩
  have heq := complexLinearlyRelated_equivalence_c1 hΩ Γ
  exact ⟨fun f ↦ heq.refl (toC1 f),
    fun {f g} hfg ↦ heq.symm (x := toC1 f) (y := toC1 g) hfg,
    fun {f g h} hfg hgh ↦ heq.trans (x := toC1 f) (y := toC1 g) (z := toC1 h) hfg hgh⟩

end Papers.arxiv_2602_09958

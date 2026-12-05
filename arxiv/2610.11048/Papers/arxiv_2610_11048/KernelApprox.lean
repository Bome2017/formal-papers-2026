module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Qi Zhang, "Revisiting Positive Exponent
   power weighted Stein-Weiss inequalities in $L^1$", arXiv:2610.11048,
   https://arxiv.org/abs/2610.11048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.MultiIndexDeriv
public import Papers.arxiv_2610_11048.Prelims

import PaperLib.Analysis.MvPolynomial.Hobson
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Homogeneous Kernel Derivative Bounds and Asymptotic Annulus Estimates

This module develops derivative bounds for positively homogeneous functions away from the origin,
the Riesz-potential Taylor remainder kernel, and weighted $L^q$ annulus estimates:

1. **Homogeneous derivative calculus on `{0}ᶜ`**:
   homogeneity of multi-index partial derivatives
   (`MeasureTheory.partialDerivFun_smul_of_homogeneous`)
   and radial norm bounds for multi-index partial derivatives
   (`MeasureTheory.exists_norm_partialDerivFun_le_of_homogeneous`) and iterated Fréchet derivatives
   (`MeasureTheory.exists_norm_iteratedFDeriv_le_of_homogeneous`).
2. **Riesz Taylor kernel and remainder estimate**:
   definition (`MeasureTheory.rieszTaylorKernel`), joint measurability
   (`MeasureTheory.measurable_rieszTaylorKernel`,
   `MeasureTheory.aestronglyMeasurable_rieszTaylorKernel`),
   and the pointwise annulus remainder estimate (`MeasureTheory.error_term_lemma`).
3. **Asymptotic weighted $L^q$ annulus bounds**:
   identification of `powerWeightedLpNorm 1 a f Set.univ` with `∫ y, ‖y‖ ^ a * ‖f y‖`
   (`MeasureTheory.powerWeightedLpNorm_one_eq_ofReal_integral`), Minkowski remainder estimate on
   dyadic annuli (`MeasureTheory.powerWeightedLpNorm_rieszTaylorKernel_le`), and the asymptotic
   moment polynomial annulus bound (`MeasureTheory.asymptotic_Lq_bound` and
   `MeasureTheory.asymptotic_Lq_bound_sSup`).

## Main declarations

* `Papers.arxiv_2610_11048.partialDerivFun_smul_of_homogeneous`,
  `Papers.arxiv_2610_11048.exists_norm_partialDerivFun_le_of_homogeneous`,
  `Papers.arxiv_2610_11048.exists_norm_iteratedFDeriv_le_of_homogeneous`
* `Papers.arxiv_2610_11048.rieszTaylorKernel`,
  `Papers.arxiv_2610_11048.rieszTaylorKernel_def`,
  `Papers.arxiv_2610_11048.measurable_rieszTaylorKernel`,
  `Papers.arxiv_2610_11048.aestronglyMeasurable_rieszTaylorKernel`,
  `Papers.arxiv_2610_11048.error_term_lemma`
* `Papers.arxiv_2610_11048.powerWeightedLpNorm_one_eq_ofReal_integral`,
  `Papers.arxiv_2610_11048.aestronglyMeasurable_integral_rieszTaylorKernel`,
  `Papers.arxiv_2610_11048.powerWeightedLpNorm_rieszTaylorKernel_le`,
  `Papers.arxiv_2610_11048.asymptotic_Lq_bound`,
  `Papers.arxiv_2610_11048.asymptotic_Lq_bound_sSup`

## Source correspondence

* Source: `Nececessity_paper_v9.2.tex` (`arXiv:2610.11048`, Wen Qi Zhang).
* Lemma `Error_term_lemma`: `Papers.arxiv_2610_11048.error_term_lemma`.
* Lemma `asymptotic_L^q`: `Papers.arxiv_2610_11048.asymptotic_Lq_bound`,
  `Papers.arxiv_2610_11048.asymptotic_Lq_bound_sSup`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory TauCeti
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2610_11048

/-! ### Section 1: Homogeneous Derivative Calculus on `{0}ᶜ` -/

section HomogeneousDerivs

private lemma partialDerivFun_smul_of_homogeneous_aux {n d k : ℕ} {p : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiffOn ℝ (d : ℕ∞ω) G {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ p * G x)
    {α : Fin n →₀ ℕ} (hα : ∑ i, α i = k) (hkd : k ≤ d) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    MvPolynomial.partialDerivFun α G (t • x) =
      t ^ (p - (k : ℝ)) * MvPolynomial.partialDerivFun α G x := by
  induction k generalizing α x with
  | zero =>
    have hα0 : α = 0 := by
      ext i
      have hle := Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hα0
    simpa [MvPolynomial.partialDerivFun_zero] using hhom t ht x hx
  | succ k ih =>
    classical
    obtain ⟨i, α', hα'_mem, hα_eq⟩ := MvPolynomial.exists_add_single_of_mem_multiIndexDegEqFinset
      (MvPolynomial.mem_multiIndexDegEqFinset.mpr hα)
    have hα'_sum : ∑ j, α' j = k := MvPolynomial.mem_multiIndexDegEqFinset.mp hα'_mem
    have hkd' : k ≤ d := Nat.le_trans (Nat.le_succ k) hkd
    have hstep : ((∑ j, α' j + 1 : ℕ) : ℕ∞ω) ≤ (d : ℕ∞ω) := by
      rw [hα'_sum]
      exact_mod_cast hkd
    have hcd1 : ContDiffOn ℝ 1 (MvPolynomial.partialDerivFun α' G) {0}ᶜ := by
      refine hG.partialDerivFun isOpen_compl_singleton α' ?_
      rw [hα'_sum]
      exact_mod_cast (show 1 + k ≤ d by omega)
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
    have hev : (MvPolynomial.partialDerivFun α' G ∘ L) =ᶠ[𝓝 x]
        (t ^ (p - (k : ℝ)) • MvPolynomial.partialDerivFun α' G) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, L, smul_apply,
        ContinuousLinearMap.id_apply]
      exact ih hα'_sum hkd' hy
    have hdiff_x : DifferentiableAt ℝ (MvPolynomial.partialDerivFun α' G) x :=
      (hcd1.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hx)
    have hdiff_tx : DifferentiableAt ℝ (MvPolynomial.partialDerivFun α' G) (L x) :=
      (hcd1.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds htx)
    have hfd_eq := congrArg (fun T ↦ T (EuclideanSpace.single i (1 : ℝ)))
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev)
    rw [fderiv_comp x hdiff_tx L.differentiableAt, L.fderiv,
      fderiv_const_smul hdiff_x] at hfd_eq
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hfd_eq
    have hL_tx : L x = t • x := rfl
    have hL_app : L (EuclideanSpace.single i (1 : ℝ)) = t • EuclideanSpace.single i (1 : ℝ) := rfl
    rw [hL_tx, hL_app, map_smul, smul_eq_mul] at hfd_eq
    rw [← hα_eq,
      MvPolynomial.partialDerivFun_add_single_of_isOpen hG isOpen_compl_singleton α' i hstep htx,
      MvPolynomial.partialDerivFun_add_single_of_isOpen hG isOpen_compl_singleton α' i hstep hx]
    have hpow : t ^ (p - ((k + 1 : ℕ) : ℝ)) = t⁻¹ * t ^ (p - (k : ℝ)) := by
      rw [Nat.cast_succ, show p - ((k : ℝ) + 1) = (p - (k : ℝ)) + (-1) by ring,
        Real.rpow_add ht, Real.rpow_neg_one, mul_comm]
    rw [hpow, mul_assoc]
    exact (eq_inv_mul_iff_mul_eq₀ ht.ne').mpr hfd_eq

/-- Multi-index partial derivatives of a `C^d` positively homogeneous map on `{0}ᶜ` of degree `p`
are positively homogeneous of degree `p - |α|` on `{0}ᶜ`. -/
theorem partialDerivFun_smul_of_homogeneous {n d : ℕ} {p : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiffOn ℝ (d : ℕ∞ω) G {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ p * G x)
    {α : Fin n →₀ ℕ} (hα : ∑ i, α i ≤ d) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    MvPolynomial.partialDerivFun α G (t • x) =
      t ^ (p - (∑ i, α i : ℝ)) * MvPolynomial.partialDerivFun α G x := by
  have h := partialDerivFun_smul_of_homogeneous_aux hG hhom rfl hα ht hx
  simpa [Nat.cast_sum] using h

/-- Pointwise radial bound for multi-index partial derivatives of a `C^d` positively homogeneous
map on `{0}ᶜ`. -/
theorem exists_norm_partialDerivFun_le_of_homogeneous {n d : ℕ} {p : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiffOn ℝ (d : ℕ∞ω) G {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ p * G x)
    (α : Fin n →₀ ℕ) (hα : ∑ i, α i ≤ d) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      |MvPolynomial.partialDerivFun α G x| ≤ C * ‖x‖ ^ (p - (∑ i, α i : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact ⟨0, le_rfl, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  have hcont : ContinuousOn (MvPolynomial.partialDerivFun α G) {0}ᶜ := by
    have h0 : ContDiffOn ℝ (0 : ℕ∞ω) (MvPolynomial.partialDerivFun α G) {0}ᶜ := by
      refine hG.partialDerivFun isOpen_compl_singleton α ?_
      simpa using (show ((∑ i, α i : ℕ) : ℕ∞ω) ≤ (d : ℕ∞ω) from by exact_mod_cast hα)
    exact h0.continuousOn
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
      (hcont.mono fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [u, norm_smul, hx_pos.ne']
  have hu_ne : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu_mem⟩
  have hxu : x = ‖x‖ • u := by simp [u, smul_smul, hx_pos.ne']
  have hscale := partialDerivFun_smul_of_homogeneous hG hhom hα hx_pos hu_ne
  rw [← hxu] at hscale
  rw [hscale, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hC₀ u hu_mem).trans (le_max_left C₀ 0)) (Real.rpow_nonneg hx_pos.le _)

/-- Radial norm bound for the `k`-th Fréchet derivative of a `C^k` positively homogeneous map
`G : EuclideanSpace ℝ (Fin n) → ℝ` on `{0}ᶜ`. -/
theorem exists_norm_iteratedFDeriv_le_of_homogeneous {n k : ℕ} {p : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiffOn ℝ (k : ℕ∞ω) G {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, G (t • x) = t ^ p * G x) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖iteratedFDeriv ℝ k G x‖ ≤ C * ‖x‖ ^ (p - (k : ℝ)) := by
  have hc : ContinuousOn (iteratedFDeriv ℝ k G) {0}ᶜ :=
    (hG.continuousOn_iteratedFDerivWithin le_rfl isOpen_compl_singleton.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton).symm
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
      (hc.mono fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun x hx ↦ ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let g : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ‖x‖⁻¹ (inv_ne_zero hn.ne'))
  have hg : ∀ z, g z = ‖x‖⁻¹ • z := fun z ↦ by
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  have hmg : G ∘ g =ᶠ[𝓝 x] fun z ↦ ‖x‖ ^ (-p) • G z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    simp only [Function.comp_apply, hg, hhom ‖x‖⁻¹ (inv_pos.mpr hn) z hz, smul_eq_mul,
      Real.inv_rpow hn.le, Real.rpow_neg hn.le]
  have hgx : g x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [hg, norm_smul, hn.ne']
  have hgn : ‖(g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ ‖x‖⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by simp [hg, norm_smul]
  have hGx : ContDiffAt ℝ k G x := hG.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have hD : ‖x‖ ^ (-p) * ‖iteratedFDeriv ℝ k G x‖ = ‖iteratedFDeriv ℝ k (G ∘ g) x‖ := by
    rw [hmg.iteratedFDeriv ℝ k |>.eq_of_nhds, iteratedFDeriv_const_smul_apply' hGx, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
  calc ‖iteratedFDeriv ℝ k G x‖
      = ‖x‖ ^ p * (‖x‖ ^ (-p) * ‖iteratedFDeriv ℝ k G x‖) := by
        rw [← mul_assoc, ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ ‖x‖ ^ p * (‖x‖⁻¹ ^ k * max C₀ 0) := by
        rw [hD]
        gcongr
        calc ‖iteratedFDeriv ℝ k (G ∘ g) x‖
            ≤ ‖(g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ k *
                ‖iteratedFDeriv ℝ k G (g x)‖ :=
              g.norm_iteratedFDeriv_comp_right_le G x k
          _ ≤ ‖x‖⁻¹ ^ k * max C₀ 0 := by
              gcongr
              exact (hC₀ (g x) hgx).trans (le_max_left C₀ 0)
    _ = max C₀ 0 * ‖x‖ ^ (p - (k : ℝ)) := by
        rw [Real.rpow_sub hn, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
        ring

end HomogeneousDerivs

/-! ### Section 2: Taylor Kernel and `Error_term_lemma` -/

section TaylorKernel

/-- Taylor remainder kernel of order `m` around `y = 0` for the Riesz kernel `‖·‖ ^ (λ - n)`:
`K(x, y) = ‖x - y‖ ^ (λ - n) - ∑_{|α| ≤ m} ((-y)^α / α!) ∂^α(‖·‖ ^ (λ - n))(x)`. -/
noncomputable def rieszTaylorKernel (n : ℕ) (lam : ℝ) (m : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - y‖ ^ (lam - (n : ℝ)) -
    ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
        MvPolynomial.partialDerivFun α (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x

/-- Definitional expansion of `rieszTaylorKernel`. -/
theorem rieszTaylorKernel_def (n : ℕ) (lam : ℝ) (m : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    rieszTaylorKernel n lam m x y =
      ‖x - y‖ ^ (lam - (n : ℝ)) -
        ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
            MvPolynomial.partialDerivFun α
              (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x := rfl

/-- Joint Borel measurability of `(x, y) ↦ rieszTaylorKernel n lam m x y`. -/
theorem measurable_rieszTaylorKernel (n : ℕ) (lam : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (rieszTaylorKernel n lam m)) := by
  have hmain : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ (lam - (n : ℝ))) :=
    (continuous_fst.sub continuous_snd).norm.measurable.pow_const _
  have hsum : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-p.2 i) ^ α i) *
          MvPolynomial.partialDerivFun α
            (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) p.1) := by
    refine Finset.measurable_sum _ fun α _ ↦ ?_
    have hy : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-p.2 i) ^ α i) := by
      refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
      exact ((EuclideanSpace.proj i).continuous.comp continuous_snd).neg.pow (α i)
    have hcont_deriv : ContinuousOn
        (MvPolynomial.partialDerivFun α
          (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ)))) {0}ᶜ :=
      ((MvPolynomial.contDiffOn_norm_rpow_compl_zero (lam - (n : ℝ))).partialDerivFun (m := 0)
        isOpen_compl_singleton α le_top).continuousOn
    have hmeas_deriv : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.partialDerivFun α
          (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) p.1) :=
      (hcont_deriv.measurable_of_countable_compl (by simp)).comp measurable_fst
    exact hy.measurable.mul hmeas_deriv
  have heq : Function.uncurry (rieszTaylorKernel n lam m) =
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ ^ (lam - (n : ℝ))) -
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-p.2 i) ^ α i) *
            MvPolynomial.partialDerivFun α
              (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) p.1) := by
    ext p
    rw [Function.uncurry_apply_pair, rieszTaylorKernel_def, Pi.sub_apply]
  rw [heq]
  exact hmain.sub hsum

/-- Joint strong a.e. measurability of `(x, y) ↦ rieszTaylorKernel n lam m x y` with respect to the
product Lebesgue measure. -/
theorem aestronglyMeasurable_rieszTaylorKernel (n : ℕ) (lam : ℝ) (m : ℕ) :
    AEStronglyMeasurable (Function.uncurry (rieszTaylorKernel n lam m)) (volume.prod volume) :=
  (measurable_rieszTaylorKernel n lam m).aestronglyMeasurable

private lemma ceil_sub_one_lt_and_le {a : ℝ} (ha : 0 < a) :
    ((Nat.ceil a - 1 : ℕ) : ℝ) < a ∧ a ≤ ((Nat.ceil a - 1 + 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ Nat.ceil a := Nat.one_le_ceil_iff.mpr ha
  have hsub : ((Nat.ceil a - 1 : ℕ) : ℝ) + 1 = (Nat.ceil a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel h1
  have hadd : ((Nat.ceil a - 1 + 1 : ℕ) : ℝ) = (Nat.ceil a : ℝ) := by
    rw [Nat.sub_add_cancel h1]
  constructor
  · have hlt := Nat.ceil_lt_add_one ha.le
    linarith
  · rw [hadd]
    exact Nat.le_ceil a

/-- Pointwise Taylor remainder estimate for the Riesz kernel on the annulus `B(0, 2R) \ B(0, R)`
and `y ∈ B(0, R / 2)`. -/
theorem error_term_lemma {n : ℕ} {lam a : ℝ} (hlam : lam < n) (ha : 0 < a) :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R →
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2),
      |rieszTaylorKernel n lam (Nat.ceil a - 1) x y| ≤ C * ‖y‖ ^ a * R ^ (lam - n - a) := by
  let m : ℕ := Nat.ceil a - 1
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ (lam - (n : ℝ))
  have hG_cd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) G {0}ᶜ :=
    (MvPolynomial.contDiffOn_norm_rpow_compl_zero (lam - (n : ℝ))).of_le le_top
  have hG_hom : ∀ t : ℝ, 0 < t → ∀ z ≠ 0, G (t • z) = t ^ (lam - (n : ℝ)) * G z := by
    intro t ht z _
    simp only [G, norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg z)]
  obtain ⟨C₁, hC₁, hbd⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous hG_cd hG_hom
  let C : ℝ := (((m + 1).factorial : ℝ)⁻¹) * C₁ * (1 / 2 : ℝ) ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ))
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun {R} hR x hx y hy ↦ ?_⟩
  have hxR : R ≤ ‖x‖ := by
    simpa [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
  have hyR : ‖y‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • (-y) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro t ht
    have hty : ‖t • (-y)‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hyR.le
    have hnorm : R / 2 ≤ ‖x + t • (-y)‖ := by
      have htri := norm_add_le (x + t • (-y)) (-(t • (-y)))
      simp only [add_neg_cancel_right, norm_neg] at htri
      linarith
    exact norm_pos_iff.mp (lt_of_lt_of_le (half_pos hR) hnorm)
  have hexp_nonpos : lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ 0 := by
    have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (m + 1) G (x + t • (-y))‖ ≤
        C₁ * (R / 2) ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
    intro t ht
    have hne := hseg t ht
    have hty : ‖t • (-y)‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hyR.le
    have hnorm : R / 2 ≤ ‖x + t • (-y)‖ := by
      have htri := norm_add_le (x + t • (-y)) (-(t • (-y)))
      simp only [add_neg_cancel_right, norm_neg] at htri
      linarith
    refine (hbd _ hne).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact Real.rpow_le_rpow_of_nonpos (half_pos hR) hnorm hexp_nonpos
  have htay := MvPolynomial.norm_sub_sum_partialDerivFun_le (F := ℝ) m hG_cd
    isOpen_compl_singleton le_rfl (x := x) (y := -y) hseg hM
  have hker_eq : ‖G (x + -y) -
      ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y) i ^ α i) •
          MvPolynomial.partialDerivFun α G x‖ =
      |rieszTaylorKernel n lam m x y| := by
    rw [rieszTaylorKernel_def, Real.norm_eq_abs]
    simp [G, sub_eq_add_neg, smul_eq_mul, PiLp.neg_apply]
  rw [hker_eq, norm_neg] at htay
  have hpow_half : (R / 2) ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) =
      R ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) *
        (1 / 2 : ℝ) ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
    rw [div_eq_mul_one_div, Real.mul_rpow hR.le (by norm_num)]
  have hrem_le : R ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) * ‖y‖ ^ (m + 1) ≤
      ‖y‖ ^ a * R ^ (lam - n - a) := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp only [norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero,
        Real.zero_rpow ha.ne', zero_mul, le_refl]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have ha_le : a ≤ ((m + 1 : ℕ) : ℝ) := (ceil_sub_one_lt_and_le ha).2
      have hexp_diff : 0 ≤ ((m + 1 : ℕ) : ℝ) - a := sub_nonneg.mpr ha_le
      have hy_le_R : ‖y‖ ≤ R := by linarith
      have hy_split : ‖y‖ ^ (m + 1) = ‖y‖ ^ a * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) - a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hy_pos, add_sub_cancel]
      have hR_split : R ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) * R ^ (((m + 1 : ℕ) : ℝ) - a) =
          R ^ (lam - n - a) := by
        rw [← Real.rpow_add hR]
        ring_nf
      rw [hy_split]
      calc R ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) * (‖y‖ ^ a * ‖y‖ ^ (((m + 1 : ℕ) : ℝ) - a))
          ≤ R ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) * (‖y‖ ^ a * R ^ (((m + 1 : ℕ) : ℝ) - a)) := by
            gcongr
        _ = ‖y‖ ^ a * (R ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) * R ^ (((m + 1 : ℕ) : ℝ) - a)) := by
            ring
        _ = ‖y‖ ^ a * R ^ (lam - n - a) := by rw [hR_split]
  calc |rieszTaylorKernel n lam m x y|
      ≤ (((m + 1).factorial : ℝ)⁻¹) *
          (C₁ * (R / 2) ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ))) * ‖y‖ ^ (m + 1) := htay
    _ = C * (R ^ (lam - (n : ℝ) - ((m + 1 : ℕ) : ℝ)) * ‖y‖ ^ (m + 1)) := by
        rw [hpow_half]; dsimp only [C]; ring
    _ ≤ C * (‖y‖ ^ a * R ^ (lam - n - a)) := mul_le_mul_of_nonneg_left hrem_le hC
    _ = C * ‖y‖ ^ a * R ^ (lam - n - a) := by ring

end TaylorKernel

/-! ### Section 3: Asymptotic Weighted $L^q$ Annulus Bounds -/

section AsymptoticLq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Identification of the `L^1(|x|^a)` seminorm with `ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖)`. -/
theorem powerWeightedLpNorm_one_eq_ofReal_integral {n : ℕ} {a : ℝ} (ha : -(n : ℝ) < a)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    powerWeightedLpNorm 1 a f Set.univ = ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) := by
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ a * ‖f y‖) volume := by
    have hsmul := (hf.integrable_norm_rpow_smul ha).norm
    refine hsmul.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [powerWeightedLpNorm_def, Measure.restrict_univ, inv_one, ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ha0 : 0 < a := by simpa using ha
    refine lintegral_congr fun y ↦ ?_
    rw [Subsingleton.elim y 0]
    simp [ENNReal.zero_rpow_of_pos ha0, Real.zero_rpow ha0.ne']
  · let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    refine lintegral_congr_ae ?_
    filter_upwards
      [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))] with y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [ENNReal.rpow_one, ENNReal.ofReal_mul (Real.rpow_nonneg hypos.le _),
      ← ENNReal.ofReal_rpow_of_pos hypos, ofReal_norm, ofReal_norm]

/-- Joint a.e. strong measurability of `(x, y) ↦ rieszTaylorKernel n lam m x y • f y` and
measurability of its integral in `y`. -/
theorem aestronglyMeasurable_integral_rieszTaylorKernel {n : ℕ} (lam : ℝ) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    AEStronglyMeasurable (fun x ↦ ∫ y, rieszTaylorKernel n lam m x y • f y) volume := by
  have hker : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        rieszTaylorKernel n lam m p.1 p.2) (volume.prod volume) :=
    (measurable_rieszTaylorKernel n lam m).aestronglyMeasurable
  have hf_snd : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.2) (volume.prod volume) :=
    (hf.continuous.comp continuous_snd).aestronglyMeasurable
  exact (hker.smul hf_snd).integral_prod_right'

private lemma powerWeightedLpNorm_annulus_const_le {n : ℕ} (b : ℝ) {q R : ℝ}
    (hq0 : 0 < q) (hR : 0 < R) :
    (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R,
        ‖x‖ₑ ^ b) ^ q⁻¹ ≤
      ENNReal.ofReal
        ((max (1 ^ b) (2 ^ b) *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) ^ q⁻¹ *
          R ^ ((n + b) / q)) := by
  have hV_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hset := setLIntegral_norm_rpow_annulus_le (n := n) b hR
  rw [hV_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) measureReal_nonneg)] at hset
  refine (ENNReal.rpow_le_rpow hset (inv_nonneg.mpr hq0.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (Real.rpow_nonneg hR.le _))
      (inv_nonneg.mpr hq0.le),
    Real.mul_rpow (mul_nonneg (by positivity) measureReal_nonneg) (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le, ← div_eq_mul_inv]

private lemma integrable_rieszTaylorKernel_smul_of_mem {n : ℕ} {lam a : ℝ}
    (ha_neg_n : -(n : ℝ) < a) {C_err : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    {R : ℝ} (hsupp : ∀ y ∈ tsupport f, 2 * ‖y‖ < R)
    (herr : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2),
      |rieszTaylorKernel n lam (Nat.ceil a - 1) x y| ≤ C_err * ‖y‖ ^ a * R ^ (lam - n - a))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 (2 * R) \ Metric.ball 0 R) :
    (∀ y, ‖rieszTaylorKernel n lam (Nat.ceil a - 1) x y • f y‖ ≤
        C_err * R ^ (lam - n - a) * (‖y‖ ^ a * ‖f y‖)) ∧
      Integrable (fun y ↦ rieszTaylorKernel n lam (Nat.ceil a - 1) x y • f y) volume := by
  let m : ℕ := Nat.ceil a - 1
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖rieszTaylorKernel n lam m x y • f y‖ ≤
        C_err * R ^ (lam - n - a) * (‖y‖ ^ a * ‖f y‖) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ tsupport f
    · have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [hsupp y hy]
      calc |rieszTaylorKernel n lam m x y| * ‖f y‖
          ≤ (C_err * ‖y‖ ^ a * R ^ (lam - n - a)) * ‖f y‖ :=
            mul_le_mul_of_nonneg_right (herr x hx y hy_ball) (norm_nonneg _)
        _ = C_err * R ^ (lam - n - a) * (‖y‖ ^ a * ‖f y‖) := by ring
    · have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hfy, norm_zero, mul_zero, mul_zero, mul_zero]
  have hint_norm_f : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ a * ‖f y‖) volume := by
    refine (hf.integrable_norm_rpow_smul ha_neg_n).norm.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hkx : Measurable (rieszTaylorKernel n lam m x) :=
    (measurable_rieszTaylorKernel n lam m).of_uncurry_left
  refine ⟨hpt, (hint_norm_f.const_mul (C_err * R ^ (lam - n - a))).mono' ?_ (ae_of_all _ hpt)⟩
  exact hkx.aestronglyMeasurable.smul hf.aestronglyMeasurable

/-- Weighted `L^q(A_R)` estimate for the Riesz Taylor remainder operator `f ↦ ∫ K(·, y) f(y) dy`
on large annuli `A_R = B(0, 2R) \ B(0, R)`. -/
theorem powerWeightedLpNorm_rieszTaylorKernel_le {n : ℕ}
    (hn : 2 ≤ n) {lam a q b : ℝ} (hlam : lam < n) (ha : 0 < a) (hq : 1 ≤ q)
    (hscaling : (n + b) / q = n - lam + a) :
    ∃ C₀ ≥ 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      ∀ {R : ℝ}, 0 < R → (∀ y ∈ tsupport f, 2 * ‖y‖ < R) →
        powerWeightedLpNorm q b
          (fun x ↦ ∫ y, rieszTaylorKernel n lam (Nat.ceil a - 1) x y • f y)
          (Metric.ball 0 (2 * R) \ Metric.ball 0 R) ≤
          ENNReal.ofReal (C₀ * ∫ y, ‖y‖ ^ a * ‖f y‖) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  have ha_neg_n : -(n : ℝ) < a := lt_trans (neg_lt_zero.mpr hnpos) ha
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨C_err, hC_err, herr⟩ := error_term_lemma (n := n) hlam ha
  let V : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)
  let M_b : ℝ := (max (1 ^ b) (2 ^ b) * V) ^ q⁻¹
  have hMb : 0 ≤ M_b := Real.rpow_nonneg (mul_nonneg (by positivity) measureReal_nonneg) _
  refine ⟨C_err * M_b, mul_nonneg hC_err hMb, fun {f} hf {R} hR hsupp ↦ ?_⟩
  let m : ℕ := Nat.ceil a - 1
  let A_R : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
  have hA_R : MeasurableSet A_R := measurableSet_ball.diff measurableSet_ball
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x y ↦ ‖x‖ₑ ^ (b / q) * ‖rieszTaylorKernel n lam m x y • f y‖ₑ
  have hF_meas : AEMeasurable (Function.uncurry F) ((volume.restrict A_R).prod volume) := by
    have hker_prod : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          rieszTaylorKernel n lam m p.1 p.2) ((volume.restrict A_R).prod volume) :=
      (measurable_rieszTaylorKernel n lam m).aestronglyMeasurable
    have hf_prod : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.2)
        ((volume.restrict A_R).prod volume) :=
      (hf.continuous.comp continuous_snd).aestronglyMeasurable
    have hfst : AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1‖ₑ ^ (b / q))
        ((volume.restrict A_R).prod volume) :=
      ((measurable_eNorm.comp measurable_fst).pow_const (b / q)).aemeasurable
    exact hfst.mul (hker_prod.smul hf_prod).eNorm
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume.restrict A_R) (ν := volume)
    (f := F) hF_meas hq
  rw [one_div] at hmink
  have hlhs_le :
      powerWeightedLpNorm q b (fun x ↦ ∫ y, rieszTaylorKernel n lam m x y • f y) A_R ≤
        (∫⁻ x in A_R, (∫⁻ y, F x y) ^ q) ^ q⁻¹ := by
    rw [powerWeightedLpNorm_def]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (inv_nonneg.mpr hq0.le)
    filter_upwards [ae_restrict_of_forall_mem hA_R (fun x hx ↦ hx)] with x hx
    have hker_x : AEStronglyMeasurable
        (fun y ↦ rieszTaylorKernel n lam m x y • f y) volume :=
      (measurable_rieszTaylorKernel n lam m).of_uncurry_left.aestronglyMeasurable.smul
        hf.aestronglyMeasurable
    have hint_x := (integrable_rieszTaylorKernel_smul_of_mem ha_neg_n hf hsupp
      (herr hR) hx).2
    have hnorm_int : ‖∫ y, rieszTaylorKernel n lam m x y • f y‖ₑ ≤
        ∫⁻ y, ‖rieszTaylorKernel n lam m x y • f y‖ₑ := by
      rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hint_x]
      exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    have hpow_eq : ‖x‖ₑ ^ b * (∫⁻ y, ‖rieszTaylorKernel n lam m x y • f y‖ₑ) ^ q =
        (∫⁻ y, F x y) ^ q := by
      have hconst : ∫⁻ y, F x y =
          ‖x‖ₑ ^ (b / q) * ∫⁻ y, ‖rieszTaylorKernel n lam m x y • f y‖ₑ :=
        lintegral_const_mul'' _ hker_x.eNorm
      rw [hconst, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
        div_mul_cancel₀ b hq0.ne']
    rw [← hpow_eq]
    gcongr
  have hF_slice : ∀ y : EuclideanSpace ℝ (Fin n),
      (∫⁻ x in A_R, F x y ^ q) ^ q⁻¹ ≤
        (∫⁻ x in A_R, ‖x‖ₑ ^ b) ^ q⁻¹ *
          (ENNReal.ofReal (C_err * R ^ (lam - n - a)) * (‖y‖ₑ ^ a * ‖f y‖ₑ)) := by
    intro y
    have hpt_enorm : ∀ x ∈ A_R,
        F x y ^ q ≤ ‖x‖ₑ ^ b *
          (ENNReal.ofReal (C_err * R ^ (lam - n - a)) * (‖y‖ₑ ^ a * ‖f y‖ₑ)) ^ q := by
      intro x hx
      have hpt_x := (integrable_rieszTaylorKernel_smul_of_mem ha_neg_n hf hsupp
        (herr hR) hx).1 y
      have hterm : ‖rieszTaylorKernel n lam m x y • f y‖ₑ ≤
          ENNReal.ofReal (C_err * R ^ (lam - n - a)) * (‖y‖ₑ ^ a * ‖f y‖ₑ) := by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hpt_x).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg hC_err (Real.rpow_nonneg hR.le _))]
        congr 1
        rcases eq_or_ne y 0 with rfl | hy0
        · simp [Real.zero_rpow ha.ne', ENNReal.zero_rpow_of_pos ha]
        · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hypos.le _),
            ← ENNReal.ofReal_rpow_of_pos hypos, ofReal_norm, ofReal_norm]
      have hFq : F x y ^ q = ‖x‖ₑ ^ b * ‖rieszTaylorKernel n lam m x y • f y‖ₑ ^ q := by
        dsimp only [F]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, div_mul_cancel₀ b hq0.ne']
      rw [hFq]
      gcongr
    calc (∫⁻ x in A_R, F x y ^ q) ^ q⁻¹
        ≤ (∫⁻ x in A_R, ‖x‖ₑ ^ b *
            (ENNReal.ofReal (C_err * R ^ (lam - n - a)) * (‖y‖ₑ ^ a * ‖f y‖ₑ)) ^ q) ^ q⁻¹ := by
          refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (inv_nonneg.mpr hq0.le)
          exact ae_restrict_of_forall_mem hA_R hpt_enorm
      _ = ((∫⁻ x in A_R, ‖x‖ₑ ^ b) *
            (ENNReal.ofReal (C_err * R ^ (lam - n - a)) * (‖y‖ₑ ^ a * ‖f y‖ₑ)) ^ q) ^ q⁻¹ := by
          rw [lintegral_mul_const'' _ (measurable_eNorm.pow_const b).aemeasurable]
      _ = (∫⁻ x in A_R, ‖x‖ₑ ^ b) ^ q⁻¹ *
            (ENNReal.ofReal (C_err * R ^ (lam - n - a)) * (‖y‖ₑ ^ a * ‖f y‖ₑ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one]
  have hconst_cancel : (∫⁻ x in A_R, ‖x‖ₑ ^ b) ^ q⁻¹ *
      ENNReal.ofReal (C_err * R ^ (lam - n - a)) ≤ ENNReal.ofReal (C_err * M_b) := by
    calc (∫⁻ x in A_R, ‖x‖ₑ ^ b) ^ q⁻¹ * ENNReal.ofReal (C_err * R ^ (lam - n - a))
        ≤ ENNReal.ofReal (M_b * R ^ ((n + b) / q)) *
            ENNReal.ofReal (C_err * R ^ (lam - n - a)) :=
          mul_le_mul_of_nonneg_right (powerWeightedLpNorm_annulus_const_le b hq0 hR) (by positivity)
      _ = ENNReal.ofReal (C_err * M_b * (R ^ ((n + b) / q) * R ^ (lam - n - a))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hMb (Real.rpow_nonneg hR.le _))]
          congr 1
          ring
      _ = ENNReal.ofReal (C_err * M_b) := by
          rw [hscaling, ← Real.rpow_add hR, show (n - lam + a) + (lam - n - a) = 0 by ring,
            Real.rpow_zero, mul_one]
  have h1_norm : ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖y‖ₑ ^ a * ‖f y‖ₑ =
      ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) := by
    have h := powerWeightedLpNorm_one_eq_ofReal_integral ha_neg_n hf
    rwa [powerWeightedLpNorm_def, Measure.restrict_univ, inv_one, ENNReal.rpow_one,
      lintegral_congr (fun y ↦ by rw [ENNReal.rpow_one])] at h
  calc powerWeightedLpNorm q b (fun x ↦ ∫ y, rieszTaylorKernel n lam m x y • f y) A_R
      ≤ (∫⁻ x in A_R, (∫⁻ y, F x y) ^ q) ^ q⁻¹ := hlhs_le
    _ ≤ ∫⁻ y, (∫⁻ x in A_R, F x y ^ q) ^ q⁻¹ := hmink
    _ ≤ ∫⁻ y, (∫⁻ x in A_R, ‖x‖ₑ ^ b) ^ q⁻¹ *
          (ENNReal.ofReal (C_err * R ^ (lam - n - a)) * (‖y‖ₑ ^ a * ‖f y‖ₑ)) :=
        lintegral_mono hF_slice
    _ ≤ ∫⁻ y, ENNReal.ofReal (C_err * M_b) * (‖y‖ₑ ^ a * ‖f y‖ₑ) := by
        refine lintegral_mono fun y ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hconst_cancel (by positivity)
    _ = ENNReal.ofReal (C_err * M_b) * ∫⁻ y, ‖y‖ₑ ^ a * ‖f y‖ₑ :=
        lintegral_const_mul'' _ ((measurable_eNorm.pow_const a).aemeasurable.mul
          hf.aestronglyMeasurable.eNorm)
    _ = ENNReal.ofReal (C_err * M_b) * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) := by rw [h1_norm]
    _ = ENNReal.ofReal (C_err * M_b * ∫ y, ‖y‖ ^ a * ‖f y‖) :=
        (ENNReal.ofReal_mul (mul_nonneg hC_err hMb)).symm

/-- Asymptotic weighted `L^q` annulus bound on the Taylor moment polynomial of `I_λ f`: under
`n ≥ 2`, `0 < λ < n`, `a > 0`, `1 ≤ q`, `(n + b) / q = n - λ + a`, and a Stein--Weiss bound on
`I_λ f` with constant `C ≥ 0`, for `R > 0` exceeding `2 * ‖y‖` on `tsupport f`, the truncated
Taylor moment sum on `B(0, 2R) \ B(0, R)` is bounded by `(C + C₀) * ∫ y, ‖y‖ ^ a * ‖f y‖` with
`C₀` independent of `C`, `f`, and `R`. -/
theorem asymptotic_Lq_bound {n : ℕ}
    (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    (ha : 0 < a) (hq : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a) :
    ∃ C₀ ≥ 0, ∀ {C : ℝ}, 0 ≤ C → ∀ {f : EuclideanSpace ℝ (Fin n) → E},
      IsSmoothCompactSupp f →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) →
      ∀ {R : ℝ}, 0 < R → (∀ y ∈ tsupport f, 2 * ‖y‖ < R) →
        powerWeightedLpNorm q b
          (fun x ↦ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) (Nat.ceil a - 1),
            ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
              MvPolynomial.partialDerivFun α
                (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) •
              (∫ y, (∏ i, (-y i) ^ α i) • f y))
          (Metric.ball 0 (2 * R) \ Metric.ball 0 R) ≤
          ENNReal.ofReal ((C + C₀) * ∫ y, ‖y‖ ^ a * ‖f y‖) := by
  obtain ⟨C₀, hC₀, hker_le⟩ :=
    powerWeightedLpNorm_rieszTaylorKernel_le (E := E) hn hlam ha hq hscaling
  refine ⟨C₀, hC₀, fun {C} hC {f} hf hSW {R} hR hsupp ↦ ?_⟩
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let m : ℕ := Nat.ceil a - 1
  let A_R : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ (lam - (n : ℝ))
  let S : EuclideanSpace ℝ (Fin n) → E := fun x ↦
    ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
        (∫ y, (∏ i, (-y i) ^ α i) • f y)
  let K : EuclideanSpace ℝ (Fin n) → E := fun x ↦ ∫ y, rieszTaylorKernel n lam m x y • f y
  have hint_mom : ∀ α : Fin n →₀ ℕ,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (∏ i, (-y i) ^ α i) • f y) volume := by
    intro α
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ (∏ i, (-y i) ^ α i) • f y) :=
      (continuous_finsetProd _ fun i _ ↦ (EuclideanSpace.proj i).continuous.neg.pow (α i)).smul
        hf.continuous
    exact hcont.integrable_of_hasCompactSupport hf.hasCompactSupport.smul_left
  have hsplit : S = rieszPotentialReal n lam f - K := by
    ext x
    have hsum_int :
        S x = ∫ y, (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
            MvPolynomial.partialDerivFun α G x) • f y := by
      dsimp only [S]
      have hterm : ∀ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
              (∫ y, (∏ i, (-y i) ^ α i) • f y) =
            ∫ y, (((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
              MvPolynomial.partialDerivFun α G x) • f y := by
        intro α _
        rw [← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [smul_smul, mul_right_comm]
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ (fun α _ ↦ ?_)]
      · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [Finset.sum_smul]
      · refine ((hint_mom α).smul ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
          MvPolynomial.partialDerivFun α G x)).congr (ae_of_all _ fun y ↦ ?_)
        rw [Pi.smul_apply, smul_smul, mul_right_comm]
    have hint_pot : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖x - y‖ ^ (lam - (n : ℝ)) • f y) volume :=
      integrable_norm_sub_rpow_smul hlam0 hf x
    have hint_poly : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
            MvPolynomial.partialDerivFun α G x) • f y) volume := by
      have hfin : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
            (((MvPolynomial.multiFactorial α : ℝ)⁻¹ * ∏ i, (-y i) ^ α i) *
              MvPolynomial.partialDerivFun α G x) • f y) volume :=
        integrable_finsetSum _ fun α _ ↦
          ((hint_mom α).smul ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
            MvPolynomial.partialDerivFun α G x)).congr (ae_of_all _ fun y ↦ by
              rw [Pi.smul_apply, smul_smul, mul_right_comm])
      exact hfin.congr (ae_of_all _ fun y ↦ (Finset.sum_smul).symm)
    have hK_eq : K x = rieszPotentialReal n lam f x - S x := by
      dsimp only [K]
      rw [hsum_int, rieszPotentialReal_def, ← integral_sub hint_pot hint_poly]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [rieszTaylorKernel_def, sub_smul]
    rw [Pi.sub_apply, hK_eq, sub_sub_cancel]
  have hm_pot : AEStronglyMeasurable (rieszPotentialReal n lam f) (volume.restrict A_R) :=
    (aestronglyMeasurable_rieszPotentialReal hlam0 hf).restrict
  have hm_K : AEStronglyMeasurable K (volume.restrict A_R) :=
    (aestronglyMeasurable_integral_rieszTaylorKernel lam m hf).restrict
  have hsub_le := hsplit ▸ powerWeightedLpNorm_sub_le (E := E) hq b hm_pot hm_K
  have hpot_le : powerWeightedLpNorm q b (rieszPotentialReal n lam f) A_R ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) :=
    (powerWeightedLpNorm_mono_set hq0 b _ (Set.subset_univ _)).trans hSW
  have hK_le : powerWeightedLpNorm q b K A_R ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) := by
    refine (hker_le hf hR hsupp).trans_eq ?_
    exact ENNReal.ofReal_mul hC₀
  calc powerWeightedLpNorm q b S A_R
      ≤ powerWeightedLpNorm q b (rieszPotentialReal n lam f) A_R +
          powerWeightedLpNorm q b K A_R := hsub_le
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) +
          ENNReal.ofReal C₀ * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) := add_le_add hpot_le hK_le
    _ = (ENNReal.ofReal C + ENNReal.ofReal C₀) * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) :=
        (add_mul _ _ _).symm
    _ = ENNReal.ofReal (C + C₀) * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) := by
        rw [ENNReal.ofReal_add hC hC₀]
    _ = ENNReal.ofReal ((C + C₀) * ∫ y, ‖y‖ ^ a * ‖f y‖) :=
        (ENNReal.ofReal_mul (add_nonneg hC hC₀)).symm

/-- Corollary of `asymptotic_Lq_bound` phrased using the support radius threshold
`2 * sSup (norm '' tsupport f) < R`. -/
theorem asymptotic_Lq_bound_sSup {n : ℕ}
    (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    (ha : 0 < a) (hq : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a) :
    ∃ C₀ ≥ 0, ∀ {C : ℝ}, 0 ≤ C → ∀ {f : EuclideanSpace ℝ (Fin n) → E},
      IsSmoothCompactSupp f →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) →
      ∀ {R : ℝ}, 0 < R →
        2 * sSup ((norm : EuclideanSpace ℝ (Fin n) → ℝ) '' tsupport f) < R →
        powerWeightedLpNorm q b
          (fun x ↦ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) (Nat.ceil a - 1),
            ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
              MvPolynomial.partialDerivFun α
                (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) •
              (∫ y, (∏ i, (-y i) ^ α i) • f y))
          (Metric.ball 0 (2 * R) \ Metric.ball 0 R) ≤
          ENNReal.ofReal ((C + C₀) * ∫ y, ‖y‖ ^ a * ‖f y‖) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    asymptotic_Lq_bound (E := E) hn hlam0 hlam ha hq hscaling
  refine ⟨C₀, hC₀, fun {C} hC {f} hf hSW {R} hR hR_sup ↦ hbound hC hf hSW hR fun y hy ↦ ?_⟩
  obtain ⟨r, _, hr⟩ := hf.exists_tsupport_subset_ball
  have hbdd : BddAbove ((norm : EuclideanSpace ℝ (Fin n) → ℝ) '' tsupport f) := by
    refine ⟨r, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hr hz)
  have hy_le : ‖y‖ ≤ sSup ((norm : EuclideanSpace ℝ (Fin n) → ℝ) '' tsupport f) :=
    le_csSup hbdd ⟨y, hy, rfl⟩
  linarith

end AsymptoticLq

end Papers.arxiv_2610_11048

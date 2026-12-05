module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04853.SpectralRKHSEmb

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Subgroup Restriction, Fubini–Plancherel Identities, and Minimal-Norm RKHS Extension

This module formalizes the subgroup harmonic-analytic decompositions, restricted stationary
kernels, restriction operator `L_W`, and minimal-norm extension operator `M_W` from Section 2
(`prelim.tex`) and Appendix A (`appendix.tex`) of Daniel Winkle, *"Minimal-Norm Extensions of
Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning"*
(`arXiv:2608.04853v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SubgroupFourierDuality.measurePreserving_section_mul`,
  `SubgroupFourierDuality.weil_integral_fubini_of_measurable_mul`,
  `SubgroupFourierDuality.weil_integral_fubini_of_section`,
  `SubgroupFourierDuality.weil_plancherel_inner_eq`,
  `SubgroupFourierDuality.weil_plancherel_norm_sq_eq`,
  `SubgroupFourierDuality.weil_plancherelReal_norm_sq_eq`,
  `SubgroupFourierDuality.weil_ae_eq_inverseFourier_of_integrable`: Fubini swap across measurable
  coset sections and `L²(G)` Plancherel coset decompositions.
* `restrictedKernel`, `restrictedSpectralDensity`, `integrable_restrictedSpectralDensity`,
  `ae_nonneg_restrictedSpectralDensity`, `ae_inv_restrictedSpectralDensity`,
  `restrictedKernel_eq_integral`, `IsStationaryKernel.restrictSubgroup`,
  `memLp_top_restrictedSpectralDensity_of_count`: restricted kernel `k_H`, spectral density
  `k̂_H(ξ_H) = ∫_{H^⊥} k̂(ξ_H + ξ^⊥) dξ^⊥`, subgroup stationarity, and discrete-dual `L^∞` bound.
* `restrictOp`, `restrictOp_apply`, `restrictOp_fHat_ae`, `norm_restrictOp_apply_le`,
  `restrictOp_kerVec`: bounded subgroup restriction operator `L_W : 𝒩(G) →L[ℝ] 𝒩(H)`.
* `extFourierFun`, `minimalNormExtLI`, `minimalNormExtOp`, `minimalNormExtOp_fHat_ae`,
  `minimalNormExtOp_fHat_coset_ae`, `restrictOp_minimalNormExtOp`, `norm_minimalNormExtOp`,
  `adjoint_restrictOp`, `minimalNormExtOp_unique_minimizer`,
  `minimalNormExtOp_restrictOp_eq_starProjection`: isometric minimal-norm extension operator
  `M_W : 𝒩(H) →L[ℝ] 𝒩(G)`, explicit Fourier characterization, adjoint duality `L_W^* = M_W`,
  unique minimal-norm extension theorem, and equivalence with Aronszajn orthogonal projection.

## Source correspondence

* `prelim.tex:54-70`:
  `SubgroupFourierDuality.weil_integral_fubini_of_section`,
  `SubgroupFourierDuality.weil_plancherel_norm_sq_eq`,
  `SubgroupFourierDuality.weil_ae_eq_inverseFourier_of_integrable`.
* `prelim.tex:113-123`, `appendix.tex:109-145`: `restrictedKernel`, `restrictedSpectralDensity`,
  `IsStationaryKernel.restrictSubgroup`, `memLp_top_restrictedSpectralDensity_of_count`.
* `prelim.tex:106-110, 171-173`, `appendix.tex:203-335`: `restrictOp`, `minimalNormExtLI`,
  `minimalNormExtOp`,
  `minimalNormExtOp_fHat_coset_ae`, `adjoint_restrictOp`, `minimalNormExtOp_unique_minimizer`,
  `minimalNormExtOp_restrictOp_eq_starProjection`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2608_04853

/-! ### 1. Subgroup Fubini Swap and `L²(G)` Plancherel Coset Identities -/

private lemma mk_out_mul_annihilator {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) :
    QuotientGroup.mk (ξH.out * ξPerp.1) = ξH := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ξPerp.2, mul_one]
  exact Quotient.out_eq' ξH

private lemma mk_out_inv_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    QuotientGroup.mk (ξH.out)⁻¹ = ξH⁻¹ := by
  rw [QuotientGroup.mk_inv]
  exact congrArg Inv.inv (Quotient.out_eq' ξH)

namespace SubgroupFourierDuality

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G}
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  (sys : SubgroupFourierDuality G H)

/-- Fiberwise Bochner integral over `dualAnnihilator H.toSubgroup` of any `ℝ`-Banach-valued map is
independent of the chosen coset representative `ξ₀` with `QuotientGroup.mk ξ₀ = ξH`. -/
theorem integral_annihilator_coset_eq_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : PontryaginDual (Multiplicative G) → E) {ξ₀ : PontryaginDual (Multiplicative G)}
    {ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup}
    (hξ : QuotientGroup.mk ξ₀ = ξH) :
    ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, Φ (ξ₀ * ξPerp.1) ∂sys.μPerp =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, Φ (ξH.out * ξPerp.1) ∂sys.μPerp := by
  let _ := sys.instHaarPerp
  have hmem : ξ₀⁻¹ * ξH.out ∈ PontryaginDual.dualAnnihilator H.toSubgroup := by
    rw [← QuotientGroup.leftRel_apply]
    exact Quotient.exact' (hξ.trans (Quotient.out_eq' ξH).symm)
  let η₀ : PontryaginDual.dualAnnihilator H.toSubgroup := ⟨ξ₀⁻¹ * ξH.out, hmem⟩
  have hshift := integral_mul_left_eq_self
    (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξ₀ * ξPerp.1)) (μ := sys.μPerp) η₀
  have hfun : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξ₀ * (η₀ * ξPerp).1)) =
      fun ξPerp ↦ Φ (ξH.out * ξPerp.1) := by
    ext ξPerp
    change Φ (ξ₀ * ((ξ₀⁻¹ * ξH.out) * ξPerp.1)) = Φ (ξH.out * ξPerp.1)
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rwa [hfun, eq_comm] at hshift

/-- Any property holding `systemG.μDual`-almost everywhere on `PontryaginDual (Multiplicative G)`
holds `μPerp`-almost everywhere along almost every coset `ξH`. -/
theorem ae_fibers_of_ae {P : PontryaginDual (Multiplicative G) → Prop}
    (hP : ∀ᵐ ξ ∂sys.systemG.μDual, P ξ) :
    ∀ᵐ ξH ∂sys.systemH.μDual,
      ∀ᵐ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ∂sys.μPerp,
        P (ξH.out * ξPerp.1) := by
  rw [ae_iff] at hP
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null hP
  let ind : PontryaginDual (Multiplicative G) → ℝ≥0∞ := N.indicator fun _ ↦ 1
  have hN_lin : AEMeasurable ind sys.systemG.μDual := (measurable_const.indicator hNm).aemeasurable
  obtain ⟨hfib_m, hout_m, hweil⟩ := sys.weil_lintegral hN_lin
  have hzero : ∫⁻ ξ, ind ξ ∂sys.systemG.μDual = 0 := by simp [ind, lintegral_indicator hNm, hN0]
  have hzero_ae := (lintegral_eq_zero_iff' hout_m).mp (hweil.symm.trans hzero)
  filter_upwards [hzero_ae, hfib_m] with ξH hξH hm_fib
  filter_upwards [(lintegral_eq_zero_iff' hm_fib).mp hξH] with ξPerp hξPerp
  by_contra hnot
  simp [ind, Set.indicator_of_mem (hNsub hnot)] at hξPerp

/-- For any coset section `σ` whose product multiplication map `(ξH, ξPerp) ↦ σ ξH * ξPerp.1` is
jointly measurable, that map is measure-preserving from `systemH.μDual.prod μPerp` to
`systemG.μDual`. -/
theorem measurePreserving_section_mul
    {σ : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) →
      PontryaginDual (Multiplicative G)}
    (hσ_mul : Measurable (fun p :
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ×
        PontryaginDual.dualAnnihilator H.toSubgroup ↦ σ p.1 * p.2.1))
    (hσ_mk : ∀ ξH, QuotientGroup.mk (σ ξH) = ξH) :
    MeasurePreserving
      (fun p : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ×
        PontryaginDual.dualAnnihilator H.toSubgroup ↦ σ p.1 * p.2.1)
      (sys.systemH.μDual.prod sys.μPerp) sys.systemG.μDual := by
  let _ := sys.systemH.instSigmaFiniteDual
  let _ := sys.instSigmaFinitePerp
  let m := fun p :
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ×
        PontryaginDual.dualAnnihilator H.toSubgroup ↦ σ p.1 * p.2.1
  refine ⟨hσ_mul, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hσ_mul hS]
  let ind : PontryaginDual (Multiplicative G) → ℝ≥0∞ := S.indicator fun _ ↦ 1
  have hind : Measurable ind := measurable_const.indicator hS
  have hprod : (sys.systemH.μDual.prod sys.μPerp) (m ⁻¹' S) =
      ∫⁻ p, ind (m p) ∂(sys.systemH.μDual.prod sys.μPerp) := by
    change _ = ∫⁻ p, (m ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂_
    have hmS : MeasurableSet (m ⁻¹' S) := hS.preimage hσ_mul
    simp [lintegral_indicator hmS]
  rw [hprod, lintegral_prod (fun p ↦ ind (m p)) (hind.comp hσ_mul).aemeasurable]
  simp_rw [m, fun ξH ↦ sys.lintegral_annihilator_coset_eq ind (hσ_mk ξH)]
  rw [← (sys.weil_lintegral hind.aemeasurable).2.2]
  simp [ind, lintegral_indicator hS]

/-- Fubini decomposition of `∫_{Ĝ} Φ` in both iterated integration orders along any coset section
`σ` with jointly measurable multiplication map `(ξH, ξPerp) ↦ σ ξH * ξPerp.1`. -/
theorem weil_integral_fubini_of_measurable_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : PontryaginDual (Multiplicative G) → E}
    {σ : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) →
      PontryaginDual (Multiplicative G)}
    (hσ_mul : Measurable (fun p :
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ×
        PontryaginDual.dualAnnihilator H.toSubgroup ↦ σ p.1 * p.2.1))
    (hσ_mk : ∀ ξH, QuotientGroup.mk (σ ξH) = ξH) (hΦ : Integrable Φ sys.systemG.μDual) :
    Integrable
      (fun p : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ×
        PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (σ p.1 * p.2.1))
      (sys.systemH.μDual.prod sys.μPerp) ∧
    ∫ ξ, Φ ξ ∂sys.systemG.μDual =
      ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (σ ξH * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual ∧
    ∫ ξ, Φ ξ ∂sys.systemG.μDual =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        ∫ ξH, Φ (σ ξH * ξPerp.1) ∂sys.systemH.μDual ∂sys.μPerp := by
  let _ := sys.systemH.instSigmaFiniteDual
  let _ := sys.instSigmaFinitePerp
  have hmp := sys.measurePreserving_section_mul hσ_mul hσ_mk
  have hint : Integrable
      (fun p : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ×
        PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (σ p.1 * p.2.1))
      (sys.systemH.μDual.prod sys.μPerp) := by
    rw [← hmp.map_eq] at hΦ
    exact (integrable_map_measure hΦ.aestronglyMeasurable hσ_mul.aemeasurable).mp hΦ
  have heq : ∫ ξ, Φ ξ ∂sys.systemG.μDual =
      ∫ p, Φ (σ p.1 * p.2.1) ∂(sys.systemH.μDual.prod sys.μPerp) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hσ_mul.aemeasurable (hmp.map_eq.symm ▸ hΦ.aestronglyMeasurable)
  exact ⟨hint, heq.trans (integral_prod _ hint), heq.trans (integral_prod_symm _ hint)⟩

/-- Fubini decomposition of `∫_{Ĝ} Φ` in both iterated orders along any measurable coset section
`σ` when multiplication on `PontryaginDual (Multiplicative G)` is jointly measurable. -/
theorem weil_integral_fubini_of_section [MeasurableMul₂ (PontryaginDual (Multiplicative G))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : PontryaginDual (Multiplicative G) → E}
    {σ : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) →
      PontryaginDual (Multiplicative G)}
    (hσ : Measurable σ) (hσ_mk : ∀ ξH, QuotientGroup.mk (σ ξH) = ξH)
    (hΦ : Integrable Φ sys.systemG.μDual) :
    Integrable
      (fun p : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ×
        PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (σ p.1 * p.2.1))
      (sys.systemH.μDual.prod sys.μPerp) ∧
    ∫ ξ, Φ ξ ∂sys.systemG.μDual =
      ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (σ ξH * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual ∧
    ∫ ξ, Φ ξ ∂sys.systemG.μDual =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        ∫ ξH, Φ (σ ξH * ξPerp.1) ∂sys.systemH.μDual ∂sys.μPerp :=
  sys.weil_integral_fubini_of_measurable_mul
    ((hσ.comp measurable_fst).mul (continuous_subtype_val.measurable.comp measurable_snd))
    hσ_mk hΦ

/-- Complex `L²(G)` Plancherel inner product decomposed along cosets of
`dualAnnihilator H.toSubgroup`. -/
theorem weil_plancherel_inner_eq (f g : Lp ℂ 2 sys.systemG.μA) :
    ⟪f, g⟫_ℂ = ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      ⟪(sys.systemG.plancherel f : PontryaginDual (Multiplicative G) → ℂ) (ξH.out * ξPerp.1),
        (sys.systemG.plancherel g : PontryaginDual (Multiplicative G) → ℂ)
          (ξH.out * ξPerp.1)⟫_ℂ ∂sys.μPerp ∂sys.systemH.μDual := by
  rw [← sys.systemG.plancherel.inner_map_map f g, MeasureTheory.L2.inner_def]
  exact (sys.weil_integral (MeasureTheory.L2.integrable_inner _ _)).2.2

/-- Complex `L²(G)` Plancherel squared norm decomposed along cosets of
`dualAnnihilator H.toSubgroup`. -/
theorem weil_plancherel_norm_sq_eq (f : Lp ℂ 2 sys.systemG.μA) :
    ‖f‖ ^ 2 = ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      ‖(sys.systemG.plancherel f : PontryaginDual (Multiplicative G) → ℂ)
        (ξH.out * ξPerp.1)‖ ^ 2 ∂sys.μPerp ∂sys.systemH.μDual := by
  have hsq : ‖f‖ ^ 2 = ∫ ξ,
      ‖(sys.systemG.plancherel f : PontryaginDual (Multiplicative G) → ℂ) ξ‖ ^ 2
        ∂sys.systemG.μDual := by
    rw [← sys.systemG.plancherel.norm_map f, norm_sq_eq_re_inner (𝕜 := ℂ),
      MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (norm_sq_eq_re_inner _).symm)
  have hint := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (sys.systemG.plancherel f))
  exact hsq.trans (sys.weil_integral_real hint).2.2

/-- Real `L²(G)` Plancherel inner product decomposed along cosets of
`dualAnnihilator H.toSubgroup`. -/
theorem weil_plancherelReal_inner_eq (f g : Lp ℝ 2 sys.systemG.μA) :
    ⟪f, g⟫_ℝ = RCLike.re (∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      ⟪(sys.systemG.plancherelReal f : PontryaginDual (Multiplicative G) → ℂ) (ξH.out * ξPerp.1),
        (sys.systemG.plancherelReal g : PontryaginDual (Multiplicative G) → ℂ)
          (ξH.out * ξPerp.1)⟫_ℂ ∂sys.μPerp ∂sys.systemH.μDual) := by
  have hre : ⟪f, g⟫_ℝ =
      RCLike.re ⟪sys.systemG.lpRealToComplex f, sys.systemG.lpRealToComplex g⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [sys.systemG.lpRealToComplex_ae_eq f,
      sys.systemG.lpRealToComplex_ae_eq g] with x hf hg
    rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, Complex.conj_ofReal,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  simp_rw [sys.systemG.plancherelReal_def]
  rw [hre, sys.weil_plancherel_inner_eq]

/-- Real `L²(G)` Plancherel squared norm decomposed along cosets of
`dualAnnihilator H.toSubgroup`. -/
theorem weil_plancherelReal_norm_sq_eq (f : Lp ℝ 2 sys.systemG.μA) :
    ‖f‖ ^ 2 = ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      ‖(sys.systemG.plancherelReal f : PontryaginDual (Multiplicative G) → ℂ)
        (ξH.out * ξPerp.1)‖ ^ 2 ∂sys.μPerp ∂sys.systemH.μDual := by
  simp_rw [sys.systemG.plancherelReal_def]
  rw [← sys.systemG.lpRealToComplex.norm_map f]
  exact sys.weil_plancherel_norm_sq_eq (sys.systemG.lpRealToComplex f)

/-- For `f ∈ L²(G)` whose Plancherel transform is integrable on `Ĝ`, `f` agrees almost everywhere
with its iterated coset Fourier inversion integral. -/
theorem weil_ae_eq_inverseFourier_of_integrable (f : Lp ℂ 2 sys.systemG.μA)
    (hf1 : Integrable (sys.systemG.plancherel f : PontryaginDual (Multiplicative G) → ℂ)
      sys.systemG.μDual) :
    (f : G → ℂ) =ᵐ[sys.systemG.μA] fun x ↦
      ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        (sys.systemG.plancherel f : PontryaginDual (Multiplicative G) → ℂ) (ξH.out * ξPerp.1) *
          ((ξH.out * ξPerp.1) (Multiplicative.ofAdd x) : ℂ) ∂sys.μPerp ∂sys.systemH.μDual := by
  have hinv := sys.systemG.ae_eq_inverseFourier_of_integrable (sys.systemG.plancherel f) hf1
  rw [LinearIsometryEquiv.symm_apply_apply] at hinv
  refine hinv.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  have hprod : Integrable (fun ξ : PontryaginDual (Multiplicative G) ↦
      (sys.systemG.plancherel f : PontryaginDual (Multiplicative G) → ℂ) ξ *
        (ξ (Multiplicative.ofAdd x) : ℂ)) sys.systemG.μDual :=
    hf1.norm.mono' (hf1.aestronglyMeasurable.mul
      (TauCeti.PontryaginDual.continuous_coe_eval_const _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  exact (sys.weil_integral hprod).2.2

end SubgroupFourierDuality

/-! ### 2. Restricted Stationary Kernel and Spectral Density on a Closed Subgroup -/

section RestrictedKernelDef

variable {G : Type*} [AddCommGroup G]

/-- Restriction `k_H : H → H → ℝ` of a kernel `k : G → G → ℝ` to an additive subgroup `H`. -/
def restrictedKernel (H : AddSubgroup G) (k : G → G → ℝ) (x y : H) : ℝ :=
  k x y

theorem restrictedKernel_def (H : AddSubgroup G) (k : G → G → ℝ) :
    restrictedKernel H k = fun x y : H ↦ k x y := by rfl

@[simp]
theorem restrictedKernel_apply (H : AddSubgroup G) (k : G → G → ℝ) (x y : H) :
    restrictedKernel H k x y = k x y := by rfl

end RestrictedKernelDef

section RestrictedSpectralDensity

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G}
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]

/-- Spectral density `k̂_H(ξ_H) = ∫_{H^⊥} k̂(ξ_H + ξ^⊥) dξ^⊥` of the restricted kernel on `H`. -/
def restrictedSpectralDensity (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) : ℝ :=
  ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, kHat (ξH.out * ξPerp.1) ∂sys.μPerp

theorem restrictedSpectralDensity_def (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    restrictedSpectralDensity sys kHat ξH =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, kHat (ξH.out * ξPerp.1) ∂sys.μPerp :=
  by rfl

/-- Representative-independence of `restrictedSpectralDensity`: any `ξ₀` with
`QuotientGroup.mk ξ₀ = ξH` computes the same fiber integral over `H^⊥`. -/
theorem restrictedSpectralDensity_coset_eq (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ) {ξ₀ : PontryaginDual (Multiplicative G)}
    {ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup}
    (hξ : QuotientGroup.mk ξ₀ = ξH) :
    restrictedSpectralDensity sys kHat ξH =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, kHat (ξ₀ * ξPerp.1) ∂sys.μPerp := by
  rw [restrictedSpectralDensity_def, ← sys.integral_annihilator_coset_eq_real kHat hξ]

@[simp]
theorem restrictedSpectralDensity_mk (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ) (ξ : PontryaginDual (Multiplicative G)) :
    restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, kHat (ξ * ξPerp.1) ∂sys.μPerp :=
  restrictedSpectralDensity_coset_eq sys kHat rfl

variable (sys : SubgroupFourierDuality G H) {k : G → G → ℝ}
  {kHat : PontryaginDual (Multiplicative G) → ℝ}

/-- For a stationary kernel on `G`, `restrictedSpectralDensity sys kHat` is integrable on
`Ĝ / H^⊥`. -/
theorem integrable_restrictedSpectralDensity (hk : IsStationaryKernel sys.systemG k kHat) :
    Integrable (restrictedSpectralDensity sys kHat) sys.systemH.μDual :=
  (sys.weil_integral_real hk.integrable_kHat).2.1

/-- For a stationary kernel on `G`, `restrictedSpectralDensity sys kHat` belongs to `L¹(Ĥ)`. -/
theorem memLp_one_restrictedSpectralDensity (hk : IsStationaryKernel sys.systemG k kHat) :
    MemLp (restrictedSpectralDensity sys kHat) 1 sys.systemH.μDual :=
  memLp_one_iff_integrable.mpr (integrable_restrictedSpectralDensity sys hk)

/-- The `L¹` integral of `restrictedSpectralDensity` over `Ĝ / H^⊥` equals `∫_{Ĝ} k̂`. -/
theorem integral_restrictedSpectralDensity_eq (hk : IsStationaryKernel sys.systemG k kHat) :
    ∫ ξH, restrictedSpectralDensity sys kHat ξH ∂sys.systemH.μDual =
      ∫ ξ, kHat ξ ∂sys.systemG.μDual :=
  (sys.weil_integral_real hk.integrable_kHat).2.2.symm

/-- For a stationary kernel on `G`, `restrictedSpectralDensity sys kHat` is almost everywhere
nonnegative on `Ĝ / H^⊥`. -/
theorem ae_nonneg_restrictedSpectralDensity (hk : IsStationaryKernel sys.systemG k kHat) :
    0 ≤ᵐ[sys.systemH.μDual] restrictedSpectralDensity sys kHat := by
  filter_upwards [sys.ae_fibers_of_ae hk.ae_nonneg] with ξH hnn
  rw [Pi.zero_apply, restrictedSpectralDensity_def]
  exact integral_nonneg_of_ae hnn

/-- For a stationary kernel on `G`, `restrictedSpectralDensity sys kHat` is almost everywhere
inversion-symmetric on `Ĝ / H^⊥`. -/
theorem ae_inv_restrictedSpectralDensity (hk : IsStationaryKernel sys.systemG k kHat) :
    (fun ξH ↦ restrictedSpectralDensity sys kHat ξH⁻¹) =ᵐ[sys.systemH.μDual]
      restrictedSpectralDensity sys kHat := by
  let _ := sys.instInvInvariantPerp
  filter_upwards [sys.ae_fibers_of_ae hk.ae_inv] with ξH hinv
  rw [restrictedSpectralDensity_coset_eq sys kHat (mk_out_inv_eq ξH), restrictedSpectralDensity_def,
    ← integral_inv_eq_self
      (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ kHat ((ξH.out)⁻¹ * ξPerp.1))
      sys.μPerp]
  refine integral_congr_ae (hinv.mono fun ξPerp hξPerp ↦ ?_)
  change kHat ((ξH.out)⁻¹ * (ξPerp.1)⁻¹) = kHat (ξH.out * ξPerp.1)
  rw [← mul_inv, hξPerp]

/-- Bochner spectral integral representation of `restrictedKernel H k` on `H` in terms of
`restrictedSpectralDensity sys kHat`. -/
theorem restrictedKernel_eq_integral (hk : IsStationaryKernel sys.systemG k kHat) (x y : H) :
    (restrictedKernel H k x y : ℂ) =
      ∫ ξH, (restrictedSpectralDensity sys kHat ξH : ℂ) *
        (quotCharEval ξH (x - y) : ℂ) ∂sys.systemH.μDual := by
  rw [restrictedKernel_apply, hk.integral_eq (x : G) (y : G)]
  simp_rw [(AddSubgroup.coe_sub H x y).symm]
  have hΦ_int : Integrable (fun ξ : PontryaginDual (Multiplicative G) ↦
      (kHat ξ : ℂ) * (ξ (Multiplicative.ofAdd ((x - y : H) : G)) : ℂ)) sys.systemG.μDual :=
    hk.integrable_kHat.norm.mono' (hk.integrable_kHat.ofReal.aestronglyMeasurable.mul
      (TauCeti.PontryaginDual.continuous_coe_eval_const _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one])
  rw [(sys.weil_integral hΦ_int).2.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξH ↦ ?_)
  have hchar (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) :
      ((ξH.out * ξPerp.1) (Multiplicative.ofAdd ((x - y : H) : G)) : ℂ) =
        (quotCharEval ξH (x - y) : ℂ) :=
    congrArg Subtype.val (quotCharEval_mul_annihilator ξH ξPerp (x - y))
  simp_rw [hchar, integral_mul_const, integral_complex_ofReal, restrictedSpectralDensity_def]

/-- Under `restrictedSpectralDensity sys kHat ∈ L^∞(Ĥ)`, the subgroup restriction
`restrictedKernel H k` is a stationary kernel on `H` with spectral density
`restrictedSpectralDensity sys kHat`, so `StationaryRKHS` embeds continuously into `L²(H)`. -/
theorem IsStationaryKernel.restrictSubgroup (hk : IsStationaryKernel sys.systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual) :
    IsStationaryKernel sys.systemH (restrictedKernel H k) (restrictedSpectralDensity sys kHat) where
  isKernel := by
    obtain ⟨H₀, i1, i2, i3, Φ₀, hΦ₀⟩ := hk.isKernel
    exact ⟨H₀, i1, i2, i3, fun x : H ↦ Φ₀ x, fun x y ↦ hΦ₀ x y⟩
  memLp_one := memLp_one_restrictedSpectralDensity sys hk
  memLp_top := hkH_top
  ae_nonneg := ae_nonneg_restrictedSpectralDensity sys hk
  integral_eq := restrictedKernel_eq_integral sys hk

/-- When both `systemG.μDual` and `μPerp` are counting measure (the discrete-dual setting of
compact `G`), `0 ≤ restrictedSpectralDensity sys kHat ξH ≤ ∫ ξ, kHat ξ ∂systemG.μDual` for every
coset `ξH`. -/
theorem restrictedSpectralDensity_le_integral_of_count (hk : IsStationaryKernel sys.systemG k kHat)
    (hG_count : sys.systemG.μDual = Measure.count) (hPerp_count : sys.μPerp = Measure.count)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    0 ≤ restrictedSpectralDensity sys kHat ξH ∧
      restrictedSpectralDensity sys kHat ξH ≤ ∫ ξ, kHat ξ ∂sys.systemG.μDual := by
  have hnn_all : ∀ ξ, 0 ≤ kHat ξ := fun ξ ↦ by
    by_contra hlt
    have h0 : (Measure.count : Measure (PontryaginDual (Multiplicative G)))
        {η | ¬ 0 ≤ kHat η} = 0 := hG_count ▸ ae_iff.mp hk.ae_nonneg
    exact Set.nonempty_iff_ne_empty.mp ⟨ξ, hlt⟩ (Measure.count_eq_zero_iff.mp h0)
  have hG_int : Integrable kHat Measure.count := hG_count ▸ hk.integrable_kHat
  have hk_eq_mk : kHat = hG_int.aestronglyMeasurable.mk kHat := funext fun ξ ↦ by
    by_contra hne
    have h0 := ae_iff.mp hG_int.aestronglyMeasurable.ae_eq_mk
    exact Set.nonempty_iff_ne_empty.mp ⟨ξ, hne⟩ (Measure.count_eq_zero_iff.mp h0)
  have hk_meas : Measurable kHat :=
    hk_eq_mk ▸ hG_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ⟨by rw [restrictedSpectralDensity_def]; exact integral_nonneg fun _ ↦ hnn_all _, ?_⟩
  let ι : PontryaginDual.dualAnnihilator H.toSubgroup → PontryaginDual (Multiplicative G) :=
    fun ξPerp ↦ ξH.out * ξPerp.1
  have hι_inj : Function.Injective ι := fun _ _ hab ↦ Subtype.ext (mul_left_cancel hab)
  have hlin_le : (∫⁻ ξPerp, ENNReal.ofReal (kHat (ι ξPerp)) ∂Measure.count) ≤
      ∫⁻ ξ, ENNReal.ofReal (kHat ξ) ∂Measure.count := by
    rw [lintegral_count, lintegral_count]
    exact tsum_comp_le_tsum_of_injective hι_inj (fun ξ ↦ ENNReal.ofReal (kHat ξ))
  have hlin_fin : ∫⁻ ξ, ENNReal.ofReal (kHat ξ) ∂Measure.count < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn_all)).mp hG_int.hasFiniteIntegral
  have hfib_m : AEStronglyMeasurable (fun ξPerp ↦ kHat (ι ξPerp)) Measure.count :=
    (hk_meas.comp (continuous_const.mul continuous_subtype_val).measurable).aestronglyMeasurable
  rw [restrictedSpectralDensity_def, hPerp_count, hG_count,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ hnn_all _) hfib_m,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_all)
      hG_int.aestronglyMeasurable]
  exact ENNReal.toReal_mono hlin_fin.ne hlin_le

/-- When both `systemG.μDual` and `μPerp` are counting measure, `restrictedSpectralDensity sys kHat`
automatically belongs to `L^∞(Ĥ)`. -/
theorem memLp_top_restrictedSpectralDensity_of_count (hk : IsStationaryKernel sys.systemG k kHat)
    (hG_count : sys.systemG.μDual = Measure.count) (hPerp_count : sys.μPerp = Measure.count) :
    MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual := by
  refine memLp_top_of_bound (integrable_restrictedSpectralDensity sys hk).aestronglyMeasurable
    (∫ ξ, kHat ξ ∂sys.systemG.μDual) (Filter.Eventually.of_forall fun ξH ↦ ?_)
  obtain ⟨h0, hle⟩ := restrictedSpectralDensity_le_integral_of_count sys hk hG_count hPerp_count ξH
  rwa [Real.norm_of_nonneg h0]

private lemma ae_kHat_eq_zero_of_restrictedSpectralDensity_eq_zero
    (hk : IsStationaryKernel sys.systemG k kHat) :
    ∀ᵐ ξ ∂sys.systemG.μDual,
      restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) = 0 → kHat ξ = 0 := by
  let kHat₀ := hk.memLp_one.aestronglyMeasurable.mk kHat
  have hk_eq : kHat =ᵐ[sys.systemG.μDual] kHat₀ := hk.memLp_one.aestronglyMeasurable.ae_eq_mk
  have hk₀_m : Measurable kHat₀ :=
    hk.memLp_one.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hkH_int := integrable_restrictedSpectralDensity sys hk
  let kHatH₀ := hkH_int.aestronglyMeasurable.mk (restrictedSpectralDensity sys kHat)
  have hkH_eq : restrictedSpectralDensity sys kHat =ᵐ[sys.systemH.μDual] kHatH₀ :=
    hkH_int.aestronglyMeasurable.ae_eq_mk
  have hkH₀_m : Measurable kHatH₀ :=
    hkH_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let T : Set (PontryaginDual (Multiplicative G)) :=
    {ξ | kHatH₀ (QuotientGroup.mk ξ) = 0} ∩ {ξ | kHat₀ ξ ≠ 0}
  have hTm : MeasurableSet T :=
    ((hkH₀_m.comp continuous_quotient_mk'.measurable) (measurableSet_singleton 0)).inter
      (hk₀_m (measurableSet_singleton 0)).compl
  let ind : PontryaginDual (Multiplicative G) → ℝ≥0∞ := T.indicator fun _ ↦ 1
  have hind_m : AEMeasurable ind sys.systemG.μDual := (measurable_const.indicator hTm).aemeasurable
  have hw := (sys.weil_lintegral hind_m).2.2
  obtain ⟨hK_fib, -, -⟩ := sys.weil_integral_real hk.integrable_kHat
  have hfib0 : ∀ᵐ ξH ∂sys.systemH.μDual,
      (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        ind (ξH.out * ξPerp.1) ∂sys.μPerp) = 0 := by
    filter_upwards [hkH_eq, hK_fib, sys.ae_fibers_of_ae hk.ae_nonneg,
      sys.ae_fibers_of_ae hk_eq] with ξH hh hK hnn heq
    by_cases h0 : kHatH₀ ξH = 0
    · have hK_z := (integral_eq_zero_iff_of_nonneg_ae hnn hK).mp (hh.trans h0)
      have hind_z : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
          ind (ξH.out * ξPerp.1)) =ᵐ[sys.μPerp] fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [hK_z, heq] with ξPerp hz h1
        exact Set.indicator_of_notMem (fun (hmem : _ ∈ T) ↦ hmem.2 (h1.symm.trans hz)) _
      rw [lintegral_congr_ae hind_z, lintegral_zero]
    · have hind_z (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) :
          ind (ξH.out * ξPerp.1) = 0 :=
        Set.indicator_of_notMem
          (fun (hmem : _ ∈ T) ↦ h0 (by
            have hm1 : kHatH₀ (QuotientGroup.mk (ξH.out * ξPerp.1)) = 0 := hmem.1
            rwa [mk_out_mul_annihilator] at hm1)) _
      simp_rw [hind_z, lintegral_zero]
  have hT0 : sys.systemG.μDual T = 0 := by
    have hlin : ∫⁻ ξ, ind ξ ∂sys.systemG.μDual = sys.systemG.μDual T := by
      simp [ind, lintegral_indicator hTm]
    rw [← hlin, hw, lintegral_congr_ae hfib0, lintegral_zero]
  have hae_notT : ∀ᵐ ξ ∂sys.systemG.μDual, ξ ∉ T := ae_iff.mpr (by simpa using hT0)
  filter_upwards [hk_eq, sys.ae_comp_mk_of_ae hkH_eq, hae_notT] with ξ h1 h2 hnot hkH_z
  exact h1.trans (by_contra fun hne ↦ hnot ⟨h2.symm.trans hkH_z, hne⟩)

end RestrictedSpectralDensity

/-! ### 3. Subgroup Restriction Operator `restrictOp` (`L_W`) -/

section FourierConstructionHelpers

variable {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle} {sys₀ : FourierDualityPair A Dual pair}
  {k₀ : A → A → ℝ} {kHat₀ : Dual → ℝ}

private lemma stationaryRKHS_ext_fHat_ae {hk₀ : IsStationaryKernel sys₀ k₀ kHat₀}
    {f g : StationaryRKHS hk₀} (h : f.fHat =ᵐ[sys₀.μDual] g.fHat) : f = g := by
  have hLp : sys₀.plancherelReal f.toSpectral.toLp = sys₀.plancherelReal g.toSpectral.toLp :=
    Lp.ext (by simpa only [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def] using h)
  exact StationaryRKHS.ext_toSpectral (SpectralRKHS.ext_toLp (sys₀.plancherelReal.injective hLp))

private lemma stationaryRKHS_fHat_add_ae {hk₀ : IsStationaryKernel sys₀ k₀ kHat₀}
    (f g : StationaryRKHS hk₀) :
    (f + g).fHat =ᵐ[sys₀.μDual] fun ξ ↦ f.fHat ξ + g.fHat ξ := by
  filter_upwards [Lp.coeFn_add (sys₀.plancherelReal f.toSpectral.toLp)
    (sys₀.plancherelReal g.toSpectral.toLp)] with ξ hsum
  simp only [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, StationaryRKHS.toSpectral_add,
    SpectralRKHS.toLp_add, map_add, hsum, Pi.add_apply]

private lemma stationaryRKHS_fHat_smul_ae {hk₀ : IsStationaryKernel sys₀ k₀ kHat₀}
    (c : ℝ) (f : StationaryRKHS hk₀) :
    (c • f).fHat =ᵐ[sys₀.μDual] fun ξ ↦ (c : ℂ) * f.fHat ξ := by
  filter_upwards [Lp.coeFn_smul c (sys₀.plancherelReal f.toSpectral.toLp)] with ξ hsm
  simp only [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, StationaryRKHS.toSpectral_smul,
    SpectralRKHS.toLp_smul, map_smul, hsm, Pi.smul_apply, Complex.real_smul]

private lemma stationaryRKHS_vanish_ae {hk₀ : IsStationaryKernel sys₀ k₀ kHat₀}
    (f : StationaryRKHS hk₀) :
    ∀ᵐ ξ ∂sys₀.μDual, kHat₀ ξ = 0 → f.fHat ξ = 0 := by
  simpa only [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def] using f.toSpectral.vanish_ae

private lemma stationaryRKHS_integrable_div {hk₀ : IsStationaryKernel sys₀ k₀ kHat₀}
    (f : StationaryRKHS hk₀) :
    Integrable (fun ξ ↦ ‖f.fHat ξ‖ ^ 2 / kHat₀ ξ) sys₀.μDual := by
  simpa only [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def] using f.toSpectral.integrable_div

private lemma stationaryRKHS_aestronglyMeasurable_fHat {hk₀ : IsStationaryKernel sys₀ k₀ kHat₀}
    (f : StationaryRKHS hk₀) :
    AEStronglyMeasurable f.fHat sys₀.μDual := by
  rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def]
  exact Lp.aestronglyMeasurable _

private lemma stationaryRKHS_fHat_inv_ae_eq_star {hk₀ : IsStationaryKernel sys₀ k₀ kHat₀}
    (f : StationaryRKHS hk₀) :
    (fun ξ ↦ f.fHat ξ⁻¹) =ᵐ[sys₀.μDual] fun ξ ↦ star (f.fHat ξ) := by
  simpa only [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, StationaryRKHS.toLp_def] using
    sys₀.plancherelReal_inv_ae_eq_star f.toLp

private lemma exists_stationaryRKHS_of_fHat (hk₀ : IsStationaryKernel sys₀ k₀ kHat₀)
    (φ : Dual → ℂ) (hφ2 : MemLp φ 2 sys₀.μDual)
    (hφ_inv : (fun ξ ↦ φ ξ⁻¹) =ᵐ[sys₀.μDual] fun ξ ↦ star (φ ξ))
    (hφ_van : ∀ᵐ ξ ∂sys₀.μDual, kHat₀ ξ = 0 → φ ξ = 0)
    (hφ_div : Integrable (fun ξ ↦ ‖φ ξ‖ ^ 2 / kHat₀ ξ) sys₀.μDual) :
    ∃ f : StationaryRKHS hk₀, f.fHat =ᵐ[sys₀.μDual] φ := by
  let _ := sys₀.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys₀.μDual sys₀.μDual :=
    Measure.measurePreserving_inv sys₀.μDual
  have hLp_inv : (fun ξ ↦ (hφ2.toLp φ : Dual → ℂ) ξ⁻¹) =ᵐ[sys₀.μDual]
      fun ξ ↦ star ((hφ2.toLp φ : Dual → ℂ) ξ) := by
    filter_upwards [hφ2.coeFn_toLp.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
      hφ2.coeFn_toLp, hφ_inv] with ξ h1 h2 h3
    dsimp only [Function.comp_def] at h1
    rw [h1, h2, h3]
  obtain ⟨u, hu⟩ := sys₀.exists_plancherelReal_eq_of_inv_ae_eq_star (hφ2.toLp φ) hLp_inv
  have hvan : ∀ᵐ ξ ∂sys₀.μDual, kHat₀ ξ = 0 → (sys₀.plancherelReal u : Dual → ℂ) ξ = 0 := by
    filter_upwards [hφ2.coeFn_toLp, hφ_van] with ξ hξ hv hk0
    rw [hu, hξ, hv hk0]
  have hdiv : Integrable (fun ξ ↦ ‖(sys₀.plancherelReal u : Dual → ℂ) ξ‖ ^ 2 / kHat₀ ξ)
      sys₀.μDual :=
    hφ_div.congr (hφ2.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hu, hξ])
  refine ⟨⟨⟨u, hvan, hdiv⟩⟩, ?_⟩
  rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, hu]
  exact hφ2.coeFn_toLp

private lemma fiber_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℂ} {K : α → ℝ} (hF_int : Integrable F μ) (hK_int : Integrable K μ)
    (hK_nn : 0 ≤ᵐ[μ] K) (hvan : ∀ᵐ a ∂μ, K a = 0 → F a = 0)
    (hdiv_int : Integrable (fun a ↦ ‖F a‖ ^ 2 / K a) μ) :
    (∫ a, K a ∂μ = 0 → ∫ a, F a ∂μ = 0) ∧
      ‖∫ a, F a ∂μ‖ ^ 2 / (∫ a, K a ∂μ) ≤ ∫ a, ‖F a‖ ^ 2 / K a ∂μ := by
  have hzero_imp : ∫ a, K a ∂μ = 0 → ∫ a, F a ∂μ = 0 := fun hK0 ↦ by
    have hK_ae0 : K =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hK_nn hK_int).mp hK0
    have hF_ae0 : F =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hK_ae0, hvan] with a ha hv; exact hv ha
    rw [integral_congr_ae hF_ae0, integral_zero]
  refine ⟨hzero_imp, ?_⟩
  by_cases hK0 : ∫ a, K a ∂μ = 0
  · rw [hzero_imp hK0, norm_zero, zero_pow two_ne_zero, zero_div]
    exact integral_nonneg_of_ae (hK_nn.mono fun _ ha ↦ div_nonneg (sq_nonneg _) ha)
  · have hK_pos : 0 < ∫ a, K a ∂μ := lt_of_le_of_ne (integral_nonneg_of_ae hK_nn) (Ne.symm hK0)
    rw [div_le_iff₀ hK_pos]
    let uFun : α → ℝ := fun a ↦ ‖F a‖ / Real.sqrt (K a)
    let vFun : α → ℝ := fun a ↦ Real.sqrt (K a)
    have hv_meas : AEStronglyMeasurable vFun μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hK_int.aestronglyMeasurable
    have hu_meas : AEStronglyMeasurable uFun μ :=
      ((measurable_fst.div measurable_snd).comp_aemeasurable
        (hF_int.aestronglyMeasurable.norm.aemeasurable.prodMk
          hv_meas.aemeasurable)).aestronglyMeasurable
    have hu_lp : MemLp uFun 2 μ := (memLp_two_iff_integrable_sq hu_meas).mpr
      (hdiv_int.congr (hK_nn.mono fun a ha ↦ by
        dsimp only [uFun]; rw [div_pow, Real.sq_sqrt ha]))
    have hv_lp : MemLp vFun 2 μ := (memLp_two_iff_integrable_sq hv_meas).mpr
      (hK_int.congr (hK_nn.mono fun a ha ↦ (Real.sq_sqrt ha).symm))
    let u : Lp ℝ 2 μ := hu_lp.toLp uFun
    let v : Lp ℝ 2 μ := hv_lp.toLp vFun
    have hu_sq : ‖u‖ ^ 2 = ∫ a, ‖F a‖ ^ 2 / K a ∂μ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_lp.coeFn_toLp, hK_nn] with a ha hnn
      rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      dsimp only [uFun]; rw [div_pow, Real.sq_sqrt hnn]
    have hv_sq : ‖v‖ ^ 2 = ∫ a, K a ∂μ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv_lp.coeFn_toLp, hK_nn] with a ha hnn
      rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; exact Real.sq_sqrt hnn
    have hinner : ⟪u, v⟫_ℝ = ∫ a, ‖F a‖ ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_lp.coeFn_toLp, hv_lp.coeFn_toLp, hK_nn, hvan] with a hu_a hv_a hnn hv_f
      rw [hu_a, hv_a, RCLike.inner_apply, conj_trivial, mul_comm]
      dsimp only [uFun, vFun]
      by_cases hKa0 : K a = 0
      · rw [hKa0, Real.sqrt_zero, mul_zero, hv_f hKa0, norm_zero]
      · exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hKa0))).ne'
    have hbound : ‖∫ a, F a ∂μ‖ ≤ ‖u‖ * ‖v‖ :=
      (norm_integral_le_integral_norm F).trans (hinner ▸ real_inner_le_norm u v)
    calc ‖∫ a, F a ∂μ‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = (∫ a, ‖F a‖ ^ 2 / K a ∂μ) * ∫ a, K a ∂μ := by rw [mul_pow, hu_sq, hv_sq]

end FourierConstructionHelpers

section ExtFourierDef

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G}
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]

/-- Candidate Fourier transform `ξ ↦ ĝ(ξ + H^⊥) · (k̂(ξ) / k̂_H(ξ + H^⊥))` of the minimal-norm
extension of `g ∈ 𝒩(H)` to `𝒩(G)`, vanishing automatically where `k̂_H(ξ + H^⊥) = 0`. -/
def extFourierFun (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    {kH : H → H → ℝ} {kHatH : (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) → ℝ}
    {hkH : IsStationaryKernel sys.systemH kH kHatH}
    (g : StationaryRKHS hkH)
    (ξ : PontryaginDual (Multiplicative G)) : ℂ :=
  g.fHat (QuotientGroup.mk ξ) *
    ((kHat ξ : ℂ) / (restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) : ℂ))

theorem extFourierFun_def (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    {kH : H → H → ℝ} {kHatH : (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) → ℝ}
    {hkH : IsStationaryKernel sys.systemH kH kHatH}
    (g : StationaryRKHS hkH)
    (ξ : PontryaginDual (Multiplicative G)) :
    extFourierFun sys kHat g ξ =
      g.fHat (QuotientGroup.mk ξ) *
        ((kHat ξ : ℂ) / (restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) : ℂ)) := by rfl

private lemma extFourierFun_norm_sq_div (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    {kH : H → H → ℝ} {kHatH : (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) → ℝ}
    {hkH : IsStationaryKernel sys.systemH kH kHatH}
    (g : StationaryRKHS hkH)
    (ξ : PontryaginDual (Multiplicative G)) :
    ‖extFourierFun sys kHat g ξ‖ ^ 2 / kHat ξ =
      (‖g.fHat (QuotientGroup.mk ξ)‖ ^ 2 /
        restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) ^ 2) * kHat ξ := by
  rw [extFourierFun_def, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, mul_pow,
    div_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  by_cases hk0 : kHat ξ = 0
  · simp [hk0]
  · rw [mul_div_assoc, div_right_comm, sq (kHat ξ), mul_div_cancel_right₀ _ hk0,
      div_mul_eq_mul_div, mul_div_assoc']

end ExtFourierDef

section RestrictAndExtend

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G}
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  (sys : SubgroupFourierDuality G H) {k : G → G → ℝ}
  {kHat : PontryaginDual (Multiplicative G) → ℝ}
  (hk : IsStationaryKernel sys.systemG k kHat)
  (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual)

private lemma exists_restrict_stationaryRKHS (f : StationaryRKHS hk) :
    ∃ g : StationaryRKHS (hk.restrictSubgroup sys hkH_top),
      (g.fHat =ᵐ[sys.systemH.μDual]
        fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          f.fHat (ξH.out * ξPerp.1) ∂sys.μPerp) ∧
      ‖g‖ ≤ ‖f‖ := by
  let _ := sys.instInvInvariantPerp
  let hkH := hk.restrictSubgroup sys hkH_top
  let φ : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) → ℂ :=
    fun ξH ↦ ∫ ξPerp, f.fHat (ξH.out * ξPerp.1) ∂sys.μPerp
  obtain ⟨hF_fib, hφ_int, -⟩ := sys.weil_integral f.integrable_fHat
  obtain ⟨hK_fib, hkH_int, -⟩ := sys.weil_integral_real hk.integrable_kHat
  obtain ⟨hdiv_fib, hdiv_out_int, hdiv_eq⟩ :=
    sys.weil_integral_real (stationaryRKHS_integrable_div f)
  have hcs_ae : ∀ᵐ ξH ∂sys.systemH.μDual,
      (restrictedSpectralDensity sys kHat ξH = 0 → φ ξH = 0) ∧
      ‖φ ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH ≤
        ∫ ξPerp, ‖f.fHat (ξH.out * ξPerp.1)‖ ^ 2 / kHat (ξH.out * ξPerp.1) ∂sys.μPerp := by
    filter_upwards [hF_fib, hK_fib, sys.ae_fibers_of_ae hk.ae_nonneg,
      sys.ae_fibers_of_ae (stationaryRKHS_vanish_ae f), hdiv_fib] with ξH hF hK hnn hvan hdiv
    exact fiber_cauchy_schwarz hF hK hnn hvan hdiv
  have hvan_ae := hcs_ae.mono fun _ h ↦ h.1
  have hle_ae := hcs_ae.mono fun _ h ↦ h.2
  have hquot_meas : AEStronglyMeasurable
      (fun ξH ↦ ‖φ ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH) sys.systemH.μDual :=
    ((measurable_fst.div measurable_snd).comp_aemeasurable
      ((hφ_int.aestronglyMeasurable.norm.pow 2).aemeasurable.prodMk
        hkH_int.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hquot_int : Integrable
      (fun ξH ↦ ‖φ ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH) sys.systemH.μDual := by
    refine hdiv_out_int.mono' hquot_meas ?_
    filter_upwards [hle_ae, hkH.ae_nonneg] with ξH hle hnn
    rwa [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hnn)]
  have hint_le : ∫ ξH, ‖φ ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH ∂sys.systemH.μDual ≤
      ‖f‖ ^ 2 := by
    rw [StationaryRKHS.norm_sq_eq_integral f, hdiv_eq]
    exact integral_mono_ae hquot_int hdiv_out_int hle_ae
  obtain ⟨C, -, hC_ae⟩ := hkH.exists_ae_le
  have hφ2 : MemLp φ 2 sys.systemH.μDual := by
    refine (memLp_two_iff_integrable_sq_norm hφ_int.aestronglyMeasurable).mpr ?_
    refine (hquot_int.const_mul C).mono' (hφ_int.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hC_ae, hvan_ae, hkH.ae_nonneg] with ξH hle hv hnn
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖φ ξH‖ ^ 2 ≤ C * (‖φ ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH)
    by_cases hk0 : restrictedSpectralDensity sys kHat ξH = 0
    · simp [hv hk0, hk0]
    · conv_lhs => rw [← mul_div_cancel₀ (‖φ ξH‖ ^ 2) hk0]
      exact mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hnn)
  have hinv : (fun ξH ↦ φ ξH⁻¹) =ᵐ[sys.systemH.μDual] fun ξH ↦ star (φ ξH) := by
    filter_upwards [sys.ae_fibers_of_ae (stationaryRKHS_fHat_inv_ae_eq_star f)] with ξH hξH
    dsimp only [φ]
    rw [← sys.integral_annihilator_coset_eq f.fHat (mk_out_inv_eq ξH),
      ← integral_inv_eq_self
        (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ f.fHat ((ξH.out)⁻¹ * ξPerp.1))
        sys.μPerp, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (hξH.mono fun ξPerp h1 ↦ ?_)
    change f.fHat ((ξH.out)⁻¹ * (ξPerp.1)⁻¹) = (starRingEnd ℂ) (f.fHat (ξH.out * ξPerp.1))
    rw [← mul_inv, ← RCLike.star_def]; exact h1
  obtain ⟨g, hg⟩ := exists_stationaryRKHS_of_fHat hkH φ hφ2 hinv hvan_ae hquot_int
  refine ⟨g, hg, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  have hg_eq : ∫ ξH, ‖g.fHat ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH ∂sys.systemH.μDual =
      ∫ ξH, ‖φ ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH ∂sys.systemH.μDual :=
    integral_congr_ae (hg.mono fun ξH hξH ↦ by dsimp only; rw [hξH])
  rw [StationaryRKHS.norm_sq_eq_integral, hg_eq]
  exact hint_le

private lemma restrict_choose_apply (f : StationaryRKHS hk) (x : H) :
    (exists_restrict_stationaryRKHS sys hk hkH_top f).choose x = f (x : G) := by
  let hkH := hk.restrictSubgroup sys hkH_top
  let g := (exists_restrict_stationaryRKHS sys hk hkH_top f).choose
  have hg : g.fHat =ᵐ[sys.systemH.μDual]
      fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        f.fHat (ξH.out * ξPerp.1) ∂sys.μPerp :=
    (exists_restrict_stationaryRKHS sys hk hkH_top f).choose_spec.1
  refine Complex.ofReal_injective ?_
  rw [StationaryRKHS.coe_apply, SpectralRKHS.evalRepComplex_ofReal hkH g.toSpectral x,
    StationaryRKHS.coe_apply, SpectralRKHS.evalRepComplex_ofReal hk f.toSpectral (x : G),
    SpectralRKHS.evalRepComplex_def, SpectralRKHS.evalRepComplex_def]
  simp_rw [← StationaryRKHS.fHat_def]
  have hΦ_int : Integrable (fun ξ : PontryaginDual (Multiplicative G) ↦
      f.fHat ξ * (ξ (Multiplicative.ofAdd (x : G)) : ℂ)) sys.systemG.μDual :=
    f.integrable_fHat.norm.mono' (f.integrable_fHat.aestronglyMeasurable.mul
      (TauCeti.PontryaginDual.continuous_coe_eval_const _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  rw [(sys.weil_integral hΦ_int).2.2]
  refine integral_congr_ae (hg.mono fun ξH hξH ↦ ?_)
  change g.fHat ξH * (quotCharEval ξH x : ℂ) =
    ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      f.fHat (ξH.out * ξPerp.1) * ((ξH.out * ξPerp.1) (Multiplicative.ofAdd (x : G)) : ℂ)
        ∂sys.μPerp
  have hchar (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) :
      ((ξH.out * ξPerp.1) (Multiplicative.ofAdd (x : G)) : ℂ) = (quotCharEval ξH x : ℂ) :=
    congrArg Subtype.val (quotCharEval_mul_annihilator ξH ξPerp x)
  rw [hξH]
  simp_rw [hchar, integral_mul_const]

/-- Canonical contractive restriction operator `L_W : StationaryRKHS hk →L[ℝ] StationaryRKHS hkH`
sending each `f ∈ 𝒩(G)` to its pointwise restriction `f|_H ∈ 𝒩(H)`. -/
def restrictOp : StationaryRKHS hk →L[ℝ] StationaryRKHS (hk.restrictSubgroup sys hkH_top) :=
  LinearMap.mkContinuous
    { toFun f := (exists_restrict_stationaryRKHS sys hk hkH_top f).choose
      map_add' f₁ f₂ := RKHS.ext fun x ↦ by
        rw [RKHS.coe_add, Pi.add_apply, restrict_choose_apply sys hk hkH_top,
          restrict_choose_apply sys hk hkH_top, restrict_choose_apply sys hk hkH_top,
          RKHS.coe_add, Pi.add_apply]
      map_smul' c f := RKHS.ext fun x ↦ by
        rw [RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, restrict_choose_apply sys hk hkH_top,
          restrict_choose_apply sys hk hkH_top, RKHS.coe_smul, Pi.smul_apply] }
    1 (fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      (exists_restrict_stationaryRKHS sys hk hkH_top f).choose_spec.2)

theorem restrictOp_apply (f : StationaryRKHS hk) (x : H) :
    restrictOp sys hk hkH_top f x = f (x : G) :=
  restrict_choose_apply sys hk hkH_top f x

/-- Equality `restrictOp sys hk hkH_top f = g` in `𝒩(H)` is equivalent to pointwise agreement
`f (x : G) = g x` for every `x : H`. -/
theorem restrictOp_eq_iff (f : StationaryRKHS hk)
    (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    restrictOp sys hk hkH_top f = g ↔ ∀ x : H, f (x : G) = g x :=
  ⟨fun h x ↦ by rw [← h, restrictOp_apply],
    fun h ↦ RKHS.ext fun x ↦ (restrictOp_apply sys hk hkH_top f x).trans (h x)⟩

/-- Fourier-side characterization of `restrictOp`: the Fourier transform of `restrictOp f` equals
the coset fiber integral `ξ_H ↦ ∫_{H^⊥} f̂(ξ_H + ξ^⊥) dξ^⊥` almost everywhere on `Ĥ`. -/
theorem restrictOp_fHat_ae (f : StationaryRKHS hk) :
    (restrictOp sys hk hkH_top f).fHat =ᵐ[sys.systemH.μDual]
      fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        f.fHat (ξH.out * ξPerp.1) ∂sys.μPerp :=
  (exists_restrict_stationaryRKHS sys hk hkH_top f).choose_spec.1

/-- Restriction to a closed subgroup is a contraction (`‖L_W f‖_{𝒩(H)} ≤ ‖f‖_{𝒩(G)}`). -/
theorem norm_restrictOp_apply_le (f : StationaryRKHS hk) :
    ‖restrictOp sys hk hkH_top f‖ ≤ ‖f‖ :=
  (exists_restrict_stationaryRKHS sys hk hkH_top f).choose_spec.2

/-- The operator norm of `restrictOp` is at most `1`. -/
theorem opNorm_restrictOp_le : ‖restrictOp sys hk hkH_top‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For `y : H`, `restrictOp` maps the reproducing kernel vector `K_{G, y}` to `K_{H, y}`. -/
theorem restrictOp_kerVec (y : H) :
    restrictOp sys hk hkH_top (StationaryRKHS.kerVec (hk := hk) (y : G)) =
      StationaryRKHS.kerVec (hk := hk.restrictSubgroup sys hkH_top) y := by
  refine RKHS.ext fun x ↦ ?_
  rw [restrictOp_apply, ← StationaryRKHS.kerFun_one_eq_kerVec,
    ← StationaryRKHS.kerFun_one_eq_kerVec, RKHS.kerFun_apply, RKHS.kerFun_apply,
    StationaryRKHS.kernel_one_eq, StationaryRKHS.kernel_one_eq, restrictedKernel_apply]

/-! ### 4. Minimal-Norm Extension Operator `minimalNormExtOp` (`M_W`) and Optimality -/

private lemma exists_ext_stationaryRKHS (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    ∃ f : StationaryRKHS hk,
      f.fHat =ᵐ[sys.systemG.μDual] extFourierFun sys kHat g ∧ ‖f‖ = ‖g‖ := by
  let hkH := hk.restrictSubgroup sys hkH_top
  let kHatH := restrictedSpectralDensity sys kHat
  have hg_meas : AEStronglyMeasurable (fun ξ ↦ g.fHat (QuotientGroup.mk ξ)) sys.systemG.μDual :=
    sys.aestronglyMeasurable_comp_mk (stationaryRKHS_aestronglyMeasurable_fHat g)
  have hk_meas : AEStronglyMeasurable (fun ξ ↦ (kHat ξ : ℂ)) sys.systemG.μDual :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hk.memLp_one.aestronglyMeasurable
  have hkH_inv_meas : AEStronglyMeasurable (fun ξ ↦ ((kHatH (QuotientGroup.mk ξ) : ℂ))⁻¹)
      sys.systemG.μDual :=
    ((measurable_id.inv : Measurable (Inv.inv : ℂ → ℂ)).comp_aemeasurable
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (sys.aestronglyMeasurable_comp_mk hkH.memLp_one.aestronglyMeasurable)).aemeasurable
          ).aestronglyMeasurable
  have hψ_meas : AEStronglyMeasurable (extFourierFun sys kHat g) sys.systemG.μDual :=
    (hg_meas.mul (hk_meas.mul hkH_inv_meas)).congr (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only [Pi.mul_apply]; rw [extFourierFun_def, div_eq_mul_inv])
  have hquot_meas : AEStronglyMeasurable
      (fun ξ ↦ ‖extFourierFun sys kHat g ξ‖ ^ 2 / kHat ξ) sys.systemG.μDual :=
    ((measurable_fst.div measurable_snd).comp_aemeasurable
      ((hψ_meas.norm.pow 2).aemeasurable.prodMk
        hk.memLp_one.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hquot_nn : 0 ≤ᵐ[sys.systemG.μDual] fun ξ ↦ ‖extFourierFun sys kHat g ξ‖ ^ 2 / kHat ξ :=
    hk.ae_nonneg.mono fun _ hnn ↦ div_nonneg (sq_nonneg _) hnn
  have hw :=
    (sys.weil_lintegral (ENNReal.measurable_ofReal.comp_aemeasurable hquot_meas.aemeasurable)).2.2
  dsimp only [Function.comp_def] at hw
  obtain ⟨hK_fib, -, -⟩ := sys.weil_integral_real hk.integrable_kHat
  have hfib_lin : ∀ᵐ ξH ∂sys.systemH.μDual,
      (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        ENNReal.ofReal (‖extFourierFun sys kHat g (ξH.out * ξPerp.1)‖ ^ 2 /
          kHat (ξH.out * ξPerp.1)) ∂sys.μPerp) =
        ENNReal.ofReal (‖g.fHat ξH‖ ^ 2 / kHatH ξH) := by
    filter_upwards [hK_fib, sys.ae_fibers_of_ae hk.ae_nonneg] with ξH hK hnn
    have hcongr : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        ENNReal.ofReal (‖extFourierFun sys kHat g (ξH.out * ξPerp.1)‖ ^ 2 /
          kHat (ξH.out * ξPerp.1))) =ᵐ[sys.μPerp]
        fun ξPerp ↦ ENNReal.ofReal (‖g.fHat ξH‖ ^ 2 / kHatH ξH ^ 2) *
          ENNReal.ofReal (kHat (ξH.out * ξPerp.1)) :=
      hnn.mono fun ξPerp _ ↦ by
        dsimp only
        rw [extFourierFun_norm_sq_div, mk_out_mul_annihilator ξH ξPerp,
          ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hK_lin : ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        ENNReal.ofReal (kHat (ξH.out * ξPerp.1)) ∂sys.μPerp = ENNReal.ofReal (kHatH ξH) := by
      have hfin := (hasFiniteIntegral_iff_ofReal hnn).mp hK.hasFiniteIntegral
      change _ = ENNReal.ofReal (∫ ξPerp, kHat (ξH.out * ξPerp.1) ∂sys.μPerp)
      rw [integral_eq_lintegral_of_nonneg_ae hnn hK.aestronglyMeasurable,
        ENNReal.ofReal_toReal hfin.ne]
    rw [hK_lin, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    by_cases hkH0 : kHatH ξH = 0
    · simp [hkH0]
    · rw [sq (kHatH ξH), ← div_div, div_mul_cancel₀ _ hkH0]
  have hquot_int : Integrable (fun ξ ↦ ‖extFourierFun sys kHat g ξ‖ ^ 2 / kHat ξ)
      sys.systemG.μDual := by
    refine ⟨hquot_meas, (hasFiniteIntegral_iff_ofReal hquot_nn).mpr ?_⟩
    rw [hw, lintegral_congr_ae hfib_lin]
    exact (hasFiniteIntegral_iff_ofReal (hkH.ae_nonneg.mono fun _ h ↦ div_nonneg (sq_nonneg _) h)
      ).mp (stationaryRKHS_integrable_div g).hasFiniteIntegral
  have hquot_eq : ∫ ξ, ‖extFourierFun sys kHat g ξ‖ ^ 2 / kHat ξ ∂sys.systemG.μDual = ‖g‖ ^ 2 := by
    rw [(sys.weil_integral_real hquot_int).2.2, StationaryRKHS.norm_sq_eq_integral g]
    refine integral_congr_ae (hK_fib.mono fun ξH _ ↦ ?_)
    have hstep (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) :
        ‖extFourierFun sys kHat g (ξH.out * ξPerp.1)‖ ^ 2 / kHat (ξH.out * ξPerp.1) =
          (‖g.fHat ξH‖ ^ 2 / kHatH ξH ^ 2) * kHat (ξH.out * ξPerp.1) := by
      rw [extFourierFun_norm_sq_div, mk_out_mul_annihilator]
    simp_rw [hstep, integral_const_mul]
    change (‖g.fHat ξH‖ ^ 2 / kHatH ξH ^ 2) * kHatH ξH = ‖g.fHat ξH‖ ^ 2 / kHatH ξH
    by_cases hkH0 : kHatH ξH = 0
    · simp [hkH0]
    · rw [sq (kHatH ξH), ← div_div, div_mul_cancel₀ _ hkH0]
  have hvan : ∀ᵐ ξ ∂sys.systemG.μDual, kHat ξ = 0 → extFourierFun sys kHat g ξ = 0 :=
    Filter.Eventually.of_forall fun ξ hk0 ↦ by simp [extFourierFun_def, hk0]
  obtain ⟨C, -, hC_ae⟩ := hk.exists_ae_le
  have hψ2 : MemLp (extFourierFun sys kHat g) 2 sys.systemG.μDual := by
    refine (memLp_two_iff_integrable_sq_norm hψ_meas).mpr ?_
    refine (hquot_int.const_mul C).mono' (hψ_meas.norm.pow 2) ?_
    filter_upwards [hC_ae, hvan, hk.ae_nonneg] with ξ hle hv hnn
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖extFourierFun sys kHat g ξ‖ ^ 2 ≤ C * (‖extFourierFun sys kHat g ξ‖ ^ 2 / kHat ξ)
    by_cases hk0 : kHat ξ = 0
    · simp [hv hk0, hk0]
    · conv_lhs => rw [← mul_div_cancel₀ (‖extFourierFun sys kHat g ξ‖ ^ 2) hk0]
      exact mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hnn)
  have hinv : (fun ξ ↦ extFourierFun sys kHat g ξ⁻¹) =ᵐ[sys.systemG.μDual]
      fun ξ ↦ star (extFourierFun sys kHat g ξ) := by
    filter_upwards [sys.ae_comp_mk_of_ae (stationaryRKHS_fHat_inv_ae_eq_star g),
      sys.ae_comp_mk_of_ae (ae_inv_restrictedSpectralDensity sys hk), hk.ae_inv] with ξ h1 h2 h3
    rw [extFourierFun_def, extFourierFun_def, QuotientGroup.mk_inv, h1, h2, h3, star_mul',
      RCLike.star_def, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, ← RCLike.star_def]
  obtain ⟨f, hf⟩ := exists_stationaryRKHS_of_fHat hk (extFourierFun sys kHat g)
    hψ2 hinv hvan hquot_int
  refine ⟨f, hf, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  have hf_eq : ∫ ξ, ‖f.fHat ξ‖ ^ 2 / kHat ξ ∂sys.systemG.μDual =
      ∫ ξ, ‖extFourierFun sys kHat g ξ‖ ^ 2 / kHat ξ ∂sys.systemG.μDual :=
    integral_congr_ae (hf.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  rw [StationaryRKHS.norm_sq_eq_integral, hf_eq, hquot_eq]

/-- Linear isometry `StationaryRKHS hkH →ₗᵢ[ℝ] StationaryRKHS hk` realizing the minimal-norm
extension from `H` to `G`. -/
def minimalNormExtLI :
    StationaryRKHS (hk.restrictSubgroup sys hkH_top) →ₗᵢ[ℝ] StationaryRKHS hk where
  toLinearMap :=
    { toFun g := (exists_ext_stationaryRKHS sys hk hkH_top g).choose
      map_add' g₁ g₂ := stationaryRKHS_ext_fHat_ae <| by
        filter_upwards [(exists_ext_stationaryRKHS sys hk hkH_top (g₁ + g₂)).choose_spec.1,
          stationaryRKHS_fHat_add_ae (exists_ext_stationaryRKHS sys hk hkH_top g₁).choose
            (exists_ext_stationaryRKHS sys hk hkH_top g₂).choose,
          (exists_ext_stationaryRKHS sys hk hkH_top g₁).choose_spec.1,
          (exists_ext_stationaryRKHS sys hk hkH_top g₂).choose_spec.1,
          sys.ae_comp_mk_of_ae (stationaryRKHS_fHat_add_ae g₁ g₂)] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, extFourierFun_def, extFourierFun_def, extFourierFun_def, h5, add_mul]
      map_smul' c g := stationaryRKHS_ext_fHat_ae <| by
        filter_upwards [(exists_ext_stationaryRKHS sys hk hkH_top (c • g)).choose_spec.1,
          stationaryRKHS_fHat_smul_ae c (exists_ext_stationaryRKHS sys hk hkH_top g).choose,
          (exists_ext_stationaryRKHS sys hk hkH_top g).choose_spec.1,
          sys.ae_comp_mk_of_ae (stationaryRKHS_fHat_smul_ae c g)] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, h3, extFourierFun_def, extFourierFun_def, h4, mul_assoc] }
  norm_map' g := (exists_ext_stationaryRKHS sys hk hkH_top g).choose_spec.2

/-- Minimal-norm extension operator `M_W : StationaryRKHS hkH →L[ℝ] StationaryRKHS hk`. -/
def minimalNormExtOp :
    StationaryRKHS (hk.restrictSubgroup sys hkH_top) →L[ℝ] StationaryRKHS hk :=
  (minimalNormExtLI sys hk hkH_top).toContinuousLinearMap

theorem minimalNormExtOp_def :
    minimalNormExtOp sys hk hkH_top =
      (minimalNormExtLI sys hk hkH_top).toContinuousLinearMap := by rfl

@[simp]
theorem minimalNormExtLI_apply (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    minimalNormExtLI sys hk hkH_top g = minimalNormExtOp sys hk hkH_top g := by rfl

/-- Fourier-side characterization of `minimalNormExtOp` almost everywhere on `Ĝ`. -/
theorem minimalNormExtOp_fHat_ae (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    (minimalNormExtOp sys hk hkH_top g).fHat =ᵐ[sys.systemG.μDual] extFourierFun sys kHat g :=
  (exists_ext_stationaryRKHS sys hk hkH_top g).choose_spec.1

/-- Coset Fourier formula for `minimalNormExtOp`: for almost every `ξH ∈ Ĝ / H^⊥` and almost
every `ξPerp ∈ H^⊥`, `(M_W g)ˆ(ξH.out * ξPerp.1) = ĝ(ξH) · k̂(ξH.out * ξPerp.1) / k̂_H(ξH)`. -/
theorem minimalNormExtOp_fHat_coset_ae (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    ∀ᵐ ξH ∂sys.systemH.μDual,
      ∀ᵐ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ∂sys.μPerp,
        (minimalNormExtOp sys hk hkH_top g).fHat (ξH.out * ξPerp.1) =
          g.fHat ξH *
            ((kHat (ξH.out * ξPerp.1) : ℂ) / (restrictedSpectralDensity sys kHat ξH : ℂ)) := by
  filter_upwards [sys.ae_fibers_of_ae (minimalNormExtOp_fHat_ae sys hk hkH_top g)] with ξH hξH
  filter_upwards [hξH] with ξPerp hξPerp
  rw [hξPerp, extFourierFun_def, mk_out_mul_annihilator]

/-- Right-inverse identity `restrictOp ∘ minimalNormExtOp = id` on `StationaryRKHS hkH`. -/
@[simp]
theorem restrictOp_minimalNormExtOp (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    restrictOp sys hk hkH_top (minimalNormExtOp sys hk hkH_top g) = g := by
  refine stationaryRKHS_ext_fHat_ae ?_
  filter_upwards [restrictOp_fHat_ae sys hk hkH_top (minimalNormExtOp sys hk hkH_top g),
    minimalNormExtOp_fHat_coset_ae sys hk hkH_top g, stationaryRKHS_vanish_ae g] with ξH h1 h2 hvan
  rw [h1, integral_congr_ae h2]
  have hpull : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
      g.fHat ξH * ((kHat (ξH.out * ξPerp.1) : ℂ) /
        (restrictedSpectralDensity sys kHat ξH : ℂ))) =
      fun ξPerp ↦ (g.fHat ξH / (restrictedSpectralDensity sys kHat ξH : ℂ)) *
        (kHat (ξH.out * ξPerp.1) : ℂ) := by ext; ring
  rw [hpull, integral_const_mul, integral_complex_ofReal, ← restrictedSpectralDensity_def]
  by_cases hk0 : restrictedSpectralDensity sys kHat ξH = 0
  · simp [hk0, hvan hk0]
  · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hk0)

/-- Evaluating `minimalNormExtOp sys hk hkH_top g` at any subgroup element `(x : G)` (`x : H`)
recovers `g x`. -/
theorem minimalNormExtOp_apply_coe (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top))
    (x : H) :
    minimalNormExtOp sys hk hkH_top g (x : G) = g x := by
  rw [← restrictOp_apply sys hk hkH_top, restrictOp_minimalNormExtOp]

/-- The minimal-norm extension operator preserves RKHS norms (`‖M_W g‖_{𝒩(G)} = ‖g‖_{𝒩(H)}`). -/
@[simp]
theorem norm_minimalNormExtOp (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    ‖minimalNormExtOp sys hk hkH_top g‖ = ‖g‖ :=
  (minimalNormExtLI sys hk hkH_top).norm_map g

/-- The operator norm of `minimalNormExtOp` is at most `1`. -/
theorem opNorm_minimalNormExtOp_le : ‖minimalNormExtOp sys hk hkH_top‖ ≤ 1 :=
  (minimalNormExtOp sys hk hkH_top).opNorm_le_bound zero_le_one fun _ ↦ by simp

/-- Whenever `StationaryRKHS hkH` is nontrivial, `‖minimalNormExtOp sys hk hkH_top‖ = 1`. -/
theorem opNorm_minimalNormExtOp_eq_one
    [Nontrivial (StationaryRKHS (hk.restrictSubgroup sys hkH_top))] :
    ‖minimalNormExtOp sys hk hkH_top‖ = 1 :=
  (minimalNormExtLI sys hk hkH_top).norm_toContinuousLinearMap

/-- The minimal-norm extension of a subgroup kernel vector `K_{H, y}` (`y : H`) is the ambient
reproducing kernel vector `K_{G, y}`. -/
theorem minimalNormExtOp_kerVec (y : H) :
    minimalNormExtOp sys hk hkH_top
      (StationaryRKHS.kerVec (hk := hk.restrictSubgroup sys hkH_top) y) =
      StationaryRKHS.kerVec (hk := hk) (y : G) := by
  let hkH := hk.restrictSubgroup sys hkH_top
  refine stationaryRKHS_ext_fHat_ae ?_
  filter_upwards [minimalNormExtOp_fHat_ae sys hk hkH_top (StationaryRKHS.kerVec (hk := hkH) y),
    sys.ae_comp_mk_of_ae (StationaryRKHS.kerVec_fHat_ae (hk := hkH) y),
    StationaryRKHS.kerVec_fHat_ae (hk := hk) (y : G),
    ae_kHat_eq_zero_of_restrictedSpectralDensity_eq_zero sys hk] with ξ h1 h2 h3 hz
  have hchar : (quotCharEval (QuotientGroup.mk ξ) y : ℂ) =
      (ξ (Multiplicative.ofAdd (y : G)) : ℂ) :=
    congrArg Subtype.val (quotCharEval_mk ξ y)
  rw [h1, h3, extFourierFun_def, h2, hchar]
  by_cases hkH0 : restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) = 0
  · simp [hkH0, hz hkH0]
  · rw [mul_right_comm, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hkH0)]

/-- Adjoint inner-product identity `⟪restrictOp f, g⟫_{𝒩(H)} = ⟪f, minimalNormExtOp g⟫_{𝒩(G)}`. -/
theorem inner_restrictOp_eq (f : StationaryRKHS hk)
    (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    ⟪restrictOp sys hk hkH_top f, g⟫_ℝ = ⟪f, minimalNormExtOp sys hk hkH_top g⟫_ℝ := by
  let hkH := hk.restrictSubgroup sys hkH_top
  let L₁ : StationaryRKHS hkH →L[ℝ] ℝ := innerSL ℝ (restrictOp sys hk hkH_top f)
  let L₂ : StationaryRKHS hkH →L[ℝ] ℝ := (innerSL ℝ f).comp (minimalNormExtOp sys hk hkH_top)
  have heq : L₁ = L₂ := by
    have hcl : IsClosed (LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap :
        Set (StationaryRKHS hkH)) := isClosed_eq L₁.continuous L₂.continuous
    have hspan : Submodule.span ℝ {RKHS.kerFun (StationaryRKHS hkH) y v | (y : H) (v : ℝ)} ≤
        LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, v, rfl⟩
      have hsm : RKHS.kerFun (StationaryRKHS hkH) y v =
          v • StationaryRKHS.kerVec (hk := hkH) y := by
        rw [← StationaryRKHS.kerFun_one_eq_kerVec]
        simpa only [smul_eq_mul, mul_one] using
          (RKHS.kerFun (StationaryRKHS hkH) y).map_smul v (1 : ℝ)
      change L₁ (RKHS.kerFun (StationaryRKHS hkH) y v) = L₂ (RKHS.kerFun (StationaryRKHS hkH) y v)
      rw [hsm, map_smul, map_smul]; congr 1
      change ⟪restrictOp sys hk hkH_top f, StationaryRKHS.kerVec (hk := hkH) y⟫_ℝ =
        ⟪f, minimalNormExtOp sys hk hkH_top (StationaryRKHS.kerVec (hk := hkH) y)⟫_ℝ
      rw [minimalNormExtOp_kerVec, real_inner_comm, StationaryRKHS.inner_kerVec,
        restrictOp_apply, real_inner_comm, StationaryRKHS.inner_kerVec]
    have htop := Submodule.topologicalClosure_minimal _ hspan hcl
    rw [RKHS.kerFun_dense (StationaryRKHS hkH)] at htop
    exact ContinuousLinearMap.ext fun u ↦ htop (Submodule.mem_top : u ∈ ⊤)
  exact congrArg (fun T : StationaryRKHS hkH →L[ℝ] ℝ ↦ T g) heq

/-- The Hilbert-space adjoint of the subgroup restriction operator `restrictOp` is the
minimal-norm extension operator `minimalNormExtOp`. -/
@[simp]
theorem adjoint_restrictOp :
    (restrictOp sys hk hkH_top).adjoint = minimalNormExtOp sys hk hkH_top :=
  ContinuousLinearMap.ext fun _ ↦ ext_inner_left ℝ fun _ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_restrictOp_eq]

/-- The Hilbert-space adjoint of `minimalNormExtOp` is `restrictOp`. -/
@[simp]
theorem adjoint_minimalNormExtOp :
    (minimalNormExtOp sys hk hkH_top).adjoint = restrictOp sys hk hkH_top := by
  rw [← adjoint_restrictOp, ContinuousLinearMap.adjoint_adjoint]

/-- Pythagorean decomposition for extensions: if `f ∈ 𝒩(G)` agrees with `g ∈ 𝒩(H)` on `H`, then
`‖f‖² = ‖minimalNormExtOp g‖² + ‖f - minimalNormExtOp g‖²`. -/
theorem norm_sq_eq_minimalNormExtOp_add_sub
    {g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)} {f : StationaryRKHS hk}
    (hf : ∀ x : H, f (x : G) = g x) :
    ‖f‖ ^ 2 = ‖minimalNormExtOp sys hk hkH_top g‖ ^ 2 +
      ‖f - minimalNormExtOp sys hk hkH_top g‖ ^ 2 := by
  let m := minimalNormExtOp sys hk hkH_top g
  have horth : ⟪m, f - m⟫_ℝ = 0 := by
    rw [real_inner_comm, ← inner_restrictOp_eq, map_sub,
      (restrictOp_eq_iff sys hk hkH_top f g).mpr hf, restrictOp_minimalNormExtOp, sub_self,
      inner_zero_left]
  conv_lhs => rw [(add_sub_cancel m f).symm]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Any `f ∈ 𝒩(G)` agreeing with `g ∈ 𝒩(H)` on `H` satisfies `‖minimalNormExtOp g‖ ≤ ‖f‖`. -/
theorem norm_minimalNormExtOp_le_of_eq_on
    {g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)} {f : StationaryRKHS hk}
    (hf : ∀ x : H, f (x : G) = g x) :
    ‖minimalNormExtOp sys hk hkH_top g‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_minimalNormExtOp_add_sub sys hk hkH_top hf]
  linarith [sq_nonneg ‖f - minimalNormExtOp sys hk hkH_top g‖]

/-- Among extensions `f ∈ 𝒩(G)` of `g ∈ 𝒩(H)`, equality `‖f‖ = ‖minimalNormExtOp g‖` holds if and
only if `f = minimalNormExtOp g`. -/
theorem norm_eq_minimalNormExtOp_iff
    {g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)} {f : StationaryRKHS hk}
    (hf : ∀ x : H, f (x : G) = g x) :
    ‖f‖ = ‖minimalNormExtOp sys hk hkH_top g‖ ↔ f = minimalNormExtOp sys hk hkH_top g := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpy := norm_sq_eq_minimalNormExtOp_add_sub sys hk hkH_top hf
  rw [hnorm] at hpy
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- For an extension `f ∈ 𝒩(G)` of `g ∈ 𝒩(H)`, `f` has minimal `𝒩(G)`-norm among all extensions of
`g` if and only if `f = minimalNormExtOp g`. -/
theorem minimalNormExtOp_unique_minimizer_of_eq_on
    {g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)} {f : StationaryRKHS hk}
    (hf : ∀ x : H, f (x : G) = g x) :
    (∀ f' : StationaryRKHS hk, (∀ x : H, f' (x : G) = g x) → ‖f‖ ≤ ‖f'‖) ↔
      f = minimalNormExtOp sys hk hkH_top g := by
  refine ⟨fun hmin ↦ (norm_eq_minimalNormExtOp_iff sys hk hkH_top hf).mp ?_, fun h _ hf' ↦ ?_⟩
  · exact le_antisymm (hmin _ (minimalNormExtOp_apply_coe sys hk hkH_top g))
      (norm_minimalNormExtOp_le_of_eq_on sys hk hkH_top hf)
  · rw [h]; exact norm_minimalNormExtOp_le_of_eq_on sys hk hkH_top hf'

/-- Unique minimal-norm extension theorem: `f ∈ 𝒩(G)` extends `g ∈ 𝒩(H)` with minimal `𝒩(G)`-norm
if and only if `f = minimalNormExtOp sys hk hkH_top g`. -/
theorem minimalNormExtOp_unique_minimizer
    (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) (f : StationaryRKHS hk) :
    ((∀ x : H, f (x : G) = g x) ∧
      ∀ f' : StationaryRKHS hk, (∀ x : H, f' (x : G) = g x) → ‖f‖ ≤ ‖f'‖) ↔
      f = minimalNormExtOp sys hk hkH_top g := by
  refine ⟨fun ⟨hf, hmin⟩ ↦
    (minimalNormExtOp_unique_minimizer_of_eq_on sys hk hkH_top hf).mp hmin, ?_⟩
  rintro rfl
  exact ⟨minimalNormExtOp_apply_coe sys hk hkH_top g,
    fun _ hf' ↦ norm_minimalNormExtOp_le_of_eq_on sys hk hkH_top hf'⟩

/-- Equivalence with Aronszajn pullback projection: for every `f ∈ 𝒩(G)`, `M_W (L_W f)` coincides
with the orthogonal projection of `f` onto `(RKHS.pullbackKer (StationaryRKHS hk) Subtype.val)ᗮ`. -/
theorem minimalNormExtOp_restrictOp_eq_starProjection (f : StationaryRKHS hk) :
    minimalNormExtOp sys hk hkH_top (restrictOp sys hk hkH_top f) =
      (RKHS.pullbackKer (StationaryRKHS hk) ((↑) : H → G))ᗮ.starProjection f := by
  let g := restrictOp sys hk hkH_top f
  let p := (RKHS.pullbackKer (StationaryRKHS hk) ((↑) : H → G))ᗮ.starProjection f
  have hp_on (x : H) : p (x : G) = g x :=
    (RKHS.starProjection_pullbackKer_orthogonal_comp_eq ((↑) : H → G) f x).trans
      (restrictOp_apply sys hk hkH_top f x).symm
  have hm_on (x : H) : minimalNormExtOp sys hk hkH_top g (x : G) = f (x : G) :=
    (minimalNormExtOp_apply_coe sys hk hkH_top g x).trans (restrictOp_apply sys hk hkH_top f x)
  have hnorm : ‖p‖ = ‖minimalNormExtOp sys hk hkH_top g‖ :=
    le_antisymm (RKHS.norm_starProjection_pullbackKer_orthogonal_le hm_on)
      (norm_minimalNormExtOp_le_of_eq_on sys hk hkH_top hp_on)
  exact ((norm_eq_minimalNormExtOp_iff sys hk hkH_top hp_on).mp hnorm).symm

/-- The Aronszajn quotient norm in `RKHS.PullbackSpace (StationaryRKHS hk) Subtype.val` coincides
with the spectral RKHS norm of `restrictOp f`. -/
theorem norm_mk_pullbackSpace_eq_norm_restrictOp (f : StationaryRKHS hk) :
    ‖(Submodule.Quotient.mk f : RKHS.PullbackSpace (StationaryRKHS hk) ((↑) : H → G))‖ =
      ‖restrictOp sys hk hkH_top f‖ := by
  rw [RKHS.norm_mk_pullbackSpace_eq_norm_starProjection,
    ← minimalNormExtOp_restrictOp_eq_starProjection sys hk hkH_top f, norm_minimalNormExtOp]

end RestrictAndExtend

end Papers.arxiv_2608_04853

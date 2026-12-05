module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_00091.Basic
public import Papers.arxiv_2607_00091.ThreeWaves
public import Papers.arxiv_2607_00091.ThreeWavesFlow

import Papers.arxiv_2607_00091.MainTheorem

/-!
# Application of the Main Nonsticking and Affine IPE Theorem to the Three-Wave Model

This module completes Section 4.1 (`sec:triad_application_2`) of
`main_34_.tex` by applying the main nonsticking theorem and its
affine integral persistent excitation (IPE) corollary (`main_nonsticking_and_affine_ipe`) to the
resonant three-wave interaction ODE on $\mathbb{R}^6$:

1. **Band-level nonsticking and affine IPE** (`triad_band_nonsticking_and_affine_ipe`): for any
   positive coupling parameter $\kappa \in (0, \infty)^3$ and any admissible spectral band
   $K_\kappa(a_1, b_1, a_2, b_2, \delta)$ containing a non-degenerate point $z_*$ with
   $Q(z_*, \kappa) \ne 0$, there exists a measurable `triadFlow`-invariant subset
   $X_0 \subseteq K_\kappa$ of full 6-dimensional Lebesgue measure ($\mathrm{vol}(K_\kappa \setminus
   X_0) = 0$) such that every trajectory starting in $X_0$ avoids sticking to every affine
   hyperplane in $\mathbb{R}^6$ and is affinely integrally exciting.
2. **Generic almost-all-parameters conclusion** (`triad_ae_param_nonsticking_and_affine_ipe`): for
   every parameter domain $D \subseteq \mathbb{R}^3$ containing $\kappa^0 = (1/3, 1/3, 1/3)$,
   outside the Lebesgue-null set $\Sigma = \{\kappa \in D : Q(z_*, \kappa) = 0\}$, every positive
   parameter $\kappa \in D \setminus \Sigma$ and every admissible band $K_\kappa$ containing
   $z_* = (1, 2, 3, 4, 5, 6)$ satisfies hyperplane nonsticking and affine IPE for Lebesgue-almost
   every initial condition $z_0 \in K_\kappa$.
3. **Concrete 6D parameter-free instantiation** (`triad_test_nonsticking_and_affine_ipe`): applies
   the theorem unconditionally at $\kappa^0 = (1/3, 1/3, 1/3)$ on the compact spectral band
   $K_{\kappa^0}(100, 300, 200, 300, 10)$.

## Main declarations

- `Papers.arxiv_2607_00091.triad_band_nonsticking_and_affine_ipe`: nonsticking and affine IPE for
  Lebesgue-almost every initial condition in a non-degenerate positive-volume band $K_\kappa$.
- `Papers.arxiv_2607_00091.triad_ae_param_nonsticking_and_affine_ipe`: generic parameter
  application of Theorem `thm:main_nonsticking_2` and Corollary `eq:main_ipe_2` outside a
  Lebesgue-null parameter set $\Sigma \subseteq D$.
- `Papers.arxiv_2607_00091.triad_test_nonsticking_and_affine_ipe`: concrete 6D nonsticking and
  affine IPE witness at $\kappa^0 = (1/3, 1/3, 1/3)$.

## Source correspondence

Corresponds to `main_34_.tex` (Subsection
`\label{sec:triad_application_2}`, concluding paragraph applying
`\label{prop:param_nondegeneracy_2}`, and Corollary
`\label{eq:main_ipe_2}` to the three-wave model).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2607_00091

private lemma volume_diff_eq_zero_of_triadMeasure_eq_one {κ : Fin 3 → ℝ}
    (hκ0 : 0 < κ 0) (hκ1 : 0 < κ 1) (hκ2 : 0 < κ 2)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hvol_pos : 0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0)
    {X₀ : Set (Fin 6 → ℝ)} (hX₀_meas : MeasurableSet X₀)
    (hX₀_prob : (triadConservativeSystem hκ0 hκ1 hκ2 hvol_pos hnondeg).measure X₀ = 1) :
    volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ \ X₀) = 0 := by
  let K : Set (Fin 6 → ℝ) := triadBandDomain κ a₁ b₁ a₂ b₂ δ
  let sys := triadConservativeSystem hκ0 hκ1 hκ2 hvol_pos hnondeg
  have : IsProbabilityMeasure sys.measure := sys.isProbabilityMeasure
  have hK_compact : IsCompact K := triad_band_isCompact hκ0 hκ1 hκ2 a₁ b₁ a₂ b₂ δ
  have hK_meas : MeasurableSet K := hK_compact.measurableSet
  have hcompl_zero : sys.measure X₀ᶜ = 0 := (prob_compl_eq_zero_iff hX₀_meas).mpr hX₀_prob
  have hdiff_sys : sys.measure (K \ X₀) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl K X₀) hcompl_zero
  have hdiff_eq : sys.measure (K \ X₀) = (volume K)⁻¹ * volume (K \ X₀) := by
    rw [triadConservativeSystem_measure, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hK_meas.diff hX₀_meas)]
    have hinter : K \ X₀ ∩ K = K \ X₀ := by
      ext z
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [show triadBandDomain κ a₁ b₁ a₂ b₂ δ = K from rfl, hinter]
  rw [hdiff_eq] at hdiff_sys
  have hinv_ne : (volume K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hK_compact.measure_lt_top.ne
  exact (mul_eq_zero.mp hdiff_sys).resolve_left hinv_ne

/-- **Nonsticking and affine IPE on a three-wave spectral band** (`sec:triad_application_2`): for
every positive coupling parameter $\kappa \in (0, \infty)^3$, every admissible spectral band
$K_\kappa(a_1, b_1, a_2, b_2, \delta)$ with $0 < a_1 < b_1$, $0 < a_2 < b_2$, and
$\delta < \max(b_1 - a_2, b_2 - a_1)$, and any non-degenerate point $z_* \in K_\kappa$ with
$Q(z_*, \kappa) \ne 0$, there exists a measurable `triadFlow`-invariant subset
$X_0 \subseteq K_\kappa$ of full 6-dimensional Lebesgue measure ($\mathrm{vol}(K_\kappa \setminus
X_0) = 0$) on which every trajectory avoids sticking to every unit-normal affine hyperplane in
$\mathbb{R}^6$ and is affinely integrally exciting. -/
theorem triad_band_nonsticking_and_affine_ipe {κ : Fin 3 → ℝ}
    (hκ0 : 0 < κ 0) (hκ1 : 0 < κ 1) (hκ2 : 0 < κ 2)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂)
    (hgap : δ < max (b₁ - a₂) (b₂ - a₁))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0) :
    ∃ X₀ : Set (Fin 6 → ℝ),
      X₀ ⊆ triadBandDomain κ a₁ b₁ a₂ b₂ δ ∧
      MeasurableSet X₀ ∧
      volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ \ X₀) = 0 ∧
      (∀ t : ℝ, MapsTo (triadFlow hκ0 hκ1 hκ2 t) X₀ X₀) ∧
      (∀ z₀ ∈ X₀, ∀ (a : Fin 6 → ℝ) (b : ℝ), (∑ i : Fin 6, a i ^ 2) = 1 →
        Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          (hyperplaneNbhd (triadBandDomain κ a₁ b₁ a₂ b₂ δ) a b ε).indicator
            (fun _ ↦ (1 : ℝ)) (triadFlow hκ0 hκ1 hκ2 t z₀)) atTop) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ z₀ ∈ X₀, IsAffinelyIntegrallyExciting (fun t ↦ triadFlow hκ0 hκ1 hκ2 t z₀)) := by
  have hvol_pos := (triad_band_volume_pos hκ0 hκ1 hκ2 ha₁ hab₁ ha₂ hab₂ hgap).1
  obtain ⟨X₀, hX₀_sub, hX₀_meas, hX₀_prob, hX₀_inv, hnonstick, hipe⟩ :=
    main_nonsticking_and_affine_ipe (triadConservativeSystem hκ0 hκ1 hκ2 hvol_pos hnondeg)
  rw [triadConservativeSystem_domain] at hX₀_sub hnonstick
  rw [triadConservativeSystem_flow] at hX₀_inv hnonstick hipe
  refine ⟨X₀, hX₀_sub, hX₀_meas,
    volume_diff_eq_zero_of_triadMeasure_eq_one hκ0 hκ1 hκ2 hvol_pos hnondeg hX₀_meas hX₀_prob,
    hX₀_inv, hnonstick, hipe⟩

/-- **Generic almost-all-parameters nonsticking and affine IPE for the three-wave model**
(`sec:triad_application_2`): for every parameter domain $D \subseteq \mathbb{R}^3$ containing the
test parameter $\kappa^0 = (1/3, 1/3, 1/3)$, there exists a Lebesgue-null exceptional parameter set
$\Sigma \subseteq D$ ($\mathrm{vol}(\Sigma) = 0$) such that for every positive parameter
$\kappa \in D \setminus \Sigma$ and every admissible spectral band
$K_\kappa(a_1, b_1, a_2, b_2, \delta)$ containing $z_* = (1, 2, 3, 4, 5, 6)$, Lebesgue-almost every
initial condition $z_0 \in K_\kappa$ generates a trajectory that does not stick on average to any
affine hyperplane in $\mathbb{R}^6$ and is affinely integrally exciting. -/
theorem triad_ae_param_nonsticking_and_affine_ipe (D : Set (Fin 3 → ℝ))
    (hD : triadTestParam ∈ D) :
    ∃ S : Set (Fin 3 → ℝ),
      S ⊆ D ∧
      volume S = 0 ∧
      ∀ {κ : Fin 3 → ℝ}, κ ∈ D \ S →
        ∀ (hκ0 : 0 < κ 0) (hκ1 : 0 < κ 1) (hκ2 : 0 < κ 2)
          {a₁ b₁ a₂ b₂ δ : ℝ},
          0 < a₁ → a₁ < b₁ → 0 < a₂ → a₂ < b₂ → δ < max (b₁ - a₂) (b₂ - a₁) →
          triadTestPoint ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ →
          ∃ X₀ : Set (Fin 6 → ℝ),
            X₀ ⊆ triadBandDomain κ a₁ b₁ a₂ b₂ δ ∧
            MeasurableSet X₀ ∧
            volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ \ X₀) = 0 ∧
            (∀ t : ℝ, MapsTo (triadFlow hκ0 hκ1 hκ2 t) X₀ X₀) ∧
            (∀ z₀ ∈ X₀, ∀ (a : Fin 6 → ℝ) (b : ℝ), (∑ i : Fin 6, a i ^ 2) = 1 →
              Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
                (hyperplaneNbhd (triadBandDomain κ a₁ b₁ a₂ b₂ δ) a b ε).indicator
                  (fun _ ↦ (1 : ℝ)) (triadFlow hκ0 hκ1 hκ2 t z₀)) atTop)
                (𝓝[>] 0) (𝓝 0)) ∧
            (∀ z₀ ∈ X₀, IsAffinelyIntegrallyExciting (fun t ↦ triadFlow hκ0 hκ1 hκ2 t z₀)) := by
  refine ⟨{κ ∈ D | observabilityDet (triadPolyField κ) triadTestPoint = 0},
    fun _ h ↦ h.1, triad_param_nondegeneracy D hD, ?_⟩
  intro κ hκ hκ0 hκ1 hκ2 a₁ b₁ a₂ b₂ δ ha₁ hab₁ ha₂ hab₂ hgap hzstar
  have hQne : observabilityDet (triadPolyField κ) triadTestPoint ≠ 0 := fun h0 ↦
    hκ.2 ⟨hκ.1, h0⟩
  exact triad_band_nonsticking_and_affine_ipe hκ0 hκ1 hκ2 ha₁ hab₁ ha₂ hab₂ hgap
    ⟨triadTestPoint, hzstar, hQne⟩

/-- **Concrete 6D nonsticking and affine IPE instantiation** (`eq:triad_test_point_2`–
`eq:triad_delta_value_2`): applies Theorem `thm:main_nonsticking_2` and Corollary `eq:main_ipe_2`
directly to the concrete non-degenerate 6-dimensional three-wave system
`triadTestConservativeSystem` at $\kappa^0 = (1/3, 1/3, 1/3)$ on the spectral band
$K_{\kappa^0}(100, 300, 200, 300, 10)$. -/
theorem triad_test_nonsticking_and_affine_ipe :
    ∃ X₀ : Set (Fin 6 → ℝ),
      X₀ ⊆ triadTestConservativeSystem.domain ∧
      MeasurableSet X₀ ∧
      triadTestConservativeSystem.measure X₀ = 1 ∧
      (∀ t : ℝ, MapsTo (triadTestConservativeSystem.flow t) X₀ X₀) ∧
      (∀ z₀ ∈ X₀, ∀ (a : Fin 6 → ℝ) (b : ℝ), (∑ i : Fin 6, a i ^ 2) = 1 →
        Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          (hyperplaneNbhd triadTestConservativeSystem.domain a b ε).indicator
            (fun _ ↦ (1 : ℝ)) (triadTestConservativeSystem.flow t z₀)) atTop)
          (𝓝[>] 0) (𝓝 0)) ∧
      (∀ z₀ ∈ X₀, IsAffinelyIntegrallyExciting
        (fun t ↦ triadTestConservativeSystem.flow t z₀)) :=
  main_nonsticking_and_affine_ipe triadTestConservativeSystem

end Papers.arxiv_2607_00091

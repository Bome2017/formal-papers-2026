module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Khoulane, Aziz El Ghazouani,
   M'hamed El Omari, "Time Reparametrization and Chaotic Dynamics in Conformable
   $C_0$-Semigroups", arXiv:2601.04105, https://arxiv.org/abs/2601.04105. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04105.ClassicalTranslationGenerator
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Generator Characterization for Conformable Translation Semigroups

Formalizes Section 6.2 of Khoulane, El Ghazouani, and El Omari (`arXiv:2601.04105`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Conjugation of the infinitesimal generators of $\{\mathcal{T}_\alpha(t)\}_{t \ge 0}$ and
   $\{\tau(t)\}_{t \ge 0}$ under $U_p$.
2. Exact distributional Sobolev characterization of the conformable translation generator
   $\mathcal{G}_\alpha$ (Proposition 11), together with its
   explicit action $\mathcal{G}_\alpha f = \alpha^{-1} \partial_x^\alpha u$ on
   $C^1_c((0, \infty))$.

## Main declarations

* `HasWeakConformableDerivOn`, `hasWeakConformableDerivOn_iff`:
  distributional conformable derivative on $(0, \infty)$ with respect to
  $d^\alpha x = x^{\alpha - 1}\,dx$.
* `conformableTranslation_generator_conj`,
  `conformableTranslation_generator_iff_hasWeakConformableDerivOn`,
  `mem_conformableTranslation_generator_domain_iff`:
  conjugation of $\mathcal{G}_\alpha$ with $\mathcal{G}_{\mathrm{cl}}$ and full distributional
  domain characterization.
* `memLp_conformableMeasure_of_contDiffOn`, `memLp_conformableDeriv_of_contDiffOn`,
  `hasWeakConformableDerivOn_of_contDiffOn`, `conformableTranslation_generator_of_contDiffOn`,
  `conformableTranslation_generator_of_contDiffOn_deriv`,
  `conformableTranslation_generator_one_of_contDiffOn`:
  explicit action of $\mathcal{G}_\alpha$ on $C^1_c((0, \infty))$.

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 6.2 (Proposition 11, L1128–1148):
    `HasWeakConformableDerivOn`, `conformableTranslation_generator_conj`,
    `conformableTranslation_generator_iff_hasWeakConformableDerivOn`,
    `mem_conformableTranslation_generator_domain_iff`,
    `conformableTranslation_generator_of_contDiffOn`,
    `conformableTranslation_generator_of_contDiffOn_deriv`,
    `conformableTranslation_generator_one_of_contDiffOn`.

## Formalization notes

* `Confshyon.tex:1128-1148` (Proposition 11): under the substitution
  $\xi = x^\alpha$, $\frac{d}{d\xi} = \alpha^{-1} x^{1 - \alpha} \frac{d}{dx} =
  \alpha^{-1} \partial_x^\alpha$, so the generator $\mathcal{G}_\alpha$ of
  $(\mathcal{T}_\alpha(t) f)(x) = f((x^\alpha + t)^{1/\alpha})$ satisfies
  $\mathcal{G}_\alpha f = \alpha^{-1} \partial_x^\alpha f$ (agreeing with $\partial_x^\alpha f$
  at $\alpha = 1$). See `Papers.arxiv_2601_04105.ErrataCounterexamples`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### 1. Generator Conjugation under $U_p$ -/

section GeneratorConjugation

/-- **Conjugation of generators (Proposition 11, L1143–1147)**:
$f \in D(\mathcal{G}_\alpha)$ iff $U_p f \in D(\mathcal{G}_{\mathrm{cl}})$, and
$U_p (\mathcal{G}_\alpha f) = \mathcal{G}_{\mathrm{cl}} (U_p f)$. -/
theorem conformableTranslation_generator_conj {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    (f ∈ (conformableTranslationSemigroup hα p hp).generator.domain ↔
        conformableLpIsometry hα p hp f ∈ (classicalLeftTranslation p hp).generator.domain) ∧
      ∀ (hf : f ∈ (conformableTranslationSemigroup hα p hp).generator.domain)
        (hg : conformableLpIsometry hα p hp f ∈ (classicalLeftTranslation p hp).generator.domain),
        conformableLpIsometry hα p hp
            ((conformableTranslationSemigroup hα p hp).generator ⟨f, hf⟩) =
          (classicalLeftTranslation p hp).generator
            ⟨conformableLpIsometry hα p hp f, hg⟩ := by
  let e := conformableLpIsometrySymmRealEquiv hα p hp
  have he_symm : e.symm f = conformableLpIsometry hα p hp f := rfl
  have hsim := conformableTranslationSemigroup_eq_similar hα p hp
  refine ⟨?_, ?_⟩
  · rw [hsim, TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
      TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
      TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff, he_symm]
  · intro hf hg
    have hf_sim : f ∈ ((classicalLeftTranslation p hp).similar e).domain := by
      rw [← hsim, ← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
      exact hf
    have hgen_eq : (conformableTranslationSemigroup hα p hp).generator =
        ((classicalLeftTranslation p hp).similar e).generator :=
      congrArg TauCeti.Semigroups.StronglyContinuousSemigroup.generator hsim
    have h1 : (conformableTranslationSemigroup hα p hp).generator ⟨f, hf⟩ =
        ((classicalLeftTranslation p hp).similar e).generator
          ⟨f, by
            rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
            exact hf_sim⟩ := by
      generalize hG : (conformableTranslationSemigroup hα p hp).generator = G at hf hgen_eq ⊢
      subst hgen_eq
      rfl
    rw [h1, TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply _ e hf_sim]
    have h2 : (classicalLeftTranslation p hp).generator
        ⟨e.symm f, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact ((classicalLeftTranslation p hp).mem_similar_domain_iff e f).mp hf_sim⟩ =
        (classicalLeftTranslation p hp).generator
          ⟨conformableLpIsometry hα p hp f, hg⟩ :=
      congrArg _ (Subtype.ext he_symm)
    rw [h2]
    exact (conformableLpIsometry hα p hp).apply_symm_apply _

end GeneratorConjugation

private lemma exists_Icc_of_hasCompactSupport_subset_Ioi {F : Type*} [Zero F] {u : ℝ → F}
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ B ∧ tsupport u ⊆ Set.Icc δ B := by
  rcases (tsupport u).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
    rw [hemp]
    exact empty_subset _
  · obtain ⟨x₀, hx₀K, hx₀_min⟩ := hu_supp.exists_isMinOn hne continuousOn_id
    obtain ⟨x₁, hx₁K, hx₁_max⟩ := hu_supp.exists_isMaxOn hne continuousOn_id
    exact ⟨x₀, x₁, hu_tsupp hx₀K, hx₀_min hx₁K, fun x hx ↦ ⟨hx₀_min hx, hx₁_max hx⟩⟩

/-! ### 3. Distributional & Smooth Conformable Generator (Proposition 11)
-/

section ConformableTranslationGenerator

/-- **Distributional conformable derivative on $(0, \infty)$ (`Confshyon.tex:1134-1139`)**:
$w$ is the distributional order-$\alpha$ conformable derivative of $f$ on $(0, \infty)$ with
respect to $d^\alpha x = x^{\alpha - 1}\,dx$ if
$f, w \in L^1_{\mathrm{loc}}((0, \infty), d^\alpha x)$ and for every real test function
$\psi \in C^\infty_c((0, \infty))$,
$$\int_0^\infty (\partial_x^\alpha \psi)(x)\, f(x)\, d^\alpha x =
  -\int_0^\infty \psi(x)\, w(x)\, d^\alpha x.$$ -/
def HasWeakConformableDerivOn (α : ℝ) (f w : ℝ → ℂ) : Prop :=
  LocallyIntegrableOn f (Set.Ioi (0 : ℝ)) (conformableMeasure α (Set.Ioi 0)) ∧
    LocallyIntegrableOn w (Set.Ioi (0 : ℝ)) (conformableMeasure α (Set.Ioi 0)) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioi (0 : ℝ) →
      ∫ x, conformableDeriv α ψ x • f x ∂(conformableMeasure α (Set.Ioi 0)) =
        -∫ x, ψ x • w x ∂(conformableMeasure α (Set.Ioi 0))

/-- Unfolding lemma for `HasWeakConformableDerivOn`. -/
theorem hasWeakConformableDerivOn_iff (α : ℝ) (f w : ℝ → ℂ) :
    HasWeakConformableDerivOn α f w ↔
      LocallyIntegrableOn f (Set.Ioi (0 : ℝ)) (conformableMeasure α (Set.Ioi 0)) ∧
        LocallyIntegrableOn w (Set.Ioi (0 : ℝ)) (conformableMeasure α (Set.Ioi 0)) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioi (0 : ℝ) →
          ∫ x, conformableDeriv α ψ x • f x ∂(conformableMeasure α (Set.Ioi 0)) =
            -∫ x, ψ x • w x ∂(conformableMeasure α (Set.Ioi 0)) :=
  Iff.rfl

private lemma locallyIntegrableOn_of_conformableLp {α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    LocallyIntegrableOn (f : ℝ → ℂ) (Set.Ioi (0 : ℝ)) (conformableMeasure α (Set.Ioi 0)) := by
  intro x (hx : 0 < x)
  let K : Set ℝ := Set.Icc (x / 2) (x + 1)
  have hK_mem : K ∈ 𝓝[Set.Ioi (0 : ℝ)] x :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  have hK_sub : K ⊆ Set.Ioi (0 : ℝ) := fun y hy ↦ (half_pos hx).trans_le hy.1
  have hK_comp : IsCompact K := isCompact_Icc
  let μ := conformableMeasure α (Set.Ioi 0)
  let μK := μ.restrict K
  have hw_cont : ContinuousOn (fun y : ℝ ↦ y ^ (α - 1)) K := fun y hy ↦
    (Real.continuousAt_rpow_const y (α - 1) (Or.inl (hK_sub hy).ne')).continuousWithinAt
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hw_cont
  have hμK_top : μK Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    change conformableMeasure α (Set.Ioi 0) K < ⊤
    rw [conformableMeasure_def, withDensity_apply _ hK_comp.measurableSet]
    calc ∫⁻ y in K, ENNReal.ofReal (y ^ (α - 1)) ∂(volume.restrict (Set.Ioi 0))
        ≤ ∫⁻ _ in K, ENNReal.ofReal (max M 0) ∂(volume.restrict (Set.Ioi 0)) := by
          refine setLIntegral_mono' hK_comp.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
            ((hM y hy).trans (le_max_left M 0)))
      _ = ENNReal.ofReal (max M 0) * volume.restrict (Set.Ioi 0) K := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (max M 0) * volume K :=
          mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) (by positivity)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_comp.measure_lt_top
  have hexp_nn : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    by_cases hp_top : p = ⊤
    · simp [hp_top]
    · have h1p : (1 : ℝ≥0∞) ≤ p := Fact.out
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top h1p)
  have hmem : MemLp (f : ℝ → ℂ) 1 μK := by
    rw [MemLp]
    calc eLpNorm (f : ℝ → ℂ) 1 μK
        ≤ eLpNorm (f : ℝ → ℂ) p μK *
            μK Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos Fact.out zero_lt_one
      _ ≤ eLpNorm (f : ℝ → ℂ) p μ *
            μK Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          mul_le_mul_of_nonneg_right
            (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity)
      _ < ⊤ := ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f)
          (ENNReal.rpow_lt_top_of_nonneg hexp_nn hμK_top.ne)
  exact ⟨K, hK_mem, memLp_one_iff_integrable.mp hmem⟩

private lemma testFunction_rpow_transform {β : ℝ} (hβ : 0 < β) {u : ℝ → ℝ}
    (hu_c : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi 0) :
    let v : ℝ → ℝ := fun t ↦ if 0 < t then u (t ^ β) else 0
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Set.Ioi 0 := by
  intro v
  obtain ⟨δ, B, hδ, hδB, hK⟩ := exists_Icc_of_hasCompactSupport_subset_Ioi hu_supp hu_tsupp
  have hB0 : 0 < B := hδ.trans_le hδB
  let δ' : ℝ := δ ^ (1 / β)
  let B' : ℝ := B ^ (1 / β)
  have hδ' : 0 < δ' := Real.rpow_pos_of_pos hδ _
  have hv_zero_left : ∀ t : ℝ, t < δ' → v t = 0 := fun t ht ↦ by
    dsimp only [v]
    split_ifs with ht0
    · have hlt : t ^ β < δ := by
        have h1 : δ' ^ β = δ := by
          dsimp only [δ']; rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
        rw [← h1]
        exact Real.rpow_lt_rpow ht0.le ht hβ
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ not_lt_of_ge (hK hm).1 hlt
    · rfl
  have hv_zero_right : ∀ t : ℝ, B' < t → v t = 0 := fun t ht ↦ by
    have ht0 : 0 < t := (Real.rpow_pos_of_pos hB0 _).trans ht
    dsimp only [v]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
    have hgt : B < t ^ β := by
      have h1 : B' ^ β = B := by
        dsimp only [B']; rw [← Real.rpow_mul hB0.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
      rw [← h1]
      exact Real.rpow_lt_rpow (Real.rpow_pos_of_pos hB0 _).le ht hβ
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ not_lt_of_ge (hK hm).2 hgt
  have hv_tsupp : tsupport v ⊆ Set.Icc δ' B' := by
    refine (closure_mono fun t ht ↦ ?_).trans isClosed_Icc.closure_eq.subset
    simp only [Function.mem_support] at ht
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt; exact ht (hv_zero_left t hlt)
    · by_contra hgt; push Not at hgt; exact ht (hv_zero_right t hgt)
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_tsupport v |>.trans hv_tsupp), hv_tsupp.trans fun t ht ↦ hδ'.trans_le ht.1⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht0 : 0 < t
  · have hev : v =ᶠ[𝓝 t] fun s : ℝ ↦ u (s ^ β) := by
      filter_upwards [Ioi_mem_nhds ht0] with s (hs : 0 < s)
      dsimp only [v]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
    exact (hu_c.contDiffAt.comp t
      (contDiffAt_infty.mpr fun _ ↦ Real.contDiffAt_rpow_const
        (Or.inl ht0.ne'))).congr_of_eventuallyEq hev
  · have hlt : t < δ' := (not_lt.mp ht0).trans_lt hδ'
    have hev : v =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact hv_zero_left s hs
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma testFunction_transport_integrals {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f w : ConformableLp ℂ p α (Set.Ioi 0))
    {φ ψ : ℝ → ℝ} (_hφ_c : ContDiff ℝ ∞ φ) (_hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.Ioi 0)
    (hψ_c : ContDiff ℝ ∞ ψ) (_hψ_supp : HasCompactSupport ψ)
    (_hψ_tsupp : tsupport ψ ⊆ Set.Ioi 0)
    (hrel : ∀ ξ : ℝ, 0 < ξ → φ ξ = ψ (ξ ^ (1 / α))) :
    ∫ ξ, lineDeriv ℝ φ ξ 1 • (conformableLpIsometry hα p hp f : ℝ → ℂ) ξ =
      (α ^ (-(1 / p.toReal)) : ℝ) •
        ∫ x, conformableDeriv α ψ x • (f : ℝ → ℂ) x ∂(conformableMeasure α (Set.Ioi 0)) ∧
    ∫ ξ, φ ξ • (conformableLpIsometry hα p hp w : ℝ → ℂ) ξ =
      (α ^ (-(1 / p.toReal)) : ℝ) •
        ∫ x, ψ x • (α • (w : ℝ → ℂ) x) ∂(conformableMeasure α (Set.Ioi 0)) := by
  let U := conformableLpIsometry hα p hp
  let c : ℝ := α ^ (-(1 / p.toReal))
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ioi 0) := hψ_c.contDiffOn.of_le (by simp)
  have hderiv_rel : ∀ ξ : ℝ, 0 < ξ →
      lineDeriv ℝ φ ξ 1 = α⁻¹ * conformableDeriv α ψ (ξ ^ (1 / α)) := fun ξ hξ ↦ by
    rw [TauCeti.lineDeriv_one]
    have hev : φ =ᶠ[𝓝 ξ] fun η : ℝ ↦ ψ (η ^ (1 / α)) := by
      filter_upwards [Ioi_mem_nhds hξ] with η (hη : 0 < η)
      exact hrel η hη
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hd1 : HasDerivAt (fun η : ℝ ↦ η ^ (1 / α)) ((1 / α) * ξ ^ (1 / α - 1)) ξ :=
      Real.hasDerivAt_rpow_const (Or.inl hξ.ne')
    have hd2 : HasDerivAt ψ (deriv ψ (ξ ^ (1 / α))) (ξ ^ (1 / α)) :=
      (hψ_c.differentiable (by simp) _).hasDerivAt
    have hcomp := (hd2.comp ξ hd1).deriv
    change deriv (fun η ↦ ψ (η ^ (1 / α))) ξ = _ at hcomp
    have hxpos : 0 < ξ ^ (1 / α) := Real.rpow_pos_of_pos hξ _
    rw [conformableDeriv_real_eq_of_contDiffOn hxpos hψ_c1]
    have hexp : (ξ ^ (1 / α)) ^ (1 - α) = ξ ^ (1 / α - 1) := by
      rw [← Real.rpow_mul hξ.le]
      congr 1
      field_simp [hα.ne']
    rw [hcomp, hexp]
    ring
  have hmap_int : ∀ (H : ℝ → ℂ),
      AEStronglyMeasurable H (conformableMeasure α (Set.Ioi 0)) →
      ∫ ξ in Set.Ioi (0 : ℝ), H (ξ ^ (1 / α)) =
        α • ∫ x, H x ∂(conformableMeasure α (Set.Ioi 0)) := fun H hH ↦ by
    have hmeas : AEMeasurable (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (measurable_id.pow_const (1 / α)).aemeasurable
    have hH' : AEStronglyMeasurable H
        (Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rw [map_rpow_inv_volume_Ioi hα]
      exact hH.smul_measure _
    rw [← integral_map hmeas hH', map_rpow_inv_volume_Ioi hα, integral_smul_measure,
      ENNReal.toReal_ofReal hα.le]
  have h1_aes : AEStronglyMeasurable
      (fun x : ℝ ↦ conformableDeriv α ψ x • (f : ℝ → ℂ) x)
      (conformableMeasure α (Set.Ioi 0)) := by
    have hcd_eq : Set.EqOn (conformableDeriv α ψ) (fun x : ℝ ↦ x ^ (1 - α) * deriv ψ x)
        (Set.Ioi 0) :=
      fun x (hx : 0 < x) ↦ conformableDeriv_real_eq_of_contDiffOn hx hψ_c1
    have hcd_cont : ContinuousOn (conformableDeriv α ψ) (Set.Ioi 0) :=
      ContinuousOn.congr (ContinuousOn.mul (fun x hx ↦
        (Real.continuousAt_rpow_const x (1 - α)
          (Or.inl (Set.mem_Ioi.mp hx).ne')).continuousWithinAt)
        (hψ_c.continuous_deriv (by simp)).continuousOn) hcd_eq
    have hcd_meas : AEStronglyMeasurable (conformableDeriv α ψ)
        (conformableMeasure α (Set.Ioi 0)) := by
      rw [conformableMeasure_def]
      exact (hcd_cont.aestronglyMeasurable measurableSet_Ioi).mono_ac
        (withDensity_absolutelyContinuous _ _)
    exact hcd_meas.smul (Lp.aestronglyMeasurable f)
  have h2_aes : AEStronglyMeasurable
      (fun x : ℝ ↦ ψ x • (w : ℝ → ℂ) x) (conformableMeasure α (Set.Ioi 0)) :=
    hψ_c.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable w)
  refine ⟨?_, ?_⟩
  · have hlhs_eq : ∫ ξ, lineDeriv ℝ φ ξ 1 • (U f : ℝ → ℂ) ξ =
        ∫ ξ in Set.Ioi (0 : ℝ),
          (α⁻¹ * c) • (conformableDeriv α ψ (ξ ^ (1 / α)) • (f : ℝ → ℂ) (ξ ^ (1 / α))) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
        fun ξ hξ ↦ by
          rw [TauCeti.lineDeriv_one,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hφ_tsupp (tsupport_deriv_subset hm)),
            zero_smul]]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      have hUf := (ae_restrict_iff' measurableSet_Ioi).mp (conformableLpIsometry_ae_eq hα p hp f)
      filter_upwards [hUf] with ξ hξ_ae (hξ : 0 < ξ)
      rw [hderiv_rel ξ hξ, hξ_ae hξ]
      simp only [Complex.real_smul]
      dsimp only [c]
      push_cast
      ring
    have hcoeff : (α⁻¹ * c) * α = c := by
      rw [mul_assoc, mul_comm c α, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    rw [hlhs_eq, integral_smul, hmap_int _ h1_aes, smul_smul, hcoeff]
  · have hlhs_eq : ∫ ξ, φ ξ • (U w : ℝ → ℂ) ξ =
        ∫ ξ in Set.Ioi (0 : ℝ), c • (ψ (ξ ^ (1 / α)) • (w : ℝ → ℂ) (ξ ^ (1 / α))) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
        fun ξ hξ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hφ_tsupp hm), zero_smul]]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      have hUw := (ae_restrict_iff' measurableSet_Ioi).mp (conformableLpIsometry_ae_eq hα p hp w)
      filter_upwards [hUw] with ξ hξ_ae (hξ : 0 < ξ)
      rw [hrel ξ hξ, hξ_ae hξ, smul_comm (ψ (ξ ^ (1 / α))) c]
    have hw_smul : ∫ x, ψ x • (α • (w : ℝ → ℂ) x) ∂(conformableMeasure α (Set.Ioi 0)) =
        α • ∫ x, ψ x • (w : ℝ → ℂ) x ∂(conformableMeasure α (Set.Ioi 0)) := by
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ smul_comm (ψ x) α _)
    rw [hlhs_eq, integral_smul, hmap_int _ h2_aes, ← hw_smul]

/-- **Full distributional Sobolev characterization of $\mathcal{G}_\alpha$
(Proposition 11, L1128–1140)**: for $\alpha > 0$, $1 \le p < \infty$,
and $f, w \in L^{p,\alpha}(\mathbb{R}_+)$, $f \in D(\mathcal{G}_\alpha)$ with
$\mathcal{G}_\alpha f = w$ if and only if $\alpha w$ is the distributional conformable derivative
$\partial_x^\alpha f$ on $(0, \infty)$ (i.e.,
$\mathcal{G}_\alpha f = \alpha^{-1} \partial_x^\alpha f$). -/
theorem conformableTranslation_generator_iff_hasWeakConformableDerivOn {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f w : ConformableLp ℂ p α (Set.Ioi 0)) :
    (∃ hf : f ∈ (conformableTranslationSemigroup hα p hp).generator.domain,
        (conformableTranslationSemigroup hα p hp).generator ⟨f, hf⟩ = w) ↔
      HasWeakConformableDerivOn α f (fun x ↦ α • (w : ℝ → ℂ) x) := by
  let U := conformableLpIsometry hα p hp
  have hconj_iff :
      (∃ hf : f ∈ (conformableTranslationSemigroup hα p hp).generator.domain,
          (conformableTranslationSemigroup hα p hp).generator ⟨f, hf⟩ = w) ↔
        ∃ hg : U f ∈ (classicalLeftTranslation p hp).generator.domain,
          (classicalLeftTranslation p hp).generator ⟨U f, hg⟩ = U w := by
    refine ⟨fun ⟨hf, hgen⟩ ↦ ?_, fun ⟨hg, hgen⟩ ↦ ?_⟩
    · have hg := ((conformableTranslation_generator_conj hα p hp f).1).mp hf
      refine ⟨hg, ?_⟩
      rw [← (conformableTranslation_generator_conj hα p hp f).2 hf hg, hgen]
    · have hf := ((conformableTranslation_generator_conj hα p hp f).1).mpr hg
      refine ⟨hf, ?_⟩
      apply U.injective
      rw [(conformableTranslation_generator_conj hα p hp f).2 hf hg, hgen]
  rw [hconj_iff, classicalLeftTranslation_generator_iff_hasWeakLineDerivOn p hp (U f) (U w)]
  have hc_ne : (α ^ (-(1 / p.toReal)) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have huf_loc : LocallyIntegrableOn (U f : ℝ → ℂ) (Set.Ioi 0) volume :=
    MeasureTheory.Lp.locallyIntegrableOn (U f) Fact.out
  have huw_loc : LocallyIntegrableOn (U w : ℝ → ℂ) (Set.Ioi 0) volume :=
    MeasureTheory.Lp.locallyIntegrableOn (U w) Fact.out
  have hf_loc : LocallyIntegrableOn (f : ℝ → ℂ) (Set.Ioi 0) (conformableMeasure α (Set.Ioi 0)) :=
    locallyIntegrableOn_of_conformableLp f
  have hw_loc : LocallyIntegrableOn (fun x ↦ α • (w : ℝ → ℂ) x) (Set.Ioi 0)
      (conformableMeasure α (Set.Ioi 0)) :=
    (locallyIntegrableOn_of_conformableLp w).smul α
  rw [TauCeti.hasWeakLineDerivOn_iff huf_loc huw_loc, hasWeakConformableDerivOn_iff]
  refine ⟨fun hline ↦ ⟨hf_loc, hw_loc, fun ψ hψ_c hψ_supp hψ_tsupp ↦ ?_⟩,
    fun ⟨_, _, hconf⟩ φ hφ_c hφ_supp hφ_tsupp ↦ ?_⟩
  · let φ : ℝ → ℝ := fun ξ ↦ if 0 < ξ then ψ (ξ ^ (1 / α)) else 0
    obtain ⟨hφ_c, hφ_supp, hφ_tsupp⟩ :=
      testFunction_rpow_transform (one_div_pos.mpr hα) hψ_c hψ_supp hψ_tsupp
    have hrel : ∀ ξ : ℝ, 0 < ξ → φ ξ = ψ (ξ ^ (1 / α)) := fun ξ hξ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hξ h
    obtain ⟨ht1, ht2⟩ := testFunction_transport_integrals hα p hp f w
      hφ_c hφ_supp hφ_tsupp hψ_c hψ_supp hψ_tsupp hrel
    have hline_φ := hline φ hφ_c hφ_supp hφ_tsupp
    rw [ht1, ht2, ← smul_neg] at hline_φ
    exact smul_right_injective ℂ hc_ne (by simpa only [Complex.real_smul] using hline_φ)
  · let ψ : ℝ → ℝ := fun x ↦ if 0 < x then φ (x ^ α) else 0
    obtain ⟨hψ_c, hψ_supp, hψ_tsupp⟩ :=
      testFunction_rpow_transform hα hφ_c hφ_supp hφ_tsupp
    have hrel : ∀ ξ : ℝ, 0 < ξ → φ ξ = ψ (ξ ^ (1 / α)) := fun ξ hξ ↦ by
      have hpow_pos : 0 < ξ ^ (1 / α) := Real.rpow_pos_of_pos hξ _
      have heq : (ξ ^ (1 / α)) ^ α = ξ := by
        rw [← Real.rpow_mul hξ.le, one_div_mul_cancel hα.ne', Real.rpow_one]
      dsimp only [ψ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpow_pos h), heq]
    obtain ⟨ht1, ht2⟩ := testFunction_transport_integrals hα p hp f w
      hφ_c hφ_supp hφ_tsupp hψ_c hψ_supp hψ_tsupp hrel
    rw [ht1, ht2, ← smul_neg, hconf ψ hψ_c hψ_supp hψ_tsupp]

/-- Domain characterization of $\mathcal{G}_\alpha$:
$D(\mathcal{G}_\alpha) = \{f \in L^{p,\alpha}(\mathbb{R}_+) :
\partial_x^\alpha f \in L^{p,\alpha}(\mathbb{R}_+)\}$. -/
theorem mem_conformableTranslation_generator_domain_iff {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    f ∈ (conformableTranslationSemigroup hα p hp).generator.domain ↔
      ∃ d : ConformableLp ℂ p α (Set.Ioi 0), HasWeakConformableDerivOn α f d := by
  refine ⟨fun hf ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · let g := (conformableTranslationSemigroup hα p hp).generator ⟨f, hf⟩
    refine ⟨α • g, ?_⟩
    have h := (conformableTranslation_generator_iff_hasWeakConformableDerivOn hα p hp f g).mp
      ⟨hf, rfl⟩
    refine ⟨locallyIntegrableOn_of_conformableLp f, locallyIntegrableOn_of_conformableLp (α • g),
      fun ψ hψ_c hψ_supp hψ_tsupp ↦ ?_⟩
    rw [h.2.2 ψ hψ_c hψ_supp hψ_tsupp]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul α g] with x hx
    rw [hx, Pi.smul_apply]
  · refine ((conformableTranslation_generator_iff_hasWeakConformableDerivOn hα p hp f
        ((α⁻¹ : ℝ) • d)).mpr ?_).1
    refine ⟨hd.1, (locallyIntegrableOn_of_conformableLp ((α⁻¹ : ℝ) • d)).smul α,
      fun ψ hψ_c hψ_supp hψ_tsupp ↦ ?_⟩
    rw [hd.2.2 ψ hψ_c hψ_supp hψ_tsupp]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (α⁻¹ : ℝ) d] with x hx
    rw [hx, Pi.smul_apply, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hα.ne', mul_one]

private lemma contDiff_of_contDiffOn_Ioi_of_tsupp_subset {u : ℝ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ))) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    ContDiff ℝ 1 u := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · exact hu_c1.contDiffAt (Ioi_mem_nhds hx)
  · have hx_not : x ∉ tsupport u := fun hmem ↦ hx (hu_tsupp hmem)
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx_not] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma memLp_conformableMeasure_of_continuousOn_tsupp {α : ℝ} (p : ℝ≥0∞) (_hp : p ≠ ⊤)
    {δ B : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)))
    (hg_tsupp : tsupport g ⊆ Set.Icc δ B) :
    MemLp g p (conformableMeasure α (Set.Ioi 0)) := by
  have hg_meas : AEStronglyMeasurable g (conformableMeasure α (Set.Ioi 0)) := by
    rw [conformableMeasure_def]
    exact (hg_cont.aestronglyMeasurable measurableSet_Ioi).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hIcc_sub : Set.Icc δ B ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hδ.trans_le hx.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hIcc_sub)
  have hw_cont : ContinuousOn (fun x : ℝ ↦ x ^ (α - 1)) (Set.Icc δ B) := fun x hx ↦
    (Real.continuousAt_rpow_const x (α - 1) (Or.inl (hIcc_sub hx).ne')).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hμ_fin : conformableMeasure α (Set.Ioi 0) (Set.Icc δ B) < ⊤ := by
    rw [conformableMeasure_def, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict_of_subset hIcc_sub]
    calc ∫⁻ x in Set.Icc δ B, ENNReal.ofReal (x ^ (α - 1))
        ≤ ∫⁻ _ in Set.Icc δ B, ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
            ((hM x hx).trans (le_max_left M 0)))
      _ = ENNReal.ofReal (max M 0) * volume (Set.Icc δ B) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  have hdom : ∀ x : ℝ, ‖g x‖ ≤ ‖(Set.Icc δ B).indicator (fun _ ↦ max C 0) x‖ := fun x ↦ by
    by_cases hx : x ∈ Set.Icc δ B
    · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
      exact (hC x hx).trans (le_max_left C 0)
    · simp [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hg_tsupp hm))]
  rw [MemLp]
  calc eLpNorm g p (conformableMeasure α (Set.Ioi 0))
      ≤ eLpNorm ((Set.Icc δ B).indicator fun _ ↦ max C 0) p
          (conformableMeasure α (Set.Ioi 0)) :=
        eLpNorm_mono hg_meas hdom
    _ ≤ ‖max C 0‖ₑ * (conformableMeasure α (Set.Ioi 0) (Set.Icc δ B)) ^ (1 / p.toReal) :=
        eLpNorm_indicator_const_le (max C 0) p measurableSet_Icc.nullMeasurableSet
    _ < ⊤ := ENNReal.mul_lt_top eNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_fin.ne)

/-- Any $u \in C^1((0, \infty); \mathbb{C})$ compactly supported inside $(0, \infty)$ belongs to
$L^{p,\alpha}(\mathbb{R}_+)$ for $1 \le p < \infty$. -/
theorem memLp_conformableMeasure_of_contDiffOn {α : ℝ} (p : ℝ≥0∞) (hp : p ≠ ⊤)
    {u : ℝ → ℂ} (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)))
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    MemLp u p (conformableMeasure α (Set.Ioi 0)) := by
  obtain ⟨δ, _, hδ, _, hK⟩ := exists_Icc_of_hasCompactSupport_subset_Ioi hu_supp hu_tsupp
  exact memLp_conformableMeasure_of_continuousOn_tsupp p hp hδ hu_c1.continuousOn hK

/-- For $u \in C^1((0, \infty); \mathbb{C})$ compactly supported inside $(0, \infty)$, its
conformable derivative $\partial_x^\alpha u$ belongs to $L^{p,\alpha}(\mathbb{R}_+)$ for
$1 \le p < \infty$. -/
theorem memLp_conformableDeriv_of_contDiffOn {α : ℝ} (p : ℝ≥0∞) (hp : p ≠ ⊤)
    {u : ℝ → ℂ} (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)))
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    MemLp (conformableDeriv α u) p (conformableMeasure α (Set.Ioi 0)) := by
  obtain ⟨δ, B, hδ, _, hK⟩ := exists_Icc_of_hasCompactSupport_subset_Ioi hu_supp hu_tsupp
  have hu_full : ContDiff ℝ 1 u := contDiff_of_contDiffOn_Ioi_of_tsupp_subset hu_c1 hu_tsupp
  have hcont_deriv : ContinuousOn (conformableDeriv α u) (Set.Ioi (0 : ℝ)) := by
    have heq : Set.EqOn (conformableDeriv α u)
        (fun x : ℝ ↦ (x ^ (1 - α) : ℝ) * deriv u x) (Set.Ioi (0 : ℝ)) :=
      fun x (hx : 0 < x) ↦ conformableDeriv_complex_eq_of_contDiffOn hx hu_c1
    refine ContinuousOn.congr (ContinuousOn.mul ?_ (hu_full.continuous_deriv le_rfl).continuousOn)
      heq
    exact Complex.continuous_ofReal.comp_continuousOn fun x (hx : 0 < x) ↦
      (Real.continuousAt_rpow_const x (1 - α) (Or.inl hx.ne')).continuousWithinAt
  have htsupp_deriv : tsupport (conformableDeriv α u) ⊆ Set.Icc δ B := by
    refine (closure_mono ?_).trans isClosed_Icc.closure_eq.subset
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra hx_not
    have hx_not' : x ∉ tsupport u := fun hm ↦ hx_not (hK hm)
    have hcont_map : ContinuousAt (fun ε : ℝ ↦ x + ε * x ^ (1 - α)) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hpre : (fun ε : ℝ ↦ x + ε * x ^ (1 - α)) ⁻¹' (tsupport u)ᶜ ∈ 𝓝 (0 : ℝ) :=
      hcont_map.preimage_mem_nhds (by
        simpa using (isClosed_tsupport u).isOpen_compl.mem_nhds hx_not')
    have hq : conformableDiffQuot α u x =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [nhdsWithin_le_nhds hpre] with ε hε
      rw [conformableDiffQuot_apply, image_eq_zero_of_notMem_tsupport hε,
        image_eq_zero_of_notMem_tsupport hx_not', sub_zero, smul_zero, Pi.zero_apply]
    have hcd : HasConformableDerivAt α u 0 x :=
      (tendsto_const_nhds (x := (0 : ℂ))).congr' hq.symm
    exact hx hcd.conformableDeriv
  exact memLp_conformableMeasure_of_continuousOn_tsupp p hp hδ hcont_deriv htsupp_deriv

/-- Every $u \in C^1_c((0, \infty); \mathbb{C})$ has weak conformable derivative equal to its
pointwise conformable derivative $\partial_x^\alpha u$. -/
theorem hasWeakConformableDerivOn_of_contDiffOn (α : ℝ)
    {u : ℝ → ℂ} (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)))
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    HasWeakConformableDerivOn α u (conformableDeriv α u) := by
  have hu_mem := memLp_conformableMeasure_of_contDiffOn (α := α) 1 (by norm_num)
    hu_c1 hu_supp hu_tsupp
  have hdu_mem := memLp_conformableDeriv_of_contDiffOn (α := α) 1 (by norm_num)
    hu_c1 hu_supp hu_tsupp
  have hu_loc : LocallyIntegrableOn u (Set.Ioi 0) (conformableMeasure α (Set.Ioi 0)) :=
    (locallyIntegrableOn_of_conformableLp (hu_mem.toLp u)).congr
      (hu_mem.coeFn_toLp.filter_mono (ae_restrict_le (s := Set.Ioi 0)))
  have hdu_loc : LocallyIntegrableOn (conformableDeriv α u) (Set.Ioi 0)
      (conformableMeasure α (Set.Ioi 0)) :=
    (locallyIntegrableOn_of_conformableLp (hdu_mem.toLp (conformableDeriv α u))).congr
      (hdu_mem.coeFn_toLp.filter_mono (ae_restrict_le (s := Set.Ioi 0)))
  refine ⟨hu_loc, hdu_loc, fun ψ hψ_c hψ_supp hψ_tsupp ↦ ?_⟩
  obtain ⟨δ, B, hδ, hδB, hK⟩ := exists_Icc_of_hasCompactSupport_subset_Ioi hψ_supp hψ_tsupp
  have hu_full : ContDiff ℝ 1 u := contDiff_of_contDiffOn_Ioi_of_tsupp_subset hu_c1 hu_tsupp
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ioi 0) := hψ_c.contDiffOn.of_le (by simp)
  have hIoo_sub : Set.Ioo (δ / 2) (B + 1) ⊆ Set.Ioi (0 : ℝ) :=
    fun x hx ↦ (half_pos hδ).trans hx.1
  let w : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (x ^ (α - 1))
  have hw_meas : Measurable w := (measurable_id.pow_const _).real_toNNReal
  have hw_eq : (fun x : ℝ ↦ ENNReal.ofReal (x ^ (α - 1))) = fun x ↦ (w x : ℝ≥0∞) := rfl
  have hlhs_set : ∫ x, conformableDeriv α ψ x • u x ∂(conformableMeasure α (Set.Ioi 0)) =
      ∫ x in Set.Ioo (δ / 2) (B + 1), deriv ψ x • u x := by
    have hcomp_eq : ∀ x : ℝ, x ∉ Set.Ioo (δ / 2) (B + 1) →
        conformableDeriv α ψ x • u x = 0 := fun x hx ↦ by
      have hx_not : x ∉ tsupport ψ := fun hm ↦
        hx ⟨by linarith [(hK hm).1], by linarith [(hK hm).2]⟩
      have hpre : (fun ε : ℝ ↦ x + ε * x ^ (1 - α)) ⁻¹' (tsupport ψ)ᶜ ∈ 𝓝 (0 : ℝ) :=
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).preimage_mem_nhds
          (by simpa using (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx_not)
      have hcd_has : HasConformableDerivAt α ψ 0 x :=
        (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
          filter_upwards [nhdsWithin_le_nhds hpre] with ε hε
          rw [conformableDiffQuot_apply, image_eq_zero_of_notMem_tsupport hε,
            image_eq_zero_of_notMem_tsupport hx_not, sub_zero, smul_zero])
      rw [hcd_has.conformableDeriv, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_eq, conformableMeasure_def, hw_eq,
      setIntegral_withDensity_eq_setIntegral_smul hw_meas _ measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hIoo_sub]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := (half_pos hδ).trans hx.1
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg hx0.le _),
      conformableDeriv_real_eq_of_contDiffOn hx0 hψ_c1, smul_smul]
    congr 1
    rw [← mul_assoc, ← Real.rpow_add hx0, sub_add_sub_cancel', sub_self, Real.rpow_zero, one_mul]
  have hrhs_set : ∫ x, ψ x • conformableDeriv α u x ∂(conformableMeasure α (Set.Ioi 0)) =
      ∫ x in Set.Ioo (δ / 2) (B + 1), ψ x • deriv u x := by
    have hcomp_eq : ∀ x : ℝ, x ∉ Set.Ioo (δ / 2) (B + 1) →
        ψ x • conformableDeriv α u x = 0 := fun x hx ↦ by
      have hx_not : x ∉ tsupport ψ := fun hm ↦
        hx ⟨by linarith [(hK hm).1], by linarith [(hK hm).2]⟩
      rw [image_eq_zero_of_notMem_tsupport hx_not, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_eq, conformableMeasure_def, hw_eq,
      setIntegral_withDensity_eq_setIntegral_smul hw_meas _ measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hIoo_sub]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := (half_pos hδ).trans hx.1
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg hx0.le _),
      conformableDeriv_eq_of_contDiffOn hx0 hu_c1, smul_smul, smul_smul]
    congr 1
    calc x ^ (α - 1) * ψ x * x ^ (1 - α) = ψ x * (x ^ (α - 1) * x ^ (1 - α)) := by ring
      _ = ψ x := by
          rw [← Real.rpow_add hx0, sub_add_sub_cancel', sub_self, Real.rpow_zero, mul_one]
  rw [hlhs_set, hrhs_set]
  have ha_le : δ / 2 ≤ B + 1 := by linarith
  have h_ibp : ∫ x in (δ / 2)..(B + 1), (deriv ψ x • u x + ψ x • deriv u x) = 0 := by
    have hprod_deriv : ∀ x ∈ Set.uIcc (δ / 2) (B + 1),
        HasDerivAt (fun t ↦ ψ t • u t) (deriv ψ x • u x + ψ x • deriv u x) x := fun x _ ↦
      ((hψ_c.differentiable (by simp) x).hasDerivAt.smul
        (hu_full.differentiable (by simp) x).hasDerivAt).congr_deriv (add_comm _ _)
    have hprod_int : IntervalIntegrable (fun x ↦ deriv ψ x • u x + ψ x • deriv u x)
        volume (δ / 2) (B + 1) :=
      (((hψ_c.continuous_deriv (by simp)).smul hu_full.continuous).add
        (hψ_c.continuous.smul (hu_full.continuous_deriv le_rfl))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hprod_int,
      image_eq_zero_of_notMem_tsupport (f := ψ) (fun hm ↦ by linarith [(hK hm).2]),
      image_eq_zero_of_notMem_tsupport (f := ψ) (fun hm ↦ by linarith [(hK hm).1]),
      zero_smul, zero_smul, sub_zero]
  have hint1 : IntervalIntegrable (fun x ↦ deriv ψ x • u x) volume (δ / 2) (B + 1) :=
    ((hψ_c.continuous_deriv (by simp)).smul hu_full.continuous).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x ↦ ψ x • deriv u x) volume (δ / 2) (B + 1) :=
    (hψ_c.continuous.smul (hu_full.continuous_deriv le_rfl)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2] at h_ibp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_le]
  exact eq_neg_of_add_eq_zero_left h_ibp

/-- **Smooth action of the conformable translation generator
(Proposition 11, L1128–1148)**: for $\alpha > 0$, $1 \le p < \infty$,
and $u \in C^1((0, \infty); \mathbb{C})$ compactly supported inside $(0, \infty)$, the
$L^{p,\alpha}(\mathbb{R}_+)$ class $f$ of $u$ lies in $D(\mathcal{G}_\alpha)$ and satisfies
$$(\mathcal{G}_\alpha f)(x) = \alpha^{-1} \partial_x^\alpha u(x)$$
almost everywhere with respect to $d^\alpha x$ on $(0, \infty)$. -/
theorem conformableTranslation_generator_of_contDiffOn {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u : ℝ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)))
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    ∃ hf : (memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u ∈
        (conformableTranslationSemigroup hα p hp).generator.domain,
      (conformableTranslationSemigroup hα p hp).generator
          ⟨(memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u, hf⟩ =ᵐ[
        conformableMeasure α (Set.Ioi 0)]
        fun x : ℝ ↦ (α⁻¹ : ℝ) • conformableDeriv α u x := by
  let f : ConformableLp ℂ p α (Set.Ioi 0) :=
    (memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u
  let hf_mem := memLp_conformableMeasure_of_contDiffOn (α := α) p hp hu_c1 hu_supp hu_tsupp
  let hdu_mem := memLp_conformableDeriv_of_contDiffOn (α := α) p hp hu_c1 hu_supp hu_tsupp
  let w : ConformableLp ℂ p α (Set.Ioi 0) := (α⁻¹ : ℝ) • hdu_mem.toLp (conformableDeriv α u)
  have hweak_u := hasWeakConformableDerivOn_of_contDiffOn α hu_c1 hu_supp hu_tsupp
  have hf_ae : (f : ℝ → ℂ) =ᵐ[conformableMeasure α (Set.Ioi 0)] u := hf_mem.coeFn_toLp
  have hw_ae : (fun x ↦ α • (w : ℝ → ℂ) x) =ᵐ[conformableMeasure α (Set.Ioi 0)]
      conformableDeriv α u := by
    filter_upwards [Lp.coeFn_smul (α⁻¹ : ℝ) (hdu_mem.toLp (conformableDeriv α u)),
      hdu_mem.coeFn_toLp] with x hx1 hx2
    dsimp only [w] at hx1 ⊢
    rw [hx1, Pi.smul_apply, hx2, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  have hweak_f : HasWeakConformableDerivOn α f (fun x ↦ α • (w : ℝ → ℂ) x) := by
    refine ⟨locallyIntegrableOn_of_conformableLp f,
      (locallyIntegrableOn_of_conformableLp w).smul α, fun ψ hψ_c hψ_supp hψ_tsupp ↦ ?_⟩
    have hl : ∫ x, conformableDeriv α ψ x • (f : ℝ → ℂ) x ∂(conformableMeasure α (Set.Ioi 0)) =
        ∫ x, conformableDeriv α ψ x • u x ∂(conformableMeasure α (Set.Ioi 0)) :=
      integral_congr_ae (hf_ae.mono fun x hx ↦ congrArg (conformableDeriv α ψ x • ·) hx)
    have hr : ∫ x, ψ x • (α • (w : ℝ → ℂ) x) ∂(conformableMeasure α (Set.Ioi 0)) =
        ∫ x, ψ x • conformableDeriv α u x ∂(conformableMeasure α (Set.Ioi 0)) :=
      integral_congr_ae (hw_ae.mono fun x hx ↦ congrArg (ψ x • ·) hx)
    rw [hl, hr, hweak_u.2.2 ψ hψ_c hψ_supp hψ_tsupp]
  obtain ⟨hf_dom, hgen⟩ :=
    (conformableTranslation_generator_iff_hasWeakConformableDerivOn hα p hp f w).mpr hweak_f
  refine ⟨hf_dom, ?_⟩
  rw [hgen]
  filter_upwards [Lp.coeFn_smul (α⁻¹ : ℝ) (hdu_mem.toLp (conformableDeriv α u)),
    hdu_mem.coeFn_toLp] with x hx1 hx2
  dsimp only [w] at hx1 ⊢
  rw [hx1, Pi.smul_apply, hx2]

/-- Explicit derivative form of `conformableTranslation_generator_of_contDiffOn`:
$(\mathcal{G}_\alpha f)(x) = \alpha^{-1} x^{1 - \alpha} u'(x)$ almost everywhere on
$(0, \infty)$. -/
theorem conformableTranslation_generator_of_contDiffOn_deriv {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u : ℝ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)))
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    ∃ hf : (memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u ∈
        (conformableTranslationSemigroup hα p hp).generator.domain,
      (conformableTranslationSemigroup hα p hp).generator
          ⟨(memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u, hf⟩ =ᵐ[
        conformableMeasure α (Set.Ioi 0)]
        fun x : ℝ ↦ (α⁻¹ * x ^ (1 - α) : ℝ) • deriv u x := by
  let f : ConformableLp ℂ p α (Set.Ioi 0) :=
    (memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u
  obtain ⟨hf, hae⟩ := conformableTranslation_generator_of_contDiffOn hα p hp hu_c1 hu_supp hu_tsupp
  refine ⟨hf, ?_⟩
  have hI : ∀ᵐ x ∂conformableMeasure α (Set.Ioi 0), x ∈ Set.Ioi (0 : ℝ) := by
    rw [conformableMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hae, hI] with x hx (hx0 : 0 < x)
  rw [hx, conformableDeriv_eq_of_contDiffOn hx0 hu_c1, smul_smul]

/-- Specialization to $\alpha = 1$: $(\mathcal{G}_1 f)(x) = \partial_x^1 u(x) = u'(x)$ almost
everywhere on $(0, \infty)$. -/
theorem conformableTranslation_generator_one_of_contDiffOn
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u : ℝ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)))
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    ∃ hf : (memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u ∈
        (conformableTranslationSemigroup zero_lt_one p hp).generator.domain,
      (conformableTranslationSemigroup zero_lt_one p hp).generator
          ⟨(memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u, hf⟩ =ᵐ[
        conformableMeasure 1 (Set.Ioi 0)]
        fun x : ℝ ↦ conformableDeriv 1 u x := by
  let f : ConformableLp ℂ p 1 (Set.Ioi 0) :=
    (memLp_conformableMeasure_of_contDiffOn p hp hu_c1 hu_supp hu_tsupp).toLp u
  obtain ⟨hf, hae⟩ :=
    conformableTranslation_generator_of_contDiffOn zero_lt_one p hp hu_c1 hu_supp hu_tsupp
  refine ⟨hf, ?_⟩
  filter_upwards [hae] with x hx
  simpa using hx

end ConformableTranslationGenerator

end Papers.arxiv_2601_04105

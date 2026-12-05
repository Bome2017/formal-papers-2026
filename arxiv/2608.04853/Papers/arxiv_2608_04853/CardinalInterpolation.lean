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

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Papers.arxiv_2608_04853.ConcreteSubgroupDualities
public import Papers.arxiv_2608_04853.MainOperators
public import Papers.arxiv_2608_04853.PeriodicSeriesBounds

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Cardinal Interpolation on `ℝ` and `hℤ` (Section 4.2)

This module formalizes Section 4.2 (`examples.tex` lines 29–102) of Daniel Winkle,
*"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact Abelian Groups and
Gaussian Conditioning"* (`arXiv:2608.04853v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Concrete `hℤ` harmonic formulas (`examples.tex` lines 39–58)**:
   - Weighted `ℓ²(hℤ)` norm identity `‖g‖² = h ∑_{m ∈ ℤ} |g(hm)|²`.
   - Discrete-to-interval Fourier transform `ĝ(t) = h ∑_{m ∈ ℤ} g(hm) e^{-2π i h m t}` on
     `[0, 1/h)` and exact `L²` Fourier inversion `g(hm) = ∫_0^{1/h} ĝ(t) e^{2π i h m t} dt`.
   - Poisson summation restriction identity (`cardinal_poisson_restriction`):
     `ĝ(t) = ∑_{j ∈ ℤ} f̂(t + j / h)` for `f ∈ C_c(ℝ)` with summable periodized Fourier
     transform.
2. **General cardinal minimal-norm extension operator `M_h` (`examples.tex` lines 60–76)**:
   - Coset formulas for `k̂_H` and `A_h` (`cardinal_restrictedDensity_and_ratio`), and under
     `sup_{t ∈ [0, 1/h)} ∑_{j ∈ ℤ} k̂(t + j / h) < ∞` (`eq:cardinalCondition`),
     `cardinal_memLp_top_and_contraction` proves `L^∞` membership for `k̂_H` and `A_h`
     (`A_h(t) ≤ 1` a.e.) and the contraction `‖M_h‖ ≤ 1` for `M_h`.
3. **Gaussian and Sobolev two-sided `L²` isomorphism bounds (`examples.tex` lines 77–102)**:
   - Gaussian spectral density `k̂(t) = e^{-t²}`:
     `(e^{-1/(2h²)} / (1 + √π h)²) ‖g‖² ≤ ‖M_h g‖² ≤ ‖g‖²` for all `g ∈ ℓ²(hℤ)`.
   - Sobolev spectral density `k̂(t) = (1 + t²)^{-τ}` (`τ > 1/2`):
     `((1 + 1/(2h²))^{-2τ} / (2 + 2 C_τ h)²) ‖g‖² ≤ ‖M_h g‖² ≤ ‖g‖²` for all `g ∈ ℓ²(hℤ)`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

namespace Papers.arxiv_2608_04853

/-- File-local alias for the Borel measurable space on `PontryaginDual (Multiplicative ℝ)`. -/
local instance instMeasurableSpacePontryaginDualRealLocal :
    MeasurableSpace (PontryaginDual (Multiplicative ℝ)) :=
  instMeasurableSpacePontryaginDualReal

/-- File-local alias for the Borel space witness on `PontryaginDual (Multiplicative ℝ)`. -/
local instance instBorelSpacePontryaginDualRealLocal :
    BorelSpace (PontryaginDual (Multiplicative ℝ)) :=
  instBorelSpacePontryaginDualReal

private lemma integral_count_tsum {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (f : X → E) :
    ∫ x, f x ∂(Measure.count : Measure X) = ∑' x, f x := by
  by_cases hf : Integrable f Measure.count
  · rw [integral_countable hf]
    exact tsum_congr fun x ↦ by simp [measureReal_def]
  · have hns : ¬ Summable f := by
      rwa [← summable_norm_iff, ← integrable_count_iff]
    rw [integral_undef hf, tsum_eq_zero_of_not_summable hns]

private lemma integral_cardinal_perp {h : ℝ} (hh : 0 < h)
    (f : PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup → ℝ) :
    ∫ ξPerp, f ξPerp
        ∂(Measure.count :
          Measure (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)) =
      ∑' ξPerp, f ξPerp := by
  have _ : DiscreteTopology
      (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) :=
    (cardinalAnnihilatorEquiv hh).toHomeomorph.discreteTopology
  have _ : Countable
      (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) :=
    (Multiplicative.ofAdd.trans (cardinalAnnihilatorEquiv hh).toEquiv).countable_iff.mp
      inferInstance
  have _ : MeasurableSingletonClass
      (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) :=
    inferInstance
  exact integral_count_tsum f

private lemma ae_of_ae_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μa : Measure α} {μb : Measure β} {φ : α → β}
    (hmp : MeasurePreserving φ μa μb) {p : β → Prop}
    (hp : NullMeasurableSet {y | p y} μb) (h : ∀ᵐ x ∂μa, p (φ x)) :
    ∀ᵐ y ∂μb, p y := by
  obtain ⟨t, htm, hst⟩ := hp
  have hpre : φ ⁻¹' {y | p y} =ᵐ[μa] φ ⁻¹' t :=
    hmp.quasiMeasurePreserving.preimage_ae_eq hst
  have ht_a : ∀ᵐ x ∂μa, φ x ∈ t := by
    filter_upwards [h, hpre] with x hx hxeq
    exact hxeq.mp hx
  have ht_b : ∀ᵐ y ∂μb, y ∈ t := by
    rw [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable htm).mpr ht_a
  filter_upwards [ht_b, hst] with y hy hyeq
  exact hyeq.mpr hy

/-! ### 1. Concrete `ℓ²(hℤ)` Norm, Fourier Series, Inversion, and Poisson Restriction -/

section CardinalFourierFormulas

private lemma eq_of_ae_cardinalSubgroupMeasure {h : ℝ} (hh : 0 < h) {β : Type*}
    {f₁ f₂ : AddSubgroup.zmultiples h → β}
    (hae : f₁ =ᵐ[cardinalSubgroupMeasure h] f₂) (x : AddSubgroup.zmultiples h) :
    f₁ x = f₂ x := by
  by_contra hne
  have h0 : cardinalSubgroupMeasure h {y | ¬f₁ y = f₂ y} = 0 := ae_iff.mp hae
  have hle : cardinalSubgroupMeasure h ({x} : Set _) ≤
      cardinalSubgroupMeasure h {y | ¬f₁ y = f₂ y} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [cardinalSubgroupMeasure_singleton, h0] at hle
  exact (ENNReal.ofReal_pos.mpr hh).ne' (nonpos_iff_eq_zero.mp hle)

private lemma realChar_eval (t x : ℝ) :
    (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t) (Multiplicative.ofAdd x) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (x * t)) := by
  rw [PontryaginDual.realMulEquiv_apply, toAdd_ofAdd, toAdd_ofAdd,
    ← fourier_one (T := (1 : ℝ)), fourier_coe_apply]
  push_cast; ring_nf

/-- Weighted `ℓ²(hℤ)` squared-norm formula (`examples.tex` lines 40–44):
`‖g‖² = h ∑_{m ∈ ℤ} |g(hm)|²` for every `g : Lp ℝ 2 (cardinalSubgroupMeasure h)`. -/
theorem cardinal_l2_norm_sq {h : ℝ} (hh : 0 < h)
    (g : Lp ℝ 2 (cardinalSubgroupMeasure h)) :
    ‖g‖ ^ 2 = h * ∑' m : ℤ, |(g : AddSubgroup.zmultiples h → ℝ)
      (cardinalLatticeAddEquiv hh m)| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  let fn : AddSubgroup.zmultiples h → ℝ := fun x ↦
    ⟪(g : AddSubgroup.zmultiples h → ℝ) x, (g : AddSubgroup.zmultiples h → ℝ) x⟫_ℝ
  have hmp := measurePreserving_cardinalLatticeAddEquiv hh
  have hint : Integrable fn (cardinalSubgroupMeasure h) := MeasureTheory.L2.integrable_inner g g
  have hmap_eq : (∫ x, fn x ∂cardinalSubgroupMeasure h) =
      ∫ x, fn x ∂((ENNReal.ofReal h • (Measure.count : Measure ℤ)).map
        (cardinalLatticeAddEquiv hh)) :=
    congrArg (fun μ ↦ ∫ x, fn x ∂μ) hmp.map_eq.symm
  change (∫ x, fn x ∂cardinalSubgroupMeasure h) = _
  rw [hmap_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hint.aestronglyMeasurable),
    integral_smul_measure, ENNReal.toReal_ofReal hh.le, integral_count_tsum, smul_eq_mul]
  refine congrArg (h * ·) (tsum_congr fun m ↦ ?_)
  dsimp only [fn]
  rw [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]

/-- Explicit `L¹` Fourier transform on `hℤ` (`examples.tex` lines 46–49):
`ĝ(t) = h ∑_{m ∈ ℤ} g(hm) e^{-2π i h m t}` for any `t : ℝ`. -/
theorem cardinal_subgroup_fourierTransform {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    (g : AddSubgroup.zmultiples h → ℂ) (t : ℝ) :
    (cardinalSubgroupFourierDuality hh).systemH.fourierTransform g
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
      (h : ℂ) * ∑' m : ℤ, g (cardinalLatticeAddEquiv hh m) *
        Complex.exp (-2 * Real.pi * Complex.I * (h * (m : ℝ) * t)) := by
  rw [(cardinalSubgroupFourierDuality hh).systemH.fourierTransform_def]
  change ∫ x : AddSubgroup.zmultiples h,
      g x * star (quotCharEval
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) x : ℂ)
      ∂cardinalSubgroupMeasure h = _
  have hmp := measurePreserving_cardinalLatticeAddEquiv hh
  let fn : AddSubgroup.zmultiples h → ℂ := fun x ↦
    g x * star (quotCharEval
      (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) x : ℂ)
  have hfn_m : AEStronglyMeasurable fn
      ((ENNReal.ofReal h • (Measure.count : Measure ℤ)).map (cardinalLatticeAddEquiv hh)) :=
    hmp.map_eq.symm ▸ (measurable_of_countable fn).aestronglyMeasurable
  have hmap_eq : (∫ x, fn x ∂cardinalSubgroupMeasure h) =
      ∫ x, fn x ∂((ENNReal.ofReal h • (Measure.count : Measure ℤ)).map
        (cardinalLatticeAddEquiv hh)) :=
    congrArg (fun μ ↦ ∫ x, fn x ∂μ) hmp.map_eq.symm
  change (∫ x, fn x ∂cardinalSubgroupMeasure h) = _
  rw [hmap_eq, integral_map hmp.measurable.aemeasurable hfn_m,
    integral_smul_measure, ENNReal.toReal_ofReal hh.le, integral_count_tsum, Complex.real_smul]
  refine congrArg ((h : ℂ) * ·) (tsum_congr fun m ↦ ?_)
  dsimp only [fn]
  rw [quotCharEval_mk, cardinalLatticeAddEquiv_apply_coe, realChar_eval, RCLike.star_def,
    ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- Exact `L²(hℤ)` Fourier inversion formula (`examples.tex` lines 51–54): for every
`g : Lp ℝ 2 (cardinalSubgroupMeasure h)` and every `m : ℤ`,
`g(hm) = ∫_{t ∈ [0, 1/h)} ĝ(t) e^{2π i h m t} dt`. -/
theorem cardinal_subgroup_fourierInversion_l2 {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    (g : Lp ℝ 2 (cardinalSubgroupMeasure h)) (m : ℤ) :
    (((g : AddSubgroup.zmultiples h → ℝ) (cardinalLatticeAddEquiv hh m) : ℝ) : ℂ) =
      ∫ t in Set.Ico (0 : ℝ) (1 / h),
        ((cardinalSubgroupFourierDuality hh).systemH.plancherelReal g : _ → ℂ)
          (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) *
          Complex.exp (2 * Real.pi * Complex.I * (h * (m : ℝ) * t)) := by
  obtain ⟨hmpQ, -⟩ := measurePreserving_cardinalQuotient_and_annihilator hh
  have hfin_univ : (cardinalSubgroupFourierDuality hh).systemH.μDual Set.univ < ⊤ := by
    rw [← hmpQ.map_eq, Measure.map_apply hmpQ.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have _ : IsFiniteMeasure (cardinalSubgroupFourierDuality hh).systemH.μDual := ⟨hfin_univ⟩
  let u : Lp ℂ 2 (cardinalSubgroupFourierDuality hh).systemH.μDual :=
    (cardinalSubgroupFourierDuality hh).systemH.plancherelReal g
  have hu1 : Integrable (u : _ → ℂ) (cardinalSubgroupFourierDuality hh).systemH.μDual :=
    (Lp.memLp u).integrable one_le_two
  have hinv_ae := (cardinalSubgroupFourierDuality hh).systemH.ae_eq_inverseFourier_of_integrable
    u hu1
  have hsymm : (cardinalSubgroupFourierDuality hh).systemH.plancherel.symm u =
      (cardinalSubgroupFourierDuality hh).systemH.lpRealToComplex g :=
    (congrArg (cardinalSubgroupFourierDuality hh).systemH.plancherel.symm
      ((cardinalSubgroupFourierDuality hh).systemH.plancherelReal_def g)).trans
      ((cardinalSubgroupFourierDuality hh).systemH.plancherel.symm_apply_apply _)
  rw [hsymm] at hinv_ae
  have hpt := eq_of_ae_cardinalSubgroupMeasure hh
    (((cardinalSubgroupFourierDuality hh).systemH.lpRealToComplex_ae_eq g).symm.trans hinv_ae)
    (cardinalLatticeAddEquiv hh m)
  refine hpt.trans ?_
  let fnQ := fun ξH : PontryaginDual (Multiplicative ℝ) ⧸
      PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup ↦
    (u : _ → ℂ) ξH * (quotCharEval ξH (cardinalLatticeAddEquiv hh m) : ℂ)
  have hfnQ_m : AEStronglyMeasurable fnQ (cardinalSubgroupFourierDuality hh).systemH.μDual :=
    (Lp.aestronglyMeasurable u).mul
      (continuous_quotCharEval_right (cardinalLatticeAddEquiv hh m)).aestronglyMeasurable
  have hmap_eq : (∫ ξH, fnQ ξH ∂(cardinalSubgroupFourierDuality hh).systemH.μDual) =
      ∫ ξH, fnQ ξH ∂((volume.restrict (Set.Ico (0 : ℝ) (1 / h))).map
        (fun t : ℝ ↦ QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t)))) :=
    congrArg (fun μ ↦ ∫ ξH, fnQ ξH ∂μ) hmpQ.map_eq.symm
  change ∫ ξH, fnQ ξH ∂(cardinalSubgroupFourierDuality hh).systemH.μDual = _
  rw [hmap_eq, integral_map hmpQ.measurable.aemeasurable (hmpQ.map_eq.symm ▸ hfnQ_m)]
  refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
  dsimp only [fnQ, u]
  rw [quotCharEval_mk, cardinalLatticeAddEquiv_apply_coe, realChar_eval]
  congr 2
  push_cast; ring

/-- Poisson summation restriction identity (`examples.tex` lines 55–58): for any continuous
compactly supported function `f : ℝ → ℂ` and `t ∈ ℝ` such that `(𝓕 f)(t + j / h)` is summable
over `j ∈ ℤ`, restricting `f` to `hℤ` yields `ĝ(t) = ∑_{j ∈ ℤ} f̂(t + j / h)`. -/
theorem cardinal_poisson_restriction {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    {f : ℝ → ℂ} (hfc : Continuous f) (hfsupp : HasCompactSupport f) (t : ℝ)
    (hsum : Summable (fun j : ℤ ↦ 𝓕 f (t + (j : ℝ) / h))) :
    (cardinalSubgroupFourierDuality hh).systemH.fourierTransform
        (fun x : AddSubgroup.zmultiples h ↦ f (x : ℝ))
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
      ∑' j : ℤ, 𝓕 f (t + (j : ℝ) / h) := by
  let Ft : C(ℝ, ℂ) :=
    ⟨fun u : ℝ ↦ (h : ℂ) * f (h * u) *
        Complex.exp (-2 * Real.pi * Complex.I * ((h : ℂ) * (u : ℂ) * (t : ℂ))),
      by fun_prop⟩
  obtain ⟨R, hR⟩ := hfsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hnorm_K : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable (fun n : ℤ ↦ ‖(Ft.comp (ContinuousMap.addRight n)).restrict K‖) := fun K ↦ by
    obtain ⟨M, hM⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0) / h + max M 0 + 1)
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun n hn ↦ ?_
    have hgt : (N : ℝ) < |(n : ℝ)| := by
      rw [Finset.mem_Icc, not_and_or] at hn
      rcases hn with hlt | hgt
      · push Not at hlt
        have hNlt : (N : ℤ) < -n := by omega
        have h1 : (N : ℝ) < -(n : ℝ) := by exact_mod_cast hNlt
        exact h1.trans_le (neg_le_abs _)
      · push Not at hgt
        have h1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
        exact h1.trans_le (le_abs_self _)
    suffices hzero : (Ft.comp (ContinuousMap.addRight n)).restrict K = 0 by
      rw [hzero, norm_zero]
    ext u
    have huM : |u.1| ≤ max M 0 := by
      have h1 := hM u.2
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      exact h1.trans (le_max_left M 0)
    have htri : |(n : ℝ)| - |u.1| ≤ |u.1 + (n : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (-u.1)
      simpa [sub_neg_eq_add, add_comm] using this
    have hu_out : R < |h * (u.1 + (n : ℝ))| := by
      rw [abs_mul, abs_of_pos hh]
      have h1 : (max R 0) / h < |u.1 + (n : ℝ)| := by linarith
      have h2 : max R 0 < h * |u.1 + (n : ℝ)| := by linarith [(div_lt_iff₀ hh).mp h1]
      exact (le_max_left R 0).trans_lt h2
    have hf0 : f (h * (u.1 + (n : ℝ))) = 0 := by
      by_contra hne
      have hmem : h * (u.1 + (n : ℝ)) ∈ Function.support f := hne
      have hball := hR (subset_tsupport f hmem)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      linarith
    change (h : ℂ) * f (h * (u.1 + (n : ℝ))) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((h : ℂ) * ((u.1 + (n : ℝ) : ℝ) : ℂ) * (t : ℂ))) = 0
    rw [hf0]
    ring
  have hFt_fourier : ∀ j : ℤ, 𝓕 (Ft : ℝ → ℂ) (j : ℝ) = 𝓕 f (t + (j : ℝ) / h) := fun j ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    let g_shift : ℝ → ℂ := fun x ↦
      Complex.exp (((-2 * Real.pi * x * (t + (j : ℝ) / h) : ℝ) : ℂ) * Complex.I) • f x
    have hsub := Measure.integral_comp_mul_left g_shift h
    rw [abs_of_pos (inv_pos.mpr hh), Complex.real_smul, Complex.ofReal_inv] at hsub
    have hmul := congrArg ((h : ℂ) * ·) hsub
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hhC, one_mul, ← integral_const_mul] at hmul
    change ∫ u : ℝ, Complex.exp (((-2 * Real.pi * u * (j : ℝ) : ℝ) : ℂ) * Complex.I) • Ft u =
      ∫ x : ℝ, g_shift x
    rw [← hmul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [Ft, g_shift]
    simp only [smul_eq_mul]
    have h1 : Complex.exp (((-2 * Real.pi * u * (j : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-2 * Real.pi * Complex.I * ((h : ℂ) * (u : ℂ) * (t : ℂ))) =
        Complex.exp (((-2 * Real.pi * (h * u) * (t + (j : ℝ) / h) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hhC]
      ring
    calc Complex.exp (((-2 * Real.pi * u * (j : ℝ) : ℝ) : ℂ) * Complex.I) *
            ((h : ℂ) * f (h * u) *
              Complex.exp (-2 * Real.pi * Complex.I * ((h : ℂ) * (u : ℂ) * (t : ℂ))))
        = (h : ℂ) * ((Complex.exp (((-2 * Real.pi * u * (j : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * ((h : ℂ) * (u : ℂ) * (t : ℂ)))) *
            f (h * u)) := by ring
      _ = (h : ℂ) *
            (Complex.exp (((-2 * Real.pi * (h * u) * (t + (j : ℝ) / h) : ℝ) : ℂ) * Complex.I) *
              f (h * u)) := by rw [h1]
  have hsum_Ft : Summable (fun j : ℤ ↦ 𝓕 (Ft : ℝ → ℂ) (j : ℝ)) := by
    simp_rw [hFt_fourier]; exact hsum
  have hpoisson := Real.tsum_eq_tsum_fourier hnorm_K hsum_Ft 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpoisson
  simp_rw [hFt_fourier] at hpoisson
  rw [cardinal_subgroup_fourierTransform hh, ← hpoisson, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  change (h : ℂ) * (f (cardinalLatticeAddEquiv hh m : ℝ) *
      Complex.exp (-2 * Real.pi * Complex.I * (h * (m : ℝ) * t))) =
    (h : ℂ) * f (h * (m : ℝ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((h : ℂ) * ((m : ℝ) : ℂ) * (t : ℂ)))
  have hexp_eq : Complex.exp (-2 * Real.pi * Complex.I * (h * (m : ℝ) * t)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((h : ℂ) * ((m : ℝ) : ℂ) * (t : ℂ))) := rfl
  rw [← mul_assoc, cardinalLatticeAddEquiv_apply_coe,
    show (m : ℝ) * h = h * (m : ℝ) from mul_comm _ _, hexp_eq]

end CardinalFourierFormulas

/-! ### 2. General Cardinal Minimal-Norm Extension Operator `M_h` -/

section GeneralCardinalExtension

private lemma cardinal_coset_shift_eq {h : ℝ} (hh : 0 < h) (t : ℝ)
    (j : Multiplicative ℤ) :
    PontryaginDual.realMulEquiv (Multiplicative.ofAdd t) *
        (cardinalAnnihilatorEquiv hh j).1 =
      PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j.toAdd : ℝ) / h)) := by
  rw [cardinalAnnihilatorEquiv_apply_val, ← map_mul, ← ofAdd_add]

private lemma tsum_annihilator_eq_tsum_int {h : ℝ} (hh : 0 < h) {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E]
    (Φ : PontryaginDual (Multiplicative ℝ) → E) (t : ℝ) :
    (∑' ξPerp : PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup,
      Φ (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t) * ξPerp.1)) =
      ∑' j : ℤ,
        Φ (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h))) := by
  let e : ℤ ≃ PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup :=
    Multiplicative.ofAdd.trans (cardinalAnnihilatorEquiv hh).toEquiv
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  change Φ (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t) *
      (cardinalAnnihilatorEquiv hh (Multiplicative.ofAdd j)).1) = _
  rw [cardinal_coset_shift_eq hh t (Multiplicative.ofAdd j), toAdd_ofAdd]

/-- Restricted spectral density and spectral extension ratio along `[0, 1/h)` for `(ℝ, hℤ)`
(`examples.tex` lines 69–75). -/
theorem cardinal_restrictedDensity_and_ratio {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    (kHat : PontryaginDual (Multiplicative ℝ) → ℝ) (t : ℝ) :
    restrictedSpectralDensity (cardinalSubgroupFourierDuality hh) kHat
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
      (∑' j : ℤ, kHat (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h)))) ∧
    spectralExtensionRatio (cardinalSubgroupFourierDuality hh) kHat
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
      (∑' j : ℤ,
        kHat (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h))) ^ 2) /
      (∑' j : ℤ,
        kHat (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h)))) ^ 2 := by
  obtain ⟨-, hPerp⟩ := measurePreserving_cardinalQuotient_and_annihilator hh
  have h1 : restrictedSpectralDensity (cardinalSubgroupFourierDuality hh) kHat
      (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
      ∑' j : ℤ, kHat (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h))) := by
    rw [restrictedSpectralDensity_mk, hPerp, integral_cardinal_perp hh,
      tsum_annihilator_eq_tsum_int hh kHat t]
  refine ⟨h1, ?_⟩
  rw [spectralExtensionRatio_coset_eq (cardinalSubgroupFourierDuality hh) kHat rfl, h1, hPerp,
    integral_cardinal_perp hh, tsum_annihilator_eq_tsum_int hh (fun ξ ↦ kHat ξ ^ 2) t]

/-- Under condition `(eq:cardinalCondition)` (`sup_{t ∈ [0, 1/h)} ∑_{j ∈ ℤ} k̂(t + j/h) < ∞`),
`restrictedSpectralDensity` and `spectralExtensionRatio` belong to `L^∞`, and `‖M_h‖ ≤ 1`
(`examples.tex` lines 61–76). -/
theorem cardinal_memLp_top_and_contraction {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    {k : ℝ → ℝ → ℝ} {kHat : PontryaginDual (Multiplicative ℝ) → ℝ}
    (hk : IsStationaryKernel (cardinalSubgroupFourierDuality hh).systemG k kHat)
    (hcond : ∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) (1 / h),
      (∑' j : ℤ,
        kHat (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h)))) ≤ C) :
    MemLp (restrictedSpectralDensity (cardinalSubgroupFourierDuality hh) kHat) ⊤
        (cardinalSubgroupFourierDuality hh).systemH.μDual ∧
      MemLp (spectralExtensionRatio (cardinalSubgroupFourierDuality hh) kHat) ⊤
        (cardinalSubgroupFourierDuality hh).systemH.μDual ∧
      ∀ hA : MemLp (spectralExtensionRatio (cardinalSubgroupFourierDuality hh) kHat) ⊤
          (cardinalSubgroupFourierDuality hh).systemH.μDual,
        ‖l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA‖ ≤ 1 := by
  let sys := cardinalSubgroupFourierDuality hh
  obtain ⟨hmpQ, hPerp⟩ := measurePreserving_cardinalQuotient_and_annihilator hh
  obtain ⟨C, hC⟩ := hcond
  have hkH_ae_bd : ∀ᵐ ξH ∂sys.systemH.μDual,
      ‖restrictedSpectralDensity sys kHat ξH‖ ≤ max C 0 := by
    have hnn := ae_nonneg_restrictedSpectralDensity sys hk
    have hm_set : NullMeasurableSet
        {ξH | restrictedSpectralDensity sys kHat ξH ≤ max C 0} sys.systemH.μDual :=
      nullMeasurableSet_le
        (integrable_restrictedSpectralDensity sys hk).aestronglyMeasurable.aemeasurable
        aemeasurable_const
    have hae_le : ∀ᵐ ξH ∂sys.systemH.μDual,
        restrictedSpectralDensity sys kHat ξH ≤ max C 0 := by
      refine ae_of_ae_comp_measurePreserving hmpQ hm_set ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      rw [(cardinal_restrictedDensity_and_ratio hh kHat t).1]
      exact (hC t ht).trans (le_max_left C 0)
    filter_upwards [hnn, hae_le] with ξH h1 h2
    rw [Pi.zero_apply] at h1
    rwa [Real.norm_of_nonneg h1]
  have hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual :=
    memLp_top_of_bound (integrable_restrictedSpectralDensity sys hk).aestronglyMeasurable
      (max C 0) hkH_ae_bd
  have hA_ae_le_one : ∀ᵐ ξH ∂sys.systemH.μDual, spectralExtensionRatio sys kHat ξH ≤ 1 := by
    obtain ⟨hfib_int, -, -⟩ := sys.weil_integral_real hk.integrable_kHat
    filter_upwards [hfib_int, sys.ae_fibers_of_ae hk.ae_nonneg] with ξH hint hnn
    rw [spectralExtensionRatio_def, restrictedSpectralDensity_def, hPerp,
      integral_cardinal_perp hh, integral_cardinal_perp hh]
    rw [hPerp, integrable_count_iff] at hint
    have hnn_all : ∀ ξPerp : PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup,
        0 ≤ kHat (ξH.out * ξPerp.1) := fun ξPerp ↦ by
      by_contra hlt
      have h0 : Measure.count
          {η : PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup |
            ¬ 0 ≤ kHat (ξH.out * η.1)} = 0 :=
        hPerp ▸ ae_iff.mp hnn
      have _ : DiscreteTopology
          (PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup) :=
        (cardinalAnnihilatorEquiv hh).toHomeomorph.discreteTopology
      have hmem_s : ξPerp ∈
          {η : PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup |
            ¬ 0 ≤ kHat (ξH.out * η.1)} := hlt
      have hle := measure_mono (Set.singleton_subset_iff.mpr hmem_s) (μ := Measure.count)
      rw [Measure.count_singleton ξPerp, h0] at hle
      exact one_ne_zero (nonpos_iff_eq_zero.mp hle)
    have hsum : Summable (fun ξPerp : PontryaginDual.dualAnnihilator
        (AddSubgroup.zmultiples h).toSubgroup ↦ kHat (ξH.out * ξPerp.1)) :=
      hint.congr fun ξPerp ↦ Real.norm_of_nonneg (hnn_all ξPerp)
    exact tsum_sq_div_sq_tsum_le_one hnn_all hsum
  have hA_top : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual := by
    refine memLp_top_of_bound (aestronglyMeasurable_spectralExtensionRatio sys hk) 1 ?_
    filter_upwards [hA_ae_le_one] with ξH hle
    rwa [Real.norm_of_nonneg (nonneg_spectralExtensionRatio sys kHat ξH)]
  refine ⟨hkH_top, hA_top, fun hA ↦ ?_⟩
  let _ := sys.systemH.instHaarDual
  have _ : NeZero sys.systemH.μDual :=
    ⟨fun h0 ↦ by
      have hpos : 0 < sys.systemH.μDual Set.univ := isOpen_univ.measure_pos sys.systemH.μDual
        ⟨1, trivial⟩
      simp [h0] at hpos⟩
  have hcob : IsCoboundedUnder (· ≤ ·) (ae sys.systemH.μDual)
      (spectralExtensionRatio sys kHat) :=
    ⟨0, fun c hc ↦ by
      rw [eventually_map] at hc
      have _ : (ae sys.systemH.μDual).NeBot := ae_neBot.mpr (NeZero.ne _)
      obtain ⟨x, hx⟩ := hc.exists
      exact (nonneg_spectralExtensionRatio sys kHat x).trans hx⟩
  have hS_le : essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual ≤ 1 :=
    essSup_le_of_ae_le 1 hA_ae_le_one hcob
  have hsq : ‖l2MinimalNormExtOp sys hk hA‖ ^ 2 ≤ 1 :=
    (opNorm_sq_l2MinimalNormExtOp sys hk hA).trans_le hS_le
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq

end GeneralCardinalExtension

/-! ### 3. Gaussian and Sobolev Kernels on `(ℝ, hℤ)` (`examples.tex` lines 77–102) -/

section ConcreteKernels

private lemma isStationaryKernel_of_even_real_density {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ t, 0 ≤ ρ t)
    (hρ_even : ∀ t, ρ (-t) = ρ t) (hρ_bd : ∃ M ≥ 0, ∀ t, ρ t ≤ M)
    (hρ_int : Integrable ρ (volume : Measure ℝ)) :
    let kHat : PontryaginDual (Multiplicative ℝ) → ℝ :=
      fun χ ↦ ρ (PontryaginDual.realMulEquiv.symm χ).toAdd
    let k : ℝ → ℝ → ℝ := fun x y ↦
      ∫ t : ℝ, ρ t * Real.cos (2 * Real.pi * (x - y) * t)
    IsStationaryKernel (cardinalSubgroupFourierDuality hh).systemG k kHat := by
  intro kHat k
  let sys := cardinalSubgroupFourierDuality hh
  have hmp := measurePreserving_realMulEquiv hh
  have hkHat_cont : Continuous kHat :=
    hρ_cont.comp (continuous_toAdd.comp PontryaginDual.realMulEquiv.symm.continuous)
  have hk1 : MemLp kHat 1 sys.systemG.μDual := by
    rw [memLp_one_iff_integrable, ← hmp.map_eq,
      integrable_map_measure (hmp.map_eq.symm ▸ hkHat_cont.aestronglyMeasurable)
        hmp.measurable.aemeasurable]
    refine hρ_int.congr (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def, kHat]
    rw [PontryaginDual.realMulEquiv.symm_apply_apply, toAdd_ofAdd]
  obtain ⟨M, _, hM⟩ := hρ_bd
  have hktop : MemLp kHat ⊤ sys.systemG.μDual :=
    memLp_top_of_bound hkHat_cont.aestronglyMeasurable M (.of_forall fun χ ↦ by
      rw [Real.norm_of_nonneg (hρ_nn _)]
      exact hM _)
  refine IsStationaryKernel.ofSpectralIntegral hk1 hktop (.of_forall fun _ ↦ hρ_nn _) fun x y ↦ ?_
  let fn : PontryaginDual (Multiplicative ℝ) → ℂ := fun χ ↦
    (kHat χ : ℂ) * (χ (Multiplicative.ofAdd (x - y)) : ℂ)
  have hfn_cont : Continuous fn :=
    (Complex.continuous_ofReal.comp hkHat_cont).mul (sys.systemG.continuous_pair_right (x - y))
  change (k x y : ℂ) = ∫ χ, fn χ ∂sys.systemG.μDual
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hfn_cont.aestronglyMeasurable)]
  have hsimp : (fun t : ℝ ↦ fn (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
      fun t : ℝ ↦ ((ρ t * Real.cos (2 * Real.pi * (x - y) * t) : ℝ) : ℂ) +
        Complex.I * ((ρ t * Real.sin (2 * Real.pi * (x - y) * t) : ℝ) : ℂ) := funext fun t ↦ by
    dsimp only [fn, kHat]
    rw [PontryaginDual.realMulEquiv.symm_apply_apply, toAdd_ofAdd, realChar_eval]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (((x - y : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (((2 * Real.pi * (x - y) * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    push_cast; ring
  rw [hsimp]
  have hc_int : Integrable (fun t : ℝ ↦ ρ t * Real.cos (2 * Real.pi * (x - y) * t)) :=
    hρ_int.norm.mono' (hρ_cont.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable (.of_forall fun t ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hρ_nn t), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (hρ_nn t) (Real.abs_cos_le_one _))
  have hs_int : Integrable (fun t : ℝ ↦ ρ t * Real.sin (2 * Real.pi * (x - y) * t)) :=
    hρ_int.norm.mono' (hρ_cont.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable (.of_forall fun t ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hρ_nn t), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (hρ_nn t) (Real.abs_sin_le_one _))
  have hc_intC : Integrable
      (fun t : ℝ ↦ ((ρ t * Real.cos (2 * Real.pi * (x - y) * t) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hc_int
  have hs_intC : Integrable
      (fun t : ℝ ↦ Complex.I * ((ρ t * Real.sin (2 * Real.pi * (x - y) * t) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hs_int).const_mul Complex.I
  change ((∫ t : ℝ, ρ t * Real.cos (2 * Real.pi * (x - y) * t) : ℝ) : ℂ) = _
  rw [integral_add hc_intC hs_intC,
    integral_complex_ofReal, integral_const_mul, integral_complex_ofReal]
  have hodd : ∫ t : ℝ, ρ t * Real.sin (2 * Real.pi * (x - y) * t) = 0 := by
    let gsin : ℝ → ℝ := fun t ↦ ρ t * Real.sin (2 * Real.pi * (x - y) * t)
    have hneg := integral_neg_eq_self gsin (volume : Measure ℝ)
    have heq : (fun t : ℝ ↦ gsin (-t)) = fun t : ℝ ↦ -gsin t := funext fun t ↦ by
      dsimp only [gsin]
      have harg : 2 * Real.pi * (x - y) * (-t) = -(2 * Real.pi * (x - y) * t) := by ring
      rw [hρ_even, harg, Real.sin_neg, mul_neg]
    rw [heq, integral_neg] at hneg
    linarith
  rw [hodd, Complex.ofReal_zero, mul_zero, add_zero]

private lemma two_sided_bounds_of_Ico_ratio_bounds {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    {k : ℝ → ℝ → ℝ} {kHat : PontryaginDual (Multiplicative ℝ) → ℝ}
    (hk : IsStationaryKernel (cardinalSubgroupFourierDuality hh).systemG k kHat)
    (hA : MemLp (spectralExtensionRatio (cardinalSubgroupFourierDuality hh) kHat) ⊤
      (cardinalSubgroupFourierDuality hh).systemH.μDual)
    {c : ℝ} (hc_lo : ∀ t ∈ Set.Ico (0 : ℝ) (1 / h),
      c ≤ spectralExtensionRatio (cardinalSubgroupFourierDuality hh) kHat
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))))
    (hc_hi : ∀ t ∈ Set.Ico (0 : ℝ) (1 / h),
      spectralExtensionRatio (cardinalSubgroupFourierDuality hh) kHat
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) ≤ 1)
    (g : Lp ℝ 2 (cardinalSubgroupMeasure h)) :
    c * ‖g‖ ^ 2 ≤ ‖l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g‖ ^ 2 ∧
      ‖l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  let sys := cardinalSubgroupFourierDuality hh
  let _ := sys.systemH.instHaarDual
  have _ : NeZero sys.systemH.μDual :=
    ⟨fun h0 ↦ by
      have hpos : 0 < sys.systemH.μDual Set.univ :=
        isOpen_univ.measure_pos sys.systemH.μDual ⟨1, trivial⟩
      simp [h0] at hpos⟩
  obtain ⟨hmpQ, -⟩ := measurePreserving_cardinalQuotient_and_annihilator hh
  have hmA := aestronglyMeasurable_spectralExtensionRatio sys hk
  have hae_lo : (fun _ ↦ c) ≤ᵐ[sys.systemH.μDual] spectralExtensionRatio sys kHat := by
    have hset : NullMeasurableSet {ξH | c ≤ spectralExtensionRatio sys kHat ξH}
        sys.systemH.μDual :=
      nullMeasurableSet_le aemeasurable_const hmA.aemeasurable
    refine ae_of_ae_comp_measurePreserving hmpQ hset ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact hc_lo t ht
  have hae_hi : spectralExtensionRatio sys kHat ≤ᵐ[sys.systemH.μDual] fun _ ↦ 1 := by
    have hset : NullMeasurableSet {ξH | spectralExtensionRatio sys kHat ξH ≤ 1}
        sys.systemH.μDual :=
      nullMeasurableSet_le hmA.aemeasurable aemeasurable_const
    refine ae_of_ae_comp_measurePreserving hmpQ hset ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact hc_hi t ht
  have hcob_ge : IsCoboundedUnder (· ≥ ·) (ae sys.systemH.μDual)
      (spectralExtensionRatio sys kHat) :=
    ⟨1, fun b hb ↦ by
      rw [eventually_map] at hb
      have _ : (ae sys.systemH.μDual).NeBot := ae_neBot.mpr (NeZero.ne _)
      obtain ⟨x, hx1, hx2⟩ := (hb.and hae_hi).exists
      exact hx1.trans hx2⟩
  have hcob_le : IsCoboundedUnder (· ≤ ·) (ae sys.systemH.μDual)
      (spectralExtensionRatio sys kHat) :=
    ⟨0, fun b hb ↦ by
      rw [eventually_map] at hb
      have _ : (ae sys.systemH.μDual).NeBot := ae_neBot.mpr (NeZero.ne _)
      obtain ⟨x, hx⟩ := hb.exists
      exact (nonneg_spectralExtensionRatio sys kHat x).trans hx⟩
  have hc_le_I : c ≤ essInf (spectralExtensionRatio sys kHat) sys.systemH.μDual :=
    le_essInf_of_ae_le c hae_lo hcob_ge
  have hS_le_1 : essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual ≤ 1 :=
    essSup_le_of_ae_le 1 hae_hi hcob_le
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hc_le_I (sq_nonneg _)).trans
      (essInf_mul_norm_sq_le_l2MinimalNormExtOp sys hk hA g)
  · have h1 : ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2 ≤
        ‖l2MinimalNormExtOp sys hk hA‖ ^ 2 * ‖g‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((l2MinimalNormExtOp sys hk hA).le_opNorm g) 2
    rw [opNorm_sq_l2MinimalNormExtOp sys hk hA] at h1
    exact h1.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hS_le_1 (sq_nonneg _))

/-- Gaussian spectral density `k̂(t) = e^{-t²}` on `PontryaginDual (Multiplicative ℝ)`
(`examples.tex` line 77). -/
def cardinalGaussianDensity (χ : PontryaginDual (Multiplicative ℝ)) : ℝ :=
  Real.exp (-((PontryaginDual.realMulEquiv.symm χ).toAdd) ^ 2)

/-- Gaussian stationary kernel `k(x, y) = ∫_{ℝ} e^{-t²} cos(2π(x - y)t) dt` on `ℝ`
(`examples.tex` line 77). -/
def cardinalGaussianKernel (x y : ℝ) : ℝ :=
  ∫ t : ℝ, Real.exp (-t ^ 2) * Real.cos (2 * Real.pi * (x - y) * t)

/-- Stationarity of `cardinalGaussianKernel` with spectral density `cardinalGaussianDensity`. -/
theorem isStationaryKernel_cardinalGaussian {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    IsStationaryKernel (cardinalSubgroupFourierDuality hh).systemG
      cardinalGaussianKernel cardinalGaussianDensity :=
  isStationaryKernel_of_even_real_density hh
    (Real.continuous_exp.comp (continuous_id.pow 2).neg)
    (fun t ↦ (Real.exp_pos _).le)
    (fun t ↦ by simp)
    ⟨1, zero_le_one, fun t ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])⟩
    (by simpa using integrable_exp_neg_mul_sq zero_lt_one)

/-- Two-sided `ℓ²(hℤ) → L²(ℝ)` norm equivalence for Gaussian cardinal interpolation
(`examples.tex` lines 77–88):
`(e^{-1/(2h²)} / (1 + √π h)²) ‖g‖² ≤ ‖M_h g‖² ≤ ‖g‖²` for all `g ∈ ℓ²(hℤ)`. -/
theorem cardinal_gaussian_norm_bounds {h : ℝ} (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    let hk := isStationaryKernel_cardinalGaussian hh
    ∃ (hkH_top : MemLp (restrictedSpectralDensity (cardinalSubgroupFourierDuality hh)
          cardinalGaussianDensity) ⊤ (cardinalSubgroupFourierDuality hh).systemH.μDual)
      (hA : MemLp (spectralExtensionRatio (cardinalSubgroupFourierDuality hh)
          cardinalGaussianDensity) ⊤ (cardinalSubgroupFourierDuality hh).systemH.μDual),
      (∀ g₀ : StationaryRKHS (hk.restrictSubgroup (cardinalSubgroupFourierDuality hh) hkH_top),
        (minimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hkH_top g₀).toLp =
          l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g₀.toLp) ∧
      ∀ g : Lp ℝ 2 (cardinalSubgroupMeasure h),
        (Real.exp (-1 / (2 * h ^ 2)) / (1 + Real.sqrt Real.pi * h) ^ 2) * ‖g‖ ^ 2 ≤
            ‖l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g‖ ^ 2 ∧
          ‖l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  let hk := isStationaryKernel_cardinalGaussian hh
  have hkHat_eval : ∀ ξ : ℝ,
      cardinalGaussianDensity (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ)) =
        Real.exp (-ξ ^ 2) := fun ξ ↦ by
    dsimp only [cardinalGaussianDensity]
    rw [PontryaginDual.realMulEquiv.symm_apply_apply, toAdd_ofAdd]
  have hcond : ∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) (1 / h),
      (∑' j : ℤ, cardinalGaussianDensity
        (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h)))) ≤ C := by
    simp_rw [hkHat_eval]
    exact exists_upper_bound_gaussianPeriodSum_Ico hh
  obtain ⟨hkH_top, hA, -⟩ := cardinal_memLp_top_and_contraction hh hk hcond
  have hratio_eq : ∀ t : ℝ,
      spectralExtensionRatio (cardinalSubgroupFourierDuality hh) cardinalGaussianDensity
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
        gaussianSpectralRatio h t := fun t ↦ by
    rw [(cardinal_restrictedDensity_and_ratio hh cardinalGaussianDensity t).2]
    simp_rw [hkHat_eval]
    rw [gaussianSpectralRatio_apply, gaussianPeriodSum_apply]
    congr 2; ext j
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨hkH_top, hA,
    l2MinimalNormExtOp_toLp (cardinalSubgroupFourierDuality hh) hk hkH_top hA,
    fun g ↦ two_sided_bounds_of_Ico_ratio_bounds hh hk hA
      (fun t ht ↦ by rw [hratio_eq]; exact (gaussianSpectralRatio_bounds hh ht).1)
      (fun t ht ↦ by rw [hratio_eq]; exact (gaussianSpectralRatio_bounds hh ht).2) g⟩

/-- Sobolev spectral density `k̂(t) = (1 + t²)^{-τ}` on `PontryaginDual (Multiplicative ℝ)`
(`examples.tex` line 91). -/
def cardinalSobolevDensity (τ : ℝ) (χ : PontryaginDual (Multiplicative ℝ)) : ℝ :=
  (1 + ((PontryaginDual.realMulEquiv.symm χ).toAdd) ^ 2) ^ (-τ)

/-- Sobolev stationary kernel `k_τ(x, y) = ∫_{ℝ} (1 + t²)^{-τ} cos(2π(x - y)t) dt` on `ℝ`
(`examples.tex` line 91). -/
def cardinalSobolevKernel (τ x y : ℝ) : ℝ :=
  ∫ t : ℝ, (1 + t ^ 2) ^ (-τ) * Real.cos (2 * Real.pi * (x - y) * t)

private lemma integrable_sobolev_real {τ : ℝ} (hτ : 1 / 2 < τ) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-τ)) (volume : Measure ℝ) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + t ^ 2) ^ (-τ)) :=
    Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
  have hpos : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-τ)) (Set.Ioi 0) := by
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion]
    refine IntegrableOn.union
      (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-2 * τ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (1 + x ^ 2) ^ (-τ) ≤ (x ^ 2) ^ (-τ) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx0) (by linarith) (by linarith)
      _ = x ^ (-2 * τ) := by rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; ring_nf
  have hneg : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-τ)) (Set.Iic 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-τ)) (Set.Iio 0) := by
      have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
        (f := fun t : ℝ ↦ (1 + t ^ 2) ^ (-τ))
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
      rw [hpre] at hm
      exact (hm.mpr hpos).congr_fun (fun x _ ↦ by simp) measurableSet_Iio
    have hae : (Set.Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iic (0 : ℝ) := Iio_ae_eq_Iic
    exact h0.congr_set_ae hae.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- Stationarity of `cardinalSobolevKernel τ` with spectral density `cardinalSobolevDensity τ`
for `τ > 1 / 2`. -/
theorem isStationaryKernel_cardinalSobolev {τ h : ℝ} (hτ : 1 / 2 < τ) (hh : 0 < h)
    [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative ℝ) ⧸
        PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)] :
    IsStationaryKernel (cardinalSubgroupFourierDuality hh).systemG
      (cardinalSobolevKernel τ) (cardinalSobolevDensity τ) :=
  isStationaryKernel_of_even_real_density hh
    (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity))
    (fun t ↦ Real.rpow_nonneg (by positivity) _)
    (fun t ↦ by simp)
    ⟨1, zero_le_one, fun t ↦ Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [sq_nonneg t]) (by linarith)⟩
    (integrable_sobolev_real hτ)

/-- Two-sided `ℓ²(hℤ) → L²(ℝ)` norm equivalence for Sobolev cardinal interpolation (`τ > 1 / 2`,
`examples.tex` lines 91–102): there exists `C_τ > 0` (independent of `h`) such that for every
`h > 0` and `g ∈ ℓ²(hℤ)`,
`((1 + 1/(2h²))^{-2τ} / (2 + 2 C_τ h)²) ‖g‖² ≤ ‖M_h g‖² ≤ ‖g‖²`. -/
theorem cardinal_sobolev_norm_bounds {τ : ℝ} (hτ : 1 / 2 < τ) :
    ∃ Cτ > 0, ∀ {h : ℝ} (hh : 0 < h)
      [MeasurableSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
      [BorelSpace (PontryaginDual (Multiplicative (AddSubgroup.zmultiples h)))]
      [MeasurableSpace
        (PontryaginDual (Multiplicative ℝ) ⧸
          PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)]
      [BorelSpace
        (PontryaginDual (Multiplicative ℝ) ⧸
          PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples h).toSubgroup)],
      let hk := isStationaryKernel_cardinalSobolev hτ hh
      ∃ (hkH_top : MemLp (restrictedSpectralDensity (cardinalSubgroupFourierDuality hh)
            (cardinalSobolevDensity τ)) ⊤ (cardinalSubgroupFourierDuality hh).systemH.μDual)
        (hA : MemLp (spectralExtensionRatio (cardinalSubgroupFourierDuality hh)
            (cardinalSobolevDensity τ)) ⊤ (cardinalSubgroupFourierDuality hh).systemH.μDual),
        (∀ g₀ : StationaryRKHS (hk.restrictSubgroup (cardinalSubgroupFourierDuality hh) hkH_top),
          (minimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hkH_top g₀).toLp =
            l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g₀.toLp) ∧
        ∀ g : Lp ℝ 2 (cardinalSubgroupMeasure h),
          ((1 + 1 / (2 * h ^ 2)) ^ (-2 * τ) / (2 + 2 * Cτ * h) ^ 2) * ‖g‖ ^ 2 ≤
              ‖l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g‖ ^ 2 ∧
            ‖l2MinimalNormExtOp (cardinalSubgroupFourierDuality hh) hk hA g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  obtain ⟨Cτ, hCτ_pos, hbounds⟩ := sobolevSpectralRatio_bounds hτ
  refine ⟨Cτ, hCτ_pos, fun {h} hh _ _ _ _ ↦ ?_⟩
  let hk := isStationaryKernel_cardinalSobolev hτ hh
  have hkHat_eval : ∀ ξ : ℝ,
      cardinalSobolevDensity τ (PontryaginDual.realMulEquiv (Multiplicative.ofAdd ξ)) =
        (1 + ξ ^ 2) ^ (-τ) := fun ξ ↦ by
    dsimp only [cardinalSobolevDensity]
    rw [PontryaginDual.realMulEquiv.symm_apply_apply, toAdd_ofAdd]
  have hcond : ∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) (1 / h),
      (∑' j : ℤ, cardinalSobolevDensity τ
        (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (t + (j : ℝ) / h)))) ≤ C := by
    simp_rw [hkHat_eval]
    exact exists_upper_bound_sobolevPeriodSum_Ico hτ hh
  obtain ⟨hkH_top, hA, -⟩ := cardinal_memLp_top_and_contraction hh hk hcond
  have hratio_eq : ∀ t : ℝ,
      spectralExtensionRatio (cardinalSubgroupFourierDuality hh) (cardinalSobolevDensity τ)
        (QuotientGroup.mk (PontryaginDual.realMulEquiv (Multiplicative.ofAdd t))) =
        sobolevSpectralRatio τ h t := fun t ↦ by
    rw [(cardinal_restrictedDensity_and_ratio hh (cardinalSobolevDensity τ) t).2]
    simp_rw [hkHat_eval]
    rw [sobolevSpectralRatio_apply, sobolevPeriodSum_apply]
    congr 2; ext j
    rw [← Real.rpow_natCast ((1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ)) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  refine ⟨hkH_top, hA,
    l2MinimalNormExtOp_toLp (cardinalSubgroupFourierDuality hh) hk hkH_top hA,
    fun g ↦ two_sided_bounds_of_Ico_ratio_bounds hh hk hA
      (fun t ht ↦ by rw [hratio_eq]; exact (hbounds h hh t ht).1)
      (fun t ht ↦ by rw [hratio_eq]; exact (hbounds h hh t ht).2) g⟩

end ConcreteKernels

end Papers.arxiv_2608_04853

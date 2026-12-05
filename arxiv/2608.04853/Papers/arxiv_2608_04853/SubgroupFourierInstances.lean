module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Plancherel
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.AnnihilatorDual
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.WeilL1
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Papers.arxiv_2608_04853.StationaryKernelRKHS
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.PlancherelMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Subgroup Harmonic Analysis Instances and Foundational Duality Theorems

This module formalizes the foundational harmonic-analytic theorems from Section 2.1 and constructs
the concrete `SubgroupFourierDuality` realizations required for Sections 3, 4.2, and 4.3 of
Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact
Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

namespace Papers.arxiv_2608_04853

/-! ### 1. Section 2.1 Foundational Duality Statements -/

section FoundationalTheorems

variable {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle}

/-- Pointwise Fourier inversion for continuous `L¹(A)` functions with integrable Fourier transform
on a `FourierDualityPair` (`theorem:Fourierinversion`, Clause 2). -/
theorem fourierInversion_continuous (sys : FourierDualityPair A Dual pair)
    {f : A → ℂ} (hf_cont : Continuous f) (hf1 : MemLp f 1 sys.μA)
    (hfHat1 : MemLp (sys.fourierTransform f) 1 sys.μDual) (x : A) :
    f x = ∫ ξ, sys.fourierTransform f ξ * (pair x ξ : ℂ) ∂sys.μDual := by
  have hdef : sys.fourierTransform f = fun ξ ↦ ∫ y, f y * star (pair y ξ : ℂ) ∂sys.μA :=
    funext (sys.fourierTransform_def f)
  have hinv := sys.fourier_inversion hf_cont hf1 (hdef ▸ hfHat1) x
  exact hinv.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [← sys.fourierTransform_def]))

/-- Almost-everywhere Fourier inversion on any `FourierDualityPair` for functions in `L¹(A) ∩ L²(A)`
whose Fourier transform is integrable. -/
theorem FourierDualityPair.ae_eq_inverseFourier_of_memLp (sys : FourierDualityPair A Dual pair)
    {f : A → ℂ} (hf1 : MemLp f 1 sys.μA) (hf2 : MemLp f 2 sys.μA)
    (hfHat1 : MemLp (sys.fourierTransform f) 1 sys.μDual) :
    f =ᵐ[sys.μA] fun x ↦ ∫ ξ, sys.fourierTransform f ξ * (pair x ξ : ℂ) ∂sys.μDual := by
  have hHat_ae : (sys.plancherel (hf2.toLp f) : Dual → ℂ) =ᵐ[sys.μDual] sys.fourierTransform f :=
    (sys.plancherel_ae_eq_fourierTransform hf1 hf2).trans
      (Filter.Eventually.of_forall fun ξ ↦ (sys.fourierTransform_def f ξ).symm)
  have hHat2 : MemLp (sys.fourierTransform f) 2 sys.μDual :=
    (Lp.memLp (sys.plancherel (hf2.toLp f))).ae_eq hHat_ae
  have hLp : sys.plancherel (hf2.toLp f) = hHat2.toLp (sys.fourierTransform f) :=
    Lp.ext (hHat_ae.trans hHat2.coeFn_toLp.symm)
  have hsymm : hf2.toLp f = sys.plancherel.symm (hHat2.toLp (sys.fourierTransform f)) := by
    rw [← hLp, LinearIsometryEquiv.symm_apply_apply]
  refine hf2.coeFn_toLp.symm.trans ?_
  rw [hsymm]
  exact sys.plancherel_symm_ae_eq_inverseFourier hfHat1 hHat2

private def ccOfRealAdd {G : Type*} [TopologicalSpace G] [T2Space G] (ψ : C_c(G, ℝ)) : C_c(G, ℂ) :=
  ⟨⟨fun x ↦ (ψ x : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun _ hx ↦ by
      by_contra h; exact hx (by simp [image_eq_zero_of_notMem_tsupport h])⟩

private lemma convStarAdd_fourierInversion [T2Space A]
    (sys : FourierDualityPair A Dual pair) (a b : C_c(A, ℂ)) :
    let φ : A → ℂ := fun x ↦ ∫ y, a (x + y) * star (b y) ∂sys.μA
    HasCompactSupport φ ∧ Continuous φ ∧
      Integrable (fun ξ ↦ sys.fourierTransform a ξ * star (sys.fourierTransform b ξ)) sys.μDual ∧
      (∀ ξ, sys.fourierTransform φ ξ =
        sys.fourierTransform a ξ * star (sys.fourierTransform b ξ)) ∧
      ∀ x, φ x = ∫ ξ, (sys.fourierTransform a ξ * star (sys.fourierTransform b ξ)) *
        (pair x ξ : ℂ) ∂sys.μDual := by
  let _ := sys.instHaarA
  let _ := sys.instSigmaFiniteA
  let _ := sys.instHaarDual
  let _ := sys.instSigmaFiniteDual
  intro φ
  have hsupp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((a.hasCompactSupport.prod b.hasCompactSupport).image (continuous_fst.sub continuous_snd))
      fun x hx ↦ ?_
    by_contra hxnot
    apply hx
    have hz (y : A) : a (x + y) * star (b y) = 0 := by
      by_cases hy : y ∈ tsupport (b : A → ℂ)
      · rw [image_eq_zero_of_notMem_tsupport
          (fun hm ↦ hxnot ⟨(x + y, y), ⟨hm, hy⟩, by simp⟩), zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, star_zero, mul_zero]
    change ∫ y, a (x + y) * star (b y) ∂sys.μA = 0
    simp_rw [hz]; simp
  have hcont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let K : Set A := tsupport (b : A → ℂ)
    have hK : IsCompact K := b.hasCompactSupport
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    obtain ⟨Mb, hMb⟩ := b.continuous.bounded_above_of_compact_support hK
    let denom : ℝ := (max Mb 0 + 1) * (sys.μA.real K + 1)
    have hdenom : 0 < denom := mul_pos (by linarith [le_max_right Mb 0])
      (add_pos_of_nonneg_of_pos measureReal_nonneg one_pos)
    let δ : ℝ := ε / denom
    have hδ : 0 < δ := div_pos hε hdenom
    have hnear : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ‖a (x + y) - a (x₀ + y)‖ < δ :=
      hK.eventually_forall_of_forall_eventually fun y _ ↦
        (((a.continuous.comp continuous_add).sub
          (a.continuous.comp (continuous_const.add continuous_snd))).norm).continuousAt.eventually
            (isOpen_Iio.mem_nhds (by simpa using hδ))
    filter_upwards [hnear] with x hx
    rw [dist_eq_norm]
    have hint (z : A) : Integrable (fun y : A ↦ a (z + y) * star (b y)) sys.μA :=
      ((a.continuous.comp (continuous_const_add z)).mul
        (continuous_star.comp b.continuous)).integrable_of_hasCompactSupport
        ((a.hasCompactSupport.comp_homeomorph (Homeomorph.addLeft z)).mul_right)
    have hd := ((hint x).sub (hint x₀)).congr (.of_forall fun y ↦ (sub_mul _ _ _).symm)
    rw [← integral_sub (hint x) (hint x₀),
      show (fun y ↦ a (x + y) * star (b y) - a (x₀ + y) * star (b y)) =
        fun y ↦ (a (x + y) - a (x₀ + y)) * star (b y) by ext; ring]
    have hind : ‖∫ y, (a (x + y) - a (x₀ + y)) * star (b y) ∂sys.μA‖ ≤
        ∫ y, K.indicator (fun _ ↦ δ * (max Mb 0 + 1)) y ∂sys.μA :=
      (norm_integral_le_integral_norm _).trans <|
        integral_mono hd.norm
          ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK_meas) fun y ↦ by
            by_cases hy : y ∈ K
            · rw [Set.indicator_of_mem hy, norm_mul, norm_star]
              exact mul_le_mul (hx y hy).le ((hMb y).trans (by linarith [le_max_left Mb 0]))
                (norm_nonneg _) hδ.le
            · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, star_zero,
                mul_zero, norm_zero]
    rw [integral_indicator_const _ hK_meas, smul_eq_mul, mul_comm (sys.μA.real K)] at hind
    refine hind.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left (lt_add_one _)
      (mul_pos hδ (by linarith [le_max_right Mb 0]))) ?_)
    dsimp [δ, denom]; field_simp [hdenom.ne']; exact le_rfl
  have hhat_eq (ξ : Dual) :
      sys.fourierTransform φ ξ = sys.fourierTransform a ξ * star (sys.fourierTransform b ξ) := by
    rw [sys.fourierTransform_def, sys.fourierTransform_def, sys.fourierTransform_def]
    have hc_prod : Continuous (Function.uncurry fun x y : A ↦
        a (x + y) * star (b y) * star (pair x ξ : ℂ)) :=
      ((a.continuous.comp continuous_add).mul
        (continuous_star.comp (b.continuous.comp continuous_snd))).mul
        (continuous_star.comp ((sys.continuous_pair_left ξ).comp continuous_fst))
    have hs_prod : HasCompactSupport (Function.uncurry fun x y : A ↦
        a (x + y) * star (b y) * star (pair x ξ : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (((a.hasCompactSupport.prod b.hasCompactSupport).image
          (continuous_fst.sub continuous_snd)).prod b.hasCompactSupport) fun ⟨x, y⟩ hp ↦ ?_
      by_contra hnot; apply hp
      change a (x + y) * star (b y) * star (pair x ξ : ℂ) = 0
      by_cases hy : y ∈ tsupport (b : A → ℂ)
      · rw [image_eq_zero_of_notMem_tsupport
          (fun hm ↦ hnot ⟨⟨(x + y, y), ⟨hm, hy⟩, by simp⟩, hy⟩), zero_mul, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, star_zero, mul_zero, zero_mul]
    calc ∫ x, φ x * star (pair x ξ : ℂ) ∂sys.μA
        = ∫ x, ∫ y, a (x + y) * star (b y) * star (pair x ξ : ℂ) ∂sys.μA ∂sys.μA :=
          integral_congr_ae (.of_forall fun x ↦ (integral_mul_const _ _).symm)
      _ = ∫ y, ∫ x, a (x + y) * star (b y) * star (pair x ξ : ℂ) ∂sys.μA ∂sys.μA :=
          integral_integral_swap_of_hasCompactSupport hc_prod hs_prod
      _ = ∫ y, (star (b y) * (pair y ξ : ℂ)) *
            (∫ x, a x * star (pair x ξ : ℂ) ∂sys.μA) ∂sys.μA := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
          have hshift : ∫ x, a (y + x) * star (pair (y + x) ξ : ℂ) ∂sys.μA =
              ∫ x, a x * star (pair x ξ : ℂ) ∂sys.μA :=
            integral_add_left_eq_self (fun x ↦ a x * star (pair x ξ : ℂ)) y
          rw [← hshift, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
          rw [add_comm x y, sys.pair_add_left, Circle.coe_mul, star_mul']
          have h1 : (pair y ξ : ℂ) * star (pair y ξ : ℂ) = 1 := by
            rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
          calc a (y + x) * star (b y) * star (pair x ξ : ℂ)
              = star (b y) * ((pair y ξ : ℂ) * star (pair y ξ : ℂ)) *
                  (a (y + x) * star (pair x ξ : ℂ)) := by rw [h1, mul_one]; ring
            _ = star (b y) * (pair y ξ : ℂ) *
                  (a (y + x) * (star (pair y ξ : ℂ) * star (pair x ξ : ℂ))) := by ring
      _ = (∫ x, a x * star (pair x ξ : ℂ) ∂sys.μA) *
            star (∫ y, b y * star (pair y ξ : ℂ) ∂sys.μA) := by
          rw [integral_mul_const, mul_comm]; congr 1
          rw [RCLike.star_def, ← integral_conj]
          exact integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [← RCLike.star_def, star_mul', star_star])
  have hmem_l2 (c : C_c(A, ℂ)) : MemLp (sys.fourierTransform c) 2 sys.μDual := by
    have hc1 : MemLp (c : A → ℂ) 1 sys.μA :=
      memLp_one_iff_integrable.mpr
        (c.continuous.integrable_of_hasCompactSupport c.hasCompactSupport)
    have hc2 : MemLp (c : A → ℂ) 2 sys.μA :=
      c.continuous.memLp_of_hasCompactSupport c.hasCompactSupport
    exact (Lp.memLp (sys.plancherel (hc2.toLp c))).ae_eq
      ((sys.plancherel_ae_eq_fourierTransform hc1 hc2).trans
        (.of_forall fun ξ ↦ (sys.fourierTransform_def c ξ).symm))
  have hhat_int : Integrable
      (fun ξ ↦ sys.fourierTransform a ξ * star (sys.fourierTransform b ξ)) sys.μDual := by
    have hinner := (hmem_l2 b).integrable_inner (𝕜 := ℂ) (hmem_l2 a)
    exact hinner.congr (.of_forall fun ξ ↦ by
      change ⟪sys.fourierTransform b ξ, sys.fourierTransform a ξ⟫_ℂ =
        sys.fourierTransform a ξ * star (sys.fourierTransform b ξ)
      rw [RCLike.inner_apply, RCLike.star_def, mul_comm])
  have hφ1 : MemLp φ 1 sys.μA :=
    memLp_one_iff_integrable.mpr (hcont.integrable_of_hasCompactSupport hsupp)
  have hφHat1 : MemLp (sys.fourierTransform φ) 1 sys.μDual := by
    rw [show sys.fourierTransform φ =
        fun ξ ↦ sys.fourierTransform a ξ * star (sys.fourierTransform b ξ) from funext hhat_eq]
    exact memLp_one_iff_integrable.mpr hhat_int
  refine ⟨hsupp, hcont, hhat_int, hhat_eq, fun x ↦ ?_⟩
  rw [fourierInversion_continuous sys hcont hφ1 hφHat1 x]
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [hhat_eq ξ])

/-- Almost-everywhere Fourier inversion (`theorem:Fourierinversion`, Clause 1): on any locally
compact Hausdorff abelian group `A` equipped with a regular Haar measure in a `FourierDualityPair`
where either side is second-countable, every `f ∈ L¹(A)` with integrable Fourier transform
satisfies `f(x) = ∫ ξ, f̂(ξ) pair(x, ξ) dξ` for `μA`-almost every `x ∈ A`. -/
theorem fourierInversion_ae [LocallyCompactSpace A] [T2Space A]
    [SecondCountableTopologyEither A Dual]
    (sys : FourierDualityPair A Dual pair) [sys.μA.Regular]
    {f : A → ℂ} (hf1 : MemLp f 1 sys.μA)
    (hfHat1 : MemLp (sys.fourierTransform f) 1 sys.μDual) :
    f =ᵐ[sys.μA] fun x ↦ ∫ ξ, sys.fourierTransform f ξ * (pair x ξ : ℂ) ∂sys.μDual := by
  let _ := sys.instHaarA
  let _ := sys.instSigmaFiniteA
  let _ := sys.instHaarDual
  let _ := sys.instSigmaFiniteDual
  let _ := sys.instInvInvariantDual
  have hpair_cont : Continuous (fun p : A × Dual ↦ (pair p.1 p.2 : ℂ)) := sys.continuous_pair
  have hf_int : Integrable f sys.μA := memLp_one_iff_integrable.mp hf1
  have hfHat_int : Integrable (sys.fourierTransform f) sys.μDual :=
    memLp_one_iff_integrable.mp hfHat1
  let g : A → ℂ := fun x ↦ ∫ ξ, sys.fourierTransform f ξ * (pair x ξ : ℂ) ∂sys.μDual
  have hg_meas : AEStronglyMeasurable g sys.μA :=
    ((hfHat_int.aestronglyMeasurable.comp_snd).mul
      hpair_cont.aestronglyMeasurable).integral_prod_right'
  have hg_bdd : ∀ x : A, ‖g x‖ ≤ ∫ ξ, ‖sys.fourierTransform f ξ‖ ∂sys.μDual := fun x ↦ by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        hfHat_int.norm (.of_forall fun ξ ↦ ?_))
    dsimp only; rw [norm_mul, Circle.norm_coe, mul_one]
  have hf_on : ∀ s : Set A, MeasurableSet s → sys.μA s < ∞ → IntegrableOn f s sys.μA :=
    fun _ _ _ ↦ hf_int.integrableOn
  have hg_on : ∀ s : Set A, MeasurableSet s → sys.μA s < ∞ → IntegrableOn g s sys.μA :=
    fun s _ hμs ↦ ⟨hg_meas.restrict,
      HasFiniteIntegral.restrict_of_bounded _ hμs (.of_forall hg_bdd)⟩
  have h_fubini {h : A → ℂ} (hh : Integrable h sys.μA)
      {F : Dual → ℂ} (hF : Integrable F sys.μDual) :
      ∫ x, h x * (∫ ξ, F ξ * (pair x ξ : ℂ) ∂sys.μDual) ∂sys.μA =
        ∫ ξ, F ξ * (∫ x, h x * (pair x ξ : ℂ) ∂sys.μA) ∂sys.μDual := by
    have hprod : Integrable (Function.uncurry fun x ξ ↦ h x * (F ξ * (pair x ξ : ℂ)))
        (sys.μA.prod sys.μDual) := by
      refine (hh.norm.mul_prod hF.norm).mono' ?_ (.of_forall fun p ↦ ?_)
      · exact (hh.aestronglyMeasurable.comp_fst).mul
          ((hF.aestronglyMeasurable.comp_snd).mul hpair_cont.aestronglyMeasurable)
      · change ‖h p.1 * (F p.2 * (pair p.1 p.2 : ℂ))‖ ≤ ‖h p.1‖ * ‖F p.2‖
        rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
    calc ∫ x, h x * (∫ ξ, F ξ * (pair x ξ : ℂ) ∂sys.μDual) ∂sys.μA
        = ∫ x, ∫ ξ, h x * (F ξ * (pair x ξ : ℂ)) ∂sys.μDual ∂sys.μA :=
          integral_congr_ae (.of_forall fun x ↦ (integral_const_mul _ _).symm)
      _ = ∫ ξ, ∫ x, h x * (F ξ * (pair x ξ : ℂ)) ∂sys.μA ∂sys.μDual :=
          integral_integral_swap hprod
      _ = ∫ ξ, F ξ * (∫ x, h x * (pair x ξ : ℂ) ∂sys.μA) ∂sys.μDual := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have h_conv_eq (a b : C_c(A, ℂ)) :
      ∫ x, f x * (∫ y, a (x + y) * star (b y) ∂sys.μA) ∂sys.μA =
        ∫ x, g x * (∫ y, a (x + y) * star (b y) ∂sys.μA) ∂sys.μA := by
    obtain ⟨hφ_supp, hφ_cont, hF_int, hφ_hat, hφ_inv⟩ := convStarAdd_fourierInversion sys a b
    let φ : A → ℂ := fun x ↦ ∫ y, a (x + y) * star (b y) ∂sys.μA
    have hφ_int : Integrable φ sys.μA := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    have hinv_char (ξ : Dual) (y : A) : star (pair y ξ⁻¹ : ℂ) = (pair y ξ : ℂ) := by
      rw [sys.pair_inv_right, Circle.coe_inv_eq_conj, RCLike.star_def, Complex.conj_conj]
    have hlhs : ∫ x, f x * φ x ∂sys.μA =
        ∫ ξ, (sys.fourierTransform a ξ * star (sys.fourierTransform b ξ)) *
          sys.fourierTransform f ξ⁻¹ ∂sys.μDual := by
      have h1 : ∫ x, f x * φ x ∂sys.μA =
          ∫ x, f x * (∫ ξ, (sys.fourierTransform a ξ * star (sys.fourierTransform b ξ)) *
            (pair x ξ : ℂ) ∂sys.μDual) ∂sys.μA :=
        integral_congr_ae (.of_forall fun x ↦ congrArg (f x * ·) (hφ_inv x))
      rw [h1, h_fubini hf_int hF_int]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
      congr 1; rw [sys.fourierTransform_def]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hinv_char])
    have hrhs : ∫ x, g x * φ x ∂sys.μA =
        ∫ ξ, sys.fourierTransform f ξ *
          (sys.fourierTransform a ξ⁻¹ * star (sys.fourierTransform b ξ⁻¹)) ∂sys.μDual := by
      rw [integral_congr_ae (.of_forall fun x ↦ mul_comm (g x) (φ x)),
        h_fubini hφ_int hfHat_int]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
      congr 1; rw [← hφ_hat ξ⁻¹, sys.fourierTransform_def]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hinv_char])
    rw [hlhs, hrhs, ← integral_inv_eq_self (μ := sys.μDual)
      (fun ξ ↦ sys.fourierTransform f ξ *
        (sys.fourierTransform a ξ⁻¹ * star (sys.fourierTransform b ξ⁻¹)))]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inv_inv, mul_comm])
  have h_cc_eq (ψ : C_c(A, ℝ)) : ∫ x, (ψ x : ℂ) * f x ∂sys.μA = ∫ x, (ψ x : ℂ) * g x ∂sys.μA := by
    let ψc : C_c(A, ℂ) := ccOfRealAdd ψ
    obtain ⟨V₀, hV₀_comp, hV₀_nhds⟩ := exists_compact_mem_nhds (0 : A)
    let S : Set A := (fun p : A × A ↦ p.1 - p.2) '' (tsupport (ψ : A → ℝ) ×ˢ V₀)
    have hS_comp : IsCompact S :=
      (ψ.hasCompactSupport.prod hV₀_comp).image (continuous_fst.sub continuous_snd)
    have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
    let Cg : ℝ := ∫ ξ, ‖sys.fourierTransform f ξ‖ ∂sys.μDual
    have hCg_nn : 0 ≤ Cg := integral_nonneg fun _ ↦ norm_nonneg _
    suffices hdiff : ‖(∫ x, (ψ x : ℂ) * f x ∂sys.μA) - ∫ x, (ψ x : ℂ) * g x ∂sys.μA‖ = 0 from
      sub_eq_zero.mp (norm_eq_zero.mp hdiff)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _); rw [zero_add]
    let C : ℝ := (∫ x, ‖f x‖ ∂sys.μA) + Cg * sys.μA.real S + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ ∫ x, ‖f x‖ ∂sys.μA := integral_nonneg fun _ ↦ norm_nonneg _
      have h2 : 0 ≤ Cg * sys.μA.real S := mul_nonneg hCg_nn measureReal_nonneg
      linarith
    let η : ℝ := ε / (2 * C)
    have hη : 0 < η := by positivity
    have hnear : ∀ᶠ y in 𝓝 (0 : A), ∀ x ∈ S, ‖(ψ (x + y) : ℂ) - (ψ x : ℂ)‖ < η :=
      hS_comp.eventually_forall_of_forall_eventually fun x _ ↦
        (((Complex.continuous_ofReal.comp
          (ψ.continuous.comp (continuous_snd.add continuous_fst))).sub
            (Complex.continuous_ofReal.comp
              (ψ.continuous.comp continuous_snd))).norm).continuousAt.eventually
                (isOpen_Iio.mem_nhds (by simpa using hη))
    obtain ⟨kR, hkR_nn, hkR_supp, hkR_int1⟩ :=
      TauCeti.exists_nonneg_tsupport_subset_integral_eq_one sys.μA
        ((Filter.eventually_mem_set.mpr hV₀_nhds).and hnear)
    let kC : C_c(A, ℂ) := ccOfRealAdd kR
    let φ : A → ℂ := fun x ↦ ∫ y, ψc (x + y) * star (kC y) ∂sys.μA
    obtain ⟨hφ_supp, hφ_cont, -, -, -⟩ := convStarAdd_fourierInversion sys ψc kC
    have hφ_supp_S (x : A) (hxS : x ∉ S) : φ x = 0 := by
      have hz (y : A) : ψc (x + y) * star (kC y) = 0 := by
        change (ψ (x + y) : ℂ) * star (kR y : ℂ) = 0
        by_cases hy : y ∈ tsupport (kR : A → ℝ)
        · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦
            hxS ⟨(x + y, y), ⟨hm, (hkR_supp hy).1⟩, by simp⟩), Complex.ofReal_zero, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, star_zero, mul_zero]
      change ∫ y, ψc (x + y) * star (kC y) ∂sys.μA = 0; simp_rw [hz]; simp
    have hψ_supp_S (x : A) (hxS : x ∉ S) : (ψ x : ℂ) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hxS ⟨(x, 0), ⟨hm, mem_of_mem_nhds hV₀_nhds⟩, by simp⟩), Complex.ofReal_zero]
    have hφ_sub_le (x : A) : ‖φ x - (ψ x : ℂ)‖ ≤ η := by
      by_cases hxS : x ∈ S
      · have hk_int : Integrable (kR : A → ℝ) sys.μA :=
          kR.continuous.integrable_of_hasCompactSupport kR.hasCompactSupport
        have hk1 : ∫ y, (kR y : ℂ) ∂sys.μA = 1 := by
          rw [integral_complex_ofReal, hkR_int1, Complex.ofReal_one]
        have hint1 : Integrable (fun y : A ↦ (ψ (x + y) : ℂ) * (kR y : ℂ)) sys.μA :=
          ((Complex.continuous_ofReal.comp (ψ.continuous.comp (continuous_const_add x))).mul
            (Complex.continuous_ofReal.comp kR.continuous)).integrable_of_hasCompactSupport
            (kC.hasCompactSupport.mul_left)
        have hdiff_eq : φ x - (ψ x : ℂ) =
            ∫ y, ((ψ (x + y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ) ∂sys.μA := by
          have hφx : φ x = ∫ y, (ψ (x + y) : ℂ) * (kR y : ℂ) ∂sys.μA :=
            integral_congr_ae (.of_forall fun y ↦ by
              change (ψ (x + y) : ℂ) * star (kR y : ℂ) = _
              rw [Complex.star_def, Complex.conj_ofReal])
          have hψx : (ψ x : ℂ) = ∫ y, (ψ x : ℂ) * (kR y : ℂ) ∂sys.μA := by
            rw [integral_const_mul, hk1, mul_one]
          calc φ x - (ψ x : ℂ)
              = (∫ y, (ψ (x + y) : ℂ) * (kR y : ℂ) ∂sys.μA) -
                  ∫ y, (ψ x : ℂ) * (kR y : ℂ) ∂sys.μA := by rw [hφx, ← hψx]
            _ = ∫ y, ((ψ (x + y) : ℂ) * (kR y : ℂ) - (ψ x : ℂ) * (kR y : ℂ)) ∂sys.μA :=
                  (integral_sub hint1 (hk_int.ofReal.const_mul _)).symm
            _ = ∫ y, ((ψ (x + y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ) ∂sys.μA :=
                  integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
        have hint_lhs :
            Integrable (fun y : A ↦ ((ψ (x + y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ)) sys.μA :=
          (((Complex.continuous_ofReal.comp (ψ.continuous.comp (continuous_const_add x))).sub
            continuous_const).mul
            (Complex.continuous_ofReal.comp kR.continuous)).integrable_of_hasCompactSupport
            (kC.hasCompactSupport.mul_left)
        rw [hdiff_eq]
        calc ‖∫ y, ((ψ (x + y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ) ∂sys.μA‖
            ≤ ∫ y, ‖((ψ (x + y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ)‖ ∂sys.μA :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y, η * kR y ∂sys.μA := integral_mono hint_lhs.norm (hk_int.const_mul η) fun y ↦ by
              by_cases hy : y ∈ tsupport (kR : A → ℝ)
              · have hk0 := CompactlySupportedContinuousMap.le_def.1 hkR_nn y
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
                exact mul_le_mul_of_nonneg_right ((hkR_supp hy).2 x hxS).le hk0
              · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero,
                  norm_zero, mul_zero]
          _ = η := by rw [integral_const_mul, hkR_int1, mul_one]
      · rw [hφ_supp_S x hxS, hψ_supp_S x hxS, sub_self, norm_zero]; exact hη.le
    obtain ⟨Mψ, hMψ⟩ := ψc.continuous.bounded_above_of_compact_support ψc.hasCompactSupport
    obtain ⟨Mφ, hMφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
    have hψ_f : Integrable (fun x ↦ (ψ x : ℂ) * f x) sys.μA :=
      (hf_int.norm.const_mul Mψ).mono'
        (ψc.continuous.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMψ x) (norm_nonneg _))
    have hφ_f : Integrable (fun x ↦ φ x * f x) sys.μA :=
      (hf_int.norm.const_mul Mφ).mono'
        (hφ_cont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMφ x) (norm_nonneg _))
    have hψ_g : Integrable (fun x ↦ (ψ x : ℂ) * g x) sys.μA := by
      refine ((integrableOn_const (C := max Mψ 0 * Cg) hS_comp.measure_lt_top.ne
        ENNReal.coe_ne_top).integrable_indicator hS_meas).mono'
        (ψc.continuous.aestronglyMeasurable.mul hg_meas) (.of_forall fun x ↦ ?_)
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, norm_mul]
        exact mul_le_mul ((hMψ x).trans (le_max_left _ _)) (hg_bdd x) (norm_nonneg _)
          (le_max_right _ _)
      · rw [Set.indicator_of_notMem hxS, hψ_supp_S x hxS, zero_mul, norm_zero]
    have hφ_g : Integrable (fun x ↦ φ x * g x) sys.μA := by
      refine ((integrableOn_const (C := max Mφ 0 * Cg) hS_comp.measure_lt_top.ne
        ENNReal.coe_ne_top).integrable_indicator hS_meas).mono'
        (hφ_cont.aestronglyMeasurable.mul hg_meas) (.of_forall fun x ↦ ?_)
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, norm_mul]
        exact mul_le_mul ((hMφ x).trans (le_max_left _ _)) (hg_bdd x) (norm_nonneg _)
          (le_max_right _ _)
      · rw [Set.indicator_of_notMem hxS, hφ_supp_S x hxS, zero_mul, norm_zero]
    have htest' : ∫ x, φ x * f x ∂sys.μA = ∫ x, φ x * g x ∂sys.μA := by
      rw [integral_congr_ae (.of_forall fun x ↦ mul_comm (φ x) (f x)),
        h_conv_eq ψc kC, integral_congr_ae (.of_forall fun x ↦ mul_comm (g x) (φ x))]
    have hpart1 : ‖(∫ x, (ψ x : ℂ) * f x ∂sys.μA) - ∫ x, φ x * f x ∂sys.μA‖ ≤
        η * ∫ x, ‖f x‖ ∂sys.μA := by
      have hd := (hψ_f.sub hφ_f).congr (.of_forall fun x ↦ (sub_mul _ _ _).symm)
      rw [← integral_sub hψ_f hφ_f,
        show (fun x ↦ (ψ x : ℂ) * f x - φ x * f x) = fun x ↦ ((ψ x : ℂ) - φ x) * f x by ext; ring,
        ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hd.norm (hf_int.norm.const_mul η) fun x ↦ ?_)
      dsimp only
      rw [norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hφ_sub_le x) (norm_nonneg _)
    have hpart2 : ‖(∫ x, φ x * g x ∂sys.μA) - ∫ x, (ψ x : ℂ) * g x ∂sys.μA‖ ≤
        η * (Cg * sys.μA.real S) := by
      have hd := (hφ_g.sub hψ_g).congr (.of_forall fun x ↦ (sub_mul _ _ _).symm)
      rw [← integral_sub hφ_g hψ_g,
        show (fun x ↦ φ x * g x - (ψ x : ℂ) * g x) = fun x ↦ (φ x - (ψ x : ℂ)) * g x by ext; ring]
      have hind : ‖∫ x, (φ x - (ψ x : ℂ)) * g x ∂sys.μA‖ ≤
          ∫ x, S.indicator (fun _ ↦ η * Cg) x ∂sys.μA :=
        (norm_integral_le_integral_norm _).trans <|
          integral_mono hd.norm
            ((integrableOn_const (C := η * Cg) hS_comp.measure_lt_top.ne
              ENNReal.coe_ne_top).integrable_indicator hS_meas) fun x ↦ by
              by_cases hxS : x ∈ S
              · rw [Set.indicator_of_mem hxS, norm_mul]
                exact mul_le_mul (hφ_sub_le x) (hg_bdd x) (norm_nonneg _) hη.le
              · rw [Set.indicator_of_notMem hxS, hφ_supp_S x hxS, hψ_supp_S x hxS, sub_self,
                  zero_mul, norm_zero]
      rw [integral_indicator_const _ hS_meas, smul_eq_mul] at hind
      exact hind.trans_eq (by ring)
    calc ‖(∫ x, (ψ x : ℂ) * f x ∂sys.μA) - ∫ x, (ψ x : ℂ) * g x ∂sys.μA‖
        = ‖((∫ x, (ψ x : ℂ) * f x ∂sys.μA) - ∫ x, φ x * f x ∂sys.μA) +
            ((∫ x, φ x * g x ∂sys.μA) - ∫ x, (ψ x : ℂ) * g x ∂sys.μA)‖ := by rw [htest']; ring_nf
      _ ≤ ‖(∫ x, (ψ x : ℂ) * f x ∂sys.μA) - ∫ x, φ x * f x ∂sys.μA‖ +
            ‖(∫ x, φ x * g x ∂sys.μA) - ∫ x, (ψ x : ℂ) * g x ∂sys.μA‖ := norm_add_le _ _
      _ ≤ η * ∫ x, ‖f x‖ ∂sys.μA + η * (Cg * sys.μA.real S) := add_le_add hpart1 hpart2
      _ ≤ η * C := by dsimp [C]; nlinarith [hη]
      _ = ε / 2 := by dsimp [η]; field_simp [hC_pos.ne']
      _ ≤ ε := by linarith
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hf_on hg_on fun s hs hμs ↦ ?_
  have hae_K (K : Set A) (hK : IsCompact K) : f =ᵐ[sys.μA.restrict K] g := by
    obtain ⟨U, hU_open, hKU, _⟩ := exists_open_between_and_isCompact_closure hK isOpen_univ
      (subset_univ K)
    obtain ⟨ρ, hρK, _, hρ_supp, _⟩ := exists_continuous_one_zero_of_isCompact hK
      hU_open.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
    let ρc : C_c(A, ℝ) := ⟨ρ, hρ_supp⟩
    let ρC : C_c(A, ℂ) := ccOfRealAdd ρc
    let hρ_int_helper (ψ₀ : C_c(A, ℝ)) :
        Integrable (fun x ↦ (ψ₀ x : ℂ) * (f x - g x)) sys.μA ∧
          ∫ x, (ψ₀ x : ℂ) * (f x - g x) ∂sys.μA = 0 := by
      let ψ₀C : C_c(A, ℂ) := ccOfRealAdd ψ₀
      obtain ⟨M, hM⟩ := ψ₀C.continuous.bounded_above_of_compact_support ψ₀C.hasCompactSupport
      have h1 : Integrable (fun x ↦ (ψ₀ x : ℂ) * f x) sys.μA :=
        (hf_int.norm.const_mul M).mono'
          (ψ₀C.continuous.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
      have h2 : Integrable (fun x ↦ (ψ₀ x : ℂ) * g x) sys.μA := by
        let S₀ : Set A := tsupport (ψ₀ : A → ℝ)
        have hS₀_comp : IsCompact S₀ := ψ₀.hasCompactSupport
        have hS₀_meas : MeasurableSet S₀ := hS₀_comp.isClosed.measurableSet
        let Cg : ℝ := ∫ ξ, ‖sys.fourierTransform f ξ‖ ∂sys.μDual
        refine ((integrableOn_const (C := max M 0 * Cg) hS₀_comp.measure_lt_top.ne
          ENNReal.coe_ne_top).integrable_indicator hS₀_meas).mono'
          (ψ₀C.continuous.aestronglyMeasurable.mul hg_meas) (.of_forall fun x ↦ ?_)
        by_cases hxS : x ∈ S₀
        · rw [Set.indicator_of_mem hxS, norm_mul]
          exact mul_le_mul ((hM x).trans (le_max_left _ _)) (hg_bdd x) (norm_nonneg _)
            (le_max_right _ _)
        · rw [Set.indicator_of_notMem hxS, image_eq_zero_of_notMem_tsupport hxS,
            Complex.ofReal_zero, zero_mul, norm_zero]
      refine ⟨(h1.sub h2).congr (.of_forall fun x ↦ (mul_sub _ _ _).symm), ?_⟩
      rw [show (fun x ↦ (ψ₀ x : ℂ) * (f x - g x)) =
        fun x ↦ (ψ₀ x : ℂ) * f x - (ψ₀ x : ℂ) * g x by ext; ring,
        integral_sub h1 h2, h_cc_eq ψ₀, sub_self]
    have hρ_int : Integrable (fun x ↦ (ρ x : ℂ) * (f x - g x)) sys.μA := (hρ_int_helper ρc).1
    have hzero : (fun x ↦ (ρ x : ℂ) * (f x - g x)) =ᵐ[sys.μA] 0 := by
      refine hρ_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun φ hφc hφs ↦ ?_
      let ψ : C_c(A, ℝ) := ⟨⟨fun x ↦ φ x * ρ x, hφc.mul ρ.continuous⟩, hφs.mul_right⟩
      have hstep : (fun x ↦ φ x • ((ρ x : ℂ) * (f x - g x))) =
          fun x ↦ (ψ x : ℂ) * (f x - g x) := by
        ext x
        change (φ x : ℂ) * ((ρ x : ℂ) * (f x - g x)) =
          ((φ x * ρ x : ℝ) : ℂ) * (f x - g x)
        rw [Complex.ofReal_mul]; ring
      rw [hstep, (hρ_int_helper ψ).2]
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hK.isClosed.measurableSet]
      with x hx hxK
    change (ρ x : ℂ) * (f x - g x) = 0 at hx
    have hρ1 : ρ x = 1 := hρK hxK
    rw [hρ1, Complex.ofReal_one, one_mul, sub_eq_zero] at hx
    exact hx
  have hex (n : ℕ) : ∃ K ⊆ s, IsCompact K ∧ sys.μA (s \ K) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    obtain ⟨K, hKs, hKc, _, hlt⟩ := hs.exists_isCompact_isClosed_sdiff_lt hμs.ne
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
    exact ⟨K, hKs, hKc, hlt⟩
  choose Kn hKns hKnc hKnlt using hex
  have hnull : sys.μA (s \ ⋃ n, Kn n) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε by exact_mod_cast hε)
    have hle := (measure_mono (sdiff_subset_sdiff_right (subset_iUnion Kn N))).trans (hKnlt N).le
    have hinv : (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (N + 1 : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast
    exact hle.trans (hinv ▸ (ENNReal.ofReal_le_ofReal hN.le).trans (by simp))
  have hae_union : f =ᵐ[sys.μA.restrict (⋃ n, Kn n)] g :=
    (ae_restrict_iUnion_iff Kn (fun x ↦ f x = g x)).mpr fun n ↦ hae_K (Kn n) (hKnc n)
  have hae_s : f =ᵐ[sys.μA.restrict s] g := by
    have hsub : ⋃ n, Kn n ⊆ s := iUnion_subset hKns
    have hrestrict : sys.μA.restrict s = sys.μA.restrict (⋃ n, Kn n) :=
      Measure.restrict_congr_set (ae_eq_set.mpr ⟨hnull, by simp [sdiff_eq_empty.mpr hsub]⟩)
    rwa [hrestrict]
  exact integral_congr_ae hae_s

/-- Plancherel's theorem (`theorem:Plancherel`): `sys.plancherel` is the unique `ℂ`-linear
isometric isomorphism `Lp ℂ 2 sys.μA ≃ₗᵢ[ℂ] Lp ℂ 2 sys.μDual` agreeing almost everywhere with
`sys.fourierTransform` on `L¹(A) ∩ L²(A)`. -/
theorem existsUnique_plancherel_extension (sys : FourierDualityPair A Dual pair) :
    ∃! U : Lp ℂ 2 sys.μA ≃ₗᵢ[ℂ] Lp ℂ 2 sys.μDual,
      ∀ {f : A → ℂ}, MemLp f 1 sys.μA → ∀ (hf2 : MemLp f 2 sys.μA),
        (U (hf2.toLp f) : Dual → ℂ) =ᵐ[sys.μDual] sys.fourierTransform f := by
  refine ⟨sys.plancherel, fun {f} hf1 hf2 ↦ ?_, fun U hU ↦ ?_⟩
  · exact (sys.plancherel_ae_eq_fourierTransform hf1 hf2).trans
      (Filter.Eventually.of_forall fun ξ ↦ (sys.fourierTransform_def f ξ).symm)
  · have heq : ∀ u : Lp ℂ 2 sys.μA, U u = sys.plancherel u := by
      let S : Set (Lp ℂ 2 sys.μA) := {u | U u = sys.plancherel u}
      have hSclosed : IsClosed S := isClosed_eq U.continuous sys.plancherel.continuous
      have hSsub : (Lp.simpleFunc ℂ 2 sys.μA : Set (Lp ℂ 2 sys.μA)) ⊆ S := by
        intro u hu
        lift u to Lp.simpleFunc ℂ 2 sys.μA using hu
        let s : SimpleFunc A ℂ := Lp.simpleFunc.toSimpleFunc u
        have hs1 : MemLp s 1 sys.μA :=
          (SimpleFunc.memLp_iff one_ne_zero ENNReal.coe_ne_top).mpr
            ((SimpleFunc.memLp_iff two_ne_zero ENNReal.coe_ne_top).mp (Lp.simpleFunc.memLp u))
        have hs2 : MemLp s 2 sys.μA := Lp.simpleFunc.memLp u
        have hcoe : (u : Lp ℂ 2 sys.μA) = hs2.toLp s := by
          ext1
          filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun u, hs2.coeFn_toLp] with x h1 h2
          exact h1.symm.trans h2.symm
        change U (u : Lp ℂ 2 sys.μA) = sys.plancherel (u : Lp ℂ 2 sys.μA)
        rw [hcoe]
        ext1
        filter_upwards [hU hs1 hs2, sys.plancherel_ae_eq_fourierTransform hs1 hs2] with ξ h1 h2
        exact h1.trans ((sys.fourierTransform_def s ξ).trans h2.symm)
      have hcl := closure_mono hSsub
      rw [(Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).closure_eq,
        hSclosed.closure_eq] at hcl
      exact fun u ↦ hcl (Set.mem_univ u)
    ext u : 1
    exact heq u

/-- If an additive topological abelian group `G` is compact, its Pontryagin dual
`PontryaginDual (Multiplicative G)` carries the discrete topology (`lemma:compactdiscrete`). -/
theorem discreteTopology_pontryaginDual_of_compact (G : Type*) [AddCommGroup G]
    [TopologicalSpace G] [CompactSpace G] :
    DiscreteTopology (PontryaginDual (Multiplicative G)) :=
  inferInstance

end FoundationalTheorems

/-! ### 2. General LCA Pontryagin Subgroup/Quotient Dualities and Canonical Duality Pairs -/

section GeneralLCADuality

private def ofAddHomeo (A : Type*) [TopologicalSpace A] : A ≃ₜ Multiplicative A where
  toEquiv := Multiplicative.ofAdd
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd

private lemma locallyCompactSpace_multiplicative (A : Type*) [TopologicalSpace A]
    [LocallyCompactSpace A] : LocallyCompactSpace (Multiplicative A) :=
  (ofAddHomeo A).isClosedEmbedding.locallyCompactSpace

private lemma t2Space_multiplicative (A : Type*) [TopologicalSpace A] [T2Space A] :
    T2Space (Multiplicative A) :=
  (ofAddHomeo A).t2Space

private lemma sigmaCompactSpace_of_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace X] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) : SigmaCompactSpace Y := by
  have hcov : IsSigmaCompact (Set.univ : Set Y) := by
    rw [← hsurj.range_eq, ← Set.image_univ]
    exact isSigmaCompact_univ.image hf
  exact ⟨hcov⟩

private lemma isHaarMeasure_nnreal_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {c : ℝ≥0} (hc : c ≠ 0) :
    ((c : ℝ≥0∞) • μ).IsHaarMeasure :=
  have _ : IsFiniteMeasureOnCompacts ((c : ℝ≥0∞) • μ) :=
    ⟨fun _ hK ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top hK.measure_lt_top⟩
  have _ : ((c : ℝ≥0∞) • μ).IsOpenPosMeasure :=
    ⟨fun U hU hne h0 ↦
      hU.measure_ne_zero μ hne
        ((mul_eq_zero.mp (by simpa [smul_apply] using h0)).resolve_left
          (ENNReal.coe_ne_zero.mpr hc))⟩
  ⟨⟩

private def mulMeasure {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    Measure (Multiplicative A) :=
  Measure.map Multiplicative.ofAdd μ

private lemma mulMeasure_eq {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    mulMeasure μ = (μ : Measure (Multiplicative A)) :=
  Measure.map_id

private instance instIsHaarMeasureMulMeasure {A : Type*} [AddGroup A] [TopologicalSpace A]
    [MeasurableSpace A] (μ : Measure A) [μ.IsAddHaarMeasure] :
    (mulMeasure μ).IsHaarMeasure := by
  rw [mulMeasure_eq]
  exact TauCeti.instIsHaarMeasureMultiplicative μ

private instance instRegularMulMeasure {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] (μ : Measure A) [h : μ.Regular] :
    (mulMeasure μ).Regular := by
  rw [mulMeasure_eq]
  exact h

private lemma measurePreserving_ofAdd {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    MeasurePreserving Multiplicative.ofAdd μ (mulMeasure μ) :=
  ⟨measurable_id, rfl⟩

private lemma measurePreserving_toAdd {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    MeasurePreserving Multiplicative.toAdd (mulMeasure μ) μ :=
  ⟨measurable_id, by rw [mulMeasure_eq]; exact Measure.map_id⟩

/-- Universal `L¹ ∩ L²` inverse Plancherel representation from forward `L¹ ∩ L²` Plancherel
agreement, Parseval's identity, and Fubini on finite-measure measurable sets. -/
theorem ae_eq_inverseFourier_of_plancherel {A Dual : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
    [SigmaCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace Dual] [LocallyCompactSpace Dual] [T2Space Dual]
    [SigmaCompactSpace Dual] [MeasurableSpace Dual] [BorelSpace Dual]
    {pair : A → Dual → Circle}
    (hpair_cont : Continuous (fun p : A × Dual ↦ (pair p.1 p.2 : ℂ)))
    (μA : Measure A) [SigmaFinite μA]
    (μDual : Measure Dual) [SigmaFinite μDual]
    (U : Lp ℂ 2 μA ≃ₗᵢ[ℂ] Lp ℂ 2 μDual)
    (hU : ∀ {f : A → ℂ}, MemLp f 1 μA → ∀ (hf2 : MemLp f 2 μA),
      (U (hf2.toLp f) : Dual → ℂ) =ᵐ[μDual] fun ξ ↦ ∫ x, f x * star (pair x ξ : ℂ) ∂μA)
    {φ : Dual → ℂ} (hφ1 : MemLp φ 1 μDual) (hφ2 : MemLp φ 2 μDual) :
    (U.symm (hφ2.toLp φ) : A → ℂ) =ᵐ[μA] fun x ↦ ∫ ξ, φ ξ * (pair x ξ : ℂ) ∂μDual := by
  have hφ_int : Integrable φ μDual := memLp_one_iff_integrable.mp hφ1
  let u : Lp ℂ 2 μA := U.symm (hφ2.toLp φ)
  let g : A → ℂ := fun x ↦ ∫ ξ, φ ξ * (pair x ξ : ℂ) ∂μDual
  let KA : CompactExhaustion A := CompactExhaustion.choice A
  let KD : CompactExhaustion Dual := CompactExhaustion.choice Dual
  have hpair_meas : AEStronglyMeasurable (fun p : A × Dual ↦ (pair p.1 p.2 : ℂ))
      (μA.prod μDual) :=
    PontryaginDual.aestronglyMeasurable_prod_of_continuous_of_exhaustion
      (fun n ↦ KA.isCompact n) (by simp [KA.iUnion_eq])
      (fun n ↦ KD.isCompact n) (by simp [KD.iUnion_eq]) hpair_cont
  have hg_meas : AEStronglyMeasurable g μA :=
    ((hφ_int.aestronglyMeasurable.comp_snd).mul hpair_meas).integral_prod_right'
  have hg_bdd : ∀ x : A, ‖g x‖ ≤ ∫ ξ, ‖φ ξ‖ ∂μDual := fun x ↦
    (norm_integral_le_integral_norm _).trans <|
      integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hφ_int.norm
        (.of_forall fun ξ ↦ by dsimp only; rw [norm_mul, Circle.norm_coe, mul_one])
  have hu_on : ∀ s : Set A, MeasurableSet s → μA s < ∞ → IntegrableOn (u : A → ℂ) s μA :=
    fun s _ hμs ↦ by
      have _ : IsFiniteMeasure (μA.restrict s) := ⟨by simp [hμs]⟩
      exact ((Lp.memLp u).restrict s).integrable one_le_two
  have hg_on : ∀ s : Set A, MeasurableSet s → μA s < ∞ → IntegrableOn g s μA :=
    fun s _ hμs ↦ ⟨hg_meas.restrict,
      HasFiniteIntegral.restrict_of_bounded _ hμs (.of_forall hg_bdd)⟩
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hu_on hg_on fun s hs hμs ↦ ?_
  let ind : A → ℂ := s.indicator 1
  have hind1 : MemLp ind 1 μA :=
    memLp_indicator_const 1 hs.nullMeasurableSet (1 : ℂ) (Or.inr hμs.ne)
  have hind2 : MemLp ind 2 μA :=
    memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hμs.ne)
  have hind_int : Integrable ind μA := memLp_one_iff_integrable.mp hind1
  have hlhs : ∫ x in s, (u : A → ℂ) x ∂μA =
      ∫ ξ, star (∫ x, ind x * star (pair x ξ : ℂ) ∂μA) * φ ξ ∂μDual := by
    have hinner1 : ⟪hind2.toLp ind, u⟫_ℂ = ∫ x in s, (u : A → ℂ) x ∂μA := by
      rw [L2.inner_def, ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [hind2.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply']
      by_cases hxs : x ∈ s <;> simp [ind, hxs]
    have hinner2 : ⟪U (hind2.toLp ind), hφ2.toLp φ⟫_ℂ =
        ∫ ξ, star (∫ x, ind x * star (pair x ξ : ℂ) ∂μA) * φ ξ ∂μDual := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hU hind1 hind2, hφ2.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply', ← RCLike.star_def]
    have hiso : ⟪hind2.toLp ind, u⟫_ℂ = ⟪U (hind2.toLp ind), hφ2.toLp φ⟫_ℂ := by
      simpa only [u, LinearIsometryEquiv.apply_symm_apply] using
        (U.inner_map_map (hind2.toLp ind) u).symm
    exact hinner1.symm.trans (hiso.trans hinner2)
  have hrhs : ∫ x in s, g x ∂μA =
      ∫ ξ, star (∫ x, ind x * star (pair x ξ : ℂ) ∂μA) * φ ξ ∂μDual := by
    have hprod : Integrable (Function.uncurry fun x ξ ↦ ind x * (φ ξ * (pair x ξ : ℂ)))
        (μA.prod μDual) := by
      refine (hind_int.norm.mul_prod hφ_int.norm).mono' ?_ (.of_forall fun p ↦ ?_)
      · exact (hind_int.aestronglyMeasurable.comp_fst).mul
          ((hφ_int.aestronglyMeasurable.comp_snd).mul hpair_meas)
      · change ‖ind p.1 * (φ p.2 * (pair p.1 p.2 : ℂ))‖ ≤ ‖ind p.1‖ * ‖φ p.2‖
        rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
    calc ∫ x in s, g x ∂μA
        = ∫ x, ind x * g x ∂μA := by
          rw [← integral_indicator hs]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          by_cases hxs : x ∈ s <;> simp [ind, hxs]
      _ = ∫ x, ∫ ξ, ind x * (φ ξ * (pair x ξ : ℂ)) ∂μDual ∂μA :=
          integral_congr_ae (.of_forall fun x ↦ (integral_const_mul _ _).symm)
      _ = ∫ ξ, ∫ x, ind x * (φ ξ * (pair x ξ : ℂ)) ∂μA ∂μDual :=
          integral_integral_swap hprod
      _ = ∫ ξ, star (∫ x, ind x * star (pair x ξ : ℂ) ∂μA) * φ ξ ∂μDual := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          have hpull : ∫ x, ind x * (φ ξ * (pair x ξ : ℂ)) ∂μA =
              φ ξ * ∫ x, ind x * (pair x ξ : ℂ) ∂μA := by
            rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun x ↦ by ring)
          have hconj : star (∫ x, ind x * star (pair x ξ : ℂ) ∂μA) =
              ∫ x, ind x * (pair x ξ : ℂ) ∂μA := by
            rw [RCLike.star_def, ← integral_conj]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            change (starRingEnd ℂ) (ind x * (starRingEnd ℂ) (pair x ξ : ℂ)) =
              ind x * (pair x ξ : ℂ)
            rw [map_mul, Complex.conj_conj]
            have hind_real : (starRingEnd ℂ) (ind x) = ind x := by
              by_cases hxs : x ∈ s <;> simp [ind, hxs]
            rw [hind_real]
          change ∫ x, ind x * (φ ξ * (pair x ξ : ℂ)) ∂μA =
            star (∫ x, ind x * star (pair x ξ : ℂ) ∂μA) * φ ξ
          rw [hpull, hconj, mul_comm]
  exact hlhs.trans hrhs.symm

/-- If a locally compact Hausdorff additive abelian group `A` is second-countable, then its
Pontryagin dual `PontryaginDual (Multiplicative A)` is also second-countable (`prelim.tex` §2.1). -/
theorem secondCountableTopology_pontryaginDual (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] [LocallyCompactSpace A] [SecondCountableTopology A] :
    SecondCountableTopology (PontryaginDual (Multiplicative A)) := by
  let _ : LocallyCompactSpace (Multiplicative A) := locallyCompactSpace_multiplicative A
  let _ : SecondCountableTopology (Multiplicative A) :=
    (ofAddHomeo A).symm.secondCountableTopology
  let _ : PolishSpace (PontryaginDual (Multiplicative A)) := inferInstance
  infer_instance

/-- Every second-countable locally compact Hausdorff additive abelian group `A` has σ-compact
Pontryagin dual `PontryaginDual (Multiplicative A)`. -/
theorem sigmaCompactSpace_pontryaginDual_of_secondCountable (A : Type*) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]
    [SecondCountableTopology A] :
    SigmaCompactSpace (PontryaginDual (Multiplicative A)) := by
  let _ : LocallyCompactSpace (Multiplicative A) := locallyCompactSpace_multiplicative A
  let _ : T2Space (Multiplicative A) := t2Space_multiplicative A
  let _ : SecondCountableTopology (PontryaginDual (Multiplicative A)) :=
    secondCountableTopology_pontryaginDual A
  infer_instance

private def multSubgroupEquiv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (H : AddSubgroup G) : Multiplicative H ≃ₜ* H.toSubgroup where
  toFun x := ⟨Multiplicative.ofAdd (x.toAdd : G), x.toAdd.2⟩
  invFun y := Multiplicative.ofAdd ⟨y.1.toAdd, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd)).subtype_mk _
  continuous_invFun :=
    continuous_ofAdd.comp ((continuous_toAdd.comp continuous_subtype_val).subtype_mk _)

/-- Canonical topological group isomorphism `(PontryaginDual (Multiplicative G) ⧸
PontryaginDual.dualAnnihilator H.toSubgroup) ≃ₜ* PontryaginDual (Multiplicative H)` for any closed
subgroup `H` of a locally compact Hausdorff abelian group `G` (`prelim.tex` §2.1). -/
def quotientAnnihilatorEquivSubgroupDual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] {H : AddSubgroup G}
    (hH : IsClosed (H : Set G)) :
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ≃ₜ*
      PontryaginDual (Multiplicative H) := by
  let _ : LocallyCompactSpace (Multiplicative G) := locallyCompactSpace_multiplicative G
  let _ : T2Space (Multiplicative G) := t2Space_multiplicative G
  have hHc : IsClosed ((H.toSubgroup : Subgroup (Multiplicative G)) : Set (Multiplicative G)) := hH
  let resSub : PontryaginDual (Multiplicative G) →ₜ* PontryaginDual H.toSubgroup :=
    PontryaginDual.map ⟨H.toSubgroup.subtype, continuous_subtype_val⟩
  let eDual : PontryaginDual H.toSubgroup ≃ₜ* PontryaginDual (Multiplicative H) :=
    PontryaginDual.congr (multSubgroupEquiv H).symm
  let res : PontryaginDual (Multiplicative G) →* PontryaginDual (Multiplicative H) :=
    eDual.toMonoidHom.comp resSub.toMonoidHom
  have hres_cont : Continuous res := eDual.continuous.comp resSub.continuous
  have hres_surj : Function.Surjective res :=
    eDual.surjective.comp (PontryaginDual.surjective_map_subtype_of_isClosed hHc)
  have hres_open : IsOpenMap res :=
    eDual.toHomeomorph.isOpenMap.comp (PontryaginDual.isOpenMap_map_subtype_of_isClosed hHc)
  have hker : res.ker = PontryaginDual.dualAnnihilator H.toSubgroup := by
    ext ξ
    rw [MonoidHom.mem_ker, PontryaginDual.mem_dualAnnihilator_iff]
    constructor
    · intro h x hx
      exact DFunLike.congr_fun h (Multiplicative.ofAdd ⟨x, hx⟩)
    · intro h
      refine PontryaginDual.ext fun x ↦ ?_
      exact h (x.toAdd : G) x.toAdd.2
  let eqv : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) ≃*
      PontryaginDual (Multiplicative H) :=
    (QuotientGroup.congr (PontryaginDual.dualAnnihilator H.toSubgroup) res.ker
      (MulEquiv.refl _) (by simpa using hker.symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective res hres_surj)
  have heqv_mk : ∀ ξ : PontryaginDual (Multiplicative G), eqv (QuotientGroup.mk ξ) = res ξ :=
    fun _ ↦ rfl
  have hcont_to : Continuous eqv :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hres_cont
  have hopen_to : IsOpenMap eqv := fun U hU ↦ by
    have himg : eqv '' U = res '' (QuotientGroup.mk ⁻¹' U) := by
      ext ψ
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨ξ, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨ξ, hq, heqv_mk ξ⟩
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨QuotientGroup.mk ξ, hξ, (heqv_mk ξ).symm⟩
    rw [himg]
    exact hres_open _ (hU.preimage QuotientGroup.continuous_mk)
  exact
    { toMulEquiv := eqv
      continuous_toFun := hcont_to
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        change IsOpen (eqv.symm ⁻¹' U)
        have hpre : eqv.symm ⁻¹' U = eqv '' U := by
          ext ψ
          exact ⟨fun h ↦ ⟨eqv.symm ψ, h, eqv.apply_symm_apply ψ⟩,
            fun ⟨q, hq, hqψ⟩ ↦ by rw [Set.mem_preimage, ← hqψ, eqv.symm_apply_apply]; exact hq⟩
        rw [hpre]
        exact hopen_to U hU }

@[simp]
theorem quotientAnnihilatorEquivSubgroupDual_apply {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (x : H) :
    quotientAnnihilatorEquivSubgroupDual hH ξH (Multiplicative.ofAdd x) = quotCharEval ξH x := by
  refine Quotient.inductionOn' ξH fun ξ ↦ ?_
  change quotientAnnihilatorEquivSubgroupDual hH (QuotientGroup.mk ξ) (Multiplicative.ofAdd x) =
    quotCharEval (QuotientGroup.mk ξ) x
  rw [quotCharEval_mk]
  rfl

/-- Inverse topological group isomorphism `PontryaginDual (Multiplicative H) ≃ₜ*
(PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)` (`prelim.tex`
§2.1: `\hat H ≅ \hat G / H^⊥`). -/
def subgroupDualEquivQuotientAnnihilatorAdd {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] {H : AddSubgroup G}
    (hH : IsClosed (H : Set G)) :
    PontryaginDual (Multiplicative H) ≃ₜ*
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
  (quotientAnnihilatorEquivSubgroupDual hH).symm

private def multQuotientEquiv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (H : AddSubgroup G) :
    Multiplicative (G ⧸ H) ≃ₜ* (Multiplicative G ⧸ H.toSubgroup) := by
  let fwd : G ⧸ H →+ Additive (Multiplicative G ⧸ H.toSubgroup) :=
    QuotientAddGroup.lift H
      { toFun := fun g ↦ Additive.ofMul (QuotientGroup.mk (Multiplicative.ofAdd g))
        map_zero' := by simp
        map_add' := fun a b ↦ by
          change Additive.ofMul (QuotientGroup.mk (Multiplicative.ofAdd (a + b))) = _
          rw [ofAdd_add, QuotientGroup.mk_mul, ofMul_mul] }
      fun g hg ↦ by
        change Additive.ofMul (QuotientGroup.mk (Multiplicative.ofAdd g)) = 0
        rw [ofMul_eq_zero]
        exact (QuotientGroup.eq_one_iff _).mpr hg
  let bwd : Multiplicative G ⧸ H.toSubgroup →* Multiplicative (G ⧸ H) :=
    QuotientGroup.lift H.toSubgroup
      { toFun := fun g ↦ Multiplicative.ofAdd (QuotientAddGroup.mk g.toAdd)
        map_one' := by simp
        map_mul' := fun a b ↦ by
          change Multiplicative.ofAdd (QuotientAddGroup.mk (a * b).toAdd) = _
          rw [toAdd_mul, QuotientAddGroup.mk_add, ofAdd_add] }
      fun g hg ↦ by
        change Multiplicative.ofAdd (QuotientAddGroup.mk g.toAdd) = 1
        rw [ofAdd_eq_one]
        exact (QuotientAddGroup.eq_zero_iff _).mpr hg
  exact
    { toFun := fun q ↦ Additive.toMul (fwd q.toAdd)
      invFun := bwd
      left_inv := fun q ↦ by
        have hq : q = Multiplicative.ofAdd q.toAdd := rfl
        rw [hq]
        exact QuotientAddGroup.induction_on q.toAdd fun _ ↦ rfl
      right_inv := fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, map_add, toMul_add]
      continuous_toFun := by
        rw [show (fun q : Multiplicative (G ⧸ H) ↦ Additive.toMul (fwd q.toAdd)) =
          (fun r : G ⧸ H ↦ Additive.toMul (fwd r)) ∘ Multiplicative.toAdd from rfl]
        refine Continuous.comp ?_ continuous_toAdd
        rw [(QuotientAddGroup.isQuotientMap_mk H).continuous_iff]
        exact continuous_toMul.comp (continuous_ofMul.comp
          (QuotientGroup.continuous_mk.comp continuous_ofAdd))
      continuous_invFun :=
        (QuotientGroup.isQuotientMap_mk H.toSubgroup).continuous_iff.mpr
          (continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp continuous_toAdd)) }

/-- Canonical topological group isomorphism `PontryaginDual (Multiplicative (G ⧸ H)) ≃ₜ*
PontryaginDual.dualAnnihilator H.toSubgroup` (`prelim.tex` §2.1: `\widehat{G/H} ≅ H^⊥`). -/
def quotientDualEquivDualAnnihilatorAdd {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] {H : AddSubgroup G}
    (hH : IsClosed (H : Set G)) :
    PontryaginDual (Multiplicative (G ⧸ H)) ≃ₜ* PontryaginDual.dualAnnihilator H.toSubgroup :=
  have _ : LocallyCompactSpace (Multiplicative G) := locallyCompactSpace_multiplicative G
  have hHc : IsClosed ((H.toSubgroup : Subgroup (Multiplicative G)) : Set (Multiplicative G)) := hH
  (PontryaginDual.congr (multQuotientEquiv H).symm).trans
    (PontryaginDual.quotientDualEquivDualAnnihilator (G := Multiplicative G) (H := H.toSubgroup)
      hHc)

/-- Canonical `FourierDualityPair` on any σ-compact locally compact Hausdorff additive abelian
group `A` with σ-compact Pontryagin dual, equipped with any regular additive Haar measure `μA`
(`prelim.tex` §2.1, Theorems 2.1 and 2.2). -/
def canonicalFourierDualityPair {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] [SigmaCompactSpace A]
    [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace (PontryaginDual (Multiplicative A))]
    [BorelSpace (PontryaginDual (Multiplicative A))]
    [SigmaCompactSpace (PontryaginDual (Multiplicative A))]
    (μA : Measure A) [μA.IsAddHaarMeasure] [μA.Regular] :
    FourierDualityPair A (PontryaginDual (Multiplicative A))
      (fun x ξ ↦ ξ (Multiplicative.ofAdd x)) := by
  let _ : LocallyCompactSpace (Multiplicative A) := locallyCompactSpace_multiplicative A
  let _ : T2Space (Multiplicative A) := t2Space_multiplicative A
  let μDual : Measure (PontryaginDual (Multiplicative A)) :=
    MeasureTheory.plancherelMeasure (mulMeasure μA)
  have _ : SigmaFinite μA := inferInstance
  have _ : SigmaFinite μDual := inferInstance
  have hmp_inv : MeasurePreserving Inv.inv μDual μDual := Measure.measurePreserving_inv μDual
  let eInv : Lp ℂ 2 μDual ≃ₗᵢ[ℂ] Lp ℂ 2 μDual :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_inv hmp_inv
      (.of_forall fun ξ ↦ inv_inv ξ)
  let eMul : Lp ℂ 2 μA ≃ₗᵢ[ℂ] Lp ℂ 2 (mulMeasure μA) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_toAdd μA) (measurePreserving_ofAdd μA)
      (.of_forall fun _ ↦ rfl)
  let U : Lp ℂ 2 μA ≃ₗᵢ[ℂ] Lp ℂ 2 μDual :=
    (eMul.trans (MeasureTheory.Lp.plancherelEquiv (mulMeasure μA))).trans eInv
  have hpair_cont : Continuous
      (fun p : A × PontryaginDual (Multiplicative A) ↦ (p.2 (Multiplicative.ofAdd p.1) : ℂ)) :=
    (continuous_subtype_val.comp
      (continuous_eval (F := Multiplicative A →ₜ* Circle))).comp
      (continuous_snd.prodMk (continuous_ofAdd.comp continuous_fst))
  have hU_ft : ∀ {f : A → ℂ}, MemLp f 1 μA → ∀ (hf2 : MemLp f 2 μA),
      (U (hf2.toLp f) : PontryaginDual (Multiplicative A) → ℂ) =ᵐ[μDual]
        fun ξ ↦ ∫ x, f x * star (ξ (Multiplicative.ofAdd x) : ℂ) ∂μA := by
    intro f hf1 hf2
    let fMul : Multiplicative A → ℂ := fun x ↦ f x.toAdd
    have hf1_mul : Integrable fMul (mulMeasure μA) :=
      memLp_one_iff_integrable.mp (hf1.comp_measurePreserving (measurePreserving_toAdd μA))
    have hf2_mul : MemLp fMul 2 (mulMeasure μA) :=
      hf2.comp_measurePreserving (measurePreserving_toAdd μA)
    have heMul_eq : eMul (hf2.toLp f) = hf2_mul.toLp fMul := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_toAdd μA)
          (measurePreserving_ofAdd μA) (.of_forall fun _ ↦ rfl) (hf2.toLp f),
        (measurePreserving_toAdd μA).quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp,
        hf2_mul.coeFn_toLp] with x h1 h2 h3
      exact (h1.trans h2).trans h3.symm
    have hpl := hf1_mul.coeFn_plancherelEquiv_toLp hf2_mul
    have hcomp := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_inv hmp_inv
      (.of_forall fun ξ ↦ inv_inv ξ)
      (MeasureTheory.Lp.plancherelEquiv (mulMeasure μA) (hf2_mul.toLp fMul))
    filter_upwards [hcomp, hmp_inv.quasiMeasurePreserving.ae_eq_comp hpl] with ξ h1 h2
    change (eInv (MeasureTheory.Lp.plancherelEquiv (mulMeasure μA)
        (eMul (hf2.toLp f))) : PontryaginDual (Multiplicative A) → ℂ) ξ = _
    rw [heMul_eq, h1, h2]
    dsimp only [Function.comp_apply]
    rw [MeasureTheory.fourierTransform_def, mulMeasure_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f x * ((ξ⁻¹ (Multiplicative.ofAdd x) : Circle) : ℂ) =
      f x * star ((ξ (Multiplicative.ofAdd x) : Circle) : ℂ)
    rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, RCLike.star_def]
  exact
    { pair_zero_left := fun ξ ↦ by rw [ofAdd_zero, map_one]
      pair_add_left := fun x y ξ ↦ by rw [ofAdd_add, map_mul]
      pair_neg_left := fun x ξ ↦ by rw [ofAdd_neg, map_inv]
      pair_one_right := fun _ ↦ rfl
      pair_mul_right := fun _ _ _ ↦ rfl
      pair_inv_right := fun _ _ ↦ rfl
      continuous_pair := hpair_cont
      μA := μA
      instHaarA := inferInstance
      instSigmaFiniteA := inferInstance
      μDual := μDual
      instHaarDual := inferInstance
      instSigmaFiniteDual := inferInstance
      instInvInvariantDual := inferInstance
      instInnerRegularDual := inferInstance
      plancherel := U
      plancherel_ae_eq_fourierTransform := hU_ft
      plancherel_symm_ae_eq_inverseFourier :=
        ae_eq_inverseFourier_of_plancherel hpair_cont μA μDual U hU_ft
      fourier_inversion := fun {f} hfc hf1 hfHat1 x ↦ by
        let fMul : Multiplicative A → ℂ := fun y ↦ f y.toAdd
        have hf_int : Integrable fMul (mulMeasure μA) :=
          memLp_one_iff_integrable.mp (hf1.comp_measurePreserving (measurePreserving_toAdd μA))
        have hhat_eq : ∀ ξ : PontryaginDual (Multiplicative A),
            MeasureTheory.fourierTransform (mulMeasure μA) fMul ξ =
              ∫ y, f y * star (ξ⁻¹ (Multiplicative.ofAdd y) : ℂ) ∂μA := fun ξ ↦ by
          rw [MeasureTheory.fourierTransform_def, mulMeasure_eq]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          change f y * (ξ (Multiplicative.ofAdd y) : ℂ) =
            f y * star ((ξ⁻¹ (Multiplicative.ofAdd y) : Circle) : ℂ)
          rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, RCLike.star_def,
            Complex.conj_conj]
        have hfHat_inv : Integrable
            (MeasureTheory.fourierTransform (mulMeasure μA) fMul) μDual := by
          have h1 : MemLp (fun ξ : PontryaginDual (Multiplicative A) ↦
              ∫ y, f y * star (ξ⁻¹ (Multiplicative.ofAdd y) : ℂ) ∂μA) 1 μDual :=
            hfHat1.comp_measurePreserving hmp_inv
          exact memLp_one_iff_integrable.mp
            (h1.ae_eq (.of_forall fun ξ ↦ (hhat_eq ξ).symm))
        have hfc_mul : Continuous fMul := hfc.comp continuous_toAdd
        have hinv := hf_int.fourierInversion_of_continuous hfHat_inv hfc_mul
          (Multiplicative.ofAdd x)
        change f x = _ at hinv
        rw [hinv, MeasureTheory.fourierTransform_def,
          ← integral_inv_eq_self (μ := μDual)]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [hhat_eq ξ⁻¹]
        congr 1
        · rw [inv_inv]
        · change (((PontryaginDual.eval (Multiplicative A) (Multiplicative.ofAdd x)⁻¹) ξ⁻¹ :
            Circle) : ℂ) = (ξ (Multiplicative.ofAdd x) : ℂ)
          simp }

@[simp]
theorem canonicalFourierDualityPair_μA {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] [SigmaCompactSpace A]
    [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace (PontryaginDual (Multiplicative A))]
    [BorelSpace (PontryaginDual (Multiplicative A))]
    [SigmaCompactSpace (PontryaginDual (Multiplicative A))]
    (μA : Measure A) [μA.IsAddHaarMeasure] [μA.Regular] :
    (canonicalFourierDualityPair μA).μA = μA := by
  delta canonicalFourierDualityPair
  rfl

private def transportFourierDualityPair {A Dual₁ Dual₂ : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A] [SigmaCompactSpace A]
    [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual₁] [TopologicalSpace Dual₁] [IsTopologicalGroup Dual₁]
    [MeasurableSpace Dual₁] [BorelSpace Dual₁]
    [CommGroup Dual₂] [TopologicalSpace Dual₂] [IsTopologicalGroup Dual₂]
    [LocallyCompactSpace Dual₂] [T2Space Dual₂] [SigmaCompactSpace Dual₂]
    [MeasurableSpace Dual₂] [BorelSpace Dual₂]
    {pair₁ : A → Dual₁ → Circle} {pair₂ : A → Dual₂ → Circle}
    (sys₁ : FourierDualityPair A Dual₁ pair₁) [sys₁.μDual.Regular]
    (e : Dual₂ ≃ₜ* Dual₁)
    (he_pair : ∀ x ξ₂, pair₁ x (e ξ₂) = pair₂ x ξ₂) :
    FourierDualityPair A Dual₂ pair₂ := by
  let _ := sys₁.instHaarA
  let _ := sys₁.instSigmaFiniteA
  let _ := sys₁.instHaarDual
  let _ := sys₁.instSigmaFiniteDual
  let _ := sys₁.instInvInvariantDual
  let μ₂ : Measure Dual₂ := sys₁.μDual.map e.symm
  have hhaar₂ : μ₂.IsHaarMeasure := e.symm.isHaarMeasure_map sys₁.μDual
  have hreg₂ : μ₂.Regular := Measure.Regular.map (μ := sys₁.μDual) e.symm.toHomeomorph
  have hsf₂ : SigmaFinite μ₂ := inferInstance
  have hinv₂ : μ₂.IsInvInvariant := inferInstance
  have hmp_e : MeasurePreserving e μ₂ sys₁.μDual :=
    { measurable := (map_continuous e).measurable
      map_eq := by
        dsimp only [μ₂]
        rw [Measure.map_map (map_continuous e).measurable (map_continuous e.symm).measurable]
        have hid : (e : Dual₂ → Dual₁) ∘ (e.symm : Dual₁ → Dual₂) = id :=
          funext e.apply_symm_apply
        rw [hid, Measure.map_id] }
  have hmp_symm : MeasurePreserving e.symm sys₁.μDual μ₂ :=
    ⟨(map_continuous e.symm).measurable, rfl⟩
  let eLp : Lp ℂ 2 sys₁.μDual ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_e hmp_symm (.of_forall e.apply_symm_apply)
  let U : Lp ℂ 2 sys₁.μA ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := sys₁.plancherel.trans eLp
  have hpair₂ : Continuous (fun p : A × Dual₂ ↦ (pair₂ p.1 p.2 : ℂ)) := by
    have heq : (fun p : A × Dual₂ ↦ (pair₂ p.1 p.2 : ℂ)) =
        (fun q : A × Dual₁ ↦ (pair₁ q.1 q.2 : ℂ)) ∘
          (fun p : A × Dual₂ ↦ (p.1, e p.2)) :=
      funext fun p ↦ congrArg Subtype.val (he_pair p.1 p.2).symm
    rw [heq]
    exact Continuous.comp (g := fun q : A × Dual₁ ↦ (pair₁ q.1 q.2 : ℂ))
      sys₁.continuous_pair (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  have hU_ft : ∀ {f : A → ℂ}, MemLp f 1 sys₁.μA → ∀ (hf2 : MemLp f 2 sys₁.μA),
      (U (hf2.toLp f) : Dual₂ → ℂ) =ᵐ[μ₂]
        fun ξ₂ ↦ ∫ x, f x * star (pair₂ x ξ₂ : ℂ) ∂sys₁.μA := by
    intro f hf1 hf2
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp_e hmp_symm
        (.of_forall e.apply_symm_apply) (sys₁.plancherel (hf2.toLp f)),
      hmp_e.quasiMeasurePreserving.ae_eq_comp
        (sys₁.plancherel_ae_eq_fourierTransform hf1 hf2)] with ξ₂ h1 h2
    change (eLp (sys₁.plancherel (hf2.toLp f)) : Dual₂ → ℂ) ξ₂ = _
    rw [h1, h2]
    dsimp only [Function.comp_apply]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [he_pair x ξ₂])
  exact
    { pair_zero_left := fun ξ₂ ↦ by rw [← he_pair, sys₁.pair_zero_left]
      pair_add_left := fun x y ξ₂ ↦ by
        rw [← he_pair, sys₁.pair_add_left, he_pair, he_pair]
      pair_neg_left := fun x ξ₂ ↦ by rw [← he_pair, sys₁.pair_neg_left, he_pair]
      pair_one_right := fun x ↦ by rw [← he_pair, map_one, sys₁.pair_one_right]
      pair_mul_right := fun x ξ₂ η₂ ↦ by
        rw [← he_pair, map_mul, sys₁.pair_mul_right, he_pair, he_pair]
      pair_inv_right := fun x ξ₂ ↦ by
        rw [← he_pair, map_inv, sys₁.pair_inv_right, he_pair]
      continuous_pair := hpair₂
      μA := sys₁.μA
      instHaarA := sys₁.instHaarA
      instSigmaFiniteA := sys₁.instSigmaFiniteA
      μDual := μ₂
      instHaarDual := hhaar₂
      instSigmaFiniteDual := hsf₂
      instInvInvariantDual := hinv₂
      instInnerRegularDual := inferInstance
      plancherel := U
      plancherel_ae_eq_fourierTransform := hU_ft
      plancherel_symm_ae_eq_inverseFourier :=
        ae_eq_inverseFourier_of_plancherel hpair₂ sys₁.μA μ₂ U hU_ft
      fourier_inversion := fun {f} hfc hf1 hfHat1 x ↦ by
        have hft_eq : ∀ ξ₁ : Dual₁,
            (∫ y, f y * star (pair₁ y ξ₁ : ℂ) ∂sys₁.μA) =
              ∫ y, f y * star (pair₂ y (e.symm ξ₁) : ℂ) ∂sys₁.μA := fun ξ₁ ↦
          integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [← he_pair y (e.symm ξ₁), e.apply_symm_apply])
        have hfHat1' : MemLp (fun ξ₁ ↦ ∫ y, f y * star (pair₁ y ξ₁ : ℂ) ∂sys₁.μA)
            1 sys₁.μDual :=
          ((hfHat1.comp_measurePreserving hmp_symm).ae_eq
            (.of_forall fun ξ₁ ↦ (hft_eq ξ₁).symm))
        rw [sys₁.fourier_inversion hfc hf1 hfHat1' x]
        have hmap := integral_map_equiv e.symm.toHomeomorph.toMeasurableEquiv
          (μ := sys₁.μDual)
          (fun ξ₂ : Dual₂ ↦ (∫ y, f y * star (pair₂ y ξ₂ : ℂ) ∂sys₁.μA) * (pair₂ x ξ₂ : ℂ))
        dsimp only [μ₂]
        rw [show (e.symm.toHomeomorph.toMeasurableEquiv : Dual₁ → Dual₂) = e.symm from rfl]
          at hmap
        rw [hmap]
        refine integral_congr_ae (.of_forall fun ξ₁ ↦ ?_); dsimp only
        rw [← hft_eq ξ₁, ← he_pair x (e.symm ξ₁), e.apply_symm_apply] }

/-- Canonical `SubgroupFourierDuality` on any σ-compact locally compact Hausdorff additive abelian
group `G` with σ-compact Pontryagin dual and any closed subgroup `H ≤ G`, equipped with arbitrary
regular additive Haar measures `μG` on `G` and `μH` on `H` (`prelim.tex` §2.1, `lem:Fubini`). -/
def canonicalSubgroupFourierDuality {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [SigmaCompactSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (μG : Measure G) [μG.IsAddHaarMeasure] [μG.Regular]
    (μH : Measure H) [μH.IsAddHaarMeasure] [μH.Regular] :
    SubgroupFourierDuality G H := by
  have _ : LocallyCompactSpace H := hH.locallyCompactSpace
  have _ : SigmaCompactSpace H := hH.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let hPerp : IsClosed
      ((PontryaginDual.dualAnnihilator H.toSubgroup :
        Subgroup (PontryaginDual (Multiplicative G))) :
        Set (PontryaginDual (Multiplicative G))) :=
    PontryaginDual.isClosed_dualAnnihilator H.toSubgroup
  have _ : IsClosed
      ((PontryaginDual.dualAnnihilator H.toSubgroup :
        Subgroup (PontryaginDual (Multiplicative G))) :
        Set (PontryaginDual (Multiplicative G))) := hPerp
  let _ : LocallyCompactSpace (Multiplicative G) := locallyCompactSpace_multiplicative G
  let _ : T2Space (Multiplicative G) := t2Space_multiplicative G
  let _ : LocallyCompactSpace (Multiplicative H) := locallyCompactSpace_multiplicative H
  let _ : T2Space (Multiplicative H) := t2Space_multiplicative H
  have _ : LocallyCompactSpace (PontryaginDual (Multiplicative G)) := inferInstance
  have _ : LocallyCompactSpace (PontryaginDual (Multiplicative H)) := inferInstance
  let eQuot := quotientAnnihilatorEquivSubgroupDual hH
  have _ : LocallyCompactSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    eQuot.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have _ : T2Space
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    inferInstance
  have _ : SigmaCompactSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    sigmaCompactSpace_of_surjective QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  have _ : SigmaCompactSpace (PontryaginDual.dualAnnihilator H.toSubgroup) :=
    hPerp.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative H)) :=
    sigmaCompactSpace_of_surjective eQuot.continuous eQuot.surjective
  let sysG := canonicalFourierDualityPair μG
  have _ : sysG.μDual.IsHaarMeasure := sysG.instHaarDual
  have _ : sysG.μDual.Regular := by
    change (MeasureTheory.plancherelMeasure (mulMeasure μG)).Regular
    infer_instance
  let sysH₀ := canonicalFourierDualityPair μH
  have _ : sysH₀.μDual.IsHaarMeasure := sysH₀.instHaarDual
  have _ : sysH₀.μDual.Regular := by
    change (MeasureTheory.plancherelMeasure (mulMeasure μH)).Regular
    infer_instance
  let sysH := transportFourierDualityPair sysH₀ eQuot
    (fun x ξH ↦ quotientAnnihilatorEquivSubgroupDual_apply hH ξH x)
  have _ : sysH.μDual.IsHaarMeasure := sysH.instHaarDual
  have _ : sysH.μDual.Regular := by
    change (sysH₀.μDual.map eQuot.symm).Regular
    exact Measure.Regular.map (μ := sysH₀.μDual) eQuot.symm.toHomeomorph
  let _ : MeasurableSpace (Multiplicative G ⧸ H.toSubgroup) := borel _
  have _ : BorelSpace (Multiplicative G ⧸ H.toSubgroup) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative G ⧸ H.toSubgroup)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative G ⧸ H.toSubgroup)) := ⟨rfl⟩
  have hHc : IsClosed ((H.toSubgroup : Subgroup (Multiplicative G)) : Set (Multiplicative G)) := hH
  have _ : ((mulMeasure μH).map (multSubgroupEquiv H)).IsHaarMeasure :=
    (multSubgroupEquiv H).isHaarMeasure_map (mulMeasure μH)
  have _ : ((mulMeasure μH).map (multSubgroupEquiv H)).Regular :=
    Measure.Regular.map (μ := mulMeasure μH) (multSubgroupEquiv H).toHomeomorph
  let μQuotG := MeasureTheory.weilQuotientMeasure (G := Multiplicative G) hHc (mulMeasure μG)
    ((mulMeasure μH).map (multSubgroupEquiv H))
  have _ : μQuotG.IsHaarMeasure :=
    MeasureTheory.weilQuotientMeasure_isHaarMeasure hHc (mulMeasure μG) _
  have _ : μQuotG.Regular :=
    MeasureTheory.weilQuotientMeasure_regular hHc (mulMeasure μG) _
  let ν₀ : Measure (PontryaginDual.dualAnnihilator H.toSubgroup) :=
    PontryaginDual.annihilatorMeasure (G := Multiplicative G) hHc
      (MeasureTheory.plancherelMeasure μQuotG)
  have _ : ν₀.IsHaarMeasure := inferInstance
  have _ : ν₀.Regular := inferInstance
  let νQ := MeasureTheory.weilQuotientMeasure hPerp sysG.μDual ν₀
  have _ : νQ.IsHaarMeasure := MeasureTheory.weilQuotientMeasure_isHaarMeasure hPerp sysG.μDual ν₀
  have _ : νQ.Regular := MeasureTheory.weilQuotientMeasure_regular hPerp sysG.μDual ν₀
  let c : ℝ≥0 := Measure.haarScalarFactor sysH.μDual νQ
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure sysH.μDual νQ
  have hμH_eq : sysH.μDual = (c : ℝ≥0∞) • νQ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular sysH.μDual νQ
  let μPerp : Measure (PontryaginDual.dualAnnihilator H.toSubgroup) :=
    ((c⁻¹ : ℝ≥0) : ℝ≥0∞) • ν₀
  have hhaar_perp : μPerp.IsHaarMeasure :=
    isHaarMeasure_nnreal_smul ν₀ (inv_ne_zero hc_pos.ne')
  have _ : SigmaFinite sysG.μDual := sysG.instSigmaFiniteDual
  exact
    { isClosed_subgroup := hH
      systemG := sysG
      systemH := sysH
      μPerp := μPerp
      instHaarPerp := hhaar_perp
      instSigmaFinitePerp := inferInstance
      instInvInvariantPerp := inferInstance
      weil_lintegral := fun {Φ} hΦ ↦ by
        have hfib_meas : ∀ᵐ ξH ∂νQ,
            AEMeasurable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
              Φ (ξH.out * ξPerp.1)) ν₀ := by
          obtain ⟨Φm, hΦm_meas, hΦm_ae⟩ := hΦ
          filter_upwards [MeasureTheory.ae_of_ae_weilQuotientMeasure hPerp sysG.μDual ν₀ hΦm_ae]
            with ξH hξH
          have hξH' : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
              Φm (ξH.out * ξPerp.1)) =ᵐ[ν₀]
                fun ξPerp ↦ Φ (ξH.out * ξPerp.1) :=
            hξH.mono fun _ h ↦ h.symm
          exact (hΦm_meas.comp
            ((continuous_const_mul ξH.out).comp continuous_subtype_val).measurable
              ).aemeasurable.congr hξH'
        have hfib_smul : ∀ᵐ ξH ∂sysH.μDual,
            AEMeasurable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
              Φ (ξH.out * ξPerp.1)) μPerp := by
          have hfib_νQ : ∀ᵐ ξH ∂νQ,
              AEMeasurable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
                Φ (ξH.out * ξPerp.1)) μPerp :=
            hfib_meas.mono fun _ h ↦ by dsimp only [μPerp]; exact h.smul_measure _
          rw [hμH_eq]
          rw [Filter.Eventually, mem_ae_iff] at hfib_νQ ⊢
          simp [smul_apply, hfib_νQ]
        have hq_meas₀ : AEMeasurable (MeasureTheory.quotientLIntegral ν₀ Φ) νQ :=
          MeasureTheory.aemeasurable_quotientLIntegral hPerp sysG.μDual ν₀ hΦ
        have hpt : ∀ ξH,
            (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
              Φ (ξH.out * ξPerp.1) ∂μPerp) =
              (c⁻¹ : ℝ≥0∞) * MeasureTheory.quotientLIntegral ν₀ Φ ξH := fun ξH ↦ by
          dsimp only [μPerp]
          rw [MeasureTheory.quotientLIntegral_def, lintegral_smul_measure, smul_eq_mul,
            ENNReal.coe_inv hc_pos.ne']
        have hq_meas : AEMeasurable
            (fun ξH ↦ ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
              Φ (ξH.out * ξPerp.1) ∂μPerp) sysH.μDual := by
          rw [funext hpt, hμH_eq]
          exact (hq_meas₀.const_mul _).smul_measure _
        refine ⟨hfib_smul, hq_meas, ?_⟩
        rw [lintegral_congr hpt, hμH_eq, lintegral_smul_measure, smul_eq_mul,
          lintegral_const_mul'' _ hq_meas₀, ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc_pos.ne') ENNReal.coe_ne_top,
          one_mul]
        exact (MeasureTheory.lintegral_quotientLIntegral_eq hPerp sysG.μDual ν₀ hΦ).symm }

@[simp]
theorem canonicalSubgroupFourierDuality_μG {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [SigmaCompactSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (μG : Measure G) [μG.IsAddHaarMeasure] [μG.Regular]
    (μH : Measure H) [μH.IsAddHaarMeasure] [μH.Regular] :
    (canonicalSubgroupFourierDuality hH μG μH).systemG.μA = μG := by
  delta canonicalSubgroupFourierDuality canonicalFourierDualityPair
  rfl

@[simp]
theorem canonicalSubgroupFourierDuality_μH {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [SigmaCompactSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (μG : Measure G) [μG.IsAddHaarMeasure] [μG.Regular]
    (μH : Measure H) [μH.IsAddHaarMeasure] [μH.Regular] :
    (canonicalSubgroupFourierDuality hH μG μH).systemH.μA = μH := by
  delta canonicalSubgroupFourierDuality transportFourierDualityPair canonicalFourierDualityPair
  rfl

end GeneralLCADuality

end Papers.arxiv_2608_04853
